import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 1053952271081603100) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1053954470105055308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 6272586620770541846548) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 221195) (lf 100059182432267) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 126450683084844) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579145) (lf 1117021358502264928) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 991289) (lf 900819985864540214) (lf 991289) (lf 991289)) (node (lf 9076798002144061571222) (lf 6493992579054663139336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 936836690403262496) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 131950455947360) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311429) (lf 1035947767908483130) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 6051198665889813790732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 909820590197129258) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 1053959967663112220) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 8855419056655101018196) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161865) (lf 7969714097152671875092) (lf 7584161865) (lf 7584161865))) (node (node (lf 112159649513604) (lf 119856096297012) (lf 112159649513604) (lf 112159649513604)) (node (lf 131953275027600) (lf 109955995090996) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 972859989864153110) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 1117002667811340360) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 918834385984782390) (lf 1564855) (lf 1564855)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7010528450110397169700) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 918844281589432392) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 936849884542795832) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 2953019403) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 1117024657037197340) (lf 7046832137) (lf 7046832137)) (node (lf 6376005711) (lf 8855419057754612645974) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 7969759133148945661972) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 6051207670890045292552) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 6494019610548032061466) (lf 2023639) (lf 2023639))) (node (node (lf 963870386419851398) (lf 1080980466318344203) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 1117012018962530504) (lf 8781442887394336833544) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178785) (lf 882795693897973796) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 125351036813340) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 8634040106774604464200) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 6272631652368769122316) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473749) (lf 7969930297422576746566) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 6442680331) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 963880277192015916) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1080983764853325914) (lf 16040714439) (lf 16040714439)) (node (lf 16040943847) (lf 972858890352525332) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456909) (lf 109960223064122) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 1035947767908483124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110882003) (lf 6272586614173472079880) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577847519) (lf 7969732118148251156512) (lf 16577847519) (lf 16577847519))) (node (node (lf 5972860937) (lf 119853210615819) (lf 5972860937) (lf 5972860937)) (node (lf 55530505183301) (lf 963880277192015930) (lf 55530505183301) (lf 55530505183301)) (node (lf 120410617757850) (lf 7674737322161552801800) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522861) (lf 7969822193439333613606) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 900819985864507420) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 8855464086054305038408) (lf 114912455614601) (lf 114912455614601)) (node (lf 108203214782563297027211302) (lf 909804097522712588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 3506539) (lf 548871) (lf 548871)) (node (lf 3691372583) (lf 1117004865827602460) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161895) (lf 7674539170375017906196) (lf 7584161895) (lf 7584161895))) (node (node (lf 1269899) (lf 9328607284) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1117018059967332396) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118984) (lf 9150639028225121796196) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507124760752) (lf 765694407004733462) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 963880280748900424) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 1080963973643714614) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 7305649318299359805448) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 6272640672762163413028) (lf 3244301) (lf 3244301))) (node (node (lf 119857170497674) (lf 136348502524000) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412634141899923931268) (lf 125351037239354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 6789068428839538032652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 936845486496284720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 1026940568519524380) (lf 7046832167) (lf 7046832167)) (node (lf 1495239061920055308) (lf 1053958868151566420) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 6493992585651732906004) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 126452897726516) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 954873077803057204) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 6124985639985762959368) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 6493974574551758274586) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 1117004865827602443) (lf 3691175955) (lf 3691175955)) (node (lf 12819292319) (lf 954863183003811894) (lf 12819292319) (lf 12819292319)) (node (lf 8120901717) (lf 747672311913824264) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 6789194542823244169252) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1117019159478976523) (lf 6375596059) (lf 6375596059)) (node (lf 8486466154191170060422) (lf 9150503904843137646664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8634112179769926238370) (lf 7453178237092054122508) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440973) (lf 972881980096708670) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 100059182235659) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848186376) (lf 119852807651372) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7449731147) (lf 1053959967663194198) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 7969822183543728963604) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 954863185889493046) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1035944469373550644) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 6789077433839769534472) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577650871) (lf 765696606027989018) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825393685) (lf 981902372551442443) (lf 3825393685) (lf 3825393685)) (node (lf 5033746499) (lf 1035927976699232310) (lf 5033746499) (lf 5033746499)) (node (lf 52232909905947) (lf 7969822176946659196936) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 1071946878650482724) (lf 3227943) (lf 3227943))) (node (node (lf 6509830173) (lf 100059182432284) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 8412697192288196706376) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391796839) (lf 738667311682322444) (lf 65428391796839) (lf 65428391796839)) (node (lf 3408215) (lf 972888577166475338) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 131948911755275) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 1080973869248479276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 9150621008329054142554) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 6051252714582900473878) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 117653516009483) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 126450683084852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 7969687068957837836296) (lf 122610110881943) (lf 122610110881943)) (node (lf 16510730430) (lf 747685506053357600) (lf 16510730430) (lf 16510730430))) (node (node (lf 5973155873) (lf 1117012563415990362) (lf 5973155873) (lf 5973155873)) (node (lf 97926681079912863791333380) (lf 1035937872303685690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690001951) (lf 8781541966586139164680) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473717) (lf 882796793409601574) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 1035927976698888220) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 9150620998433449492552) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 5903633724897170210836) (lf 135805726941383) (lf 135805726941383)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 1026937269984591900) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 8486466160781729382484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 6125039689778361270292) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 112159514787892) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 900819985864507444) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823225868432) (lf 9150666053121420951658) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 7305793441184017317910) (lf 974899) (lf 974899))) (node (node (lf 3557007381) (lf 109960223260744) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629402) (lf 7896107283534492270646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401685) (lf 738665112659066888) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 1035953267949748324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 136347495694394) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 855785091249979448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 3825606693) (lf 126450683084828) (lf 3825606693) (lf 3825606693)) (node (lf 114362968260804) (lf 8855473099850629562452) (lf 114362968260804) (lf 114362968260804)) (node (lf 13355938164155175485482) (lf 7969732111551181389844) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695889) (lf 128652189450292) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 1026930672914726964) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 7231790284410349322248) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7969714100451206758426) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 963886877818667092) (lf 5838921751) (lf 5838921751)) (node (lf 12819308721) (lf 9150539923744552026166) (lf 12819308721) (lf 12819308721)) (node (lf 8120901705) (lf 765686710423339016) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 1117024658043895920) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727339044) (lf 6051252709085342334988) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 7674755369545411149892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 109960491499548) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1026920777309929516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 8855473100950141190230) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143398363182) (lf 7674737328758622568468) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731785) (lf 981884783653765174) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 981902372551442484) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 7674521149379438624776) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 909811794104107034) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972959255) (lf 117654187327499) (lf 5972959255) (lf 5972959255)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224209946) (lf 7305793433487435923464) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457321) (lf 7674638259462424887334) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 117653515960348) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 9150566955237920948296) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808365639) (lf 747674510937079820) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391835) (lf 1071975465952804952) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 3892674571) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 116554675683372) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 1035953265466703968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 7969714098252183502870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 9060483130) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1080989262411497524) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 6493974564656153624584) (lf 122609976631447) (lf 122609976631447)) (node (lf 991345) (lf 8781442900588476366880) (lf 991345) (lf 991345))) (node (node (lf 10330573028833030733832) (lf 125351037239307) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 125907840311491) (lf 112156629106746) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393488019486) (lf 8191291192222633558024) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408183) (lf 972868785957175334) (lf 3408183) (lf 3408183))) (node (node (lf 3557138469) (lf 6442926108) (lf 3557138469) (lf 3557138469)) (node (lf 972888033719779464) (lf 954875277631717452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720846534) (lf 6789077440436839301140) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1117009263874179100) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 981901273442500692) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 7010483405318030360596) (lf 8121032805) (lf 8121032805))) (node (node (lf 112709673787525) (lf 117656804573236) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 1026920777309929524) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 5903588682303826657288) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 7969885235038023893014) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 1035937874518523976) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732412989545260630046) (lf 8486403093894271664182) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426882121) (lf 6789149491433807593480) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 1117018059967332363) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 1117024657037197370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 666609717644263436) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 7674737348549831868472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 1080989262411497500) (lf 7046897701) (lf 7046897701)) (node (lf 114362968211596) (lf 981902372954128470) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 7305658332095684329492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 136348770959412) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 1117002666804314164) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 7969660047360073564168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 7010501423015074758682) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 116557561462868) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515681) (lf 8486466144289054965814) (lf 1515681) (lf 1515681)) (node (lf 136903762026697) (lf 7453277314084833198088) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375389) (lf 7674674287159932289060) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 109955994976284) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 7305631306099873546252) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 936856481612562500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 117653515763723) (lf 73735) (lf 73735)) (node (lf 128654337392778) (lf 6442926124) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893198023) (lf 9150666042126304673878) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 7969903248337021779988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1080981565829988404) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 8781325793804024987656) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712122584) (lf 6272631663363885400096) (lf 16712122584) (lf 16712122584))) (node (node (lf 2214764553) (lf 1035945571099918422) (lf 2214764553) (lf 2214764553)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 122610245001371) (lf 8191237149027105013768) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 7231952430489609371686) (lf 3375405) (lf 3375405))) (node (node (lf 6644129827) (lf 126450682724380) (lf 6644129827) (lf 6644129827)) (node (lf 114912455614661) (lf 1080973869248675912) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798918) (lf 765688909446594572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291))) (node (node (node (lf 109960827576454) (lf 9328918572) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 1117010363385823276) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461164236816) (lf 1053968763756265568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161873) (lf 7969732112650693017622) (lf 7584161873) (lf 7584161873))) (node (node (lf 10134659219) (lf 126450682773515) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1117019159478976564) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 7674566185375712411656) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260675) (lf 7674728328156437577760) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 126453166162016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 117654187327546) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 1071931485487693832) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 792726999885283370) (lf 3440955) (lf 3440955))) (node (node (lf 11074289796) (lf 981894675969933340) (lf 11074289796) (lf 11074289796)) (node (lf 50033081294923) (lf 9150548943038434689100) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720617126) (lf 675621314945531924) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 15302172804) (lf 1080973869248479260) (lf 15302172804) (lf 15302172804)) (node (lf 99740291233317385788735498) (lf 1080976068271931468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274597) (lf 7010456383720266088468) (lf 7047274597) (lf 7047274597))) (node (node (lf 352267) (lf 100064886702132) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 128649974775852) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1117024657037197408) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175186128) (lf 7969741119849947774998) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013723795) (lf 954873081225707592) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 981884780365168694) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 6789140484234552836104) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 8781587015776552484896) (lf 3383707) (lf 3383707))) (node (node (lf 86871821664394) (lf 131948912312331) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182341) (lf 1053962166686400570) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 6124985642184786214924) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 972870984980430890) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 7046750245) (lf 1080981565829988380) (lf 7046750245) (lf 7046750245)) (node (lf 1495239061920104516) (lf 9150566961834990714964) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121032777) (lf 720657311219318804) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 9060483124) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 6442926132) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 6051252716781923729434) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 1117002668079775816) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564847) (lf 9150503894947532996662) (lf 1564847) (lf 1564847)) (node (lf 6510288981) (lf 7674593206973476683784) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 7674611236765148987428) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1080990361923141643) (lf 6375612447) (lf 6375612447)) (node (lf 127008023060679) (lf 8412634141893413404744) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007331) (lf 6493947545257412608012) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 972878681561825336) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 9060122652) (lf 9463472261) (lf 9463472261)) (node (lf 7046897673) (lf 100059182432300) (lf 7046897673) (lf 7046897673)) (node (lf 7449747535) (lf 9150566962934502342742) (lf 7449747535) (lf 7449747535)) (node (lf 1071985919098699946) (lf 765693307493105684) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 900819990360948790) (lf 1695919) (lf 1695919)) (node (lf 93696104730989123407855654) (lf 981901273039798324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 6124994647185017716744) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 6789167515727921758234) (lf 2023607) (lf 2023607))) (node (node (lf 7896026205551422750854) (lf 1117009264881107028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 8855419040162426601526) (lf 4765294659) (lf 4765294659)) (node (lf 136354006221000) (lf 7231952413996934955016) (lf 136354006221000) (lf 136354006221000)) (node (lf 3277089) (lf 891802893152731172) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 128649974349852) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 8855401035659521736776) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369535652) (lf 7010501415318493364236) (lf 15369535652) (lf 15369535652)) (node (lf 3490133) (lf 936857581124190278) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 9328918556) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 981894675969933356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1117012562409160794) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 6051225692985136201750) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940557) (lf 109960491499578) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1080983764853276724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 7231817306008113594376) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577847487) (lf 738678306798600224) (lf 16577847487) (lf 16577847487))) (node (node (lf 5973155861) (lf 119856096346202) (lf 5973155861) (lf 5973155861)) (node (lf 55531042054213) (lf 981894675969933370) (lf 55531042054213) (lf 55531042054213)) (node (lf 999919527894007962) (lf 7969885227341442498568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375413) (lf 8191183122324250886182) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 954863182198259740) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 9150611991234194735176) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 936825695286984716) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 963886874261880860) (lf 6912598055) (lf 6912598055)) (node (lf 129206375243971) (lf 9150666036628746534988) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755017) (lf 7969687075554907602964) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 109960223064116) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1117019159478976556) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 9150666049822886068324) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16174940336) (lf 792716004769005590) (lf 16174940336) (lf 16174940336))) (node (node (lf 7748434236364146507923) (lf 981894678989979720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1116992771199549494) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 7453223270889304653832) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 136347495694347) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 126450683084858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510223393) (lf 7010429357724455305228) (lf 6510223393) (lf 6510223393)) (node (lf 3178821) (lf 972874283515314224) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 3825524745) (lf 1080983764853276700) (lf 3825524745) (lf 3825524745)) (node (lf 114912724082885) (lf 1080980466318442580) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 7231862348601457147924) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 126450682724363) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 963880277192015924) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 6493920521460625080328) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 1117004867103031372) (lf 5838659603) (lf 5838659603)) (node (lf 1564857) (lf 8486457137089800208438) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 8781397851398063046664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489772093574) (lf 7896161336625625464904) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 100064886702108) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 6442876972) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1080981565830070358) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833871) (lf 828743702276407316) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 963870384875814966) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1053958868151468084) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 7231799291609604079624) (lf 117112082825364) (lf 117112082825364)) (node (lf 2039929) (lf 828747000811290650) (lf 2039929) (lf 2039929))) (node (node (lf 5972877333) (lf 981902375839809622) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 1053942375477149750) (lf 13356277955) (lf 13356277955)) (node (lf 52232909840411) (lf 828737105206640648) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 6789167522324991524902) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 109955995041820) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745221) (lf 8486484168583169130568) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 6494001588452941152268) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 972891875701358672) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73733) (lf 136347495137291) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 1117002666804314156) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855491117547673960538) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 6125039690877872898070) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 117657073008698) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 128649974775860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 693629116385280008) (lf 135804250415303) (lf 135804250415303)) (node (lf 16510599358) (lf 765699904562872352) (lf 16510599358) (lf 16510599358))) (node (node (lf 5973155849) (lf 1117012562409111563) (lf 5973155849) (lf 5973155849)) (node (lf 97926681115943860034904068) (lf 1053952271081603130) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 52232909938767) (lf 7674755336560062316552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 7969885243834116915238) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 1080963973643681820) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013001) (lf 8855491107652069310536) (lf 119311039013001) (lf 119311039013001)) (node (lf 135805726941351) (lf 6124994653782087483412) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 1035944469373550620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 8634040113371674230868) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129454227529) (lf 6272613642368306118676) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 116557292929076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 109957605818379) (lf 5704491029) (lf 5704491029)) (node (lf 1414162721943142426) (lf 8043681236124437119030) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348809) (lf 8781388844198808289288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 1053967664244621323) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 1117018059967332410) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7305793459875714990136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 128649974775836) (lf 3288637449) (lf 3288637449)) (node (lf 936861435992506508) (lf 9150621005030519259220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962059) (lf 738671709728833556) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 131948911951883) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 1035937872303685684) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 7305577260705321746440) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 6125057707475405668378) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 981901273039798283) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819308705) (lf 8043744286519220420662) (lf 12819308705) (lf 12819308705)) (node (lf 119311441764553) (lf 6789194527430081380360) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277083) (lf 792723701350400036) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 1117024658312331376) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 8486457146985404858440) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134550210374361710628) (lf 6125039685380314759180) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 909834883848290372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 116557292929052) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 1080963973643681836) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 9150621006130030886998) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 7969885233938512265236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 100064618610742) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 117654187327540) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 7969669054559328321544) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 936833391868379162) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825393673) (lf 117657073090646) (lf 3825393673) (lf 3825393673)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 1558295504352788506) (lf 7453367386077380771848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7969786164642314584102) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 119852807651356) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1026930672914923592) (lf 48933703852041) (lf 48933703852041)) (node (lf 56631493189671) (lf 6789167508031340363788) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))) (node (node (node (lf 900799099506311300) (lf 116557292929068) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1026937269984591916) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 1053967664244621408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913457) (lf 720658410730946582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 6442926091) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 1117018059967332404) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 6789122469836043321352) (lf 118211661586583) (lf 118211661586583)) (node (lf 991329) (lf 7969822190140798730272) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 125353654517856) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1117004865827602490) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 936823496263729160) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 8781623047872106397734) (lf 3522871) (lf 3522871))) (node (node (lf 6778363941) (lf 136347495383068) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819656) (lf 8855392030659290234956) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720846502) (lf 7010438369321756573716) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 981902372551442460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8412697198885266473044) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047258185) (lf 7305631310497920057364) (lf 7047258185) (lf 7047258185))) (node (node (lf 79174300680324) (lf 117653515960331) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583703085) (lf 1053942375476805684) (lf 7583703085) (lf 7583703085)) (node (lf 5839151171) (lf 6124949611188743929864) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 891795196571336726) (lf 2023651) (lf 2023651))) (node (node (lf 10000416900) (lf 1035937874786959432) (lf 10000416900) (lf 10000416900)) (node (lf 1432179320012783646) (lf 8633977046484216512566) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 5973401673) (lf 7010510420318724866056) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 747687705076613156) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 1117018061242564708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217821735768226848774) (lf 7822338331533634011208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7969885253729721565240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 1117018059967332380) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 8412697199984778100822) (lf 1695823) (lf 1695823)) (node (lf 130857656139978) (lf 7674593213570546450452) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433735) (lf 100064618299446) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 954875276826345524) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 666607518621007880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130775) (lf 738675008263716890) (lf 16712130775) (lf 16712130775))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1450145) (lf 8634040096878999814198) (lf 1450145) (lf 1450145)) (node (lf 1117012018962530504) (lf 7969786148149640167432) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440925) (lf 8191183121224739258404) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 116553870049308) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 963880277863219272) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369781444) (lf 7453205258689818394636) (lf 15369781444) (lf 15369781444)) (node (lf 3375445) (lf 972885278631592004) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 117657073008668) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 136347495383084) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1026940568519573594) (lf 14966972619) (lf 14966972619)) (node (lf 16175194343) (lf 909808495569223700) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 1035927979182309430) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1117010363385823284) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 5903651732698609958920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712122552) (lf 6493992592248802672672) (lf 16712122552) (lf 16712122552))) (node (node (lf 3825475605) (lf 1035945571368353878) (lf 3825475605) (lf 3825475605)) (node (lf 15235375299) (lf 9150666024534118629430) (lf 15235375299) (lf 15235375299)) (node (lf 122060489244874) (lf 882780300735184904) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 7305739406784581795878) (lf 3391789) (lf 3391789))) (node (node (lf 87650737709102135901454371) (lf 128649974415388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 119310502125765) (lf 1117002666804510792) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798886) (lf 792710507210866700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 109960827576452) (lf 136347495268363) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 119853210615852) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1080990361923141728) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584161841) (lf 738672809240461334) (lf 7584161841) (lf 7584161841))) (node (node (lf 10403094675) (lf 136347495383047) (lf 10403094675) (lf 10403094675)) (node (lf 466997) (lf 1080992560946430004) (lf 466997) (lf 466997)) (node (lf 135804116066455) (lf 7969714090555602108424) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 882793494874718240) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 128651921014880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 1035945568885194810) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038159) (lf 5534689831825006821388) (lf 14967038159) (lf 14967038159)) (node (lf 3473723) (lf 828755796904312874) (lf 3473723) (lf 3473723))) (node (node (lf 15302172834) (lf 109957605818396) (lf 15302172834) (lf 15302172834)) (node (lf 58829979623499) (lf 9150566957436944203852) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 5903651739295679725588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1117002666804314140) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1117004865827766348) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 7305604288900155785236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 614411) (lf 9060171828) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 131948912312364) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 8855473108646722584676) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175186096) (lf 747680008495218710) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161207443) (lf 954873081494143048) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 100062001053750) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061472918) (lf 7010501413119470108680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 972865487422292000) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 131950724382816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 1080983764853276730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 6272559594774731063308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 828759095439196208) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 3825606695) (lf 1117010363385823260) (lf 3825606695) (lf 3825606695)) (node (lf 1495239061920104460) (lf 1026937269984690260) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925227) (lf 8781370836397368541204) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 9328918580) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 136347495383092) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 5903624711100845686792) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691))) (node (node (lf 14228299908) (lf 112159514951756) (lf 14228299908) (lf 14228299908)) (node (lf 1564831) (lf 7896161326730020814902) (lf 1564831) (lf 1564831)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 7969759141945038684196) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1080990363735162982) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 8486421118188385828936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442819) (lf 7010456379322219577356) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 1071957873766760504) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 3489890315) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848202788) (lf 109955995041836) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 5302214727) (lf 1026938369496318038) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 792714905257377812) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 93696104730989123407855638) (lf 116554675683380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551708356) (lf 6272568599774962565128) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780949) (lf 1117009263874179083) (lf 2214780949) (lf 2214780949)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 136354006204616) (lf 7305739390291907379208) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359011) (lf 936838889426518052) (lf 3359011) (lf 3359011))) (node (node (lf 1318945) (lf 131948911886364) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 9150548940839411433544) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7453223273088327909388) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 972886378143219782) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 125353654517788) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 109957605818412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 8855464095949909688410) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 6125012669280108625942) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 116557292929082) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 7305604282303086018568) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040845503) (lf 6494001599448057430048) (lf 16040845503) (lf 16040845503))) (node (node (lf 3825475593) (lf 1026940568519524363) (lf 3825475593) (lf 3825475593)) (node (lf 55531042086981) (lf 109957605818426) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 828753597881057318) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 981884780365135900) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 8634112164368642523208) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526567) (lf 972854492306014220) (lf 131407143526567) (lf 131407143526567)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3244399) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 981901273039798300) (lf 6912663591) (lf 6912663591)) (node (lf 129207314784459) (lf 963886874932985940) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032807) (lf 8781343814799604269076) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 109955995041803) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1117021358502264876) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 9150639029324633423974) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 7969822184643240591382) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 7527172402059630149686) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 7674584199774221926408) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 136348770959456) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 128649974775866) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 7231790286609372577804) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195205) (lf 8781623053369664536624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 7046897703) (lf 1117012562409111580) (lf 7046897703) (lf 7046897703)) (node (lf 112713566560397) (lf 1117009263874277460) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 7305649324896429572116) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302673) (lf 126453166161972) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 981894675969933364) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 6789068426640514777096) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691241495) (lf 963886877550231636) (lf 3691241495) (lf 3691241495)) (node (lf 1564849) (lf 8634031089679745056822) (lf 1564849) (lf 1564849)) (node (lf 6510288969) (lf 7231889363602151653384) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 7453277329477995986980) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1117021359509012586) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 8043735289215570313288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 7969687071156861091852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 7969885260326791331908) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 3892543499) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 136347495333932) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1117010363385905238) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 7969849205141493235732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 963870381587218443) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1080980466318344244) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761551593620) (lf 7305586267904576503816) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147481) (lf 7674728324857902694426) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214780937) (lf 117654187327495) (lf 2214780937) (lf 2214780937)) (node (lf 13624713411) (lf 1080963973644025910) (lf 13624713411) (lf 13624713411)) (node (lf 1558297154224275530) (lf 7305766411889671651336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309863) (lf 765703203097755686) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 112155286732828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 8634058121173113978952) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616103) (lf 6789149493632830849036) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 8781623070961850581072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598025) (lf 136348770959388) (lf 598025) (lf 598025)) (node (lf 3288719403) (lf 963886874261880876) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 9150639022727563657306) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 6493974572352735019030) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 119852807700491) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 131948912312372) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 6051252706886319079432) (lf 119311441649815) (lf 119311441649815)) (node (lf 15973728446) (lf 7674638256163890004000) (lf 15973728446) (lf 15973728446))) (node (node (lf 10330573028833030750228) (lf 1117012563684425818) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 125907571876035) (lf 1080973869248479290) (lf 125907571876035) (lf 125907571876035)) (node (lf 105784551419033653416149022) (lf 909801898499457032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 891803992664358950) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 1116992771199516700) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 9150639012831959007304) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143297191) (lf 6272568606372032331796) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1053958868151468060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 8855401042256591503444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161893) (lf 6493974571253223391252) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000833945388945089052676) (lf 116553870114827) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 981884780365135924) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 5534653800828964536328) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059))) (node (node (lf 5704425477) (lf 109960491696200) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 900819987475267638) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 6272640657369000624136) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7453232293481722200100) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 1117018059967332359) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687883331) (lf 1117019159478976570) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 7969876246530466807864) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 7046832165) (lf 131948912312348) (lf 7046832165) (lf 7046832165)) (node (lf 114362968260748) (lf 9150639019429028773972) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 6494001592850987663380) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 136348502523956) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 1053952271081603124) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522516036) (lf 7453151213295266594824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 6272631660065350516762) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 981901276328181844) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243169) (lf 963870382258569270) (lf 12819243169) (lf 12819243169)) (node (lf 136903762043093) (lf 7010555456314998652936) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 8781442902787499622436) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 3490021404) (lf 12819112095) (lf 12819112095)) (node (lf 57729259987013) (lf 8634031099575349706824) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603336999258325028) (lf 6272613637970259607564) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 7969930296323065118788) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 116553869918219) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 109955995090988) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966989007) (lf 8855491115348650704982) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 891794097059708948) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957257) (lf 100062001020939) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 1035945568885194804) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 8191029983444245594120) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 972862188887408666) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972877321) (lf 1026938371845161046) (lf 5972877321) (lf 5972877321)) (node (lf 14161600707) (lf 8855473083357955145782) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 792724800862027814) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 6442876956) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1035937872303882312) (lf 57729796874249) (lf 57729796874249)) (node (lf 65428391780423) (lf 7453250294686092181516) (lf 65428391780423) (lf 65428391780423)) (lf 3473755))) (node (node (node (lf 900799099506311300) (lf 9060483116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1035944469373550636) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 1080989262411497568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211025) (lf 6272631657866327261206) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 9328918586) (lf 1812111379) (lf 1812111379)) (node (lf 466999) (lf 1053968763756265524) (lf 466999) (lf 466999)) (node (lf 135804653068487) (lf 7231844327605877866504) (lf 135804653068487) (lf 135804653068487)) (node (lf 925793) (lf 828750299346173984) (lf 925793) (lf 925793))) (node (node (lf 32437673631771) (lf 126452897726560) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 963886874261880890) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 972852293282758664) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 1071947978162110502) (lf 3359035) (lf 3359035))) (node (node (lf 6778429477) (lf 918844280247222300) (lf 6778429477) (lf 6778429477)) (node (lf 972891882211803272) (lf 963882476886474828) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1071983720075411622) (lf 7305586274501646270484) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 117654187327516) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 8486484175180238897236) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 7453205263087864905748) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 117657073008692) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 1080963973643681844) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 936831192845123606) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 1053952273028038728) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732412989545260630046) (lf 8855337975369133785142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901719) (lf 7231871349203642138632) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 8781397866791225835556) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 7896125307828606435400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 6051225687487578062860) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 891813888269008952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 9060122635) (lf 2483134469) (lf 2483134469)) (node (lf 3825606665) (lf 1117019159478976540) (lf 3825606665) (lf 3825606665)) (node (lf 5436465227) (lf 8486484176279750525014) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139946) (lf 747678908983590932) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695879) (lf 100059450884107) (lf 1695879) (lf 1695879)) (node (lf 34638441930775) (lf 112156629106740) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530437) (lf 5682272789415183171592) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 6272640667264605274138) (lf 16712130743) (lf 16712130743))) (node (node (lf 963857191810515078) (lf 1035944471856726100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416589985) (lf 9150548930943806783542) (lf 12416589985) (lf 12416589985)) (node (lf 119311374647496) (lf 8191147077034557440008) (lf 119311374647496) (lf 119311374647496)) (node (lf 3490077) (lf 828752498369429540) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 119852807585820) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 8412679177889687191624) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781412) (lf 7969714092754625363980) (lf 15369781412) (lf 15369781412)) (node (lf 3391829) (lf 999906876395864132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 119852807454731) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 918844280247222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1035947767908532314) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 7969930269934786052116) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 1116992772206690358) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 119853210615860) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 6051225685288554807304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708208312) (lf 6789140497428692369440) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5972959253) (lf 1117010364392734806) (lf 5972959253) (lf 5972959253)) (node (lf 1613893) (lf 918844280247222330) (lf 1613893) (lf 1613893)) (node (lf 122060489244826) (lf 8781532959386884407304) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 7453313359374526644262) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 131948911951900) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214755541699262988326) (lf 828739304229896204) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211615))) (node (node (node (lf 1138699) (lf 136348770959404) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1117012562409111596) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 1117019159478976608) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 6494001593950499291158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 136348502523962) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 1117021358502264884) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 720650714149552136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 128649974775819) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377247941) (lf 1117010363385823290) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 5682263784414951669772) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 882798992432857130) (lf 3506491) (lf 3506491))) (node (node (lf 125355399856260) (lf 1026930672914726940) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 1026932871938179148) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 6051225691885624573972) (lf 62129454243941) (lf 62129454243941)) (lf 3424615))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 6912532515) (lf 1080976068271767580) (lf 6912532515) (lf 6912532515)) (node (lf 129206509478091) (lf 9150611993433217990732) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243913) (lf 7453178241490100633620) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155211) (lf 3892740107) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 136347495694380) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 9150621013826612281444) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124760752) (lf 6494019608349008805910) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 963880280480464968) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 1026920777309962294) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798001593970114710) (lf 7231862342004387381256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 1071944679627227168) (lf 3195149) (lf 3195149))) (node (node (lf 119857371897994) (lf 136347495694343) (lf 119857371897994) (lf 119857371897994)) (node (lf 7822338331541218279556) (lf 1117012562409111610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338081) (lf 6493920523659648335884) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 7969930285327948841008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 119853210615836) (lf 3288653833) (lf 3288653833)) (node (lf 1495237412451287052) (lf 1035944469373648980) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 6125057704176870785044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 125353654517812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 918844280247222324) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 6051198663690790535176) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 6272613645666841002010) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 8043735279319965663286) (lf 12819292335) (lf 12819292335)) (node (lf 5973385289) (lf 8191102041038283653128) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 765702103586127908) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787)) (node (lf 3391821) (lf 882809987549134910) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 9328558108) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786177097736) (lf 116553870114860) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 6375989323) (lf 1035945568885276758) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 7674674278363839266836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 954863182198259723) (lf 1187857) (lf 1187857)) (node (lf 93696104703966975552176150) (lf 1026937269984591924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118761551708308) (lf 6493929528659879837704) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577781943) (lf 7969759136447480545306) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675913) (lf 1117009265149542484) (lf 1543675913) (lf 1543675913)) (node (lf 6644342851) (lf 1026920777310273590) (lf 6644342851) (lf 6644342851)) (node (lf 1794139) (lf 7674674271766769500168) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 972867686445547556) (lf 3211559) (lf 3211559))) (node (node (lf 6509830175) (lf 136347495268380) (lf 6509830175) (lf 6509830175)) (node (lf 57729796874309) (lf 981894676372734024) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273482311) (lf 7969732107153134878732) (lf 57731273482311) (lf 57731273482311)) (node (lf 3359063) (lf 936859780147445834) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 126453166161948) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 1026930672914726956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 9150612001129799385178) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 6789095455934860443670) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 116553870163979) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 125351037239348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 7674539163777948139528) (lf 135804653084887) (lf 135804653084887)) (node (lf 16510730462) (lf 6789149504627947126816) (lf 16510730462) (lf 16510730462))) (node (node (lf 5972959241) (lf 1080983764853276683) (lf 5972959241) (lf 5972959241)) (node (lf 97926090784102505085681668) (lf 1026930672914726970) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 891787499989942280) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8781478932684030279718) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 100062001020956) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 8855473093253559795784) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 5682272796012252938260) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3260783) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 116554675683356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 8412679184486756958292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274569) (lf 6051252713483388846100) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 109960491499572) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1117024657037197356) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360086160) (lf 9150666050922397696102) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 828744801788035094) (lf 974931) (lf 974931))) (node (node (lf 5704425491) (lf 109957605818375) (lf 5704425491) (lf 5704425491)) (node (lf 1414164371814629418) (lf 7822320307239519846454) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882133) (lf 7969732104954111623176) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 7010510435711887654948) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1035953267681312868) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 131948912312378) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1071953475720249392) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 125351037239324) (lf 7046750217) (lf 7046750217)) (node (lf 114912724033677) (lf 9150611997831264501844) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630361895557480490) (lf 7674584206371291693076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433745) (lf 128651921014836) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 109957605818420) (lf 100067571941522) (lf 100067571941522)) (node (lf 8043744303020015894674) (lf 7010429355525432049672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838725143) (lf 963886874261880843) (lf 5838725143) (lf 5838725143)) (node (lf 1564833) (lf 8855392018564662329398) (lf 1564833) (lf 1564833)) (node (lf 8120967257) (lf 7305676339897124077576) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 954873078608461896) (lf 1646665) (lf 1646665)) (node (lf 1603338648727339076) (lf 693631315408535564) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 891820485338775620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 9328607260) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 100062001020972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 882786897804951572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 981884780365135883) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1117009263874179124) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 7453160220494521352200) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 882790196339834906) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825475607) (lf 117656804655190) (lf 3825475607) (lf 3825475607)) (node (lf 14161584323) (lf 1116992771199860790) (lf 14161584323) (lf 14161584323)) (node (lf 1558297154224275482) (lf 855758702970912776) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408169) (lf 6789194543922755797030) (lf 3408169) (lf 3408169))) (node (node (lf 10805821584) (lf 116553870114844) (lf 10805821584) (lf 10805821584)) (node (lf 57729259970569) (lf 8855419050058031251528) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 7453232280287582666764) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 999913473465630800) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499205) (lf 9328558124) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228259887) (lf 981901273039798316) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487368) (lf 9150666044325327929434) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974385) (lf 6789122477532624715798) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 6442926087) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 136347495694388) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 6125039683181291503624) (lf 122609976631495) (lf 122609976631495)) (node (lf 135255903944894) (lf 792721502327144480) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10330573028832359645192) (lf 125353386082400) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 117111747289283) (lf 1117002666804314170) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913153249393756454942) (lf 7969930263337716285448) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 936839988938145830) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 109955995090972) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 9150666034429723279432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805189808295) (lf 6493929535256949604372) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1080980466318344220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500738633) (lf 6789122476433113088020) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 116557561364532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 100062001020980) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 882787997316579350) (lf 679987) (lf 679987))) (node (node (lf 5704687637) (lf 1026930675263766600) (lf 5704687637) (lf 5704687637)) (node (lf 34638576148527) (lf 8412616117599299239990) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288983) (lf 6494001586253917896712) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 7674593222366639472676) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 1117018060974129252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98530627489893313900199942) (lf 1117021358502264890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 882806689014251576) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 3825508361) (lf 136347495694364) (lf 3825508361) (lf 3825508361)) (node (lf 112713499443340) (lf 9150666041026793046100) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 6789149498030877360148) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 136347495333899) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1080973869248479284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522515988) (lf 7674512142180183867400) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040055) (lf 6493992588950267789338) (lf 2040055) (lf 2040055))) (node (node (lf 100615985488019) (lf 116557293027412) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515697) (lf 8412679167994082541622) (lf 1515697) (lf 1515697)) (node (lf 136903762043081) (lf 7231916385199915925512) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326235) (lf 7231952429390097743908) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 100059182366748) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 8855392028460266979400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603338648727093284) (lf 7010483400919983849484) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293521) (lf 8191291225207982391364) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1105927) (lf 116557561364508) (lf 1105927) (lf 1105927)) (node (lf 128654538793098) (lf 116553870164012) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040730831) (lf 9150639020528540401750) (lf 16040730831) (lf 16040730831)) (node (lf 16175194347) (lf 7674755343157132083220) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288604689) (lf 100064887046198) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 1053959967663112244) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 675614717875765256) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 6125057710773940551712) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5973155863) (lf 1026938372113596502) (lf 5973155863) (lf 5973155863)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066907) (lf 7969876220142187741192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7010591501604692099110) (lf 3309867) (lf 3309867))) (node (node (lf 3422904355) (lf 125351036878876) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 1053952271081799752) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231)) (lf 3490139))) (node (node (node (lf 109960357789828) (lf 6442811403) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468971) (lf 117654187327532) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 1117018059967332448) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 7231862349700968775702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 125353654517818) (lf 1812127763) (lf 1812127763)) (node (lf 8120639543) (lf 1080990361923141684) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 7305631303900850290696) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 126450683084811) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 116554675683386) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 999873891047030792) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 6789194546121779052586) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 954873077803057180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8634040108973627719756) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 7969669061156398088212) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 3825524773) (lf 1035945568885194780) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 8634058127770183745620) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 7674566191972782178324) (lf 8121098345) (lf 8121098345))) (node (node (lf 112159850864778) (lf 119852807651339) (lf 112159850864778) (lf 112159850864778)) (node (lf 16174686353) (lf 1116992771199516724) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 630578721601978376) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 8191327228716233981974) (lf 2023603) (lf 2023603))) (node (node (lf 14228299922) (lf 1053952273296474184) (lf 14228299922) (lf 14228299922)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 6789167521225479897124) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1053968765970890854) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 8043699260418551283784) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 8781541992974418231352) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 4630618117) (lf 4630618117)) (node (lf 7046897713) (lf 1117021358502264860) (lf 7046897713) (lf 7046897713)) (node (lf 5436465223) (lf 8634058128869695373398) (lf 5436465223) (lf 5436465223)) (node (lf 130857655943338) (lf 6789167512429386874900) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433759) (lf 100064886734902) (lf 1433759) (lf 1433759)) (node (lf 31339772698647) (lf 1080976068271767604) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 5903633718300100444168) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 6789149501329412243482) (lf 2023655) (lf 2023655))) (node (node (lf 963870385950048390) (lf 1053958868151468043) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104465954111648) (lf 981884780768084022) (lf 104465954111648) (lf 104465954111648)) (node (lf 136354006221012) (lf 792708308187611144) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522845) (lf 855774096133701668) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 6442811420) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 8486466154184659615816) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909249589412) (lf 6125057699778824273932) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424597) (lf 1071964470836527172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 119856096296988) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 954873077803057196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1053962166686449754) (lf 14966972615) (lf 14966972615)) (node (lf 16175194287) (lf 936830093333495828) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 1026940568519524404) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 6125012661583527231496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708208312) (lf 7231862355198526914592) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3825377289) (lf 1117010364661170262) (lf 3825377289) (lf 3825377289)) (node (lf 46734412161093) (lf 954873077803057210) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060489179290) (lf 7453376393276635529224) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 7674674288259443916838) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 136347495333916) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 8634103157169387765832) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118569510) (lf 7969876222341210996748) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244383))) (node (node (node (lf 106507) (lf 100064618266676) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 125351037239340) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 1080992560946430048) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 6789149499130388987926) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161191059) (lf 136347495383051) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 1117024657037197364) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 6125057697579801018376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 891800694129475616) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 128652189450336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 119853210615866) (lf 117111747289221) (lf 117111747289221)) (node (lf 1004422578034032798) (lf 5903624713299868942348) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522875) (lf 7969885246033140170794) (lf 3522875) (lf 3522875))) (node (node (lf 125355399856260) (lf 1035937872303685660) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1035940071327137868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 6125012668180596998164) (lf 66527500755045) (lf 66527500755045)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p30737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c34c41db8e8a076a00ac6f900291bde37b8014a1f70c2c0d38275063142a603290a8a1f31ae483046dd8d761b72814c08b2051408e0459022a04b022c812501981164062207c08d081d028604380a0842701941094411811a104220ac08d0829086e032821a842f019410b421580ca085210cc0650431094e045825284ab022c12a42578116095a7efc08b1fbd09660458258874f019c1d3413b80c604ea0a0c0630281050e031814280f3018403c409d810e027204dc0870135027e043809e827f018c09f413d80c604f203ac06100e906160448184830702240c14189811206221d4c06707510eae03383aa874b019c1d250f78d721b62800c35320013fb60238feca1eb06cc3a5c0630e9543ce2d28032a1e3099c85fc7690ebf20643af4e1d8a6e36ee35d86d88ad715ac0c7818d1b2115ae6dd81911c390c762b590bf06390eb603383aca1df195c37647858fc61e123d2c7870f4943b624084308e5b20d439650eb811206f487150e9836603127f0c08b1fc11c5e030804700e9029e38b80a69feb011c7fa50e7808e4052872c0ef08a60312871c0ef21c31154062407180460074038508da11a025a03dc04900f5437e33b8472a1a3020c840508980b2021484490d0a1bb20743fd50cb8692432a3d0c8370f41436e045827f0189104e0468412882f023420b50d980ca0a0406250d7879211c286ac1a7010203dc1609080a1a700dc04b478390221e0c18d50d1887a01641a483bd0731433e3d784728e371c6c05350cd89861512865c627080543262c28fe88e231c4405350bfa17e029a40ec839103a1a62863c051023543161858318a18710bc24550c18b0a11da85fc717217b20443c147318e3e1cc283cc015014e41e437b47578fc61d5a413c063038213a409e478f904e1e3a85dc0f920ed1e763c3879ca1731e143f18734a16f417484e508da11a029a85ac1df03f11c4e38980a69fd3029c23b8fe90e2141f60ee907ca16707740fc506b81f2018c835424f8616093a858c4990ace153a836c06520d942be041824e8ecb20e43b2477790721dda833c061008a419a84fc061213d42b63dc87870e1d1c363ab87e30e19424604380e121211bf637e87b8959742ac565811313b542ae0888117142942a61408212a14f1da43a8c8190ea1429605680b9210941b6140906c8fa320e43e8482d905e20b238cc719014d1ef641c87bca1470a9c15950a1854e0c4284fc0e72109427615382b0a137037c83f509988ae0312845c0dd211541c605680b320e141de03181bf20ed42561539094a12f07542eb820e8e93209c3a4508180b6029c8408134a12b0ac482983108eeb20ec3ba47658eca0ac2383c8370e0d424e2d88fff8d323ffc3f65091809a026a3a9c8370ea5423e0ce818f014e0254846c711106a1c12845c0870086026a844c79d0dfb029c37e871a8e2b1c540534797904e1e5a843c34909b20e72842c04500e1420e046845101891c7e413871ea1031c7c4138714a0ff021c838507d851a41ee03282cb04251cce40887328e5f20dc3974793906a1e4a83cc8370e25061e04481868e9703e409d47218e4220443a54fff9076206a101c08b04051d360468ffe8df71bec3a648039072200a83bc2cd027541d63a680a70df61c62101c28904ad07ee0fd801d040541ce1f4807683170224080818aa0e3012c04d506f80ca0a34836c1dd042541ae0df813a80ef018403b5069803e00c40fc4073809201ca833c0e500e14196044818aa0c7196c374477386ea1312380c7010ee5414e82987748dbb14d436e41e783ce07a435350618a721b6282fc17703294176415905b90721d9282cc6b10726136a82bc6bd06061b7282ac1e300651dbe41d876ea0a720ec3b15051892e12da827c495204d413609882c4a0970a9410682c2903f207c34c5049890a1a1a39dc73b0f7f20bc3df47cf8f9e20ec39c50478d6e1ba2394c6b70db51bfe37f8728a08b1adc36c47038e061f3c2a650438d721b6c1988688a083153c188903f8fae1fac3be503d90761f3a81dc177062540e62a790378d321f4c417881ea06b1eec3e3c83b0f8d40ce81586a6a0631cec3b3c82f0ecd40be14f829d018940b624c854ea05700b401785a8a05307b41458254a04f1ad428b813109b940961448252a0470a1c12a502186fa10c2248c40d0861122624480b10921407e286901d892a12d280dc01b005e0e1a80cc1df04a5405e27b84ef0215405603080e700e114161a98504a027023422c8353082d404607c811aa01f403c6b783bb1ac5403e8048d73077e3582806c45f038213dc2bf500b816203040e7500987a20ee46b3500780ce0e9c36283a4a00b1e64801c8110e41078e0f081e30d4d4006033845907493ffe22d84169ffb03fc2574ffb8d361a842804ff9836e15fa36fc6b90dbd3fde07281b3039d3fd60728ff380c201c23edc8350fb53fc607c811c9fdf1adc36e4fed80c2039c03a4feb88e21e4c7f4c8350f5d14160468459081d13fe282869d09fd3f9e0db81ce9fcb114c03383d906960e9a7f1c06108a60f841d3407380c203a41f380729fc30a2c12b4fdf83ca094a7eec3fb0c591fbe41c87ee830b04240c24fdb9fb630ac2878c4a9fb714542908c149fb3128425180329faf159c24c854c9fab3f54588852b16693f5628a851916293f4e234846d1809) (ReplayFast.packedGroup 6 0x125c29181171d7312dc75bc2b31d671db43e24da19b4209847604ea9810e022c0448d9d1d6a097475b4e63893e158266ec2ed1d6633740f7909511713376759887d016a00a410980a9010e006404580891fe63af46ce8eb91cc63ad466e825d06620ccc0a68ea89d7b0234045808903e6266c88a89af049a33841108ebc9d6721f446f80b50152023400c808b0052022490682131d6607cc4cd91151fe626bc905824d1d79483600c802903f13ace75982c11cc5482e1608cbd0442398a89bc0b3226d48262b286ea9b5726cc4c680b70152021c044892b091a36aa903c24d062618ac403877aa40b44d44c64dab88d602446d551fb8fe616ba753c1f323613806043808b0112368475381931c013ac605a80a905413aae046808b224d36de37988789b4b021c0448db71b49261637986f1130936de8fd8e19032236da6d2cda51d5536b604380891c163ac40c98daca4071bcc4b152018de6218a8ffc08d011247f625285609c071bcc47a4da59c06064c6d251fb831a063c6c551f9850e079410a51f7850247c226dc68d0d26136a8fac1eb03da1a9a8f9c08304da1c628f8c1dd042947be2eb839aa3db46ac20b51eb810a111c38851e9848208f47b245818b0215c28f3c1bb0305479607591e3836a03128f0c0eb036e03128efc4610755477613f9018847b08f469f822b1ea908f611f8225047a34a28edc6170c222f9a8ecc6050c1617fc5f044ff80c613fa8ebc5930b69475620e841b1b19474e6ca81551af513fe03384fea3a3118437351cf81da037c6c951cd89ca0d5c37385e3074d472e20e8094a393152c1ff51c584ba47128e3c05102414716049870d215d470e399870b012947060d280f702f103ce07980f71af946fe0839064a37b015401951bb83a6097c85751b9889a172c1cc51b7818602c410a801d00e946d627291b388be0eaa8d0c459234146c62c885b0a35f125428584b6a35b1fe43f650938b22424a8d5c4a50ab9049607d8182823f049400d811ea3530dd426651a78d4216ea8d2c49f0ee5468e24f84c4a3430d4c1d3519f83e2099a8cec5af071f1e9c4024385870a007c1c7519b869a0e1a8ccc76d0561465e24f84c6a32b127c265519386fa132a8c8c6c90a0d463e36482e4a31b1274264518b8d4216f42dd8055069e0e1a8c4c49d098d461e1be85c0a30b414c85151838b3218ea8c0c40d0ab545fe1bc85baa2fb1674019517b810202148b784970fa61efc25b51798f1a1ec28bbc59d0b3600ca8b8c49f0ab525de32f80c48c5b18b44bb49a98232066247cc7750e7122ae2cc85bc8c5b0204041862d10161dfc47c88ab13470a9c189462d8de626a437a89a322e218b437486db06621a128bac1df04a945ce0428083133945c635b86f3135118b604280830c8a195c316499d8b2618ba316c62d133945be24b8552a2db021c06f80c4a2d70abc8b4c01b03f1459e1a583db0749437686e85daa2cb013c04e516380a207fa8b0c1b701da43828afc05b09b220848028134a2bb167c31d515b850a1a0422b866ca2b306e40808182830b155c0c251578ce2172c32751558d821ba28a9c1b9027545460c181870212156a8a7c3eb00f14536340848ea1e7169c879514b8bc617a43535149858243ea8a3c35706aa1a9a8a2c351070d450e22983a6a2831fc43e9854ca27f1974373513d850a1ba289dc45f075944e62208710a26f009c09d51358dea26ca899c02d023544c60e0813aa25f1994373512d80363fca895c0191fe544a62cc85baa24f195c31f50e980c643a2892c30b034e05e2891c2830386438a890c59f0c81447e299849d0ee544762c48470a2370d0c1cb511981f2050a88bc055070d44562cc8640a2270a9c187511188420252887c453074944361a58386a217136409a50cf8e22433a884c34b0759441e26785c5075944160f18200a2071be43b151018b9e43fe1a18398a1fb114c1d650e58d821b9a86bc4810d1543563d784708f9b1f3440d50d38e061d8a1a8c351069e1a9a865c1a90e2143063b78762a12f01147f942e985d204f2847c0ed091542360238ff2a11303e486350878ea61e02174c6c905c50b86170869f05d10c663aa90bd0631421603f908ca013032c847483b888a4222127c083049d20e606a90d6906f11048604835810a432a417c44f0ae5209613c90d49047017c84b4821888e421a40fc06721c9206603f90d2902b01440fc481387a640220bcc08102f1025e03f809682f702040bd417f810205fa1ccc05f0731024e03f809288030214200439780be0e5a1cec05f07390e6e02f839a82fb02040be420f80ba083a09ac05b02690ffe04283fe812b01fc04a481188d6108a128c08304a1100e04284028ffb018c84247f1905e207a3f5c82f0ff91f2e41787ca8f4f20bc3f8479f90721e9a3adc8390eb51c4641a87108f1320d43cf477f8f121dfa3b6c7890ed91d863c487608e7f1e2439f472b8f121caa3f4c7eb0fd11f5e3f587d68f9b1fac3e647c38fd61f0a3d6c7eb0f591cf63f5873c900f206440347ff90321ffa3d5c8190f551fce40c87f28df320ec37c41db9076076a400c83b10011fe641d87f88f0f1e1c40a47e58f0e1f923dcc7870f711e463c387908fc71f8c40947e190221f823a1c8110e851bde41b86f68f1b20dc3c64699904a1a6240dc8230d311d1641086988df3)) (q (ReplayFast.packedGroup 6 0xdec0194e01809e02826f6cd191eb20edc7ad4dd58b2616c46d5d1990fed227682d82b483fb07f470088639c062402427c113242507f6431808d010e022c700887d03fa230c4b6884f125622744d7824d07f639d46ea489d90c638040fe884f118625b443e886d02ee3aac6d5484f918625b443e80b7015202340438019011600a442789af222a18fc4cd8437086a0dd4247868110da22e4100817703ee3aa2427c87d049a230c4b6887d011a021c00c808b0052022421b837d10da22e4100899b02ee07dc75a41fd90c638044c6913510c63804427898d1bda212c89b808d010e10d44a3889d10fa0aa405a808d011600a424089230a3e084c0fe9115135e093474f87bb1c261dd42ca830f13563b6618a8ec38d7e418a74fc08d010e12d41ae84369c27093415487c10f76201c3ba86f91c260c3c3548e65862a1ba20fec923128e21f401580190052266c1c581fd06c63992709c645049a3a7a44ec08d0112124c24b856112d9213e4318e0110fa37b442780b70152123475589af049a24ac1549137016a006404580291c263b0c342829304c6084c3ac8775061e0c540fc889c9d87093476182671ceb02444364e1390c621f40f888b8909f44dc42588631bda380443e898d011a022c70986f5136639d488a89af0d061a2c12682931d86213c131823904463d2a761c6450eb2200474fc62b0b2a196c4d54e759256251c43e802b003200a44cd838d03fa0d94732c1f31e6e39dc15f8f109c7f1ae436d4e13816a00a41094e0190961ca26f6c86310961ca446f4db78d761b6a431c6f311ae212c6db86f31c02218c4618ded130a3aac4bf4ded92c605dc6f64e01909636dc37980270032022c4318939130a3aac4bf824d0246229408c82f31c7d37ce32286ec9bdb022c044824d05ee3b0a6f3c81b1b871f0c25a4cdd8f86206a427cf7b1e9a089410f82629097213c66e884b1b6d37062d88db58fe61da26d6c2a502220aca6d2c2a50565212e4278cdd1096380a6d1c6510fc61c626d0c1f71b3923ae707818f1b012346054912a917f196c342484b929644dc043808b01120cdc475884b1b42021c044825f04b6368a425c32b066e212c0bb88bf11a23352475c32b066e212c00c802903f23aa40bb88eb117e23461858da49097006401481f9016a084c043808b1096211c0f88ea9113a0c2c6e1825d1e5522fe00c802903f20cdc19580b5042602a490590971186234445f88a09a0b07cc674c5930b6133560458e0119aa063c0c88e1299ab3804043808b1b0a06346da48eb810e022c6e0818f1db123263798924917f022c0f88ea9113a0c2c7878d05044e3caa44ecf211cea0b04784488f8c2a16c2441c593049a18aa42dc3fb0a9921462919050909f02d40148213226e2324427885110b60444441485b803202a47f9885a90bf14d46dd485b918602240888889114205dc42d81310296051c44e853519d1216e0448e65197a083403688ad21f2223a428c8c3003202a47f9884b10a236ec42d813110b6217c05b80b310c615fc28b85671d3d213e46480270032046c0548ff305da44dc0458089117e212c427884705520acc3b1876f10a223ac6dd885a91d70aa490a48519186217c05b80b30a7214d4428885b0afe218c03681310ace3352461c08d0112398a45fc8bf004e006408d80b50052084c0548ff3226e230c05980a911ea073c0e48e18918722fc46480270032046c05a8029042602a47f991370166021c04580891bce04c40e78e19039205440a689530a6a32e245fc8c9004e006408d82ed226e021c0458089117e220c6f382a705661dac37f873d11d6230c0e488d6918706540b8817700da23444618539232d23ae2848151232e06540bb88d09193009c00c811b01523fcc1769137010e022c044889711d622fc425888311920a9c159876b0f86379c4a58dad011a022424984970ac223426f3cded1bce0ccc6f94897a422044c0888896a423211c08b885691d723ac0138019023602d40148213226e02cc0548857039e484290ac6b5026237b41625211815200647f98e19039224e2475c0270032046c05a8029042602a47f982ed226e022c04488eb109e211c15482b30ec61dac3b787c3129638649088ca10262054442d84b7092e47fc42f5211855205340b38ded058a1a3c25b4e199c2232946f482c1044e38641988e14929702a405981ce91d7009c00c811b05da252c44482a505661dac37f87c311d536b625b815102aa3292475c0b3015223d40e78523039246bc0b88e2111d601b429b88e29297009c00c811b016a00a410980a91fe60bb489b80b3010e0224908894b039e379c6d68537242a05dc651814d1bf548564b1890d039201b46524dad9b5a05dc4b18523039238826d6c089194605546d64de79bce35ec0c78de892970aa40458089242e0acc3b192151bda04c4160894b02ee37fa6f6cded0616379a90bc089114222740bb81311bcd4856154876f0eea0c440bb894b209b1ad48265211816a00a4109808d011247fc2af85610aca124c0138019023602cc05481cf242240d44a95213892a144425b5211815200647f981c9241f3844652822f1c453376480913719ba21b40bb896d11be023404491ff0abe15844af85650926127c4a390358d6a04c4288811309ba40d425b520b804e006408e4ec18b2609341fd862e9d7b) (ReplayFast.packedGroup 6 0x1bcc4d349a18d82492a48bc917194a324c0c78ca2922f245c64c819119b5245e0c9818d192d23660fb85b6907f019c0308cbb077632ca3fdc06700c6018466b83bb19991f9e033806119fa0eec67b439580da183c1c98d6684170cdc34542078b2216ba096c06300c2385a094c12d025241e2035d0450fce01940318021002e232c3fd85370a721ca436b8121040e082c1ca824100d63a121cac06500c60e546f58e7d02b20cf4735439580ca05340a3920f067a38d2105c06500c2008400b812110a632a2103c8cb208a1fec29b85390fce1ca436b8207041608a41118021002e0484033806100460e544298cab1966329c19885cf03fe32bc91d82c111b10e5601080170242018c03088531941082e031806100d6335a103c021002e0484031822f044e01ac7458df9067a04ae0ac8e7280d7008400b812100ce0184095806b1caa051c6b3412b80ca018471e81471a5101ae010801702420184011806b247607fc0958cbb1a22051410e8cfd067a34fa095c147044238ca035c43f0042005c090806100ae491c9278131025e04ac41f88c511b2045c1058207072a32ec06a806b20f1232e35e83030db51fee82287e7122e1ca40318919077a01841dd8cd70762356c0328d290dae009400b80230ff648ec0ff838b1a22130c10e8cbb1a7e051419e8cfc8ff7018448c83bb00ca0ef469484650042005c924924f08da26841068393119614d409087fb11892686031806119ae019469489a111b20b0434583311a9d2466033806500c201b468f8d6704463c5c6844917a08a230403180611c32019444582f1122e39fc7428cc304820cdc73e49179116018c03080170046083448c86b92476245c0ff81f51cf608bc6604e1980ca018c0308021002e04c448386bb0a6a1b6c481888b0242045c92c8e3d195209040a68e35067a386292cc88b00c2005c011820d123248ec48b81ff03ea329c1178e32a4af045c25d525580ce018c1de8e99029a3bf2929c6b92475494635d924aa207440c158524f90fe08344544d3b843a088469d4dab9b5646c2926c2a503ea16448d886b31ffd492e0338063093a140a924c8d3041a25d23f3c6b70fce1b62923c959041a232a918ccbf02ae33ca70bcde91c2e48c46569235829e3282918c06300c2056c827c1451991385e0318de900c232fc652814919e537a66f48165029a05646f84de9a09e385c0a98de8a09f051c0af8e6e9a7b083c39081349a6b02e405581ce9a1b087469f4d01a0b60aca48ec06700ca018c0a681591bd637d42e78df8913b019c032865b0bf11fee08b8cba8fcf1ca43f3830305da02f4055806500c6343424792310d0a191432b865b1a0201b4460888b12322474152820d0d66165469a8e851eaa176c0a38233113a1fea69ac065002e008c120823b03f23c2a680c0bd0156123c91886850cb6019403180610042005c69e8d351182222c6808cc30262241c29a89030242045c6544d3d80ca018400b80231a7e34a410e81f91a2134d60328061002e008c30788d91a02345c11a81f919fd34060318061045234f466386e5058234d2472c2291a011f9e39485090a721f9a439ccef045233c2421c22f04823b923f3cd0d1c3a0c0c91a87e71086008400b812100c601844a7893711a6228c08b81311bde32841208df89087239401080170242413c0e48843022e21ca827c1ef00ca01848278221044632ea472c021002e0484030802303f2214c92247e79c3a0c0c010801702420bb492388e50fce224c49b8873213a1dac3f4858c90e707c443952478672483a922ce291c660904653504f9c7a389c11a8e348fcf1f9c08b88a28fcf16343f387cb022e21fc827889891cb239408b8884a41f0194030920ea487045c851876b0f86484a722ce45195608bc71a52419d66428a686cd0d1e2f005c01181f89a1b0194030924124863c5c1178d0ca487019403082230476348a920c06500c235cc7b782211e8948fe11382211e5148f691b82f505f621fa91dc06700ca48e62cb85f6a46f0194031832105c148d605d80ab054248c63409230a467045c8d75231a08e1adc19886daa45f18dc31c85f0a45b06e4276813ca43f0d0c1d983968087010c90f5073809241ca915c461074d471677782271dd11d5e331859f0be11c2e1a6840e82f31b0c374400583ce084a001c30b04ba00140bc800300224712002c7350e661d5c385824f000a024a914c54b02fd471613691c4a44f069407b8134a44b0d6c353522384e6083a910c1ab0269487e06e8074a43b0e0c02885c0a4371174319835b0821486640387d4901320043b147d78d561ab435786a90d1e1a3437986f1243220243eb8b4d18963cdc2b2857518c2153c51a8177171d486663d8b4d06421ba4322866118fe18ac5429217849a2e3a508d2170222045c508521793ae044c5634853a42e210c08b8852a42f044c0888892a42b018c09e80270189484603282150052031281cc2a902ee40e28cec65b23371afc3735199893a1b2435350fd87e243f41fa5135808a01da895c5390ee5418e2c985ae9e9b1a3c3488eb89e6f1b0c19086ea9e5712942ad91a10a0d3c860fa82b50ed21dac3f987c30b623c4634984b69e1f103421b4f098b2e16ea75ac4230f5a1fd2754c5bd0b7601548cd4e9f8d9213f273ac593233a18a2709c5930fda20043144e0386da))) (q (q (ReplayFast.packedGroup 6 0xd948eb416382c6328230ec6130c0e18746434e7d877a20826d3c61f0c122fa269acd35201d204e69a8d73102635d269bcab1176204644fe4d35a4c2491a67cc6210c3e2f8a677cc3306ca3022665c5fd0c2618445f44cbd97c647645ee4cb3808a3fc2651c49f0ab932660de812493af0d2c88749c1868a106c1ff498f83ca408a4acc5a5081618ea4aac955136a07d44e0495583e207cc4eb493b8bea17c416f86c5028524660ee821a91530a0410a47fb84de036c33e8fe8809f013c04d47e79972054c6fb46fd878a108401f80cf087e0d0c37e921f0f2a1e5c3c687b306ce148c23846fd878a108401f80cf0a22145c1b3917908e110be28885170a3a30b2096c07900ee02c400f83a4825704ac49b8515125904ae290850f129d02ae096891900c6018405583b70df902ae69a806300c204b448c842f075e02f405d80ab00ca015c011812b198632fc3f38ccb0ff633442458cb3083210ac64a8ccf007611141a48cb10e0a1e241ff84010a8e189464c8cbd201209cc12a8cc48ff704b43fd412b8786018c69a812a8fcf02ec03180610046020c1298cc4825b10bc0a3812d085e24640a280611a6a3a441da8cf48a83125c25a412d8fce0ebc69b812d123210bc05e80ab00ca018473e81471d2215044aa88a91a6a33bc67c85cf134e263c1be848a91530ebc0a380bd0156018469a8da719f115060128017071622a42cb923b19461b5c2a048a980ca018474888a90b9e34d467748a99276045c45449558dae0ebc29a806b09b225644aa861b1d23018469a8cfc92b302f4055806500c20df491d848b12b235cc2e78d229cfb051421747e7885e051448c83bd1a6a1f9a72dc5470afd393e2ac90649c730edc7dc4d37885e051c217814b085e01840a28d3519f504b6217810d1a6a04b265ac62504a932ce05e80ab2185208641083c9079e3f0a658c19319611bde04181d50ded32c60658094992f16ec2fcc6a1099510be0338061192e492c21785f9196a32c47568cb299630ebc05e80ab091e019c032806300c2393c6588d1d1996356c26c85cf045234dc3408e390bea3c5c4ac85352199393e0308021002e0ed408d8cba9c8715142a18cb7893a132a65ac42f0bf2019c0308cb7196a354265bc91d1ab60ec46b94cb59ac20f1c6b34ca380ce019436285f6923b0eec83c46fd876a335a2fcc6fd079e17e40338ead1ca920fe1308096904349647d546fd80ce10bc2fc80631d22053473e45f987860edc2178ead1c9d10be92583af017a02ac01280170bf210bc1c384c30dfa0ef41e1848b1cbd1bf603083af004a005c1c384c3017a02ac41f848b196d10be925925b00c217e464b8063085e136465083c31bf110be37e8c970bf220841e188210832112c0318e5f1bf210ac21781ad1cb636641a48ca3123a0e72651c0c9010a019471e80bb00ae008c3ca87970f421c5420082730c4a0954721482180c21064225806500c6015c65b8ca1195210ac65a83491976173c41087950f420ffc2a3854b1932328a37ec5f900c20ef41dd8cba88eb1bf423a4f9380ce018c350869b0a0d17e6925806100ce496c2fc8cb29a871f143b682b887830f046a283cd1f250f061e083b31a8549ae1df83cb1aa1492e03380611d5a49ac659924b197149ae756926b07860f04730526b80ce018c6fa81551ca5493e9278fad07ae3eba927c3cd249d49a61db83c307823eea933c4d9129d49960fb82b924c736d42db526187820f0c1de8fcaa4bf359c1d98d5aa4ab49546b1525d8cc21ba292dc4c31c7149661ea8faea4ab355c1da8d74a49f0f3c7e24c979d5a325a923d24707a60f547e252479f820f5c7e14e518de2260264bd24700ce325c728806700c232cc1ea8e54992f491c64b8067075e02f40558e5500d62624247860b113a25d2923cc97075e02f40559247077a0f0c72f848f113a24744ba524780d60184923924b877e32ea923c0611972491c41f8cb699b71b5437c8828992f018466d8c9700d614b47568cb71972491e1d780bd0156122c24785450a86386403080651952019c6598cbb113a173c4c789a6a3271da43a88246a19b191403380650b9617d431189a6a0f30ed46aa4f179af20ed46ae4ead8042005c08d4e998b2e16f24c7c60b0c2e263a745c6a10d36140a686cd0d1a5138e60108017024136e63d087469b4f22742474c97992e0ebc0338da71b720f5c1e78e391d1634d477e4e8b80d6019c8668e7d9a6a3bda71cc3cf075e01ac03380631c7243340a68e909c730f5c0338063029a3a626dcc06700c63a6c69a814d1dfd369e64b83af00d6018c1db83c30782369c6dc8d35029a3bea6dcc3c10786325c1d7806b219a36e469a8f049b730f0403583af192e0f0c03183b7029a369e75090cd1d2d325e66d83af017a02ac6d383c31cbe123c44e806b192e247648e8d351c45369e03385f980ca38e41178e548beb17e434d85f49a9f353c75681911b71353e0c9818d1b4d336e6a783c907a6336c1d7806b00ce018c73e8d3524aa4334748814d1ded39f66a783d519b6019c0318e7d028e3a6a73eccdb1a9e0f540338e549c3312748c94e17881a18ea6a7c06719b6018405c80ab0b16073c67b4cdb80d601841dd83b9077a35d41d88d5b075e1fec8668cbb1a6a05143f3489d8d7e2272666c3af0a8932be1a483fe993302e40109064992f) (ReplayFast.packedGroup 6 0x5ba66eccdd09714f5e05387e10ad94f5693693bd0afd4f4e15286b50fe13c8630a8f20a7a314d48c453cf86ba16d29e6c5930c554f2e13393c9a17e0ae29e3c26719d21d843fb53c583ee37529e1d05b0e4d4f062ca86b30c8e4efe10685daa77b411c231926ca64b4c9426e53bb88ba489420b52a188f64a829dcd2190c514ede01884aea76b0a941788ebca76718048d853b187f6108a9d7c1f725d94eb634590e707dd4eae8a383aca7530d946e153a786ba16ea33fc29b0cfd3ae615284971d714e961478004a747045c75b53a18b764e7e02a81f8a73b14b428b8baaa737149c2888bbaa73314b45dc53978182122a91dc59724754e5632293938aca4b6a9c8c0c305164e3e8aa857f0dd94e36082813ea717191418a9046894f129c9585389a64a3f5a9c3c45b08254e1625386a6a70740f42a752f9854a07c497c53818aca0c5493650278932159c813537f8aca18a432292daa6fb380c2dd52e3822e4b8a9bdc11705714de622d8410a6ef2b743798ae4a6eb19143734851822e21429b9c65d08fe1a0a9b8c5970b7d4dbe1d192baa6db125c1fd851f06be119c25a842326d71eac3e040158e6600529b4c4970a9d4d9e00e8031070d4d96306862317652cae35786ab16554d8e291852717b54d8614d8262a6bf2d3c28f8b1ea6bb0a9435782c2a6b71834559524fa49e2ae4577851f159d493e9ad924f0a562aa29adcaaf0a4a2b12930cb290a4a2c52445c0ab1115143628692610a5e10bc60b450da6ba4d6c286535d981a30b428c8baea6b7143c2928bbaa6b33a346a481471c9114365ed850d18994d5e37988b4a6ab11ac2368aa6a6a71454555535188b6117496d534f8de61bd457f534d8de22bb29a5c5950c8e18aa9a4c52f0a3a2b4a9a3c61f0c462ada57bc61f0c1a2bda9a2c51714f14d0e2318ff8a683145c621533f8a3a14c45dd533d816215fa99dc0c301620a82956d2ad086d4ce621b80e3091d4cde35686af16694cd61be9333869a1042998c69d097a1b62997c1f105614cb6108932b8bee17cc23083a4a653078c0fc5327a1160fba992c7cb0fa54c8e3ad882aa6431bcc575531f8392065298ec6450d094c6e2289319a52a104298bc2810d094c56017801f02354c4e36385a30d4d4c460368170a61f1a8434e82110bf53eae1e883cb077e3eaa986c7670f4e0adc2da835d021a132a985c49f2613015402884caa60f41e41225305984a3a9c5385303893229b26e1d0631b861fd2980c49518854bfe3f1879aa5fb084c2fd52fb822e12da97cc2ef05613ade75b84baa58b4b143fa52f783de0d746a152f58a124112979c2a50d661be2978c20d1e3545f62e185bd070245f2977c0ab12054bb615282b0a5d736d415c52e98a4a14844fd52e78d8e0b9a972c6bd0a7a1b62971ceb724254b8636885b0a5bf04c43e2872b02d94b762408682a5b71adc37352d98c8a1a0a96bc2ed0e514b5617686daa5a70134050522586b24892968c2ef1a854b3e2908c44a59b024421352cb854a0ada04ec04d01394b262328424a58f1fd43fb876d0f860adc34b84b8a58b1f0c25d52c38de62b12712d281082138367068e25031e366a940c45125014b060fa91b0a57f1b0c3754f118f863c4295ec36520394aee36285f0a5730d4c22c8410a56f0fb402483f2a56b143c6245293a526095247cc8f91a711f3e3e7916ea56710ac22884c50942127c20b52b18d821a9a957c6b90bf52c1e85182b3054a2c1a956c41708a210e2955c52f0a622f4a954c3750236132a953d2a50dea1bc461652a598561bcc61b52a381d201d2950c48301894a7e2538032a53b0d6c20b529b8f861fd294cd2190aa54a5e35f85faa52b0d6c1a685baa52707b40ef85bca52314842928bd8a51f0ddc784418b8372062a946c82b2517416c3de82b325131a5c25b52858b2e4a12943c593111d4a1635c85f09a6b12a435348139a6a204a941c7670fa51f3e3e789a8a5031174343527f9346414e829909c8bb30e4c2ec527d8fe22014317527b86ee170293cc48106ee0fba93bca41023230da93ac7f1100949ce3058c70a4e31dfc189526f86c6475a6a1cd43097549b635b86eaa4d303ec09152618a3e14842858bc4a49f147c2908ab8a3d317f46d5400384de000a8e6c06923d113ae27591cca38b039403c4843908647122c0c4410b01457e0d6915ea18b09d48625157889a455a41dc0d5107539f62328e7c907f00f441f523f845648fa37bc05d0ded48f6176923c923b0f0c48e5229a4d2493a0d4c1a9245147be22691eea3b717fc8ed5111819e44428f2c28323c940d624a9034849f09d4127483781b220da41ac445106920be0d7882e904709dc41149c1887a2702658c03b1961496e0d9813ca45b040491651538bfa46c240cc10122a503260648818a4b30a2480c52518a6a49420c2c1bd030940a631a90289fbf0a1c7ef4f2d8826104424f834d099534e604080831345342e69c8d0b044e3cb269cc21d044234e2925c45f09ca459a4c1c6f31305491e0fb8266a4771b6c36c85f30be20a34165845f09ca459c2df922383ba084a909c1172425223e0fa888ea3b314cc26251798c8a433619081789d4f180c75350c385020862859c247236241e63f7874ea047077410b500f808e42ca804c0e3013d3fc60ea92229fd31b04252857509f93c5e2ba91aa9d23)) (q (ReplayFast.packedGroup 6 0x2f443f857f0aca01ac29f849f0a86008c15388bb219a23c437a89b10cae26b4462835d06f2265c4a7c1f523ad231675684ca917701ac4c4487f815625d44a78f3710fe230445d89890a72490c462498980461bcc46e494f8046145c488894f0046161c375833300ce018c73884d91df925ee0fa91e892eb01ac4788f3711b925be26b86f8802f008400b85390241253e03380631f361364746491180461bcc48849378c6e1042488c9110d6e22d2488c6b712221b04032806312ba24dc4a78e7f0d8604c446e494f926e253c91b88dc929f083435f89a6926f1b0c18249118d6e1b0c17788dc91e31bcc01148d38d82019c03184a50aea141a451c147028a33f243ac2a70df113fe8d685dc817714dc27f40238046262446588d30046262405589111c3a253c035806700ca018c098887521f2418492480bb09a23a0243ac023131202ac4888e1d129e234c098806500c601840108017126e228c09081171bf237ac1178ca0817752c4011898900ca018c35c92491cfe1b5c7414023a95639444ba86ab283a0194031806124a620ac36a8023219a492469481551d09008e43a8e51283a25bc05d80170046195c4bd825511e2228c0fc824d03e23c9a929d05b29593e4e0988e849ca322744b749818d8e4d7c35182ea92df2604a5788a31ca22604033806500c6005c011806b0d72494c2b285f712de07fc7c9861503ea39ec9338f42a9630bec45154af8de22622728ce51131226044ba80ab12221824451806b00ce018c0108017208a387429c894f126e048408b8e5509b237e2a56c8f11146510c43a54ab85da0bdc91b88d2a7274e4c03554a986f23c22095c4cf0256250c2858988a94f0a2ca52d1f504a9528e2f69436907f033441f412980b604a291dc6b92475528602390548cd71afc33586e8a93f4fa4761549d8232428aa4dc053070d03b60769098a933417c81890a292ef19744bb4405880a156a39dc497022612dc39d905ea92f0a148f05495864a0c8c062549388ae1b9aa48c15f26b1523e31e8fdf0bf55236043808d086d49569149254a91704e4281944f0a01522609c82e6a90f111c2a58caea90b50c469a54838d3a1a7c08554818b360dcc2dd4003819a000aa28d4510b8551fe0ac8145198d51f62f586a6a6bf1b1c2fb50c5a18a4d7aa3dc59d0b794e163649384a8f33d1c6ba82211ee10b4e16986a6a68b0934131504fa68a2a1a679cde919e6413c6565477849a510ca3ac8090c5551ce3b688330da951661be84389eef0dcc25084ca9e4b195431e4f1f9eee3c7c1308dd29baf0234a2c4dc79b8e096c1308dd69b8f371c12e8f249d5310442cd8ea8a8e317d4a0b90009d3f151474f546f84fe0a1431e546d84fe094aa35c24d061d51a60248076a72f02b49cb5467837204f2a1dc5990b7a516ca1d5465a6ca148429294638c1a2f52888c03f222151860ef8258a7431a8c0f093a08fcf0bd417d8a9e82bf1f9c0af814919a5517e0dd9064a8bb093493f5169805a45a2a04cc432812315aa2dc0550b7551661a68032a8af0d34940840ea88b51145b2852516ed51162909444a8a7514c7108cb9029a37daa2ac20d184d514ea298cd302b239c2a29c145028e33eaa28c3870b3616f2a25d43f149949861ac840ea24b0b9c17181bf02794316930852b289515263bb881d0a920c4285cc28d042903d607a912521724312a27c45f074d51367828d75029a3a82174c2e905c14ff69bc8560a6034ff49808c22a8972c3c58a8521163d512636394310d4d48fe400862a9a6734cc681923f1e194cfe297933ea88f07c412254458a562d7aa21c1f12139510608286a6a87f2a941268afc9a8b0eec1ea8d44a87b138427381e29a6b1b2469a543b8b32190485a85bca8730a9c6f35431855650e2a0cd41926c534cea188d32a8730ab40195433a8661a2aa1bc28f042950d6294852f175d50ce24584570d094e667c18fa906163b529b1d363273230b2a18c233043a3462a17cd4b1f0a089c7b2542d8d9212a415686a6a8571a94171535fa6be2cc29cec523273934ce7a7923f1a6550a615786a6a84f014c090423d847a090c11f822d1a2d509607e80ff0d4d508e15682e2a843506c7a7822f1a65507e15382a5160950763068974a83708a41208d18957f2afc2338ab6804b005c012806100ce0e341f854198a5214c452f4a6d8a52147453654178d8a17caa0ad2630561504e0fb93cf0eba098a27ec503226213f2a08ca8b03ee2be2a07c34b075150362c98628a8171804647540987f62fe2490c0ab1241501e24b8495188150061b29400a80b2a3c0fb8afea8071e843d8540186c62ea29ffc36506c62e7a981c49726054ff624b8499182d4fee28e8c4485f30bf417c8a98a7f31a5c99751d7a3ae0ac29fbc6f315f94fd63149219a4321542876c37521d94fce2b286eca7e30dbc26553758aca4dd29e7c7a70ece0ae4158810d0d2a4f3c26553ef8a6646229f6c3a307d94b1614d82489d230d949628e90a7d742b423853e98cb6467434291230d054da681e93688e0b1e2438253e78af61b9a881c2a505e6440a9c1d3830ec54f9635a82a510354f8e1b28363174d4f8615282f125c54dae9b58428a64b126499253dfa08a1fd428487c30a81475e6da91d6a7bb0d949ee5325a64a153a9eec36317411c0e38187eca7b714f482253d98442) (q (ReplayFast.packedGroup 6 0x11140438c9b0112337c0458d1500be02dc059807d01ee06941c48d270dca346c13a830b077e133c2bf854702fe1cdc39987a5014e100c06680cf0c4a345c8ad8d22877f022c68a808919be346c1858275034a023469083bf075e161c3c18798877f022c68a808919be346c185802b0032238c30083bf076a266c4ab8d251a3a14d41c543898112337c0d2808d1a420d24222802b003213642a585730fbe1f743cb87a1072e0ffc1d783b508320e2468e4d659a2a189c6954d5f89860e2a6a6c7970731237e46f8ec31a9a212e42587289a9b357c4cd48df9a9a1ca46b2832111bd359615d81fc9a9b212c4cd8d4d0cb6357e30a89b29a9b02d4014907b0be9347e35f859f2985339668f9507011233940458d2f1aca1afc6af86e51a9a0c2c4804d65811233940468d649abf022c697808d1abe35a42f886270b3e26baa83c6b90db6212e465884aaa0b180c4cd4d658abe35944b64d1f816a006401482151a3e088c0ff8d08a327464c15a550389020ddc21c85c32122435a157c031005e0aba9e9c49907f64f4c40286288bf30df42fc9186aa0300bc25591d78ac2475c2ad54ffa23e2f62a7ec08b011a4452a7dc57521c953e637986f1169953de37a8aeea9eb1bcc54b4ff98ab23fe2a79cae703e6292aa78c1f503e229faa77c69505611d963b28770a9db16447ffcfff0b5d53ae5d7811913f553a65db86f11771539e3c9878aa9cb046450254e38af644faa70ca37023230b2a6fc6f517b553762978c269433286408b89de868f121c345404180820d1a94cc6c705d53f769fa83fb1fba1a4c94c53f587f64fd2a6dc2a729b3093418953bf8d664efaa6bc65729ab1a0ca578684a9a734048618684a9a3429ca2345db854a1acc10682ef265e176ca67c7f90ec553362cf94cb8cc218f2a64c1c30afd531e0fa82ef054a3752a62c28d000939963228e6485ab079c16a54c38cc217c216ac28d05aa084aa60c3211d8552fe33090cca97b03940e7523ba08e48ec96d54bb86fa1312a42d4850065525e2319496a973198496d457d8d8215f437554b788c6116c8ae54b5894a49827aac20d05520b0a686cf551a1a34427aacf55044e08847994f559e3608cc7aa54b38b0a0732a58cee31cf6053468854afa5b6448c8234703892e164c1b285af07f61c0aa56c0530989216e24c885a9e4b167c79254ab81f603fc2ae51d9893a4762a3fc65522b9367e0c9818d1b3d519e6298511186550ae34e942aa83b19b423186ea9e530a2c12a423188a60eaa112c2311e5208947c2821d1ec93ca6794823504463d3a794cf2904523c32118c231047e08e41168f0a8463089410f82311ea934ce11e8d32844b3ccc78d82251e793a36a4a86ea9c0b38146c74dff9bfe360a70dc01f00e9382e6ca8e0b031e3882702ce1b031e38126ffcdff031e384254cd41d1d1929460f881f315e5290e5218a9903e22942521c1f503e6290aa0ec60d0c32187c6425357808e4ca2746ce8d191618246434e8d8c0618546474cd38c36322a660c2271ba1053e6608cd302a2053c6a44cd3998233240b48cd29983059c0b2814d1d19015e660816700ad330668781511981499e8b4811a85a3086410a82d103cd49262cc9248a4a7509408d5249a8de438a91ec1bb22a135966b2854b1abd417628c86ad0c460bf436a905d265d48d622d870a9bf305346fc52338a8e41924ebd1f520490f661ec89d6a41f0d242228398a41304140a1514f8036453a188c2a90621475e0de8182a35b07040a0415b82b646b20ecc1d928fe32aa8d6c1c51bd248d4679492d80aa00cc1b9892ca29f00bc1c4511d828a053c6c4510ba19a07f23c8c7910e1d4386074914ea1bf279c1068a3083cb07941438212a15f03e4852813aa07f0404a334efd828204fc056801b00e93ab622c835307593a0611d8ca89cf30ee488e4e51869a4de2327c5cb073a4bfc3274def889e194a6f5c40d0ac1375e07c813e9a030a3c10c4ca1837e05024d3c1171a01265e08c8da493130a3c48c496f887a11ca496c0550401241e29c9044920708440fc48e188b6103a18cc59f0be50c1e254850283af0c1c0eb8319215d22ee02a8dd6913340fc2a748938bae17347ce488581b6437a429c28b0c6e095a41ec1e7042d178621f84d5243d177e0748061038643822c3c44506920e5a0f6c25704a607b431d4569835a442a1a3c343076612cc1b341d982b205346f741158b3218f2087c5e112de0b1a05ec6570d0902e632b863c802f08342ef4015a47a008c00a80170de6257200bc015113202ac4838911004601ac2b286eb208a005c29c892d022e1ca41998587241d015e0a68e78802b005482280bc802b02e435a89110046015c28480bd00d615942b485670dd60c540988853107a222c29c8893092a221445d82a90ee220743bb87bd235e407408a8113021e0d1c188830f02f6076400a48538262244403585650dd60c5401185670d6a02ac15282c50ee2416c3bb87bd2466214c481890b093e15740b990a111c1214e29c88531b4925d66d288c59d6646ba45dc6eb062a221415482c490ff0c5490440bd817204c415d806500c601841828cc91cfe08bc74740b990fe159405c80bd0afe22ec035802326ae008c462802324861bcc4a18ead232d22ee43f856500d6008c9ab887f0aca01ac01188bb118b1bcc47e48bb8172) (ReplayFast.packedGroup 6 0x3662697c351237934b61658d8880e30e648dc85c50b9e366c6c18071286d349e06d83b10f66249433e8d989a47070409e4cdf876236340248cde9a43110c6cd4d1d9b02346e11a8d869a1b039c6c38d03846a36622efc44b0bbe365a67fc071042933ee19e8d8899e7036c33e847699cb18dc4c74cdf875e01da66cc0cd1b31177e222843f1b22364c04685de8f6f1f8c3db4cd58202479a668c5ed0ff7360c3cdc2291b311e1e138867701b610fc02f83bb048208fc1148235192636246c18d811fea41f46bf8d8b03421e6c8dc8341001e0d2438d87fb219e36443c385850832455c6cb862526f11e6e11a8d810482324c11f8d891fea35fc1148d8320fa362c0d080db04e210fc02f879b0f2e1f8c38a915701061894667c98f1b09331e1998d8a998b3664660c22321ce360265fc5d7068611341ce4caba30a4282398d2270e624702654c0c512ee44fc22a8686993f4d8c64ec5312869326e294852f1849325664a8cfb1de6054c7384c95a46205540b58e6e932302b47f9497f92fe26ec08b89b492ff04440898a4692f312644cf497392e6395c20f8d9292e7108420d8d9092df32042918c3492c700c40f485bd0719254e21f8589077211da4a5c01f074d24f620d89250c4e24c63d887a10801249620d896e91ef42b423943198d72195418c48c991923cf47b282211a952326464822f0446340a464cf0d04763462456d0c303ca3c9211bc2371e36090c67f4237846e08e469448a79426045c4ec487390e6229c64e82291935229e11782411b9521ce6ed8cc1193d08f611e9421285d210e421887319f922869d081fa912f43841df4891844608bc68947379c8a1cdc65d82271c79222608381828e6f26441148ca8877f34344448737077d222668682350476088c68b4659a8de1964342415b82ee41020a4cde919e6056c6528149197d21be1de83b11ab5219e073807a90cb0f1c7e0485781ce01e2425c01d00620e2a423ceab0cae4e4ca6b456b8d5e440a237c46f0a1e14844a9446f9262145449c4121892a143c25b40cd9096252c09080cd011611bc655884719aa21bc444824d116253f479288a70bfe22b2237c85708de04844a580cd004e0064045811b114e15ac2ff8f251159215e23781211296009c00c94fd023615ae4508847112222c41fd856a88df11bc327c08d010e10d2237c0cd09021bcc06686231229048623780cd1096048400c80270236252c42b86f30c9d215e08880cd0ad6335446180870112189c70686f312c60fec32d8879124a25e412689b30bfe23da327c0cd0116193c4b985ff12fe3c944bc464fa9fa25fa2b5c08d010e02242b588571d5e064c6d4446fa40203321c4c0270032046a090c0cd0c9e048430c886482430334367884b011a022c89380891296021c00c80270242225c70588570c9e212c06686cb10ce151429f84cf07121bcc4b9897f12723a441fd91ff03ee29ea1c4c089010e382c42b866f011a23242408433127a0f6c21e83890b0e1e5c3d986f308dd24f604380891c3e38240c78d9290cf03343658ccc8c9f193c36780cc8c9f0334306864e90af023404380890ad6381a327c94b0032009c0908897019a02a417e8ff310ae006401488670c9e24f2433c0cd05fa021c00c80290112219c6ff8223045e07e46534867816a00a464a821490af219c42b8c959e124bdc74c49b386fa52324d2c37923b121b61538ebc90972614066c0b301520334425898d134a25b44d981cf1186251c2918cab192a07244364cab9186482a64ace21022621b24d9c8c3011a022429f84e309ca158a4d2c84b10da212c4c681c9016602a40e789a5004e006404488b9023604446fd49a582ee24024cfc3fb277215324c8c22f048238d24abcca7046a32aa48dc69f0d4617c2475d345049a48fc3ac4429812210a2472c59509324bca410c3c31041033642580cc91bf23ac6fe48db9b623a8c0c88e0e901b02dc05988c30a6a15fa39bc22f048208ec78540cd92021cdc4d780cd048608ec120887d11721f76a2190bf26891cde04594fd1336180c30a89ab1e4a26ca066c1fd119603322b9c1911b65033639b89ab019a53f44d78029016a085405480190116240443e824d1fe615ca39bc6010199193e0fc8e988c03483474c45739a5e173c68a43899a9e38120ffcd810b5a3632066c8d1019a237c67285732a0a172c2e782bb016a021c00c808b00520224394821503fe33fc68a8cdf193634ac0e9825f0712346c87d9087049d0e2616686e519860e246934573919626aa1dfc8e519fd033646f8ce5016a00a410d808d011603341df8d151a42359469584450692172c13b86531322267c40691270f2e26943098398877f02cc04680270116173c4c889ab11b641141df84cf0286186c0988cc5199e336413984450692189c32992ff23710efe2e78991011a00ac00c808b12b6387429a891b07160ed43098d2d1aa6357413984450692189c32740cd819a173c4c889ab077e256c70e8572877f173c46d80b3011a021c01384cf0286186c0988c95199e11141a483990f2e1ecc30a8229134a331c755915b19a2033c20e8472819b02d4014821b0166009c06689ab11b641141df895b028604c466145738c36246a1dfc02b0032387429a891b07160ed468e40cd816a00a410d80cd226e330a066c0b50052086c0468d210692))))) (q (q (q (ReplayFast.packedGroup 6 0xaec0a0444985be00bc89d8d8f235a0b6c6c185d700ba04046be808104e6069c38c86fb05763fc41078d8503a21e6c6c091dd1b0d0b7e0818101089e11342248d971b1e364480b8eac84a303cc12886c50d8e0502128cd9b020235f40d3831505b6360c02e8081020a040c13980f1005e00b4353859f04aa36140ea830b05be09443138d910bce029c399817f0a8e1d3437745e7820604040178021004e03cc21d844f088611342088d971b26363c9509017221d0b7e040827301e21d543a987330e2605fc22684490a8e363c8098d9085b704046be8081020a040c1398e0905760b7c16d82cf0d4e362c6c481a70bce363c02f8d350bca167c6cd898f089a36146a78e218e321e1487d4d4f8036031c7f98d4f1925179e7048103020a0b7c353802d0bce08522f7c5e70bde1a9a65accb50805382e6c991cf199f03a431ace211afd09ce31a8d9b199e1984139826b1a6b00b410a4635999e09cc135802d0c8a18d48ae82148c6b09cc135802d0426333c13b8d850c7209f46c586450c6a09cc135802d05ba17c410a463584e600b473782ad0c6a362c16d8d351b3609dc8128d849a6b00bc2f6878d0952382c0854635855a333c139802f04fa09d46cd8d850bda18d469a878c9cdf09cc1358e09805a084a667c2731c12366c13b8cce9c1309cc13580f1005a382422b846108c611746c98d8f1b2e3644737821b057648fc7858d7b09b215a480285869e1700b4139826b1cde086c08282df05b6362ca538f0aa47f0ef466f8c929cdf19a4704c27304d60084013802d01e6031412a8d8504da09d46c38d8b1aca324c7378d811c1241b2918c2150bcb1794a3e42739b0609e46c582731b0a00b4812521f8dc618d435350db8dce1a6c31d49738662361a498c44308ca36444b9920b0c4e0d144984e058346381270fcd651c3e0312707c2bf0582383a748c2ab261e4c4a13dc27b09b2175c748481f888611342248d931b1e3644046881e9e1709d46c24d039b1e340c2e58d989a07363c1a1843f075e0e643cb87b31e1620da67dcd8d1b1e0d0c21f805f011a0ebc06a80f308b6340c6cd8cfb1afe487c03080e71aca436486d82831b0636146c585d7034235346ae521f88ca0fba67dc0f31b4603ac64990d91b0608ac67d4d0388b6119407982851aca0fba169c79d1b1a03540798d031b1e10fc4a985e1243e39e433b8d7b099e134420c8d9b1b2e486c0b4813d235a3624156810505a5340e1d785891a06365c220922f99e63662681c353075e162428480d508ca36641fa867d19e611e422184191b364ae42828d03225215546c0922f0f1a17a49ab522f808e13d4882520b81aa11946c88973087a11c266cc46101e60a1466c8d64a1330a1484c51e781d201e28e0c0f304d609c46b28d86a37b1b946c551b98df63fc28abc1511afd035606a80d919fd4406649822f1b313abe1d8911a9caf0ebc1f48d9922023632079c0f31b06395c75751038452360a72bcd9901e608bc6c14df39b2218dc12a40d781ae034c67fcd7f1b46324a11cc14d1af503ce0798d7b015a02fc67f8c931fe6007402382131b020b3c11c8d8899ff03cc6bd81b31afe02fc0b28d891cae0b3c91140f3817e440c15d8cff192637cc0a6806d1b3635fc72b81b1036e07748f880f31b2e528c2e28d8f0ad2136422587250f3a0e6a881c0ad017e084c00e81dd1fe6395c64950e9837a1baa67fccff015a08440938d9900e2361c11a908d1b0133fe05680bf19fd41f619e8d7e9caf395c6c04eaf992602b47f980471d5e36026f9cd9920fa35fc0d98d7b23a6054c6f98d88a0fb05940b38d891b2a37ce32280bf045e360c6f98d7b059e084c10c907d03d213b495d4df3829a35fc0da81b71be5432626c839aa17f003c6c2839d0b8a47e2843c2bb042536c67f98c928f1b11841d6441588b6365a038c0e7050208547f986c71af6368c6bf8e711b32007c01a8047009207fc84382cb1b1642fc6c68d991b260f1c6d18d7f01b2016c07380791b620f8c6c7843f068601c43ca87990f2e1e343f08d5d06d2361420c8973245e4de420a8d970a8e161426c856c9b6336c46bf50bf9b4635fc8708db0a10f35ec6d1911d1afd41f6109802d027d41ee07590e89fc710f41a284009f830a3c230866c9e1719c46cc4239847236626d1cd991e16362411c8da29e1736647fa8d81046a0cf46c34ef387c2386c7f14cc19b0636643cd8cc11b0d3abe1118d989b473fd46c04d3d8b8a0a1c6c282811b0e0a3c6cd805b04d647cc3f186510ce63662008c2871b0a020c1408d87051e366c02d826b01b6110c33b8da2801b06ac02d82c100161c5484087490022083a005c00b001a34f2751c26b05020a0c6c18d8b03aa0b04748c20f0e42489a738c19f034235ec16d8d8a9cdf366405880ad015e02a472b8c931aca346a72bc23b1b31391626c86e51b2d38d608194409c4305346494e1f992603ac0a68d7e9c1f3624706c3311b15382e146802d020e382c3538d350d8a086a705c02d051a179410a4e0985b60b2c6bd81531b11381e1e18d989c0b11048644dfb9b26473c07483df1afe324c0b38d949bd30cc46c44dcb81ca36ce6bf83e31b6305446ca4da98b9a36626b4c8571b0d359603080e70189357604182750e29334621f843d0882110c6c78d911b2e366c0468ead292e33446c34d4f8486) (ReplayFast.packedGroup 6 0x446c7805b04e600b4079827b0e2620941f087a1099e13646c28d97014a095431286371b220d2472d840284f700446c7805d1af6008401380f30e6506a68e7863482ff035c0ea8d9b0396360c02e8d7b034a00446c780f1005e030c148828b1b163614160830b03520f840bf84450a8e3644333841683ab072c6c181050e32030c0088d8f0396360c2eb805d1af6069407880f304fe0a0c6c28d8b03aa3a8c18582c104f6133c4118d970e8e1cbc72d817e8e3300446c781cb1b06175c02e8d7b0e32035c1698e0f1b0d1c660e58d83020a01746bd81cb1b06383c38c47838582383238cc0111b1e113402e8d7b034a09cc040805b0e361e7438c86fb0396360c2eb820f0f36004c0e88d87073236041d7806d1fda324a169c0111b1e01746bd80f10042009c07980c701aa03146c9845508a2365c8af8d90839700b416981cb01ae22a46c341cb85a61e0c01687e1050e0a346c28d8b03960f823f0c2d31a691e0e0088d8f00ba35ec010802701e610ec226843f1b36364c14780ed0e6b333c06242d3805a0b4c14682130596362402e8d7b02a6447467f42d385a636621f0c05d1af602040d2827300b63882169cd8b02e600446c7805d1af6008401380f305a60a3c1f08733887610fc70580c487c30174008817305a60a3c12885c51af606940408d8f00b609cc0788021004e03cc38c871b014e1e143ce90030e6a15a46cb8463018a382c1dd83990692364487d8ce51b090b4ea41891b0be21a84085401187c2360c02e8d7b05a60afc6c482c11b1600443f043e18022324c16982bb005a42a43c140118e66171416982bb00ba35ec0168da31afe067c4078d8b0582360c3f1821307c200446c9480f8fc601746bd87330042009c07983a11b9636640628283051a440c6c347e3803601da3d1c05d1af6008401380f3224603bc6c590d90582360a399c02f0e660e9c02e8d7b0fc61e8c64947e385a60aec02e8d7b02a605346c48d7f0fc6360c1608cc68fc700b410b473385a60aec02e8d7b003600b406180b10436360c16082bf1b16362439980750fc30ccc31a47339af61e8c88042d380ba35ec02d827301e200bc169843b08be116422984611b2e36446c98d9b035a021406a871b21021ee426784d31b2a1ccc1d483af07b636346cc867112491cce169845f1b2e01746bd843b035a114c6c980d504e611646c8808500b61c643f184611b3617146cc86710ca10b4e00d82d30e66364c3f092a319251f86399805d1af603cc0a68d7f239e073a399c02f05a60e9402e8d7b0e66365c2728d950fc2203c64947e19b46455a399c0d5005e0b4c1d385c5074a12a4267805d1af609cc07881ad08824204040800b1afa360c08385ee85a70b4c64987e11b061ccc3c1c2db1b0d1cce01680f30e660a043c147e1a2020b4e3f087250f720ebc6d183e107ba0f8c6bf8d931b1a36542c4920b05a6361c3998cd91a41203e02e84e523a51f864078d8b00ba35ec01080270f46324c0a68d7f1b3247943f0480f80ba35ec07880212442133c3d18c9323a605341ef8d7f1b26366466887330fc309046c347a39b4636ca399c05d1af6016c13980f1005e1e8c140828304fe360c6c58d850356020c399871501aa364c3f083df07c2474c64947e1874a0e9c26785c524421c863908ff08f4701746bd8021004e03cc70f4783903e366c2f682148eab0a0439ac02d210d1cce38f8749026a441c7f842dfa102072e15d821683531cd43c291488203089c6d8405d80ba04046cd828f1b060a14082c79b1b0d040602e81011b0e0a046c18cc52201040602e80c3020a040c017802d0f36360c0808d8f0bde0eb409c8216820304046be805d0f36360c1468d8b050e361418581a901ae020413981cb192601642268783014d0b6e1208d9883970174057912c8353017406181011afa0084013819d034e35fc6c58da323ca0a346498d87044e360a02ec05d1b160b6c6c1879b1b0e3314649822b1bd1029621d802d08c2118c22e8d8f1b2e36442a583491969017616d8d8300ba04046be808104e603c401681a7014a094416f87330eaa10ec230846308ba1c6c6c78d971b221e942a581a906920c2c0e584028eab0b6c313cd83004e36642f3c0f3045208bc6c38d651925160627b878c85bf029412881011afa069c16d8d8300ba0204082810304e600bc010802701e6029c21d80c505be365c2c0843f087a363c6c884f722963ab22c0c02f0206041405281011afa069c040827305b6360c02e8251014e009c01080f30876031416f8d971b26438c074844f9b0e089c64944498c661b8435342df8882112c6c7914b1bf648aa128c021004e03cc06380d5018a115c6c940a5820235f40d382db1b0609cc0788021004e00b40798d9b04a2031c06a80c51b26114c22a84511b1e365c6c885d70a96029440787a31bde20d40e5c62504aa3612052c0d51b2611546cb84511b22152c05287330fc205ec2b781cb201635fa128cd9b020235f40d382db1b060174040827304a20b7c05387150fc21e5c22484cf089e363c65f91ef1b1a0ebca348e071925113e26781011afa069c0178021004e03cc27b84ed1b2e365441785810a8e152c6c98d9122864a842824449820235f40408273034e0b6c6c1805d05be1c643f186fb0892365c6d482db1b0609cc01680f31bde189412a8d851fe2)) (q (ReplayFast.packedGroup 6 0x40603d91e71b2501ee02e8d8f1b321e1c6c3885700f6365402e8d8f1b321e1c6c383bb0ce203546d18d7f07d236340518d030f2e365c3d98cfb025d01ee03d862d00ba363c6cc83bb0ce20354226805f019a368c6bf89530f661ee43cb839907360d2426784d11b22365c080845b23821c6a03dc05d1b1e36643c38d8701ce0eec33880d5089a19140668da31afe03cc2fa90d900f604d46c683e91b2a254c3d9879707320e6c1a484d1082a364209ac05d1b1e19142fa807b1b32033407987871b0e039c86c83bb0ce203546d18d7f0146340c3cb8d970f66116c097c9251b2101ee6cc87871ad101766cc812f0162114c22c8d931b2201746c3813507423fb403d8d8d086647549b881ff078e2e8a09ac12f1b32114c6c986711b4635fc22f8d970b0a31ec097845325b1017609782930162030c6cc8229046a360c6c0805d07421c5a097cd99025e361c11482351b06403c6c0412f9b32033407980e721b233146c1410588ba0a146b241019afe03cc0d1819d1b2e0b4c6be40a5808e01da051c43f076243fa038cda31afe10fc2318d9719be1614917405d9b0e08540ee82351b0100860b28d89059e08e2009c5990b8100460d191ea801b03bc84c400b805e00446c780a51afa041c084800b0876113422584451b36365c6c885590892105a005c00d1b3601c46c1800b1b2e008401380131afe368ca4b844e8027028c0068d9b0396002c6cb81a900e2360c0088d8f00ba35ec02d82730036067c0a68715192605443cb81a4801b01746bd801b0202361c0068d7f029a4054649400d8146002c6cb81011b0e004c02e8d7b00e2360c0d482730022363c2eb800d03a9040603887fa8147004c0388d830022363c02e8d7b04e6028c0808d9b0bae00346c582830209028e061801300e2360c0058d970022363c02e8d7b01e2028c06a80d71b26361c3d1828504fe04d46cd8d850e46175c8dc4101802601c46c1805d1af609cc07882910516362c6c281ab05824342009c0711b06002c6cb80111b1e03cc267801301aa035c0d48d931b0e030c3d1828504fe15fc6cd8d850bae3fc46dc812e802701746bd80711b06004c0cf81ab1afe362c6d18c93044e0cd46c3401380ba35ec0388d8300260afc6c481011b161e6c4b940138016004c6cb410180ba35ec0388d830016365c16080138202004c6cd846300e2189a009c10100e2360c0058d97014a35f40088d8f00ba35ec02d82730042175c12887150f2e1d243cd820f1b0e004c0e890eb073236046c983bd21ce324a128c0111b1e01c46c185d70c8a002c6cb80a51afa00bc04180850c5a36146c8845b0ab2105c31c9296820309446c380af00e2360c00d810084a301c46c180111b1e01746bd805b04e60a1413f8d9b1b0a175c04190751fe101c603882510502361c06b805d1af60a346c581ab1a7909460058d9700e20a1c6c2828f1b36020c13982811b0e035c02e8d7b00b60a346c581ab0e361e9409780c301e200b407982df099e15fa097c0a51afa00446c785470ab220d46c840718016365c0528d7d0212041c02e8d7b04e603c401681a9025e01c46cd85e50396086c15d9081035646f2038c12f04a200446c7805d1af603c4016807119260ef469a85c507361e648018213057648846c581531a5904be128800b1b2e02946be80111b1e01746bd8273005a133c097839d1b3601c4649814d1afe0b746c8827b10750e760528d7d0212041c016923080e300446c7805d005a084c6cc80710f0e361a16ec45b1ff10b4e22d85590afd09460058d9700ba35ec010802701e6364c8b084550e6906a6010802701e6031c06a80c508aa364a005c02d0016360c0d4828d210e002c6c181a9051a01746bd81ad0022363c26c80a51afa0424083827301e200b42b487250f3a09448408083010a003c6c28d91073a17144c7821b0c720b743534251805a0b4a0d4c00b1b0600b40d4825101ae361c14082d385a609ee2e2821484a3362c12880111b1e03c402e8d7b035215a4392879d0e3e002c6c181ad09b202946be810700b609cc01690811aba003c6c2839d050e171410d86c305c909460088d8f01e201746bd81a90ad21c943ce871f0016360c0d684d900b609cc12890811aba42fa128c0a51afa042406b8d8705020b442e282d28353002c6c187551b0e035c15d805d1af606b401682171a7a084a005c05d1af6002c160827b1b15002e3cd8d870022363c0d48d9b0bae094402e8d7b035a136413980f105a6002c840427b8f36361c02e8d7b057e37a2128c0111b1e01746bd80f104fe0a0c6c28d8b05821c842b441a98f36361c02e8d7b035a00446c784d904e603c41428251039642040d482c11afe075619a8d8a839700b404180851be636120d4c79b1b0e0a14128805d1af606b40088d8f09b209cc07890810f0644720d2cd951cae01da0bfc6371e51029605281d51b3601746bd8021004e03cc14282511c3e07546cd805d1af6069404080111b1e016c139843b08ba118c22b871b1b22365c6c9879d0692136491f8396814b01746bd81cb1b06029415f8d8905820cac6c540a59b0e05fc0088d8f00ba35ec010802701e602946c5827b087610fc2ef81a9018909ee6c380a51b16035c0ea8d9b00ba35ec0d280810022363c13980f11c8a4202052c17f01ae07546cd81cb1b0601746bd81a50102) (ReplayFast.packedGroup 6 0x2b5e2ba8fe9257245c255ad12b0d3a418200bc60f002d2a6e18a904c915f2bac45786f515f5276e3598f54916308548fb947a915f2bac45788b113b653549fb49db916222bca4f8af513b62bac32e8c9315ae2ad464a949526422bf4465926d1fce2a6c68091ad039208340988e6a992b0a7c1a34ab5916222bca4f8af519262b5c5758ab523be0e4c9fb88b1115e527c57a88cb29a624ec54d4c938cba197c45888af293e276c5758627015a0a7c9908afd11961a2ca6981c901da03a44214c858aee44fa60bc6b9250a48e474c828f244524f649e901c97e71d7c1344af187ea44241f9497382e615820e3c1c72109005e35a8393002d254e154904c929f16449df494b8ede1eea49ed1fb0f8124ee307820d1ed924c608c84ba924b04640ca48eb8b6236d43f1445788ae4532464c577225d22a60f881f315e1229e330915c8b47167c2d1825491230ddc2dd483ba73a4e6c5d7851b181920d60298d5e905f45a48e348258a0603e427e4823841a207e09882c6901f04c40b647fb8c124f023f1c2a7056d1f8697591528f4b07d4975888e8f470b94173828d00191e767738e7f029a34623cdc6570c75079e0f394368f231d3c12342d3a2aa18f418a82d28f0f0aa440e47838aea12948c04755887e11ca3a4c03f06ce1e4404a474783ee1fbc82d94ef0b611cd60d286a11bd508b628592bc843f08b410f473389d240fa392d3e3176e0d845f9472189d246b238fc6a3055a0aac9be4719a62a16a4815801d02351c5e2c886b10d3118d61539414833f16640d280131e1e077c026819e8c4f52542be89768c3b0ddc2e145eb8bfe36aa26dc6b109b617722f3c183031206f42ad45dfa28e0e922d9c02d00624d9c8be838a8b432ac45538365155115c6453811302222b222b4c1191a85134632b90cc88c31afc37544519bae42ec2be813a889f11442074449888e472221dc24d269510be07f929e882b16ec894859b255905b608882f102da4f0c6d24407a28e0ea211bc65722a908b6464822d046d01ee03d861d080e185c3058c84880f18742038c8a843f232411b822b043e3442203c5ab0c3a502a201c03104a609641458958858307d416082b887c31034893439d8b4e0692065c03f0196063c8e1817a8733070c761427b8de609ec36a435991560154894434186823dd47a482211af10d064488d2b04763c7216fc365129d0b7632b86e885b7195496e427b8d5e09ec8668b3e85a7092c18742c19b6a16ca15fd07919d10a467c88f7b06163b2a143c1f51ba909fe1d1923884f709ec32d87d684f71aac62e42738226045c4ea425b84b6044c08b89dc84b7285c0888acc84a30944506811115850946089811713a5075621781d50a5214bc60642398a52537206bc0d71bb6372412d8dd8841f29040888afe83ff016c02f8df483ab10bc626842f0a46305a0d8c1b12979055ea48815703aa37c40b08cc883ab05540a58cac80cb1a7435282e480bb019402e414f829e32520e8c2a703ee536c126924703220ada0e5c49d297506be1bc91a7099106a603990e70d1506962068640833f026c05780e3092209520b2c0e30135058e351869b05c5057e323859511d5055e0af815702d6058a097c441035e1c42080c29123c503ce07d906481af035c7bc825f1e65035e130825d1e4d035606c913880f732f48ed8ccb17dd01c6203915c80bb077469740218b0a15c2005c02100160b6c64940219b0e36640058c93045e08ec1218d831b023624836802120f900360f38214801703542e2800b00ba00346c3405d801601746cd8d99019a018407980711b26115c03d4071801603542e280d71b1e01746cd8d99019a0184079843f07761fec14780c508ba01c46c887b306923532005c0d50b8a035c6c7805d1b3636640668061001602bc07380e91b0e364c21f83bb0202360c2f58235047e36046c480472446077416480330bca34bc1a083591b1a0e646c887971a4d04066cc80b1015e03342f340d59b3203340808d8301aa02bc05885e681ab035c6c78d990202360c2e7812f001b035c6c7805d1b3636640668da31afe0184079800d050a04146c980c51b22035421f83bb08c60d246cb83990b0a1e5c3d9847123aa04d60248ff2820301746cd828f286e47c400e8d811a1a3fca06bc0d7020234346c0412f8452361a080c1011b3201746cd8cd91b0e035c05791f1220504066cc805d1b3633646c385ed2205035e02e8d9b19b2361c2308d99019a0184079807b818a0a3c881405d9b320334030800b00ba17142e685cb1b06363c8fc8d8500f6364c06a84430ce204046c0804703ba47c401980af06820d2c1a980d71b1a36441d7893c820334346cc805d0b8a172c6c7807b1b2617346c191f91b0a03346d18d7f01e6035c1d783dd07c636346ca85891262116486c8d1a81af01d48db894a80f703a4779405d998204d4316810100ba363c2268d9900f6364c0398d8d076a0d0c1cc879d01d2017c0668da31afe03cc8fc8d8504ee0594738871b01ae04bc6c341659b32430c8118d1c826b01746c7844d1b3201ec6c980731b1a0ed41a183990f2e017c32280cd1b4635fc030800b01e617d409a804703ba00cc2d085f112761b1c6bd906d03ca41bc0cf8d871b0a362c06b8d5c826b191402e85f51b3201ec6c9810101d203340798d1d025f4364140847f0541))) (q (q (ReplayFast.packedGroup 6 0x26c637a8bd48ca71adc5b38bb10c872ac42eac1171a5d0fe6558850925f509de478894322420e14493807b121653a4312849706ca3df44888ecf1f660fe44d0830b061a3e9c37286431f7e163c2d282771ffe513c7d785d50ca6483a4d0cb6f12bb1bcc5b248f191e2257435b904723ea199c129495d928623c449389ad00f60e144d0890b12ba2d7c52f817701223b3c7688daf08364024769495d892e0d947d38ecf02ee257418449ad8d7e49724d0c38500f6242ca74849706ca3e9c76789690611194e97f865286132db45f78be706121aaca7649698de228124aec6f116dd250e5d486f1174d249e5e789218de22f42488cfbd1f66152c767490b97c61bc45f048fd95722aa455985a1156224f455548f18512094c0f681eb243d23761c1921d0995234e0508e01009a004a460c1f723d122d65dc940117c5222e38686a68f372f9c4088ba48e1b0054879436fa9ca2ee21b3c5a511c10c5e6c98d8c85871b042ba94fb1a3a33ec3308f2a849f15d428041d38cc2466a049c36f098900f601e825f03a6024c386824e841303e409e40bb9c6a04f2033ceb300cd02ae1a1836680d70a9c2f54067854a0ad2012cedd1e76161479c40238552082418b82c2802b005401186f3004a0bb491b82f511b9018e0488268804b00544788024802b1ca43cd83030156019c031802300d6005448885650176141c97788c1111612949da890a8f37494400a4025924200947388943004a14243cd895d11a625a445a81171a5a23f23cdc025099e14fa211c603249904ae301820680c30c8417540259242019c03080230dea26c44d08943004a49e41f883f3124e0d74232812b0ed623f473588b48257250c01186f51362019c03187ad0f86108c1fb812b12ba3a2c469896907f61e6c4d6412b82564072012c9a100461bd44d8892100ce01841f984810049268649089a1002921ce421819310e5268629989a09cfb3d4c1178f8a9ce314cc00a4e6f846634922d7c5910bfa16ba735c1172145396e3f687f70eea1d843b681d09caf1bcc5ec415b8932056a71cce39190e186c5f44e398c1e180c5f1486f90de35cc71c8fc292371a8c34f86a50bee4e9448d4e4585123362711c3f71fad21be73e886f1acd388637a8b989c3f0aa41538a969c1f198491d4e0d8e4232849364c9786fa325a705c69b22fd38266fd82169c0f43041634dfb8b3a07742de4df5865215f2313c627292a45526f9cef51d1e05346a54def98e609345c448dfa9e253ca46dc8db11bd3676338867d1f19236e46d8193031a36726f4cddd03263bd203ac0a900e933e63b0934499a7334c30c8cf90c462f82669cde919a62fba6f4c61519f1376e641929118553766048800a90cb0ed44324dcb9f763f141d88fca9b93108401f83b10686028ca7383688f6f155422d92608023161400846518de631d2226c4770f6e19421cdc44d0735194622182710cee19426e1c6c90a063a2c3528780812f10f420e8471215a025a6dcc7d70da91e069c294848e5f0a3c109417d834e43ec18587810e5e05f26d9c03b0322472a23bc4430cee11da6d8c4c11ff936ae8e394270b8136a6261811e926f117449b4da38102432a008c43d01b2004486a4d9ba16e1b526ccc5ff1b85365e69182ea9a6b34d47fd46739f9a19cc7c34d958dd2525c375448f81de123a6c9c4cf267e145c5ed4d9183ee17aa6c7d0a70491363699f8bc50a5a3132027c435009e10c266ec119092a0d9466e4d8ba62a3cb26c4d4b70afd361e0fa86150c6917ee2ef85fa9b0b128c08d4d83a9761a848c34d818c063752697c6d90a1234bc36d4d7b8c0623aa492c1c905f635ea2c1c177124a52742c193690ec535fe75990508e770724291873a831306240c3818b021200bc06083a70a0d072e0e5924e9afb06f40c34d7b8222428c6b4d3c31abf14b49884d4fa8e6428a2bdc6c1069615ec1d345a7a86200cc2d391989a9b16549df4d3d8272042a69ad44f1d1524960bb949d2062249244cc8990621000e0c880029a5f0bb4696d24120a1286650c811302222b3a302cb8f0c0a2e2a695ce23194a090470a4d279c46228c7394d219a423bb43398f029a4319f43388ef09a0722248198182850f0a9c14346339906148c61b45a9a1c210e2275c6c9094a15d4a7d8f170dd6340c19383291a3a156c22e915906b6486c3198183232200b427585e30b52540c3364d1d894a15d478b86c122b2140268dcd1b1a0509e613c82751e95346e90d855a9a1b3acc15b4d03894a15d478b86c10dd64ac40dd888899ff3cac67dc4e922b246aa672c4a50aea53ec78b86c122e245642838f2b0cc24ae266fc65729f5336634f86a5294915ee2bd91d099a31bcc3788c4a999f1a8c34f86a523ea263c79485f299971bd4605445181f2114265ec44b219121be1dd886e88131024a8048858886221244ec89d1d8532be05f8cbc8007069c0014c93844e324a222c445195d332620d8fe288af03bc22b4cc7887e3aba662c5ed1f810416046810499831b04a714cbf80c2528207ac1a701e9227644e93e8997b0c8c9c84cb58a5e4d02649c293239908fe11f941a95fb0bcc9ae4afb85564c4a1aac34b06aa132a57ac05120a9111e223841b0b0a2704a01883885170a2c31b9174880f1a6c3518406851b0a3410c493d8b2217fc287893c95d7124c35093a70969) (ReplayFast.packedGroup 6 0xadc15c869525c1175618a90a0861b1bcc4fd42638cae1a0a0c2cd9305aa06145e78b6d0d6e175455b418585aa098c1868185155a298c153811703ee0adc3b487f30ebe454c5e59287111e4d845e6858f0496532a0c2c2d5030a1ca2436c6f5155d1f866bf87e2830b0b54131830d05da0c0c0fd811f0ca621b40bb86f5155e07d413989050fc237f40c28bd4920b2abc5eb8615298d23c65579243177521b6548886d16291c0e5489243162119d637a8b1484c72d9c52a8aa10e062dac08b872903ee0bb433a82b90fc2163c3b48b6905361d7c33082630fe3092c31e47038b26045c394867585da1e92329c6f513f516be37a8b648a9b4004a4742df8fe233a2091d4df17dd04263788e5680f7042403d8b9f1736048c4658b0c82472e849da8aa680f7042403d88f102462eb45af8bb1176a232c00a86b7120a2c3c16f849309322eac6608627015e00142a68bb321ee196c8ce84e50be9153630183f9a98e2aa216fc01507f6241433a87028247042403d88f107f2232c2d78123179a2c4c154872905da0b7c556412386ca048c2a688cb1635153600a891f092e194ca4f8be487f32f245b38bdf092e0fec48585650a9a1f4c3df83f90b2a19d44cf9179162d0fe65ee83f921ed242e8ce8f3717ba2c5c33ac5950ce923c635b865705ba4b6c3cdc79b06cd1fc667c87f68f370a240f6879b13ad1c0ea4f8bb28ceb0aa435987f1228220149bf46538b220aa435992f51bcd16be5b1812316d50d9e8938367017104260848ba90de62e821adc65b0d7e167ca3f8505291d0c2605e80a10d05042603d89a10bae16bc35f865b233a3b0c866832306b61c94321919d0aca125c0848bed07f615343ea88070611042630c81088c230aa435787f082131afc084865286b7167ca3f94b70a0a0d6c20745af8b5e1c922e4c6f3178d16be2eb86110c86125c2d78bed17d2164c33a87030c8a17248668b1f14d60aa493a8ec08e07164c1fd899f281a15944028f37163e0aa435987f08ceb164c24b836520c604243f686a90d861be41548b1e8b5f186424b86532752042428786c30d8216bc5df46538de62f5a308c6110c872ee43798bae8c2313441b284970c222fa458f859105521acc71c8ffe8c23134430c84970b5e1bcc5ea45af86ca16443558fff0de60aa458a435b80624bf2184cec114d5081e00a86570d0602f475590db0c76448c34d82dc81430054361817922461b9a03dc07b174e1bd45d0407b9b5e249c03d80a11b26048e1fd8365092e411428485410f821eec403903d281a4e542a640a181422fac37a8bd680f7250ca7480a1070a01ec35f890b02462f3c5f58cd302130fec1b2810882472484050890b02461844a6f412386ca048c1fd90631cea19d475a41238de22fb2084c70326ea39d203dc07b0212242c1b28123179e2fac5f78be7092e4a446cc41239242194c24b83650b5e048c767830903163a5a084cb6b16ce2d8c5b68b6907f60d943238e7481430284103818502122e7c5cd8ba3174a125c478410986b6028410381850c8636bc49383650142081c0c286b7031605cc24b90450a1215043dd903d0a9e159496d926d0cca517c0178109074e141c29e492797c2204637a8bd286b70284103818506b62d720c2c6b72972167c0c281bd1021081e05082070cc2167c35f86e70dd2070c0c28811a37e1a9a103c94329d2028403d818b070a242c1b28e9710220d945e78be70612081a408c18b06ca3a5c32983650b5e2484184c7f50f86125c2a0814b09710286050879b114e0284184849310222e8c5d288f191962c342118aa690230284184849310222ec45d988cb161e108c554481181420c241ad8493061a0d944088be7208a142409584b490230d941ad90450a1212d439487c105da1fcc2d78d8715651eb601693b686b72d9c1ad8b5e86130c2468f8505114d0c264a1830929d11e6e34e92610f6e44ba184c0a100f62684249838512160d94767812382462fbc5f383090d5616447d38fff06420aa458e4643976e2ec45d9872905da232c5878aa9055225ea1adc36516c62db45b493df0b5d0c365e486b70c850b5609182779cae2fba091c6f50de22f6a050c2770a0a0c349a8840f06b6048c0508b5d174e2e6c5d18ba50bfa164452e8aa713ea07dc08c88ea82471adc3538661255e0b5482340a1a6a2103c00f803102462eb45af8a5f176227dc0508aa9040202440bb8da082470fdc0918bc9179e2f2c9ff85af0fea1eb44088bc682470fdc09183650f3634ba095c7c10fe604aa3cdc365208a14242a087c10fe61eac2d7879b17a9048e9a8840f003e00bc53389fd1a6e048c0508dd8861b250c13b85051a3e0c32392cbc70de62f422ebcbe30b431bcc5e9430d84ee141449394e90bae01ec1c284970b422db45f78be717c21c9435585911d9e3df41868ffe8b4301ec1c2890b06ca3b3c2d089a08ca71bc45f445d78c6e18e4a74807b092e175c5f78be717c21c9449e85910d562f0c7ff82a32561175e03d838512160d947678faf1f7e3f7c7b485d716d216860bb896884ef23c489082770ca62e7c5ae8ba7173629745d18ba50bfa164467d85a103ee045c47546538ca636be5e78d8d8dea2f1a329d1210ca636346c9cbb70dea2eba6c6c36519f634be5348be7208a14242a087c10fe63a9a67dd0450a1215043e087f30b5e)) (q (ReplayFast.packedGroup 6 0x74411b81fb066e0cac82393d51a0202b43aec079077d17fe0b6884703a1168616e8323064a195c161832d120915368fa825886cf0bac16882e4861b195c3cd82dc85ab15e493681bb194508de87b919d101a22720e8c30d17c6248c0b6807b16de2f6c5358a05157225a411b82d517da164c72d81d10b610b565028b6f1246195c26881ed163e2f440bb82c30c4e2f142b3849905aa0c5444c42c3853e412211bcb6f054e28145358ba901220d9c5f68657046e2f4424f82c30a9a2fa42c8930d0eba1ea4923826904960a4c893868707ee4b2211bc4d1163e2dbc2a3823686cf0a9c0488593049a099c1b38759062620040b981770c5e2f441fb8e62846f0d6c11b8be9178a16443598567093240e21b3c5930ef21dec3d3875f100e16d4923841f0c5d0b567618be90b220aa435a849920720b542b290ef17d90c362d0816d06ce0aec268830d0de62d94532891f155e2f5c2c885ff03ee396c2d843678fc216840b6807b12ba1bcc1b3480f87ee25ca1b3ca65178e387c58a8aaf101e07dc24f82f302e64f3c1b38f170ac220142a683f713f22f5a3f0c5a102da25743f082bb09a24334322830d02ee1bcc532891f155e2f5c2c882a7240d1f864ae85a102da0c340bb87e10de6203e1548a65155e0bcc0fb83671db242521b3ca6517aa364455742378cae1b0424e82370dce275c1b346998de62eea2a6c6570d7e167c2a6947e8ceb07dc17985ea85ab164c12682d48ca7093493e45af854a17aa2c1c60d17b90e668ce83991b110b56938869882db19d403d82d502da280c5ec8ab70a2e217c5e145178392145c407416d80f60b5442f82d50cea194c408816d05e221b20b6c5af05520aec4a98315208e49b48d686f5155e2eec2c181111b5a04c47f78df10ed2142464c875f02da399c532818f0616491a2c1caaf0b0619844bd49538dea2abc5dd8dad2182254a33ac67505aa232c58e467585aa232c33a4a5582ee4e0a4fed41d0dd127ee3f6880127992566330895893f309344ce495992b20e9468f49158366050202bc057122a3b840aa8e68922b015c6764335866a24524fac32103fa20ea4d0c6eb26861ba24bdc97b17a91bbe7f082030ddd25a64b48ab892ef0abc2ef45fb8d421a942fd496983ee29aa4a1c20d1c79189e6608626927b1bcc557492d8de22f0a493c0e1013d005600a8dc28f0300543c045a7802a169a490c01515e9245600a8d948e3f005438f45b3802a16ca217c015085d189e00a86269217005484148bb802a22ea080c0150201241600a8ca891fb0054a2448f1802a45da471c0151d19232600a94ae916b0054a6a48a9802a4922453c015125920ee00a949481db0054076481b802a25da3fac015292d1f0600a94308f0700548be4703802a380a321c01523c1175e00a916c8a4700548b044a7802a448a1f0c015205d031600a80c480670054019436f802a3f62116c645062a4552095c36502564af20e8c89d1c7106162d284a680f701ec1b781850a464f6a0c2c64300f60dbc291807b06de08b40f681850bae0f845e28bdb17da281455c8119235e1f043dd87c50ebe1dd43b681d114d50f863798bbb17ae2abc24a86ad0b260a9ca75881b05131f0c09041ed8cae10341f08e1703da1a6c14482dc845b190c1b7807b045a148e2ba919d0a4508b63c1836f030a14342eb822d05760c8476188fd054e1c0c37993dd177624f448f4783870a0dbc03d865719be143429d85d70e761fd43798ba9116a29ac3c18a048feb2e849ee89fb14ca1e0e0488dde8e77402404f80e10d0d08b639d8bc517da08b458f84950b261f0c15486b510351cee37993dd17762f5c58a9337092a164c1548de6845b2ea45e2822d17b51c0e5d48bc517d22814358859119b9148e3608cff1a390dbe6c9807b06de0b5435b81850e762f845ec8a690a461c0c20687831192229c5e187f517ce125455b835d0b221ac4a1c473b85aa1cec39447f5881a4ce4248473b85aa01ec1b781850dea0bb45e985830f0623c2381cbeb049a1ca41768ab71152490c93f8bc302e63c5a2c1c3030fe90fe61668ca086df364c16a818500f60fe42ba8579124e1ca41c282ed06061c0c41d853d02820dbc1b2873b1d2a04c45e143f985aa01ec2c183f88feb241458a473b86ca361c4364583894a346c96d43f9a7b60b521b7cb9d05da490c5534185802a01ec4718b6716be0614a4f8b6513de29545508b6902323a9c3fa87f70f861db48d792f916c213ac58041858b5e2db203dc01500f606141b788cb03fa527c39d8583175a2ec44fb8b0f1766180c4858499175633043138485053e1a1c32b83f91769160e39d818506de232c2c189208e7724545af4583802a07f4a4f858313f22ab45e581f5023216446bd45838e76125c4a1890b15662f5417781190b0634b239dcb150e7627824a1c9cb084627fa490cbc9156227f469b82fb1a5a160c5e94915802a06141b788e316ce2d8ca4f849716d22a8421188cb1601242e2c882a90d6608343019039272a4372392cdb51d4d0dbe321801500f606141b7850d1982242c29089230e49242e00a850d19822454392c627090a0a7c345436f8e4a26841b789a112420c343798a6512162aba3f0c6f316290dbe5f18a6b15720dbc0fb87e092432ac469b82fd1a59247e5ea94c11629242e0fb811920a21f043e287f30eda) (q (ReplayFast.packedGroup 6 0x1bcca314b5d9406465a48ec24d02ee49fa410c821123a35441e38d60924735146a383c31f3124161268dd287b31a0c1ec85f4868f033444e4289a93a0464144876a85cf03e46914061920a0d1c0308137814245a41bc892281430de42e14061920a1b0c173834700c22ed42cb80cd290216ec9958211176101860308905068e1b0c8b493a116ce24141a3948105ce028432e80cd113a1b0c1908f3716be07042bf4061920a0d1c1738bb3176a2d7436585bd0d461674050943700c204dc07c865d0a86465c5b4c57f1e6d2d9e4b985b912452c3e35686ab15a92c363c6913b0dcd297e1b885ba881f045488a8665081d0476a12811c868f0c841a3448da2d241a40fc84af03c50d1e52f82e7091a0d1c066916920d207e43e081dd15ef1b0c6cb8f36868f0d1c5da82e7003e015402390fd05ce1b2c29f4a5f920a12341738a5f0d863cdc8b481f9274208446cb4a5f920a165ca2d448d864224141a38a5f176a1b2c17385c306f622ac30e86c308c627f40578ff3091a2ee252fce99120911662cb923906964caa1a3c905068e297c02a8459019a1c7c050865d16260fd252fc90501421974066889d0b761a8c2ce8ba107ea1162050c0cd0d0602843424459868e24141738327019a227436183211e6e11648c581e31742297c8348b6894bf1a8c52f4459819a116402a83710f822c4c52fd1691b2d116658781c117c50d1e48285bd068e24149b980cd113a1a8c2ce8ba107eb0c9c3618c9506423cdc06283f383820baa1a3c90505ce033444e85bd0b3a2e8435185c3064e1b0c23183211e6e0bac6cb8137178e406a173c90507ea2f5c1f98af7120a1b0c1fa849d019a520452f81e305ce0e0c2dc845885cf24141fa8a5f1bea0c9c0668cc1018a1b0c5eb8b0d12d20d1c87382e6961b24141fa8a5f17ae2d9c1908b0c94bf2f5c2de8b5d0d46167409c8a5e97af12740668afb17c10fd61f983f517ae2bda5d1c6c313fa32a437443f587ea2e8a5ebcbd717470c845d186c30dd651945f28b0d273e0aac0ee8c0f83c613c41754b0d976a1b0c3758cc1120a0fcc2dd859b161a0e9c05284e924aa4d6a5f2cba3176a33046fa89050b8651a44828bb50b7a05e42ce9437019a0f841df4ba387e6033444e934694bf0184a1b832122a90fce4828a5f19320ddc066837b06da1f045d18c0f17ca1b0c1908f37197227f427b84e9015e12341f94cb98d860c848aa89fd19530a3c1754c99981e2f9452f890522521b0c1908f3722aa27f4057828f0b8630c417584f709d242341f84c318d4616ea607ca5f07eb03346fa8cc1064e325406242e78b76170c1fa83ef0b3613b41734be594be2f5e3618905019a165c1d1942d247208443818f0894bf2f7448280cd176a297ca408bd707061f048cc859d11e22e8409c806097af24145ee8bb514be127436185c30b76078c3518ba100c204e45eb40618d8601825ebc90514be12743618bdd176a170ca4080cd124246341908f37104e2d7a52fcbdd14be4d9448286cb28ca2f5c9b3939f28a2014c0248545022e32e411d8e3097af2f745da8cc11bea03341938bc788fa2e961f0868a94bf24145ee8bb51982297c6fa83270b8616ec2cd8be31d520e9c35093650d861b2c06694651d3e15d458b854516d6495408b8921174a1bcc72c8bc707f62f5a5f1c0cd08fa1a2c8488438864f0c9c32f817897c33c245d8c37317612f7e1be85ba97bb1bc4066889d0de6188c5ec4bd38a5214bc6154ba3974622aa5e4cc7b0a4230c25ddc0bf015a0a825dcc53f15e1123605780c309192ed631186cb1b4e18345f34bb38b2e1b1c066937107060dcc996836e9763165c1c1836e975b14ac6ed4ba58c1a2e92491d481019a16ec350869b12452eae2cc942c974f47e4a1b863c97471b242cc91290d4e0deca1d90b5296a117431e4ba1842a50dc98b42e7819a1c7c5af82e712f60cc43454b7596ea14545bb4b9f8f1a1a0a5ced279009a3ab42194b6b8d92522a5b4c5bb222e16f25b3c52f0a62518a5afc0cd161a16ec02a87c116260baa586c6a316192d760668b1b8b8616f41c188f096031a8c5804b17814a51a42e14b139bf607e2587c5c30b761a8c34d8b0d8b3a0baca1b91f70d091e0e2e183710f052c069d085bc85cf0b9c1728dfb21712bd623e868a9563166c69a447d890a11f40624aa18b2a267a548c51d259e303a533c61724e5297e06683098cae0c22482c90514bb18643068a5c80cb01940064a5d8de631c252acca308b6280a502c71924a5160e30c86230b05280e24f91d701f615824ebc6f311bd2416a60890492f70ca4193896892e7127c353436f86de23f24b4c47f090e03124aec32701890fce1f992b71fe5129e253868292a752b426349239242132a3f0c49f0fc1247e3798c7a88c73cdc23190cc920b18643cd486d8de628d2408c52f0a3a312a00ac1390029203652a90a28fc34c2c882479b8de219423abc0f905cd17fe24a81191a1a12da22cc7c10f010b568299112846f0794a3841d18cc61d5c22c915c80f70744465807a82db362c9bc407b83a21ca403d816d03a208dc35b85ff03fa321416a83e10656411c40d84850d1517fe03d81d102da08dc2ff81fb03fa1adc64282d507c2127c822879b0cb63b0c82194c5112d1e6e24f883d1a060efc2b091351e5908de0e8807b10be0744394807b02da) (ReplayFast.packedGroup 6 0xbaa44cc177113139ae32a8f2528fe079428285f49cd320841f7807a816b02cc05a4e63989e319c644885b180d02d605480b5016e48447314e678b3e1984a0b4e639fe60efa280c6c32856140417545a9a0e616a272cd1450d16427c5784e458d8602fc19489fc9bb337648274e3d8cb60e8271cc66102291996a7e866492bb0ca44ae45a9a11616a271ac0ad26792f6e3618bdb05d52a3e54286f3151d38c66038c6707f632224fdc9fb19d1388637989be9c2b4c8c36a46658cce199406247cd8d6a1f32709c6bf0cc2074c37494b7299129d62948b7694df1bc45e9422d93b608b44a747878c8a45522f8ca7314de29d4981878687431afc8cd936f0dd217c40e183a09c071bcc5424de782ee3f7227fc6b3041a180c27f8ea6930b2614902466b864619aa5f1c52f17c528361fb91149417379c505849914192f862978be09bff1bc45c74c8f98fa1bd4647451d8a5e14726fec6f3165137e663b86f5191537c67108b909bcf125c24a8a1a9bbf08347c947cd8f9a409a28ec51d143935166a28b3d0d622d5a6a2c6b30d6a314a071cd4501c5376e95a8c28976704dc36a882b0fde07cc7538ce9176511fe23f8487075a425c1f84dd98a5e147453b4dd39ee23d1ca3c821d213e3e2a0f4c21703ca07a405c448b81de122a6e5ca410dea28da665cccb1809370e28e8c489b670de48944db1995e40626d0c47d0d11365625292b099e3310c8d78c628807100c6444b558c8218ec333901885cb1b0c1728d230dd500c6103830d00621a6c05c442fa26210ba4afcfe104061ba2280c4a909e210be83b86ea87f30fe46ca4187830e06ec87441d9806610bc07c850082cb076470a8cf1028e39b204dd2ad0096059404d843101624a721c5c2a92075013e00c802b011a02a4a46804f09020e2a018c657017a1a0ca368031089d0c3632b830d0dcd1e1e2c8878691471aac35786f116a921962408cb887af0f5c4518cba8b4b477c118868288072e4c1268a88877316942018da0876721947d583b31f720ee47d748659b9621947da83bb1f590ece1e283b31f85240643e824d120111ae7e9846a928f1b0433293e688df11bc4a3898d0a16257a6d0c40b0c81367637a8c629b333e247b7821d1e8935b61e58da10715349e3798a82891f4cec2474bdb904e1baa48bc29f0c4d088611089169753152c6b643d79a4e05646fc43cb97b62ea41eb83cb07a235526b7d255245249ac6ce40039f163b547c18fa91cc2000c6f24d579aae335a439c8730e6d34ee8d0922b23052f6e5d48bdb079a0f146b94bdb9ab60f4c7dc4ba99a762ea41e383c91ae92ea66b783cf1f9511ae5f78ba908d62f6a451c8a319ad08de32a947f046e3c922b9c59d0b81088646d82210ae5355e74e83c91d2d0c5e6ab8d1882d70c5c99f8d9882a7054c7b081551cfd054e0b581531d0517366d885cd0b9e3e7a6d8cf5b0b963d9a6d7cfa11f2e10846ee4d579eb60ef47af470d8c7a18fc046870c9a773eec7da83d51aad343e6d78d3b1a1e089c7984daf9ea639bc78c411d80a604726d6c0530715369e37886f318fd08ae1158d289b430d2c4094d9f815e02fc0e74243951e1bd4543422b848608ac7b683bd1edd21be7098ce8904320844374d9da452497a6ccc52d0a3631326a5c37d091119ce3398fd11f1619dc7e549239246352c7d083bd1f3932866508d95a35a1baa6a4cd491f29364e2338c0a850b0a143364d919f3e3d9c2e78fa49a9335241db8f9a9923324437a8c80966b4a4459a8bb69b1723c43e0919881c717e41be8f77255a013404d80b101c6105c8104b25a32e2c948ca4d899d5a10c26c3d09d160535fe2ca8874849f1294360824e9af71a4c25c4d478d3e3ca472286e89a8b0df48ca4d37893e4ff46514d3583ea4bb2697c6ab0da934b615886910da9346e0898117139534363798ae69563165c55845838b0638e223bc0cf1b65036e06d84768af715eca0745b3805216ca010c4410041258e0ee896299db03646764bad81b22eb267fc2f11b5933ee0dd8186869f0d3c6d84a5f8b36297a458c4a127e10a0614088b08b6700742d940d583460352010c1a30041258e00e896299db10fc73c4bad834652ca0ebc27503ad22a6a7e88a896eb3e5c7ce83b11f4129562948b749407280c20880c1024a29525afc6a706a21304a4d4b358d962eb2592c3750a8519ce6ce86728d9f14bc9fd461f8552536230cc76d25f1145628a8b35165114562908515164904de378813719da2d7c30c94a9026e1944367861e8da32d342908b2e8c3f04dc30f8619026e018436586f30da24a9c4368b4d02320a9475b835d1e1133e6378865090db1bc4436412182320482328c6f315d9186609b86190ca1115622a94928c3f187c676c60d123d33761528bb0966f1ab43578b3696130a945844cb986ea10e25a8c6af0d562d4259ac50f166929762ca9206868f15e48b8413796be0d1c09b8a5c8ae737fc6cf85731d4915f62be881b22a90d1e30686d1019a2d7c64a8627068e1bcc5c58a3115d232a66138289188d29761a38a5c9933447c1ba90ed08723ab4993444d81b611325f2c05100652f8e2948a0e97c314745bc4bdd8d2616d25ebc6f313cd0e861d0857e978f0c8c4b4868884ff1b1413f46538552194a5dcd39701d92ece3798c789763046475b4b678de62ba25afcbdd0c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c3518ba104aa0bac12f84e9038248520b1c5bd28f62e840b142e9931e336412a802d05d1088674c8017044214243658c9f0f3e4cfa273c38306e6362a260cb5d232e468c1a68a0284433a641104281a84a36aa110c221002e0c842de8281066e058a12fc11f1f063d1c6f28e6104be25fa12bce8b2329088674c822084071b1c101898f04b2095c7f0854d03d6030c748929909e617ea110c6511156005c365822106421b0c79b8463067e05b40db8d9f13fa139c2bf879f09d2463c17082ab04290886455801704420c8436190cd13fa02bc147875c8443005c32888ab0d961ea419383210d863cdc231833909ce061c11085430afe38d40e080791a1e514c1688215098215ca110c017093a1e7c16884e905d61a8c15685bf11ba046c700946906e61f0411092008f3f12748c489530f3d139e24f8b5d22e2475c2a184e909ce00b41568e6c8f534a0498c479fa62a2dac08d4787a846348c1704651823e1b2c2a288ab026e170c2d98f8b1cc2380412c8dc712fd150665782568a43292c30f8aa288531bc472b43c58de2380a134cc950c4d091e1bc9370802f0c0400b82691bfa09a400b85411d3251ec10b8137048e284c4dd820d03e23c6a123c01704d214841e28247173614ac5f843c58a42150428483c51d32005c09b85bd192a170c25a93730d461a6c4fa837b03fa1ba4375857d2052206c53680d7037a06dc0f886811cb2236a123c0171d3209a42908541026e1b2ca0c92f903e21da437987510f562ebca2a8429048d15ae1068dbe8a83005c13492c28a43148474c801704d22cac09b86d51056416c97c86f314e114864558137078a3a6400b826916561b5441887ff28f6085c56488af041a35343228abb139e291c39d80911ba112d664a91650b8509a625a8521002e09a41e286cb218a32543cf85148a3304642a044b58a3209a474c8137096a0d742e145419e9a4a3436a44b5896a20ac36a86910d562ec44f444b5a0b61ef449884b527f226da28cd4f504d3005c28c86af078a3a64a3d8217026e1e1c36a882b0f7a09a4009835d203a15043798ad319be2b72134c1370d5e005c1e28e9928f6085c28c87870daa20c43ff882b0f7a22bc2b5865113aa27644e689cb0b2a4efc9b6835f203e09a2328c017078a3a64a3d82170a321e1c4578b67026e1abc36a88290ede20c43ff882b0f7a16549df86450ca20d742e0869b0dd20c544ed86f3154515ae28c88af026e1abc00b83c51d3251ec10b87870daa20c43ff882b0f7a16f464a85c30d360d7480e937313ea07f4374857d0c8a15aa3c3ce99026e1b2c290924f13aa2af45748c950b8608348b28dd10122292a328c113097515ae6a68ad48a3314a409b84270d5e1b54415905b132e38821e2c017026e1bc41e28b2f153a27ac08c87d70da21b54415905b0f7a3a0a1e2c0170d960f1495344db8b2a15aa1e2c6f1115621b432889970de61da46018c7f0ebe2a1404881f1242e099a134c64513a253ec4e9401781420c041e28293026e005c37984db1d320a7c3c387a904d2299443c85190c4e29da3d4c6f31faa1e7e46b862684d307c497c87690ea21d7ca238269041a437c0488bfe8f0f1bcc73788a50c4d136e37886f329f221b426d8a8518064be40f8809117e61da226dc6f11ce9005e26d80170d9b1bcc527401789b6005c09b86af0daa20ac82d86f319fe26fa26dc017078a0a4c09b81f1084e1bcc59089e71d3202443cf8e1504d1109e3578425a8e64be21e6c6570229005e49e83c50de6249c09b88a5152e27545578abd0d5e024436a934d106220a474c829f0ffe1f1c31390c315d22b4c10680170726373432284db06624fca1e2c301084a1bcc1e2853114c90f1621281371d320f1436686f303e20f345ea8b15041a4be415287690eca0f4e3a882c702aa091a1e6c3c503e2109409b84271d321bcc28c83cd16422ffc5fa92f9054a08345a487690eca2bf460087ff062a1e1c6a643cd884a14641e281f1026e109c74c86f30a120f347ea89e7093a024466086c1169220f45a5931915ae2cfc1fd8dc51e2a422c68543cd83e2142474c92f90ed21d443af87ab0f52437c50e8b49048e28cc56b83cd07a64ec451347a99d3202441338429048e08346238b4918f209345c54429879a0f4c21443c5884a14242138e99026e39c45538e6f148a12743798a9713aa2abc66086c1041a024441e83c50f521fac5a488af26322b5c6a68add0c8a0fec39d8dce9693004c32b918319be515a1e2c0910a1239e44578ad715ba0fec1e244259d3204dc212893d0de626fc527879f1d1924f63798a4a884b3a6409b842503e21bcc3cf8d9b0daa20ac82d92f916091e7e35586af1691109649e84271d3204dc3798a9713aa2af457486af0122083436a882b10621e7c3ff8e79115e35342ca86450bba1a1c1c9846515a61094a7d83fb15b939e6009868b06ba39e2213c1370de61bc443687d729f22f646018aed150a024497c82a503e21da43b6905d0ebe1eac4198c4b04ce1b54672824b18c23a541e2c3c5084d3a561fb83fb222a369a522ca450a56292a746c6d51056416c67f4e8ba62a280a741cda505664a245974e578a62395a73cc465085139d6576852b156d0f161e28424954f2af42958aa69ce32acc2958ae89cdf39bc29593529cdf2b4c28c8aae966b1bc459a4e6d9742) (ReplayFast.packedGroup 6 0x13ac17d82e1132e2bfc44e8af90a5a1b0c64283af05da2b6c1d5851307260c9c52683210e7613442a182e9287e3dfa22cc6c71e123a6422c8055120514b64cb82e105f62bfc5728a4d0d86433479b84d10c8a1594552818713be1504457943f00da14b40bb8de719c23b1c2d48ac0932f1bc44cb49d185f62b024cbc2e1132d273624f89cc939f0bec57946ad8d5a1aac62349cda6164ca2203c407281e16ea4e1c1dd174d0e062dd85bd00aa1e021b8c37107021f022f8c1dd0be119063638640937f0bec45c49bba062066a4dbca3f023230d24d6cc33023228f22eac1730ba9142e28585fe933f53dc57f498f86020b8417d898f133e180ca608af8933f0bec4c7830105c229340f984d1115e50fc8bc89fa932f1bd4493498f85c20c044bcc9270dea253e17d8afe927b0bec55c492785f62bba485c1f503e62922170c6bd25a9019635e806505c123ae37a825a86ab4c541aa42e5805a0aac17248d982ee2b9244cc2ad291121e605d902b0279203e98a88b08f47118c5b4473b8af23cda386c7ef27651b360fb890a8d0f1644475446b88d6320c6c98bee8ceb447c03d4641a5ce03e489241018e1a190422e81008ca312a469e45a38b46263c9af461181d210e22f8d43723ee1a1a2f5c7731b0a46a211bc59f046d10162bb84048a5f27d437445218aee19a48cd45158a8a35b2287c5290a5e2b121d0c52f14e90e2e0fd806a83cb0c0409b81e4845b19842cf83a0840f1244787848320fd07960f28515040e07f40f2850f0b26249ca7a822d19f21bcc52589d51546387c2908add071605dc3bc92070c22191424c82c30c4e2b4a290c22d0de6127c290882b0daa14248d28d1d1cdd14863bb88030a4216be407899c845b1bcc1168a4a8a1f079428785158a2a531c3664515a78a1bcca0f450f83ca07f42c989270b5653d43578cf90de6292c5628aa3049a387c2878ad30c4e0b0c32283c591be27ea0f2c1e50a2a369c49383c503ee1bc437994f910f22e3c47e92ed0ca21d8c2cf86610eea385c1698e128a2b33e40f2c1e503fa14542d78927053a195c34e869b0d5218ec31e824b0bd61a0c21584c50996142408686f31a9e29622f5d413017b0a4c05e4515924e079445781ed053a195c34e869b0d521b0431e824b195e094c00e802d255239bc36a882b0eee1bcc1c5c9d5152e2a8c1c58adc83cb14542f586cb1b4e1bc4379886d254e14643288fdb299a079473345eb99f214560fe86750e7614542d7cd2703ee1bcc44e85ae8a2b07f449385ab0a2a1abc44c85eb0cae0b0c31387a314da146436a8a570be220aa2f5c2a50d5e07f43a381f70de620ac2f586d50cae0b0c313889d1952295244cc1ed124d14560fe89270cae0b0c31385150a3237f239dc1fd124e22bca7a86af0cae0b0c31387a30de62b145518ad30e762ba233ac89917ae0a9433a89c303ee236233ac89917ae0a9435789270de6283c4df89f10cea07dc16d92e91b3524c63c490d4924f16ac46b490b9cb633a247ec2a7161123666ea86f31465235e0fd85a091331bcc4ea44b986ca12e2369c59f11f916de68686d51056416c37985b68ca31b4c37894f9150a194463d48798de22e3c3eb83011b3519d64f38a310cea26fa2dbca2f19fe2d1a2d0c30100d515ae301894e8a4b369c64841eb83d6351a250c2ef1a69024e250809289ff382c830416d88b605b2213c0d91c090d6e1908af6853b3aac2d040cb833a032a035c13700d502d600c80b4840f1abca7a4031840e02f432b829d053e1a0c485832521de15e401840b98a4a1462035c56b017243340358cf903ea1bc43798a85171e0a9c9e285eb1b4e198463d406b89a2530479b8565219a19141ad81f50de601ac27f86950d2e0a9c5b88b8d084e267c5bf44ffa78a17ac63c442789d653042688b790d5a2f845d9406b94b201ac540435b915e24f40f989fb0de608b61268aa2817315ac05c8cf90d9607d411683150de21bcc43694f918062e3c54284270c6a4254284835d06ca05dc95391a318c108b60fa86f10de653e4a6382a51b4e17ac4d68c7a817315ac11681f50de6507c6ea85eb05621da43b687f30ebe20cc2d885b70b1e1a34349835d0daa142427f80b9233a0d6c2ba91a30f46376a1add19d0aca3b0c18a835b18be2e345a58899146502e62d78bff146202e4048824b248d13fe43c87a3150108b62b5893d03e61bcc5518abd13aa2a5c70f80910d5e08b457487a3115e09349e3422d8b223a9c10684ff0fda1dbc3fc86f9058e08b426b8ad28b5f2d2c2d78c7890f3293ca638a8290630c1419f473b85521644287465183ee16ba2b5c1630ad619440b1879a8ca3134468686f314fe237c5fe8a2f17121ceca21456b82c61e6c0b1856b0de629fc46f8bfd145e194439dcdef106115ae0b186570e761bcc53f88df17fa28bc04887a3168e07a42b58c709063024487847a98b2a25e2287c50f092a336a3d1ceab11391d762978dc28ca3237c57392ed168d186630c87f68bf736d446c454d81d250ca25ac2af2449095609c87a2812f033c04b4221a9fa004c5d584e682c7005c190822101423a6412a8221002e1b2c0ea8a6f192a170c313816306f60cdc05a42559d3208844558017026e433423182550d960a143368d9f067e0bb412fc6f10de621b4953851915d909562318f370d8616f464a84b528f6)) (q (ReplayFast.packedGroup 6 0x18fe66a8e7e8b5f082471b451399263d3a21bccb11c6d0e767738d190f3a05643a58e3685f337ec39742df8d86365c93642bd84d2079417c41f3853607cc17a820d260e3a9a0d2c29b03e6185416f419f951628f41ce8c8f0b5e30245ca8af90c7e023c4328437190e067c64685830d99067e1ce8c8f0b5e30245ca8a3d033e2d5c21b8c8718fa2be40d28c6902ee504431f808f10ca2fa415489ab0bfe0a7432b8c531a8a1a6c31e85130ace1264125932520820af493f4437873a16bc604837d225216bc6048c8f0c7e023c1ce837d0872121421b886513564acc31385428c7f2be451e8c7d033e119c5ab41a5834a07b464645af95f2067c5ab8a3d151631f42d3c09108cf044467f81c913750e7657c8c33147a2a2c0cf8b57054a119c62994670739119e4d68c330b4e321c2d78467191a31f4545819f16ae26ac64795030c4e2fa4161851f0c8a0bbc97c8b950ed63c4450e4467951626b46198a3d18fa26ac6048091191e189c64a8be908ce147c1af936b097516be2d38c87135a28f454585990b5e30244698091001636ac07e80ff256116be4d5863e8b4f26b40cf8b57054a30cc4d594110b4e0adc60487690fe616bc646863f991e17fe3138657058516be4d5926f17d2323c48b90d68b4f106461989ad19de0adc963876b0abf16d4206c7c31af50e760f885fe834b2a2c1268af9054a127c2c99411261a1de440285af0c3d067e51e819f18122a2c04881a50ed61cf41ce819b039231f21ceca3d02222be20d2ca8b172a2be41538269265d067e5ca8af9054e067c6438a69147a09a4a08909d0ec61dd40d2824b1fbe49fc187817302ee0c54634840d1bd647f42af869d0d4a12b46cb41a594d22e5413485a718d20e7439a81a5081a05cc8ac86a30d3618fc84a8315286e0baa2d3c269172a28f484e876b0e7a2e540bb8111263e31f21dcc24b141a154a0cfca6907722a2c51e8b9504d226ac57c81f128861d8c3ba85a7049647e493f911302e605dc634819f081a37ac1b891fd0abe1a7425683151b2d169e1348a8b15f2510c3b1903d03e216644d59115034a0fdc63481770fc6154c6198493093223748c38c5322d2169a534ca8b147a2be48bc8c8d172a09a463e8a6917d251dc2c785931122321a534c9251729286650881e5143127de4fb89cb02262aa24fbcd1b022227da530c9ed02322cc2470c51b20b11c160e18331178d15662ac88e0883f0d1420f84490e0a025252bc6a10d46042a4dfc4c3284d245615d8131075e24544df940f075208c4017813f1aad245674d89151bae3bf477f8e5502b2359a52acaed0bfa2b9a528c01d22651936326840088e719c42394a4983ea0f62496c3d914a207d4526491b8a8645fc29f43d994a22a2213bc3d904ed2426152820d1c0e4be234cc5970d724cac91180c3051e0e9494243d987b22db22edcf092496305a1eccab7054e1adc03d872905da0c0c58e83d90ec61dbc2ed8bb710be0f4c35a904d02620c5416393bd040a0834412923917cd176e03d8ab70e520c0c58e83d90ed61f0c17690450a122f6415384b1022e3af429e92fb24ae2f3c349835d29f644a43228beb143a29a21ecc2f1288629a21e9caab07a62c44465869887a7176c5e28a6116c20f645df86b3054a246c10681f125f218343b2876907a6366a2edc92d177a29245e18a6116c20aec48d83d9177e242445a86450cae197c6809293178208342ca824d0bca2c5c2ed82411a292926530891b07b229145df46998d322f12523c11103925262522c60905360834a6892f8943b0934a3a90a2925b16ac03d48a9853617921ecca6111522f0c4968bc5155638fc176829b07b219845e085e516c124b649688a98cb60f66454807b1e123a6402a8b1307b1246e13482ef162122a65e1807b24761bc45e245e583e21f7203ac01900e911768ee868488b71174877865708b644a434186850e1615e4454445da52a10449bc845d0dd90b2614782d10bca0b2448d4a1381ce0cfa09dc9910a6e01e403b80ad003604ea501c4ed027d27f653981f1158d25de5cf83ee82ab05440aa8cfc87970f2c8a18d6e87870f0c1da83cf19ed1f8e08c81770fc64a0c8b7482592ee0e92362c7fb299e36922eec6030b2217721d1c3a30d8a209227ac4f509de078a4f4c4211fd6028a41cc43d083620e23aac3b10ea91eb63d681e2932304fc0a0801b132106d60da81b724d927668a38b0c87873bdc1e18cf491931a0446449d38796503c40949cf8a7a35ba421c28d1a02411a1ebc16507ae1cdc42182410452051466149bf87560ea40588e1a87830f046a44757a62a046c3e08756932f46cc8ef86e6931f0ab481947878d860c843c38f3692f3058c49ec37d0b85249e2fc81628e331c64353444b9eb6112c7b14901920226ba134c26911960c044df49039a423c0478386771ddd226651d8b9318ce38c420181771d89194629c90568a5b42e4a1b904685d31a842cd82558d921f0412a803284231b2444c401584fe08441d193ed256e005438142e1855a1942134c30105c214b413482e88e7745a486342e185c225e2363c481251e0ddc30e889114be45a4350869b11e232fc5ce452d85d20b844c782ed139e1b0c86683211e6e0b943c394371e123a648b4870285d30ba429686f305fa2aba296c2e905c224f2174c30105d20b8449342e98a5a) (ReplayFast.packedGroup 6 0x1e39a8f5f087e039477380dd1b9a003c7b08001062e02b467687b30f621e5c3d08707196238dc0558007072e133c26a874a815703746e680e51dce32c471b80c7015a025406d818f0a8e028e0798ebe8083039477380dd1b9a0c5c39a8f5f084200fc67687b30f2e1e3c2f080ab008239fc2588cb31c6d003e00087351ebe031c0078f5b00be10fc06a8dcd01c2039c7a780eb1eb210840978f571eca19f43aa87b30f2e028c0d0c6e50b9904ce3448276825f039477380e71e9e01fc18b87351ebe031c13781a1012e433a075d07301c103263218512801302a405880af0c863d3c064825d0011038600080a9016202bc0708ee70c8608f2070c1c50021036e06380ad1962025422284e281ab000406e80df0021032e274814d1cfd004677382e71a31003e0078dcd01ba038411e400f816200047b2924b1eb2139418b87351ebe031c210800f1e9e03ac0738ee71a3203540658f6700221b849d540cb888611ca008cf590e6a3d7c210808f1eca0004056914b0bd200442198e350e521b942a38557026e0b8c75f8bf924122c8c06581331cfd035677387b10e0e0e7c21b40118aaa38d2007c0010e6a3d7c0588f6509ca0c5c149867d001e0f8c11e400fa366177c13b85e90d1100060008f630e6a3d7c2c280d480033d8c0008f5b001e373400880d59dce016e0758f4f01ca324c68c401180fe017c39a8f5f08820c5c06381a30022109c38a80d51a32039c04b8f4e8023004439a8f5f08820c5c06d8d1901ce3d3c1368f4b00b61ecc3d887970f421c1c0978f5d069210742c3844907fe136475f8547031639fa097c7351ebe02bc31b812f107e45d4786412f8832108449b834d1eb1036e0d187351ebe110418b80c7016203543d987df08e2106420e84211eba3d641e8870a81ab01a40e287351ebe02b43cb81670f3a05647b08e3701f208242678cc7004326fc7ac401180be1cd47af8441062e031c7b380d51e9e03ac0738ee71a3200847ae8349083a11c400887b30f6204bc3d0864c80433d9c06a8f4f01ce34640758ee700be0c5c39a8f5f015a036c0d688370f5e1f6c010879d02b2133c2d741ad81aa3d3c0758ee70346039c68c87351ebe110418b80c7016219244f48f59025e1ecc3ef84710ade10642a3870a825f0c5c0568797073632f42678e7f02b216ba06dcee71ece01fc39a8f5f062e109c3388f6481ab01fc02f87351ebe110418b80c704e2036c3d78711025e368c0d68f570c7e3afa007c0011eb6017c7b183170e6a3d7c07080df1e9e3b9c0078f5d010a03547b382710cee109a06acf5d0692037c77380e11e9e037468c805f0e6a3d7c7b18441062e031c32280d51eb2380420c847100221ec413787a11eae521c91e8ebe81ab00e441c841b0f661ec4008823f04661e3c3d0826d06d227ec66440978cfa3d92007c0e11e9e1cd47af8441062e025c06f8ee701ba017c39a8f5f08820c5c06387b30f5e1e5c14580d51b46003c3ce8ebf072e133c81f40019ec6000412a8f5d08023734145c0dd01c23d3c138826d1ece3d2c1458d3288033d8c39a8f5f0882100438787b900b63d3c07580e71dce134c68c44019ec6000412a8f5d06a602a42008d1901ce03947a78ee704e209b47b38f4b126e18dc20c9013107e32c47868e372956077c5f2440184aa3d742008f4f01d63b9c269c39f02b238da200c35304e209b47b38f4b126e106414a80c887a3151c2b7439f9dce01a405683d084ab1cd47af8441015a09543d887a10e0e0e7c7a780e101d6039c6e68ee71a3210746588e3707a3059c3ce8f6109da08221cfc7351ebe09bc138826d1eae3d9c7a5839f1b9a107441f8f0d03be10047ac80551926346407283d1086e3b9a200c9c10a8e152c67d8ebe87a302c4054834b07ba00cc1d390070bc650921cfcf4b01ba34647b2823b24b23c3212ac3170e6a3d7c0638471083a373407080971e9d000639a8f5f1ec6110418b80011b9a037407080df1e9e025c68c80591dce1cd47af8441018e1ebc6d181670f3a3afc9168f6080b70c5c39a80971ebd000639a8f5f1ec6110418b80c7016201fc0008e7f00b606b4388871b0f5e1f942388419084210747ac8f5d0a0a151c2b684cf09a6459c7b04001816202bc05480011dce039483d806e812f33cc7b2406f8a263462004d0191e95000603f87351ebe3d8c2208317015e01bc26782550f12035402c8001001234640738f4f073e3d7420e80970802098412e86251e1a45d47a5439f80b234648008ead07c626447b286df00c2261a12ac3170e6a3d7c06380b10f5e11c4210841d1eb23d748b390011ec20f740b38d1880df3d8c0d1807f0e6a3d7c2208317018e01bc38893d70f5e151c2388419083a245a037c3170e6a02a402c8d1901ce243c1f183dd00de3d844a6815d044a4fb41cf84fb09e638dc0f18255215d0c5e39a8f5f062e3d841e88f6489c738dc07d8f5c862f0ebc39a8f5f01620c5c7b283d5078e34647ac80e701ba03941a5916724963d3c6e68ee7074e133c27684e31ec619f42c281a31cfe016c4d582711ece1f8c8a549ab8e6a3d7c220807f018e11d49eb8419083a151c48bc5051eb91f8e1368f4b0cc2333a18bc3af0e6a3d7c18b8f5b076251a47ac40fb831e3afc07d8e4e8e97082473f473581d2346407785128e5f26fc6f642e78f3a056427482e71c6d))) (q (q (ReplayFast.packedGroup 6 0x9fc0238ff3015e02c40748041225219b436086e703f213d4a1e83ec808345a40238ff3015223c407480b1015e3fd4873900f04fe38741ee837706f20db438183e903c2077ca138d95081e19b4866830500b60104180805880b7067c18085710472392202cc059120605a4339405985ea2d6a020c00111263642019c0b3037a295c019402189ca150a008c43f08420ec401040078d163fb42de4001800e3b9c0008d190676144a000c0011ebe43840038ee70022419c71b403d823e046c07f84c480233d840038ee702963fdc73f40018022422c0038ee70002073c0d98e7f002234640a3909b1c6d0046020803d1cfe00447ac8d1902a6051c6d48e36808300447ac8001026900f60038ee7036600040e7403997a618ca010c0cf11ee0252008c00100220ebc1e480791a310046008800706763b9a008c06f1b9a008400c801b008e01147868e371eca16b40088225084200fc01c803d1eb61e3c1f1836b09663d8201ec0071dce1c24888819103623afa01cc421007e001c7738391068637241b485cd0f161fd43c98f63198e1364267925b1cfd003e3938170800f00040038d19001e39fc0a290971c6d00860008ff2801f3d9400780071a3200e401090e11ebd00e60038d1900023d840ae87fd1c6d008606c903f099e06e491690730e663d6c7ac8f6308960ed466385850f2e1ecc679883708e23d3c338841b1ece04147ae400f800e3464000800f1c6e05747b0912d20e63d6475f8e37104e3d8c00883eb07c63d7c7ad8021027a04fc0df92be804306342678cc70f321d0c5d64011800201e2007c0071a3200043fe4007838a01a40ac81670f3a38dc7b080f900223d8c003800f09da280c09e903f0c82030475f91091d5a0eac7ac8f5d07be152c2238f5e801f01a40e281671ec200447b181591c6e1e7407c80d11eb6003c75f811f0962130c6518f591bda00e41a1811b262a012c6e6818f083e1d242108f5d0832113c7af400f80d207140ac8e370f3a03e40dc8182800f01a40e281671ec200447b181a302b238dc3ce80f901a20164352869f0d46001c6e6807f006e010415d82d705563d5c4df8f5900b600f47ad844b0042003c8ac8ebe801f3d8c0d180d1031e003a010c0bf04d602ec38a84cf0f2e446a007c1731eae3d8c02c802104a63d2c13c800e807b03e4276813d207e02cc75f818f083e3d741a98ead124217cc786817f007a3d2a02dc0f9137e3d6403483af1bda0f242768f5f262a443a020c0071b9a01a40e281671ec200447b181a302b238dc3ce80f901a241ac40c8dd714063afc2678f5b0896063c397802180423afc7ab803700fe3d8c02c841f22363d743cb8d5d0e2a3d2c13e88531ecd001e03481c502b2001c71b400f8616020418e817c800f012c808879c800302a405680010d3e016c77380071b9a037468c8159073a38dc0258756800f001c7b1805b1dce1cd47af858508820c5c063804108e21ed43a18bad012e38dc02d8ee7001e02b40c780a280831cd47af842100823d6204bc7351ebe001c7b1805b1dce16142208317018e00ec0c980091eb201049f580948083003c39a8f5f0162106420e870b1eb9003e00380010d4a157400080ad1111002621093eb2221001e00780091dce000405680dd1b9a025c0038f590e6a3d7c06e8dcd0842039c7a7831722221c3c3dc88851ece1b940738009067d001e0048ee70082346402480dd1b9a001c7b080ab07d2492c07380010d461a7c18b833f1eca17dc0d089fe8157063c0c98ebf1c6e130c9344097831e222475f400780123b9c00380010d461a7c0568151017639fa020c069001f002400380010d461a7c05680bb0f39002605780b101ca346405480c8800f00240728ee7000e3d6c27284f71ec2054473f4007800e3d6406e8dcd007e1cd47af8421099e331c3ca87a10e0e02aa004c0071eb21cd47af8d1900823d6c00484e91ec21bf40078dcc8013133c0038f590e6a3d7c68c80411eb6331c3ca8707016202b405780a90f3a175c3218dcd1a661084004404189ca13dc0a94007800e3d842748e7f20e6000468c81471c6e03f44df4007800e000428480411a32059c0a981611dce0b5c87a8e3680831424000869f0d4a0c5c39a8f5f01ce03947a78ee70b120104281834b07ba513c2e286e5089a3d9a020c0010d3e1a9416b810309ee13f2003c0b1015e02a40038ee701ca190c0374007838a001c5098d18801f037406f8d191dce001e06580408003003c7b080071a3200046e680df02ce3b9a000c0071a32003c7b080010e6a3d7c05680971eb2054c0b086fd1c6e3d6c27b8208812f02a40588001015e025c7738643000e34640078f61015a054c0b08e37041203e427c84f106a224846994097800e3464007804182ce3d82003c00f1ec2000418b87351ebe031c05680dd01ca37347738589000e3d6421080410326063c71b8ebf01f603cc7ae8547087a24c44e0404181ba373439a8f5f000e3d64210800f1ec20394773858901ce3d3c18b80c722221c3c3dc809708f1001e0038f5b01ce3d3c00083170e6a3d7c058834b07ba513c1d284ef1eca452c33e8132800f03746e680e51dce003c7b080010e6a3d7c06380a900823d640248007083210747ae834d0f6e394491a85590a8e3afc0c7819d01aa05ec07880f7111639fc27c8d2281ab162439687410399) (ReplayFast.packedGroup 6 0x2d6c3b58f370e7a1fa42b2819b0b1a023c04884651972302a09ec539004a318c29c899f02f22d3c15282f10a663134641850902fa1da43b187f30ffe04f4349817f111e14946d98c7682ff14e494387fb18ee067c12386bf139905f60bf899e82f314e413481790ed2060c5c841798a7228dc3af82691906267c12181f105362e442f280630a4a05f466540258a6614e401280a1189a12640bc8b4f04d23cdc2b28b9103061d8c81e854f02ee28da0c1c99f054e4cbc12141798a6614e40508c4d0932267c28482f1054a060c09ec6b502621dbc3e386f9058e413426e84df062a15942e98461033d028637a8c590ace12644cf80a116b609a45cc8a41041e2032050c5171481009629c80a1004a2bbc299853901420094626849921da0fdc240864f0a8e063c5a784d1190204f444e86c302f231f432293bb0d6218a41519274831f0bc42998539189a1ad409884810c9e227463e8909150d009687683f710ca023c2998539004a063456d8467144906369c49026804b43b42a38539004a064c3128a9f031a3cda012c48104c6151c240864f21da14cc29c80e10d8e203c52481fb082e1d348059281066e00920c6c80f0e9902862998539014206340c7819300622d6462b8269298212640cf8b970d622a34a2182a70ec61db437c87170b1e45fc6444193915e134454f418f8a6614e40c988af15b6195c24c818f05522a920c9c5330a72064c62b8517147d064e2a385330a7236cc1cc819f032612645fc8a790b4e28920c9c657054a063c2118c4e831f409c3e687c90b1e1f44711863a831b02842a385330a72313464084991b6631dc2688b4f15de0e6463e859125e6060e3b1817f99fe28da099c111146d028629985390142301462683fb093204f40998b4f15de05e4322865b0c5231f440386b10e8a0a9c5c841798d8605e437383150aca2e44153815b146d04ce0998aee827b14e42c7859322fe31da099c2a505e21ad424c83fb27a6450440e86450aca1dc454d86ec814314e429980a10a8e18940998b3d281205fc71e858f027905fe29985390142151c3128133167a50240cf8595027b14cc29c8adb14f204f43b488070c5e09345be413d8a7214cc67f8a24826709a479b90cd298215943228133033d028629c80a10ace1264560885b0fa61f2c8138a9f219a53043228aa1033d02860bf8539014227ca06ec0b30f4607f2050c2a702fe159c31285470a720374504813d138e216c12687d30faa1d9c40382b1133a07bc0508a3a82ff159c0e48111093214e40bf89d1101a2dca0bfc85b0fb21cfc0cd905f0122296a0bec5330a720dd41038b2482f7461c0b1416984d207920b0c4d103c9057632e881b0af2238a0acc78705ca50da0a9c135091904be134812f115d054624f918a829727dc39b41478726245209eca3f145a0fec5044135a8b616f2099d40917f2310c56d8c5714f22a842ca86970c522024997412f85de2d6207dc0fb20d2450a082ca61153d040e5b78bed14d62ae407fc59528ed03ee8a18fe506ae1702079d1690b7903c622e811481d74b5c070c26906021f9a06ec2f504d20c044f640db8226044454940d58cd6035206cc5970b76459c60b40d58b2e38e480c85bc81a31a2c87385bb275a0d5c4bb40cb80e6001a064c6a10b72132a04ad33b012902eea698f1a81573c2474c8c1700aa4432051ca7101464a9c4658b29014602ec95380ab014630ac39482ed158a291430a8c271c1e309205dcb290156028c6158ac501761adc14d82ef25f229143b48c270ea219842cf9447040a17ca05dc0a3254d02ae05192a711962ca45628c29014630ac17788a916ed028e49c80a309a2195c5bb8b29055202ac44e88b50b32460c6139455185a1aac30682f7158a510c0f887631b361d943ba8afd05a60c5428686c708b502ae05184d1165224e444e8c27158a186498240a3985224e40518c2d158a0bf45bb85e5052622746138595263a51da051c0a3158a30a4465904516520a9497c853d0ec61dd45bb861f28d60c549368a0f0aea05dc60c40a392721ca40518c270cb63b0c382919c814702ac61280a314e102ae70e87290b8a303435b88cb16520fe4421860328aa3e4a051ce1d181a02ac35486b90d7a309c5948ac505e2028a055ce1d181a1b6c17680bb184e1ac405540bb8db23a64784859706f60f6c58985f681570c0c5628b29014704c44844097913a210a04ac2a1107644f2002c2190d7e0012037c9d71259016600c802903f2010602085bd0b3a170c1b68e990c3a058c45580151c3a33042088ba1077e01646fa83e100b7022c06689af125647fc4b683fb12023e0202cc041192a07f431340419d320102023c3bf03ce011a020c01500b2191402d804122a9016e02c86c10c8a00541df86e906420a3202cc8ab002a016c1df80471a021b2402c405b9156005499d8285068243348614047808e016c6bc82331e91016e12082351a250166680828f06425072023cf8f1a8208ec79a4041850643341988219043d005670e80410c3a058c0238015019a021c0458eb101ae21f200ac05900b60fa41f38047008222ac70e8135015e02c418280150cda433202dc0410b85016602085c300b201041bd85bd1d3237ec174821680b3010402c81350b8501660738224808f01042e1837b00b10106020804700b332547f94041a01e)) (q (ReplayFast.packedGroup 6 0x2ba42ca86090026093421d815f100a202c0f787eb0ec24efc1328a97011e09a435e8303219a118c4af82851e3d066e00b8aed115e06145778a4b0c8a191c574923b15ce0694009401781d6005c0cd8ae8802f005c0ce8ae683430ebc307806d162e34a20cec18515de411428488a5116a197c32287290d6e22bc2ca85c51496004c4af824d0c56201440387bf0fd6067456986b103422abc83080a3092a4074575874506ba0b441518e1f0b8645a416f897b13b24eb20d0c6b10c1e17620cece1d155e2c5c307806d1a61005e00988af149609342d58595030a2bbc46f86031d4e27ec3f686450ede1fe400b90cd152d063e4658a96830b06140c78cf90cae0f348c1819d03da32bc80c88aa833b058c92c845a831f1bc457681a1026e22bc18089d5033a2ba435586cb1496540c0c7882b0daa14240e58e6e831f200c3bb85950d56004c0c78e1f049a0c4c40e862f02e605dc24983f70ac22b720d0ca4b115e0c044ea819d15d21b2c55e816325a602440d0818f060906860099461120906769a6819b914a22720c2cae7030a07920c7c01319f2292c86686450d56018413484d1115e09342ca862b100a20b436a850f269214c44d28aae830b004c03085ab219a19145258cf909a222bc12683c482fb090c37a8b4f133e0bbc5228c8f1be222a4292817d03a505fe157818482fb090c4cf8df1054e0bec0be831506421b945a7817f0ee24134626818f0ec61dd4a3585250b3e0b4a0c7d2f9133d05fe4cf8df1054e416c3bb93af28d60c3c63b8525049638e20bec99f05f6320c1218df10d7e1ba433088a90a49051e4418e6528d504ee021807928d21842067c29b014f07c46c7932e802f4efc9c589da8027004c55180a7160a507c00b8b8f05de033c5c486f1172213fc70e819c819f029c5828aa305de049400b8b8f283e033c05181171e41049628480fd208a2e42067c0a70026033c5c890f9034103f66ff8017828e005a067c0a703c9005e0538aa300262e2c00b8e1d01fa2de40518495014e2c1455180170846068c5c440a78026019c47a80a71712325444e86c3219a3cdc268862717161b1c322815d0aca2e345bc8b710f522dfa053c5ab0026019c4658b9100c209a45518a5903f6066c0358481298232641d040679bfe06e2009caa3019e019c5c88dff00ce2e44009944516ca051c5c5860b01462a8c28c89f080cf004c053812517163a64033817d25c904965b2860f0b8a04ec09280a700262d94036817f162e05f4688413b824a004c0518b65171e04ec52c829b00da09243a7905b26f62a8a09dc62116c904960d68aa28027029c0098b91024a07bc4bc41259546004c5c88b650c4606f409d8269031e2e2c35586d51056416c09282b8831f004c0c78b90828f23d444e413b80262e445b28623037a029c58286af05ee1b54415905b02762e2c2cb817b03de4bb4551413b8026005c55140138026029c42f94811196060c07e4013814e2e3c09d90571546004c87b8b8a82772d945c78621014e14d45bc806d028e165c4658bdf160a2dc4244813108d235cc09d8e9c828f2d9429a88cb028d06f60de8b9116ca146c42f8b78837b14c45b2418f91ea1bc444e8b8e814f063c5c88b650a622e240f286171546029c52c819b84d21d1c41594c10daa1aac5c540a7814e063e0c78aa317122d940cd8b8f0c26033c52c81f70e8e1d3c03692c483372e24465819a831f2a8c0c78b0516ca2e240d88b70831f063c0dcc8cb172106c61b0861b03ea498c250418f9712079405ec2690715005e00b80a7831e2e3a00bcb910c1a2c1410686af05de507c47788f303ca2e2400b8afd058e06ac52c92f90ed21d443ff944705320a5418d90bd017a029c5c6864b1a99005e3808765106607bc36a80170a12360c30e9444817b2e443068b05041a02f20d6c1f114b102f658282ef14b24be43b48751017a511a009c18f0026068e58282ef041a1acc2e2941f16f204c41638771134e028c27f814716c9004e58282ef0c120834a0f8e1d16ca01b442f80a3022e149c8c981ef1d6e0bbc1ae80130d8a2e320d0c0fd03422e3c5828b8b03e629620a3c0fd03422e2c582814716f103f65828b8b034603f45c441a397162c1427f885f16ca101c5bc839329a624ea0d0cb8b171e18142fe860717222e2427f8b6483372a8c58281e51722507c17781a116ca186c0cd41a19c3a2ad40cecb7925c6028a0cdcb05298e2e3458281e51722064c07e8b8a8327195418c88ad0d09063e3788b9080cf43dc74c8f09182e07bc1ed834b0306217c03341838d323a620bfcb8b16f22d9458b85a5072905f605181ef1c3a36ec5b28509014a03ac55181171a860d74784817c80cf2c140758dbb0a12028c784835d1546045c033925682fb01b45c5860f01462a8c08b811f197505e61bb928f0902034209ec1f50e19049608889f081fb2a8c52c87250941033e13482f116090026067800881333bfc77d83b719f900962998539004a04f404c8c6318862b945168517168a09a426890cd298231b4322819f14fa03fc5c34099827a02640f68030813305e429c849f118614cc44e817d10ca2c94838907f024a026408d82c3194603f437095030e3105f6461825726e61a2c1f09333068d05e624083e504ad04f609e85390486267c37a81f1129e14cc62c85091482083c0e485170572) (q (ReplayFast.packedGroup 6 0xd74042807f0106491c4cc92cd06fa24a20cbc211108a020403f80830392065c39c8775110e0c4c15488cb1101084610a82230422087e46588bc8423085410f80810421088e10f807f08cd087e4268d39054e1de43b3932f25f209a4424421590820204438821191f203ca0ecc877002e218403f808303e203ac08893ca82d31bcc01cc1e50b5605a400b806103ee1d1c41581c30072134406881fb00d614a42988675014500e637886cb03f600e4408853129fe01aa0e1c06104d21b54696868d1b8105ae284879f02d506e60dc801682cf2364552411b83ca1e6a017c02f02350556158817882730ac400b402f805e04e43648307055a00b419082eb29464552017c02f0a66047a017c02f042a36b48a78835003604e436483070f3e08440178027005a076425482ad0bde0bac0e18333063e04e436482ad060e12a43cf85ef05d6452c00d80770422009c1988da102aa36ec6694155a89a05540b3421189520ab42f78210842b04e415686c9023e36a41be8ab116bd06a61b885b90f01016e02d8041007608540d4821f01de088c074889d0d861a1432285bd0d42011a111c05520d245a42738386843f1a2c01d8cc11bea0f8210ac03b1bea33041f0803b064e227410a821f0d15085610a91f10ae5087e020803b043e06a407780e90d8630c419092bf05d613c427481390b76170c6b7859b124246340a5421f8076227466080410af60e9c2cd85ba8207040c0cf405b80760c9c6fa847d19822e9201dd4c111960c8402d89b3019a009c01483270082085490685bd0d462f6c64f803a80b753f404680190052232c0fc816300b501662cb8e3c8083016400ac321002a32542be4015843e16642cd85970d4601048668f3717461604274801507e1087e02085ba84334d3c00b415f8de6005a020c04106f60db43e086c90b720e0435381dd0642057a10bc1e51935082635a82a51045081e7e28f6b045e358a102c8df039225520f9c4cd008a00f20f3c2231d01078628b93e10145059e66b81671ce5074e40d904683a317ec9d741cf807e004a0e6c6032165072e8d4804b0bd5036e06d89e3022e27220dfc1c91abd06f60fa8365056a1da43b587f30abd018e14d8062835f0d541d240d1837e06f4284933f0d9e06741bc86f1102245fc0d78f090b3611fc06841bf8eba1b2c09b851d269237643668be0837b1b2c0ea41b9a146004a04dc80f013506b63018dde83233cbc7a882231b3103de7428ee9029a34a207ac0f501ee3b9411a8ee881ef088c10e8eee81eb3b6c76b82291dc5022e02a910481131bd400b403b84d23e8c26782bb0112022c0438ed51f06379401d8ea1059a3ea407b8e61032203d207bc2691f46133c01d8ea1059e42246e9403b810e37940458f8301123b5401382691f460aec913871d0ea600ec73080f705963ea49cc82752376431c7a340f7805220546e9403b8576022476a92270e461bec38e870701ee02347e480871bca022c7c182691f46064401d84770e623f2c9cc82cb1ee21bdc7f88349068a17147e28fe51f7506a66608df5064e03120d2c6f30025068e2c884a103ea180c6e0403d807a13320d0c1f505720b04206876a833b360c0b1419b8dea028a04cc3c30131064e35b815d1169063e49e873b192d01c6038895883130bbc52241839d5617fa0bcccf915fd01c6331807082bf1a9428041419afa062201fc119092e05dc406887f1955004601f801081e7044498f40ab81e63c240c183730155040618186dc81e303c445540b98172028a079ce9914be1a6206cc1790c39005e0a08a9701760364574801701e6166452a869b0d4220f446f81fb25e103ce06c801701e62abc08091f90282340431e4141830a232c5774101830a2bbc0c7810101b22ba409fc20d05ea0002080c0bb15da03645748609030a2bbc00b8a4b06062a5c10681f315ce387470488ab15a645a4098813f1d0903ce00b810101e622ac46f4101875e02ec57680d915d2182400b818515de07ec8348d3b138605042478fed0202057c106818e82bf08ac000410181b207ec574818515de0c0c0808a9682830ebc52580bb15da0a6c06c8ae9030a2bbc0a08303152e0294106806d1a2d050606c8a4b01762bb414d8ae9030a2bbc4658a97041a0bd47a740f381762bb406c8ae90c12292c14d8f33030a2bbc46580bb15da03645748609152e430c97840bb802e02ec455818515de166432c80d91196246454b80f3155e2ba4080c20d034102ee0c28aef119602ea079c0eb002e061457780d915d222944658a9729a6083400080bb0b3244a44558359112250ec22d84ff192a03cc0d49165284e42d4080833110e6275205dc0d915d22a5c1068ae711be07ec30180ba81b30614577801703a6347c394904509ca0c0c54b8ad30262292c00b818515de064c576829b01b22b9c46f81fb0c2a39ec7998bbb0281036635c81d101b1005e0c28aef0336232c54b815f0d721b6c00b8aed0c422abc70e8ad302621b64525829b115e38340ce86eb0dde0cc4009824d1d0d06760c28aef002e2bb40cd8621155e38740af88cb15a643e40518a970aca40d44ea419b82be06145778a4b002e2bb414d88af114a004c12681a515ce1ae436c8e3f119648ec4af866b0cd23de45dd833d06623594775926d1a621c840a68e8882bf0614577819b1496005c576829b115e) (ReplayFast.packedGroup 6 0x1adc2d5904503f6242c067861b00be02cc05680c1036a238c0e091b501ca1a2c87094b081cb0ebc4648f431e8a215c1de8d1080bf0164465805f01ca05149de405f80b202a4057829f0e522bd402f414586561ca2072c9f503fa074a067c0591d860cac71f405f8656017c9ea409f815a189a032c3af139d017e018885f00be0d8c48585ab03f60ebc1c2861b1e81017e8228059006224d4075862700da02bc02f83031e6e0c84a6084e900c9017e561805900622c9c02f8c1d233a196c27284e1000a17d204bc5272745016601d8089006200ec30981f50b56232c018806d01d60ebc02c803108da2cfc15280cf14f501660fd8f4523ce344201dc03115c631845c28925145500c60728031007631bc13b8ae300b2319427f8e1d18423104075924317090166483805918d6164c610904515c614dc620940724261f0c46593e516850166571822d208a14dc29c8c4111963084075809e8077039401880590076211c633884715ca07d40428eab113a067c2688a7d0e4a056202cc0e5006200ec03d805912da319c44e819f15ca02140fa80830fee1db484e8b8680b31ca435b8e1d0db2418417688cb1c1a07f444e809700b2051456f8ad1152a06b4570414582a6027c60d8c1d028a2c9a0a9cb33187630f40a2c2a503ea360204fd2432426252c0a24059915e30fc60f9243170500ee0cb805903fa00ec06e4059992a189c06c937313ea027c0cc89a100b213fc6318a7d145a2fec65a8091004a07246de4059833201640a9858f0b3a071c39486d90a5a0cdc08f868b07d6094439b41c795ca067c5168c43170e308c98086b1023221d43dd8cf082a7054c2de41998d361b0c35b85bd22fe2b946318a2d168a310c0f78c23054a142a0cbc90d17a22ab417d889d116a2f2c3228657179a298c07f8b6280631724901819703323254a8180310b4207bc02c81370c4e03440e385f122d22284075835b03b1071e0cb81992a0600c464a862701a216840f78137038e433407581d984f604e6379882b20b604e20e3c1970332540c0188c950c4e03449b989f50b4207bc02c81370cbe206c34081c711c626840e0833f05da47c413d882b20b607642dd86a305d60826379813883b30f941f3944c838f1a0434d86c30b7626241f283e71ee23e2c1138d7483331bcc01c41978de63182078c65701e100e662d803914f505669768d8681cb03943788d9c81cb02240728d8d01d61bd405190450a6e30e49218012828b2c0c1048b80827b0c84866830302b103964838d8c81631884067405f841a183c09e81f50f2100d608b928a801339f411382411ee10006004807901ca3bd40738f85016202bc03b80a5226a04b400e801f1e7a392c1d3821d000205141098e8f05b213cc2f7400980f2039477a80e71f0a03a47d080c7008637747ce805f087e01dc052913528d200d479e8e4b1f2e36bc5ba82611bd200440048297038d063645781f5191104e600b941f027105862bb857907c1049e47e8154824b1bc448f40f3918a0ae205dc19f0de6311a04ed27b02c502161348b4505de2b92041c6032581020628481d5193e093c78b8041103101f66cf852280d703cc035809d01e6020409b807d031a1bcc4be4081824a03cc0b0806b042901f603580f300fa089203fc23705b639aa03ec12500fe0204042808300fa07d444f90cd1e6e13443228565115e48649e6407d824a01ac03f8081010a020c4b290cd1e6e1344a6086450aca264c3168595243218c2035c0bb01e6076403581270c3a01f2093c199017603cc0ec8137032e01fc4b388b31b7221a42848127033a25020ecc1ef017603cc04080830de6005c93f801280fb02ec0cc80f300fa1bcc48986230a62227410f407f80fe04960798197130501fe111807f017703cc17b81d880ff01fc07980bb0d5e084205dc19901e6020404186f3122602ec43b862303e21b5493f812480ff03cc03f9503044608960f28214844703cc030826903321344a6084eb01a2087e697862c842b03cc04ec6f312e101fe079809d05ee01ac10a813700fd08561c580f2813b03cc0ec806b042201840fd807f810a01fc64a809d1bc23774195845a842303cc37988d483b303cc13482fd110106664158199110e1d6c03f8083233e21c20ccc0f310561ddc69c815e832f1bc4079418d99d20e3c8b9417f83e243c2093c081010a01fc3e740f381d607640cb80f312d622dc4358a4711fd03ce10a8223044a411407580f3024e14e429b8210824f021404080f30aa215942a986970d1e1a4c2498fd700fe049c79b819910b1049e2b29045010a020c29a86bb21ca3cdc93688e70c8a231c18a8d390a921dec3b88807058a18c4093893f0a0e251c330817f074d03ce04087d90e7e1dfc0798d39208a0634474853510a90636042818d043d08968228081010a225429a85391136223424c8567216206343e988810f960c0c4708e3f0c59088e822850922f6088c089884484470214040916f0fa61efc4284215a08a227c0758215129214d4499811711da461469c4215913e232c467851710b90846040808522de3f5c49741d9832e0204042898b12c207644a88499002e154c3ec80130efe34e20ecd0450a1214d400b80a3022e45ea0ccc4671199065e040807f03b2065c45b88ff1a721dec3be875f0f561cf443589a903322514086919510f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1684373831503de1a6c3f881448243020409088d681932d1c06480128243048409c81270c8a1bb437382c30d3a10144fa41399e6e0794040813719463c5c06886f3030a28bc5a380a305e61462093c121233a3cdc0f2808102e61bcc6388a7f18e6004c70f8a5c82433cdc0f280810f35043e1ba84328207049c67c40c39056030c43640dd81a2040a061c7bd0d963344953812119f102e6a7c86f30de233e443682f3017209da05dc1370fae030a040c0bb020e02ec365808101ba07bc379818501460bfc15c8f4d0eda20cc09b86d4820f1bcc0c281170145037605d86cb026e058c040811f0b860ddc2a288ab0b663984565825912fe3e0c12681a48177001c05d813702c606742fc8509021a03ac06e8db881774c2c05d9267232d02ee365810701764652083d30b24cd040e18081391b710376415905b01971bcc0dc40bb86f20df46728542816f1a1437484a70dcd027e1068a9e80e715e495f40658a56147c611405d8176311c02e83d315aa2dec4928a1e80bb311c56a9045027a2ce429c8c11022e03ac284895b0dea3ae46288c3d192a064a019c6b5026203ac3b787c7209a4e0426e402d81d6412a004c02d000e019400486b70e521b649ed83e504150026004800700ca14fa004c04926e600b4032805d2212009c01980b7000e2bc40758073026e067c0ea82070b96173c7b98d250d020022039c1d5013d0126003807300ca00cc05b805d004e101c1e9850d0a7603ac1038049013f0c147d1404981d604dc0cf8ab914d62c7c2e785c70b9607c4024407380ca01740138007075e4f6c286853b01c20c147d181370c1e067a032c02d00662c0405b8027000e1b040fe8627015e02b464a829f15ea451402a83be805b00cc05b805d004e001c2e185bb241a45a483486a10d3600b40da8065013e02a403983af07960e9c41084850916423c6668729085e0f5a064c2f31b3501ce2e1920d0b761a6c05480af22d223c402686a1036a00b401980b700ba03c41f08c950d0a1a2c57a8645211e03ac43989ff140227bc4e580ff137101962e1920d0b7645a4478804d0d3641a407880650872121403980a9805a031440d868505061ba2039c02d0872121447185792559019602e85c320d216ec34d8b0d0066001c03280a90b8648342dd869b019601748b488f1009a1a840da802d0b1e07bc01980b7004e01cc345832d066e1bac8988148815302a405f80f10b8616ec34d802d241a1a840da9069006602dc02e8977090e25a447189f5036e0704374915b07ad02a602e85c320d216ec34d8b0d241a45a4478804d0d4206d4016858f03de00cc05b8027000e02a40328073090e057429740738916423c1e9868510e619144f089ff00e6272a054c0f10b761a6c01693190b864834350868b02c21bac2b181bb07c101ce075820d00931ac415292ed0ed21d8c3ff876f021d00ce02485bb0d3600ca024c04900e64054345405b802e320454387dd002500ce2e185bb0d424d5a013c8cb01521b0c05b8b01004e0ca41f992be804f00cc361802d064e009c06280b700b611644cb800701e20a7c3d1868b15ea2c5c08f931b2316052c6b7901b23ad00ce05b805b0d86001c078895f0066032438f937307e900ce02d826901e204dc0688039013a20ac82d80d902c607bc01940c9819a11bc4808f82816f37ec02e8ba08153001c02d853e804f017402d8029004e48345d085bd0d460d6a02ec601113900ce061869105622c3a016c65d01b9001e064837d06f200b434d80330b7a3fb42a68006806700b434d85bd0d7e1b0c064837d01e207bc36083790d6e1aa41c181f922d2017407580330d061914081891b13a500ce9cb814314a200ca02ec13702bd00ce2a1830502ad00b6064838300ba00b402d81fd113a189c14f86850d1619140749329008d00b607880c900ba0df41b980b7113a00cc69b8c85038645642f3818107c206f42609171005a041c342868b0b72197c37283670436225a019c0c9070601741be8379015202dc05f803306420c940a8814f030e4ca42de88f11942295a0a7c29f0d1603a4192832109864464195814e82a3031440d80dd88aa1a0a019c0c906f20df4054805d06e60e0c37486eb0cba38d42bf94330382219c99485bd0b3a00cc2618337029d02de46180dc8153032c05480b7118627d44d040cb866a1a14345865f177101761bc837d0d421a94998849d02a2128c1a785bd01ba01741ad80cb038e0cbc4d041c7a71a0c140a441c39c4a0cb422d41bd86fa0dcc69b8973190a041c99a85e6836b014499440c98b8616ec064859d102906b690e925282bf034418080c382be366c0d240bf817e030c191865f271d06668349169095d027622c815f0b2e00e4415905b04d202740f7909d034904a637980a280731bcc378806104d200e46dc88110a6209dc542804102d231d201cc6f300c209a426894c10072034435686d48073016ca6081a50de63cdc00b82a70aea00e436180610d9609a41c594f105621dac3e18129223e05ac6cd81c30d5631c2094c0170146125c08b803f17c612da045c1e30116458c264406b80d604a20cbc06b08e90566035871282a74d5455f4145802e0b5400940e580261bcc6f840cf86ca07d407581bd0d2a1a5c2da929b097102ce3ba903d02ee0ee44d1406383e2517202fc1f100c5016601883af00b2) (ReplayFast.packedGroup 6 0xe4567804f02f21b0435b8adb092a1afc0cf8045158200240958af2808b1adc52686bf033e01143d38ea700122bca022c6b7149a1b0c54f80170d7e067c354869d0ef21f4c02288af0b2a2a94329861f07ee05cc2b0816713bd011636086b715b61a6c32b8044809f00e404440459c2e18ec7118ae480731adc35f819f0d8600e40228b4f03122a1a022c6f5007300e435b8045001230da022c0450d6e253c3608c5924862e62022c00900731adc01c8c2f0d6e03ac3608c4f24862e4a01cc0390d6e1afc0d1819e80731adc36186c1169e2cf407581f51662041407940218d6e1b040ea401f8266005a00acc8b02f22e64a0286868007009429f4001803e013c00a800100060084013804104d200e409b8c9d00c1008600f8009009e007c00a800100720114010403981c61cec01c4045802a000c0278045075e447c01880eb0d961bcc43692a7039e33e2030c6cb04bd008609b80b88007007c01085bd003e165c001801f008a1a8c3508061009e0054010818703fa1e0c650810a8007000400f804f0005018600f8015009e0004010811f007305ec493837d013500860f78001026e007c010800901b90086000801f009e0274001c0271c8a1e8a000c01f0d960354078800104d200e4866882b0cce22ac82d81ef22d247c4001802106b5000e00090cd0cce007c06a8015115647c479b832129fa166402285bb026a228460781a88003007c455801f01e203544518301008a00043758315002a007c040859901aa03c403081ef19f203c4378806711fa1db43b288331b722f2401686d08003005400f807d009e011404087ad0b32035407880610502077c08a81e309262d541fb81ef030e159427084ef0dca03ac03f8031075e16ec215842d00020cdc59a80028103007c2cc8bdf002901fe869820880fb005400f859917be007c2cc8045009e01f400f859900fe2d5425488bb0b7501fe00f8599008a45ac3534015803e0024027808b003e058c6d89069081e04dc0f7801501ba0c0404083af006202d403f8497025102d6335922304fd022e027801f02c636c4834840f03de0114003808b060202ea045d169241a1424068849d03c606d445384c8802b013c00f81631b6241a4207920d03de09a405d80d1002a10a203ed16900f9020659a80ba80ff058c0f786cb19f21494a7c84db024901f63d681992851019e3658102808b007c35f804501e222ac8b486c10d86019c0a1804f1b620454332869b20d2103c03086e301d61b2c03e807f060a37ca03fc0e7106101f600f804501e222ac8b486c10d86019c0a1804f1b6204543329069081e03ac33394fd0d3a1b2ca5e833901be03b403e94590a7d019e00f804501e2013c45590691b62103c07591690d821a74365806703660ce47fa807d0a7e150c98492a880fb52ec4178a6f26b1019e022801f009e03c44558db1022a2eec37186c30d9620c2030c8911769011635f86c10d52007c0278045000e1bcc00b80fd0602028c06881370daa14644148a0b146235fc51940458602013c36086bf0d86034409b86a90daa20a436586f30de233e429294f9024a33444728c60803f018400f84d10089007e15e81e500c2013c00f811b00fe04dc64a8eab16a2189c36785b680c30af4045804f00c204dc00f83af006207945a880670102168488f89d700f902060f7807d0d8214cc040406783ca0af4365821714321b54415905b0f7a2c1c033408b807220ac82d86f30027237c00b909d002501f609b80d1018d019e8288ac680c3018400f865b25ba235a030c1271d86011637986f10f3605a4542402185461bc40aa401f803e0794010807b25561bcc0f28b51002e299c53f8b4705e6109200fc0210d96018479b8067003e01f48f38045011605ac64e408b83f63c141028f46808b07ec365854309d2275ca58401f8d9602f4022801f00f6203c03b8514808b01ec01084630d960e9c045807728d2011472183b2811701ec134806108c600841d386cb000202f403390cd1e6e0c84361804f102639a42a184e10a8a20d40a082c906fe0b843e08bda800300044914067a19a008401480190402168405a84570c9d008601081e503fa22743cd40218d7e01ec02786cb06423cdc86694c1297e03240c38067198a4a640f585310042022a033c04f00f6032479b94bf29824334190866b00f614c44c0806104d21afc36581870b46022c08382c90522019a045c0610115041e270854281933cdca5f94c10642118c030866b009e062c80681c10b4615fc274853101174e64033c6f300cd020624e808a809f020409085790186013c461816101921b8432f87e115ea1682064c0c30242013c46181610d09013e02785a103de030c09b81210aea020406486570cb60344379801700261ab415e8d9a8193020402785a103de04dc0908575219a079459b8a91018f1bcc0648016809f04842ba8081009e43340f286f3002e2d1c00980a3145e31141798288809f030c09080810af207b402785750812106433786e110361b9432d8fe1018e121489d80d10d96047c29f810710f239046fb8e4d1cba07fc7298275035610fc379819681971ba4161883a8187020408d8081057a0e2c09085750d9600e4415905b0186032c59240c3818600e2065c10d0195049e190811a82433cdc0f2808102421bcc3cd8017168e07b432b90ef05e6)) (q (ReplayFast.packedGroup 6 0x11aa078c001041d03b600088b881bf00044c640dd8002316206cc00116f903460008c4c8197000456d40c98002302a063c001180903160008a368187000455240bf80022a7a05ec001150d02ee000887c8173000464140b580022d3a058c00114b502ae0008b98813b0004585409b800223ea04bc00116b5024e0008a4c811f00044ef4083800227b2022c525001200040c6812f005a22bc51f89af008a14945cb909d0ed21d8c3f987750106067ca6086bf233a3b0c32d8b59062a0c440b98177000e127c2908561019612d49bc4085893e001a03fc6571d5602da039c3cb00c1019e4ae8073018901968ca800680c7156c003403986be0182016cdf9007213445a98a8915e6266c1ec81fb005a313c027c6c119be060c186402d854a03ac99787630ede195c26786b5113a067c0f4820d005a242478e831505ba1a6c31d8ead1e26135c2e892f280732a245798c890072313c5c98403054e28ec075932f00c61d8c0cf8775009e3b0a031c6b10b2a2bcc1538a89132a0f6499785e501fe018c3b48763052a0a64325817502ee1d7c403887502b2099c317849b0f4202441ff4039972628ec3128065000e05dc03385650071019e57982a70d821b9c8ce8645033e165404240659336189c0568cc10d8212942ba84eb233a340c8fe84b523d900e65798c770dea322c644899b17260a9c0328a3b02ee019c0cf803900fe313c31382c30c8a02169038a8880ff126403f902c80cf2bcc153899b1d861afc32d83150196056c6608c4e80cb31dc37a8c8b0a8e01940cf919d0d7e4e1c2a0806680cb2bcc5c982a70a8e00e40328c4f1cc6126403fc6b1206d019601c85471c622bcc5c982a718ee1bd464580bf19121b04660841300ca19148668b530d66450424994a500cf061c44c4065980e4fd40bb8a3a80b3044c427851125bd0096012854280af3e247a282611bc501360fb82b88097338c2a58d5280072ad4001403d8d6a207a001c0010096000c0128375098a46a401e86a12439012e43280250395000e88f80570096009470980032351012e88f8057000e267c026805901d6372c03382431be22474292400386ea012c65c800307d607ca025c04b004a17aa001d11f0006019202bc057234901665798b5318ee313c28b8a3a80af0004012404d80b211ec2418375223e1944026807f23524694262869d03e60e244ae81fb0f463cdc00089a1038224b402b407f8ca2447c03f404d86ea023c042930b009a1052047c3750b85021688f81f922d20aac0ee835a80b3016404291a501860092042d11f010a03640fd408586ea170c02c88c3232a2194248804b0d862274502405980b2433203fc0010005016602c911f00fe021485287a2810b01641ba83ef202610c203fc375223e132c458869d0d4a128c9dd810f21160fbc3c685ed06b501661ba911f197210c4845805907de5334756405980fe0dd4265869d099a10c431c86371972422c7ef85f300b101fe1ba8431291a32e4205908b009601fc3b986d300b301641f7407f99720dd425f804b007901960498375223e43f202cc375223e0f7c6c4403b83ea27f2018c453035d001e00380010061001e4658006806336746378007170e00c40138c66806300c40cf8a7d15ca001c13481f7213a1da43f980828063367463794c1000f001c01d8d9d0de2001e01d8007006231bc0f28c6480930d945ee84b88063000400380590076319c01d8a7d168a07dc04292ed03461da40cf87f30d7e00c430d81b11a0a2fec14e8c6c800f016401d800118de001c01d95030091001e01d8c63168a0a945168bfb000e308c018835f00ca02145d84059a6ee00ee04d807f00b202e4075904500b214d404780610a1201b404b89e514520a94004803b016226f204bc0eb04a206fc393905b006a3694593407fa08a016404d8535011e01842848017144e2cfc0518c5b02320a9407580350012025c393803b06ba18840368171038a3c2403f8c5c8137023c03090450a12027404d8059016a02ac5a040b580b202d405cc0ab15bd02d602c8517145202ae00486f500750276047806115a22ccc61c8a1b19fe072408880eb1ad1026e00b8a27167e04440758cff02621dac37f806d02dd023e1d7803081170a04005408184e6028a03ec0eb057e0912033c1f70485018603088cb00cd01ee08b92d080cf01f403d806707a501ee03080ab00f5019e0338ab316322f5428b89fe80fb01ec004827700ce26c4030904500f600247848c172476383c71f9073198a018482286b700f6217c78485db0b2e047423089f700f9019e03d800904ee1bd400b8067162a0624532407f8b8a210c106813f128644d422880f680fb0cc439b40679196018603380610211019e0918061809201ea027c31528d5011607580450b56013c03d861b06c622bc85581a0809f22bc0008061136e28fc64083af008a25bc02780eb115e16ac0c682b90ed61cf43e1931f20a205cc78b8030809f000407588af136e013c62b4061808a22bc82292d70a1214dc56588cb00c2019c51989751441019e1528bb106ca0d740f08c4908ce3c845fb808f18aa120421c406196962cec027c1f501e501164578001186a28548228acb008a14dc60988cb03c22cb2022c0a30b5601ec0758001186a22bc4658b2d09424f0c0df40218002008201cc5910b2a3222010c0210d6e) (ReplayFast.packedGroup 6 0x84017811701c2003485187630eea03a4003811701c2428c3b587c310a200fc0624007806e007c003402581c2008c921802e80470034953401f8baa1baa000c00d0432000437a804d005e0a9c012800d019203dc54792a50122008c0228049003e00b2011c00d019201345478091005e09340bf8022804b0004006801501ba003410c8001001a019c01780e1002a000400689852146042c05086f5004a1dac0e48517010a014c39e809712a64c540ca90cd021e05cc90d805a8003003405c8001008a00bc00b802701790106322864702261ba2000c0e1005e005c15380bd000200b44608107297e013a000c01701be02f42cc80d5020e01040009481010a23740878082800302f406380c501220004024404181aa041c00b80bd005e01f406882a705361824023804f008201b203ec017018e00bc24c807d0189020e0c480b480fb02f4059875900bd0126010859911a6022a017c00d01c9007e0fb8365056e4b1c3b587c30091005642f801f017600540068cd2802b217c00f802d002a0384041835d196e0434006821901ca1b0403e80d3005e1d8c04980d70eea01142c7859105a619840834083801a007c42f80e1005a005404d8219010600ba04dc01f10be0054016809b043217ec07f40c39da63f3c2a58fc6803f217c00a83050176217c07080c31c3200340798489003e391a061c73b018602ec2e184c3156216f2061c015226e03e458d40bb801a127400a80bb27de14cc1d140bba7de043442f8107134a00b454c859110be00b400a806f0b621fdc3b6809b805a00bc10c81f701360adc37a82a50169026e01680fd02f24b2c04b40519ad6152c6b840158202005424e805101e204441bc9469001a0df41b98379018603cc04d859715f6080c1b781f901da02ec08281f11e45026e0798107013601b46b94111893a1b2400a80512652170a078c0150d921274994822080a300541c180f100a2170a078c015070632da00fc01f00cf1bd4078404d801a042a00ac85f002900be00680fe802b00b4033810d0d9209a4006802f23b2086407f80e5012607dc02690cd008a1da433087f3020e160c8a9801480cf4f4400680ff04321274265835d005a04549f7806704d24994088810a822b00b407e817904d212749f784cb06ba02ac669863482271afc083410f8d861f0435341099dbe341c0a68e7681d3034406ec6f501b9035e0fb8dc10099034e03e82b2819735dc5d48cea810704440e8808281870de46a54053810a131a003c053006e001a030c3b100c102fe1dd8060816f0edc03040a9877a0182053c3c900c1027e1ea806080db01b4030409b8c1e018204cc61b00c1023e1e38060811b0ed40304087879e018203fc46d00c101d61c9806080e7188403040678c260182003c55d000d016e2b0800680a71294003402f80a600ba027c66f0211011e07580a6805703ac3d24025804a14fa014c0eb050d009e07588a8804703aca21400d8046232c006401981320182006c027004609a4361802b0012257c01680450032003400382bb02260c84866864503f601bc01481871e663aec79f8dd510de3c9c14381a721f6075c1fe809b0f0a0a648f940278056040c06180230d86257c004800d000e044c0c3808f02ee00a476440198046009c00c802b89a2008a00cc02b0526008c36182690226006486683350d0207ec037805b00523d142c58ee2805300b43018106801b008c3618c85001a230c01480ad00120f84006802311860c2401480ad064e2bd43618113021e011c01192bf093e05b48eb40478642008a015c8cb004500a63618c85064e019a00cc045005a02ec431809301d9003601180270032008c3618113001a53ec6fa91ff094a191434080a901d207ec023400d8052033404380230d8601fc4af801903f6003401583bf01ae01d405d402b8d02442a014c01900461b0c6428327022600ac95f857908fa25a401480a88057008c1938113065225744bd847d005303a40308231070a273a006c01900461b0c642832704d2044c0068ba10d4a00a44ec802b257e0ca44ae897b059611f4074806126ce1b6c29d83c08057008c3618029016e12b42558019064e044c3728579009e25a4054896301d214f4039401980561a2c00c816080573cdc011401980461b0c013868b190a044c00c802b010e02348ff83ad086a0e347348019202901d635b86d907d601d204ecca7045e389a011c0230e520cdc00481fb208a044c42188970d15024e0fb909d0ed21d8c4038775054e051a03ec2a7054a0272027c0210dd6121423e857d0af212ba01bc575000d008e004806f005a044c08380230ed21fcc30191b0804700b408981070b22008c0228037013e02fc06180eb0c061acc15485b121261fb4027876f0ff2032c16384d70bb900de01680eb094200da011c113020e008c301806b81d6531c01bd09d0139008e3128113020e164404f80bf018603ac30186b3055207342d8807d01a61fb43fb876f0ff220043b080930206008c163856b0bba27e413381db0c960d2401b806a82273b0c19688be821f128c4c7400180025382016c001005900960008024802b000400a409f8002027a02dc00100b5007e000801e821700046e54109800205f2050c0010141041e000819e820b000448041038002512a07fc001048503f6000940481ef000493b40f38002))) (q (q (ReplayFast.packedGroup 5 0x16a4007402380021f143b6800705da004c15a872b0f761dbc822850902624f6401e401f8002004c8228509054a00ca00ec1c90005005e70e8038802700340008013000a005c075808915b22b344ee81c900b2232c54e4013801a000470e8017002601fc075800502a601b408f825b0276003c6564019839205c2009c0011c3a001408f801d238a0064036801319750066000801f1c3a00748e2833d038a001408f806d002a00644ab401d803e003c0008303208a001408f80171c3a422c42b80a521c201dc03c801d015e084c07a81c9136a015c0c88229002a38ea00fcdb70001006e0f3809c803300041818019194a34ac117906d1c2100660008303067a367c911873680270014040800d11d5003e002832b066e0ce4007801312fe0054006825b053601b469f401580e6026412d80091421004e00083371196001408f833900260cac822800f22aa14f2007c0011c3a00040078005023e411436b88cb0dd2004e695873705f207ec1029244801f0004002811f208a1b5c465897f001a328412d829b02c900160008013001e411429c80070dae0c0c25e866b000a005419b9469077d004e000800f208a12f400386d7002a0c0c41e853928d2004c1df401580aa4ca2009c337000d003e00088cb208a14e400a800f008644d403b90e100f2215c8e2812d014a019400e801b015e02b4919821309961a842df800d01ea081446d801300e6026451c40139e823d140308f42801f000435b8001208a14e446586db0672009c0078013001a122400c8bdf0b86325c35081b4803300640fd8205004a52c2009c0150061003e00a801f001e0304800845f004645440094027802a375c9c684ca804b0424043808d1a11007e412800f801e007c0128fb8803f007c043808d1ac1003e007809f011e02fc6a8400f801e356c0308d66804b3f0c05b8d72803f3554749814d1df1004e009801f004a009c043805119cd009e7d8854b1d99009604f808f0095007e00f809f011e356200fcd71010e3eda009c0cb1222029c061400f814e02a47d740078e520002001c117006a003a000c007003e000401280030d7e165c0d680e2800700940228001000e01bc016800d0006334c67487ef102e1fdc3b6801f0d7e257c0fd8f27020603ac014806b002602ac0588321008201fc33f40258002001c001801f002a01c2011c08500c5007e00f8007031e000200fc00d153201bc0fd821901d6041c01685910b621fdc3b6801f213a02aa00fc107005a164400080070b621fdc3b68003002a03ac015909d021a22c41d48f4300ea0362003c007003e19bc10c402183e24f2402f401f801a05e4003c023004a) (ReplayFast.packedGroup 4 0x5c0018009000a001c12d904505da004c284801505721dac37f801b142e01b4010c1710392028a00dc35d000a005c001800904b6047c00d80a7016e021c72a8e5f1e1203ea00dc005002e001c001800904b6004c176801505721dac01c86ff0002001400b80070012096c17690450a12008460181710392281a00ac35d000607bc2e140038002001c1768013208a142400a802500da081400140158002006c0fd8005023e41140158015011e021c65390e11c5d00ae0fd8005023e005c719800d04b5006e000800703f6001408f8303208a0bb40098029005a41cc425801b1c66036c50881d112fd006e000802b000e001408f8303002a006c12090a91c5100b6002811f1c5600547a0402b800a047c65380151a2100a6000800706060bb400990450a12290c0128cdd12a9005e00280170335009600980050075005e0008017000a001c37a8081023e19bc82286d7002607eca788e33019a19e433d8e2f1c5203bc04a4017802e00860009045004a001a00bc001000a001c37a808106060bb400980171642279c0108a4e802f000400280070dea020408f904505da004c28482a51b4a3adc3b5835d0f8612dc249849500523c24000805d002e2ffa014c001208a001c18186d70b8a182441e8942804f0004003830300262d1c0678b20804b)) (q (ReplayFast.packedGroup 3 0x5c0038303003e27aa008c0010006387400b800705da004c8228509003a288a005c001208a003c870802100060f8c8458e1d000a047c00b801301020054005800921ae53c401381fb1c5e38b4210801103c22fd2007c00f000d0086006801b8002000c00280a31c3a005c00383030026285c59785171829005600080031c3a005c00383030026001451a8c4b03c22d32001c001002e001c1818013208a14240018009002a006c01089c513d607c403d40218002005c003830305da004c8228509176215a415281f114a5006e0008005002e001c12d8303208a0bb40098509142e2cbc67f806d0ed61bfc01040158002) (q (ReplayFast.packedGroup 2 0x6c5d884bb0046288a004c001002e001c1818013001e07c4529800b001200a2007c001000e0c0c00280db00160bb400990450a12350c010400b801a0004003800f0016039c46890450dae0252005c001000e41140078069002e0bb428480050042002c006825b002212548d787bb0f8a1cac00c8001001a) (ReplayFast.packedGroup 0 0x6800100260024152800b000a000c70e8017000e0bb4822850904b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30737 : (runProg 6 (evenMask 217) (s30737,get4 s30737 0) p30737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s30737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4998 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1894,(R Z5734 u112 112),Z1894,Z1894⟩,⟨Z2669,Z7056,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5293 u86 86) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2068,(R Z5848 u112 112),Z2068,Z2068⟩,⟨Z2914,Z7220,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5419 u93 93),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2238,Z6795,Z2238,Z2238⟩,⟨Z3339,(R Z7481 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z638,(R Z4662 u112 112),Z638,Z638⟩,⟨Z1757,(R Z5561 u93 93),Z1757,Z1757⟩,⟨Z2459,Z6887,Z2459,Z2459⟩,⟨Z3608,(R Z7676 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R Z5025 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,Z5765,Z1937,Z1937⟩,⟨(R u20 Z2685 20),Z7078,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4284 u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5328 u90 90) u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7288 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4506,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5457 u112 112),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,⟨Z3427,Z7503,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4698,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,(R Z5656 u112 112),Z1797,Z1797⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z7761 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4055 u78 78) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R Z5054 u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1986 7),Z5793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7114,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨Z2171,Z6750,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7332,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4579,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R Z2292 u76 76),Z6838,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3469,(R Z7544 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4931 u78 78) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z5676,Z1827,Z1827⟩,⟨(R (R Z2611 u118 118) u122 122),Z6947,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3712,Z7823,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4095 u78 78) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5249 u86 86),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5820 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2862 127),(R Z7168 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4374 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R Z5392 u90 90),Z1388,Z1388⟩,⟨Z2216,Z6767,Z2216,Z2216⟩,⟨(R u127 Z3254 127),Z7407,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4623 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1724,(R Z5523 u93 93),Z1724,Z1724⟩,⟨(R (R Z2346 u110 110) u125 125),Z6864,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3534,Z7593,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z4954 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z5695,Z1851,Z1851⟩,⟨Z2639,(R Z7025 u116 116),Z2639,Z2639⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z922 20),(R Z5010 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨(R u20 Z2673 20),Z7063,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5301 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u112 112),Z5858,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7236 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,(R Z5428 u93 93),Z1459,Z1459⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4666 u112 112),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1761,(R (R Z5566 u93 93) u112 112),Z1761,Z1761⟩,⟨Z2472,Z6891,Z2472,Z2472⟩,⟨Z3620,(R Z7725 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z5030 u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5770 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7084,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4294 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5353 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6735,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7296,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z496 12),Z4547,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u127 Z1598 127),(R Z5466 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u12 Z2258 12),(R Z6816 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3437,Z7512,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨Z2556,Z6926,Z2556,Z2556⟩,⟨Z3674,(R Z7792 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4063 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z996 20),(R (R Z5200 u86 86) u90 90),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u7 Z1993 7),(R Z5798 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z7133,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),Z4332,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5377 u90 90),Z1369,Z1369⟩,⟨(R Z2186 u122 122),Z6754,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3060 121),(R Z7341 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z549 12),Z4591,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u1 Z1672 1),(R Z5489 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2308,Z6844,Z2308,Z2308⟩,⟨Z3501,(R Z7566 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4937 u78 78) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,Z5681,Z1831,Z1831⟩,⟨Z2618,(R Z6957 u116 116),Z2618,Z2618⟩,⟨Z3718,(R Z7838 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,(R Z4111 u78 78),Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5255 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,Z5830,Z2042,Z2042⟩,⟨(R u127 Z2868 127),Z7188,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4387 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R (R Z5398 u90 90) u112 112),Z1392,Z1392⟩,⟨Z2222,Z6775,Z2222,Z2222⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7421 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z565 12),Z4642,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1735,(R Z5527 u93 93),Z1735,Z1735⟩,⟨Z2408,Z6868,Z2408,Z2408⟩,⟨Z3568,(R Z7610 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R Z4961 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨Z2656,Z7038,Z2656,Z2656⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5015 u78 78),Z958,Z958⟩,⟨Z1920,Z5756,Z1920,Z1920⟩,⟨Z2677,Z7069,Z2677,Z2677⟩⟩,⟨⟨Z267,(R Z4272 u90 90),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5315 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u112 112),Z5869,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2941 57),Z7265,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4486 u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5445,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),(R Z6804 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3382,Z7493,Z3382,Z3382⟩⟩,⟨⟨Z657,Z4676,Z657,Z657⟩,⟨Z1765,(R (R Z5570 u93 93) u112 112),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z7739 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z981 20),(R (R Z5037 u78 78) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5780,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2745 u61 61),Z7091,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4300 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5357 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6740,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7303,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4556,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1637 96),Z5471,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u12 Z2262 12),(R Z6827 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z4722,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R (R Z2582 u54 54) u58 58),Z6932,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,Z7803,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4076 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R Z5216 u86 86),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5808,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2850 u63 63),Z7153,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4340,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z5382 u90 90),Z1376,Z1376⟩,⟨Z2194,Z6759,Z2194,Z2194⟩,⟨(R u64 Z3089 64),(R Z7386 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4595 u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6856,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3512,Z7583,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4943 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,Z5685,Z1835,Z1835⟩,⟨Z2625,(R Z6969 u116 116),Z2625,Z2625⟩,⟨Z3735,(R Z7851 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4199 u86 86) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5270 u86 86) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z5838 u112 112),Z2052,Z2052⟩,⟨Z2884,Z7198,Z2884,Z2884⟩⟩,⟨⟨Z387,(R (R Z4394 u93 93) u112 112),Z387,Z387⟩,⟨(R u12 Z1397 12),(R Z5405 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2228,Z6782,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7443,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4651 u112 112),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1744,(R (R Z5535 u93 93) u112 112),Z1744,Z1744⟩,⟨(R Z2426 u63 63),Z6875,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3574,(R Z7628 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4972 u78 78) u93 93) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1868 u116 116),(R Z5710 u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2660 u116 116),Z7043,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5019 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z5761 u112 112),Z1924,Z1924⟩,⟨(R u20 Z2681 20),Z7073,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z286,(R Z4278 u90 90),Z286,Z286⟩,⟨(R u20 Z1194 20),(R Z5321 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z6716,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7274,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R Z1574 u32 32),Z5449,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2250,Z6808,Z2250,Z2250⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4687,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,(R Z5584 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2538 121),(R Z6899 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7749,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z985 20),(R Z5044 u78 78),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5789 u112 112),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,Z7100,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R Z4308 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5361 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7311,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R Z4564 u112 112),Z535,Z535⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5476,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2282,Z6833,Z2282,Z2282⟩,⟨Z3451,Z7526,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4925 u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z5670,Z1823,Z1823⟩,⟨Z2596,Z6939,Z2596,Z2596⟩,⟨Z3696,(R Z7810 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5228 u86 86) u93 93) u112 112),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2016 71),Z5814,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,Z7159,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5387 u90 90),Z1381,Z1381⟩,⟨Z2207,Z6763,Z2207,Z2207⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7399,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4602,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2336,Z6860,Z2336,Z2336⟩,⟨Z3527,Z7589,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4947 u78 78) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1845,(R Z5690 u112 112),Z1845,Z1845⟩,⟨Z2634,(R Z6980 u116 116),Z2634,Z2634⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4228 u86 86) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5283 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2056,(R Z5843 u112 112),Z2056,Z2056⟩,⟨(R u64 Z2895 64),Z7211,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4403 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1404 12),(R Z5410 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2234,Z6788,Z2234,Z2234⟩,⟨Z3323,Z7463,Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z4656 u112 112),Z620,Z620⟩,⟨Z1752,(R (R Z5552 u93 93) u112 112),Z1752,Z1752⟩,⟨(R u127 Z2443 127),(R Z6883 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3593,(R Z7641 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4994 u78 78),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1873,Z5723,Z1873,Z1873⟩,⟨(R Z2664 u116 116),(R Z7051 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4999 u78 78),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1897,(R Z5735 u112 112),Z1897,Z1897⟩,⟨(R u20 Z2670 20),Z7059,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5294 u86 86) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z5850 u112 112),Z2069,Z2069⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7223,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R Z5423 u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2239,Z6796,Z2239,Z2239⟩,⟨Z3341,Z7482,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4663 u112 112),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1758,(R Z5562 u93 93),Z1758,Z1758⟩,⟨Z2461,Z6888,Z2461,Z2461⟩,⟨Z3610,(R Z7683 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R Z5026 u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u20 Z2686 20),(R Z7080 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4286 u90 90) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7293,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4508,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5462,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u12 Z2255 12),Z6813,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3428,Z7507,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4699,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1799,Z5657,Z1799,Z1799⟩,⟨(R u121 Z2548 121),Z6921,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7764 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4058 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R (R Z5193 u86 86) u90 90),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u7 Z1987 7),Z5794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2771 u125 125),(R Z7116 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4324,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1363,(R Z5374 u90 90),Z1363,Z1363⟩,⟨Z2177,Z6751,Z2177,Z2177⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7333,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨(R u1 Z1663 1),Z5485,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6840,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3472,(R Z7550 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4933 u78 78) u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z5677,Z1828,Z1828⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6950,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3713,(R Z7825 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4096 u78 78) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5250 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5821 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z7174,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z364 71),(R Z4376 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R Z5394 u90 90),Z1389,Z1389⟩,⟨Z2217,Z6771,Z2217,Z2217⟩,⟨(R u127 Z3255 127),(R Z7409 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4624 u112 112),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1726,(R Z5524 u93 93),Z1726,Z1726⟩,⟨(R Z2347 u125 125),Z6865,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3563,Z7594,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z4956 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨Z2651,(R Z7029 u116 116),Z2651,Z2651⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z924 20),(R Z5012 u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1903,Z5750,Z1903,Z1903⟩,⟨Z2674,Z7064,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5305 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u112 112),Z5860,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7246 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z436,Z4482,Z436,Z436⟩,⟨Z1461,(R Z5429 u93 93),Z1461,Z1461⟩,⟨Z2243,Z6800,Z2243,Z2243⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4667 u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,(R (R Z5567 u93 93) u112 112),Z1762,Z1762⟩,⟨(R u64 Z2474 64),Z6892,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3632,(R Z7728 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z978 20),(R Z5033 u78 78),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1951,(R Z5771 u112 112),Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),Z7087,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4295 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5354 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6737,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4548,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5468,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2259,Z6817,Z2259,Z2259⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1816,Z5663,Z1816,Z1816⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,⟨Z3675,Z7798,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4064 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5201 u86 86) u90 90) u112 112),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5799 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2837,(R Z7135 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4334,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R Z5378 u90 90),Z1372,Z1372⟩,⟨(R (R Z2187 u110 110) u122 122),Z6756,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3071,(R Z7360 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z550 12),Z4592,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),(R Z5490 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2310,(R Z6846 u116 116),Z2310,Z2310⟩,⟨Z3503,Z7568,Z3503,Z3503⟩⟩,⟨⟨Z773,(R (R Z4940 u78 78) u90 90),Z773,Z773⟩,⟨Z1832,Z5682,Z1832,Z1832⟩,⟨Z2619,Z6960,Z2619,Z2619⟩,⟨Z3719,(R Z7844 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4115 u78 78),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1129,(R Z5256 u86 86),Z1129,Z1129⟩,⟨Z2044,Z5832,Z2044,Z2044⟩,⟨(R u127 Z2869 127),Z7189,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4388 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,(R (R Z5399 u90 90) u112 112),Z1393,Z1393⟩,⟨Z2223,(R Z6777 u116 116),Z2223,Z2223⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7432 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z566 12),Z4643,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1738,(R Z5528 u93 93),Z1738,Z1738⟩,⟨Z2412,Z6869,Z2412,Z2412⟩,⟨Z3569,Z7614,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R Z4963 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1862,Z5702,Z1862,Z1862⟩,⟨Z2657,Z7040,Z2657,Z2657⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z5016 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,Z5757,Z1921,Z1921⟩,⟨Z2678,Z7070,Z2678,Z2678⟩⟩,⟨⟨Z268,(R Z4274 u90 90),Z268,Z268⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4487 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5446,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2247,Z6805,Z2247,Z2247⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨Z663,Z4679,Z663,Z663⟩,⟨Z1773,(R Z5575 u93 93),Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7741,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R (R Z5038 u78 78) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1973 u118 118),Z5781,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2757,(R Z7093 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),(R Z4303 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5358 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,Z6741,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z7307,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,Z4559,Z509,Z509⟩,⟨(R u96 Z1638 96),Z5473,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2270,Z6829,Z2270,Z2270⟩,⟨Z3446,(R Z7520 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4724,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨(R Z2584 u58 58),Z6933,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,(R Z7806 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4082 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5219 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),Z5809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u63 63),Z7154,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4342 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R (R Z5383 u90 90) u112 112),Z1377,Z1377⟩,⟨Z2196,Z6760,Z2196,Z2196⟩,⟨(R u64 Z3090 64),(R Z7390 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4596 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6857,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4944 u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5687 u112 112),Z1836,Z1836⟩,⟨Z2629,Z6972,Z2629,Z2629⟩,Z3737⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4214 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5271 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R Z5839 u112 112),Z2053,Z2053⟩,⟨Z2885,(R Z7200 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4395 u93 93) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,(R Z5406 u90 90),Z1398,Z1398⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7449,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,(R Z4652 u112 112),Z599,Z599⟩,⟨Z1746,(R Z5540 u93 93),Z1746,Z1746⟩,⟨(R Z2427 u63 63),(R Z6876 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4977 u78 78) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1869 u116 116),Z5714,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2661 u116 116),Z7044,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5021 u78 78),Z969,Z969⟩,⟨Z1925,Z5762,Z1925,Z1925⟩,⟨(R u20 Z2682 20),Z7075,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4279 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u20 Z1195 20),(R Z5323 u90 90),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2097 57),Z6718,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2955 121),(R Z7276 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4496,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5450,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u12 Z2251 12),Z6809,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3390,(R Z7499 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4688,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1790,Z5653,Z1790,Z1790⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7750,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),(R Z5045 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z5790,Z1977,Z1977⟩,⟨(R (R Z2766 u118 118) u125 125),Z7102,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4314 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5363 u90 90),Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6746 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7318 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4570,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5477,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2289 u112 112),Z6835,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3454,Z7528,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4927 u78 78) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z5673 u112 112),Z1824,Z1824⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6940,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3707,(R Z7813 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4088 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5233 u86 86) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5817 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2856 127),(R Z7161 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4352,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5388 u90 90),Z1384,Z1384⟩,⟨Z2210,Z6764,Z2210,Z2210⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7400,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z558 12),Z4604,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1704 65),Z5506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6861 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,Z7590,Z3528,Z3528⟩⟩,⟨⟨Z833,(R (R Z4948 u78 78) u90 90),Z833,Z833⟩,⟨Z1846,(R Z5691 u112 112),Z1846,Z1846⟩,⟨Z2635,(R Z6990 u116 116),Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4247 u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5285 u86 86) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z5844 u112 112),Z2057,Z2057⟩,⟨(R u64 Z2896 64),(R Z7213 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4413 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5412 u90 90),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2235,Z6789,Z2235,Z2235⟩,⟨Z3326,(R Z7466 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z621,(R Z4658 u112 112),Z621,Z621⟩,⟨Z1754,(R Z5554 u93 93),Z1754,Z1754⟩,⟨(R u127 Z2444 127),Z6884,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3594,(R Z7650 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4995 u78 78) u112 112),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1879,Z5730,Z1879,Z1879⟩,⟨Z2665,Z7053,Z2665,Z2665⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5000 u78 78),Z917,Z917⟩,⟨Z1899,(R Z5736 u112 112),Z1899,Z1899⟩,⟨Z2671,Z7061,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4258 u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5295 u86 86) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,Z5854,Z2072,Z2072⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7225 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4476,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5424 u93 93) u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2240,Z6797,Z2240,Z2240⟩,⟨Z3372,(R Z7484 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),(R Z4664 u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1759,(R Z5563 u93 93),Z1759,Z1759⟩,⟨Z2463,Z6889,Z2463,Z2463⟩,⟨Z3611,(R Z7695 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z975 20),(R Z5027 u78 78),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5768 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2719,Z7081,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4288 u90 90) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R (R Z5338 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6733,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4528 u112 112),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5464,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,⟨Z3430,Z7508,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4700,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1813,Z5658,Z1813,Z1813⟩,⟨(R u121 Z2550 121),Z6923,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,(R Z7768 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4059 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),(R (R Z5196 u86 86) u90 90),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u7 Z1990 7),(R Z5796 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z7126 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1364,(R (R Z5375 u90 90) u112 112),Z1364,Z1364⟩,⟨(R (R Z2183 u110 110) u122 122),Z6752,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4583,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6841,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3477,(R Z7559 u116 116),Z3477,Z3477⟩⟩,⟨⟨Z758,(R (R Z4934 u78 78) u86 86),Z758,Z758⟩,⟨Z1829,Z5678,Z1829,Z1829⟩,⟨Z2613,Z6953,Z2613,Z2613⟩,⟨Z3715,(R Z7828 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5251 u86 86) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,Z5825,Z2030,Z2030⟩,⟨(R u127 Z2865 127),Z7175,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4382 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨Z2220,Z6772,Z2220,Z2220⟩,⟨(R u127 Z3257 127),Z7412,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z563 12),Z4627,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1729,(R (R Z5525 u93 93) u112 112),Z1729,Z1729⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,⟨Z3564,(R Z7595 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R Z4958 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z5698,Z1855,Z1855⟩,⟨Z2652,(R Z7032 u116 116),Z2652,Z2652⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R Z5013 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1905,(R Z5754 u112 112),Z1905,Z1905⟩,⟨(R u20 Z2675 20),Z7067,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4267 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5308 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u112 112),Z5864,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2939 57),Z7253,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨Z2244,Z6801,Z2244,Z2244⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩,⟨⟨Z653,(R Z4668 u112 112),Z653,Z653⟩,⟨Z1763,(R (R Z5568 u93 93) u112 112),Z1763,Z1763⟩,⟨(R Z2476 u46 46),Z6893,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3633,Z7729,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z979 20),(R Z5034 u78 78),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1957,(R Z5772 u112 112),Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),Z7088,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5355 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6738,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4554,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5469,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u12 Z2260 12),Z6821,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3441,Z7516,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4714,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,Z5664,Z1817,Z1817⟩,⟨Z2576,Z6928,Z2576,Z2576⟩,⟨Z3677,Z7799,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4067 u78 78) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5206 u86 86) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5800 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,Z7141,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),Z4335,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5379 u90 90),Z1373,Z1373⟩,⟨(R (R Z2188 u110 110) u122 122),Z6757,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u64 Z3077 64),Z7372,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4593 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1692 65),(R Z5491 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6849,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3505,(R Z7576 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4941 u78 78) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1833,Z5683,Z1833,Z1833⟩,⟨Z2620,Z6961,Z2620,Z2620⟩,⟨Z3722,Z7845,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4116 u78 78),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1132 7),(R Z5268 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨Z2874,Z7191,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4391 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1394,(R (R Z5400 u90 90) u112 112),Z1394,Z1394⟩,⟨Z2224,Z6779,Z2224,Z2224⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7439,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4644,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1741,(R Z5529 u93 93),Z1741,Z1741⟩,⟨Z2423,(R Z6872 u116 116),Z2423,Z2423⟩,⟨Z3570,(R Z7616 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R Z4964 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u116 116),Z5703,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2658,Z7041,Z2658,Z2658⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5017 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z5758,Z1922,Z1922⟩,⟨(R u20 Z2679 20),Z7071,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z269,(R Z4275 u90 90),Z269,Z269⟩,⟨(R u20 Z1183 20),(R Z5319 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2086 57),Z6714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4488 u112 112),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1553,(R Z5447 u112 112),Z1553,Z1553⟩,⟨Z2248,Z6806,Z2248,Z2248⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4685,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1779,(R Z5579 u93 93),Z1779,Z1779⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7744,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u20 Z983 20),(R (R Z5039 u78 78) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5784,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,Z7096,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R Z4306 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),(R Z5359 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6742,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7308,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4560,Z519,Z519⟩,⟨(R u96 Z1640 96),(R Z5474 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2271,Z6830,Z2271,Z2271⟩,⟨Z3447,Z7521,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1821,Z5668,Z1821,Z1821⟩,⟨(R (R Z2585 u54 54) u58 58),Z6934,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3692,Z7808,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4083 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),(R (R Z5223 u86 86) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2012 71),Z5811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,(R Z7156 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z341 7),(R Z4343 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R Z5385 u90 90),Z1378,Z1378⟩,⟨Z2198,Z6761,Z2198,Z2198⟩,⟨(R Z3095 u58 58),(R Z7393 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z555 12),Z4598,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1700 65),Z5500,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,⟨Z3522,(R Z7586 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R Z5688 u112 112),Z1837,Z1837⟩,⟨Z2630,Z6976,Z2630,Z2630⟩,Z3738⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4226 u86 86) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5272 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,(R Z5840 u112 112),Z2054,Z2054⟩,⟨(R u64 Z2886 64),Z7203,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4396 u93 93) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5408 u90 90),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2232,Z6785,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7451 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z602,(R Z4654 u112 112),Z602,Z602⟩,⟨Z1749,(R Z5542 u93 93),Z1749,Z1749⟩,⟨(R u127 Z2439 127),(R Z6879 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3589,(R Z7632 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z879 20),(R Z4991 u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1870 u116 116),(R Z5718 u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2662 u116 116),Z7046,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R (R Z5022 u78 78) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,Z5763,Z1928,Z1928⟩,⟨Z2683,Z7076,Z2683,Z2683⟩⟩,⟨⟨(R Z295 u78 78),(R Z4280 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 Z1217 96),(R Z5324 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2112 121),Z6720,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),(R Z7285 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4498,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1579 u63 63),Z5451,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2252 12),Z6810,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3424,Z7500,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5654,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z6918,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7752 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3911 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z987 20),(R Z5049 u78 78),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u7 Z1981 7),Z5791,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7105 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1347,(R (R Z5366 u90 90) u112 112),Z1347,Z1347⟩,⟨Z2164,Z6748,Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z7320,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4572,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1649 96),Z5479,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6836,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3456,(R Z7529 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4929 u78 78) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6942,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3708,(R Z7815 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5247 u86 86),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5818 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2859 127),Z7163,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4362,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R (R Z5390 u90 90) u112 112),Z1385,Z1385⟩,⟨Z2212,Z6765,Z2212,Z2212⟩,⟨(R (R Z3120 u122 122) u128 128),Z7401,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z4614,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1712,(R Z5521 u93 93),Z1712,Z1712⟩,⟨(R (R Z2344 u110 110) u125 125),Z6862,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,Z7591,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4949 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5693,Z1848,Z1848⟩,⟨Z2637,(R Z6999 u116 116),Z2637,Z2637⟩,Z3752⟩⟩,⟨⟨⟨Z194,(R Z4248 u86 86),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z5290 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,(R Z5845 u112 112),Z2059,Z2059⟩,⟨Z2897,Z7216,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),(R Z4414 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1409 20),(R Z5413 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2236,(R Z6791 u116 116),Z2236,Z2236⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩,⟨⟨Z623,(R Z4659 u112 112),Z623,Z623⟩,⟨Z1755,(R Z5557 u93 93),Z1755,Z1755⟩,⟨(R u127 Z2446 127),Z6885,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3595,(R Z7665 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4996 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1885,(R Z5732 u112 112),Z1885,Z1885⟩,⟨Z2667,Z7054,Z2667,Z2667⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z921 20),(R Z5009 u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1900,Z5741,Z1900,Z1900⟩,⟨Z2672,Z7062,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4259 u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5296 u86 86) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,Z5855,Z2075,Z2075⟩,⟨(R (R Z2928 u118 118) u128 128),Z7227,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,(R Z5425 u93 93),Z1458,Z1458⟩,⟨Z2241,Z6798,Z2241,Z2241⟩,⟨Z3373,(R Z7488 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4665 u112 112),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1760,(R Z5564 u93 93),Z1760,Z1760⟩,⟨(R u64 Z2464 64),Z6890,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3613,Z7723,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R (R Z5029 u78 78) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5769 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z7082,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4292 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5352 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7295,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R u127 Z1597 127),Z5465,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u12 Z2257 12),Z6815,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3433,(R Z7510 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3672,(R Z7774 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4060 u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),(R (R Z5198 u86 86) u90 90),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u7 Z1992 7),(R Z5797 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z7132,Z2826,Z2826⟩⟩,⟨⟨Z334,Z4331,Z334,Z334⟩,⟨Z1365,(R Z5376 u90 90),Z1365,Z1365⟩,⟨(R (R Z2185 u110 110) u122 122),Z6753,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z7339,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4584,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1669 1),(R Z5488 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2295,Z6843,Z2295,Z2295⟩,⟨Z3500,(R Z7562 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4935 u78 78) u86 86),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1830,(R Z5680 u112 112),Z1830,Z1830⟩,⟨Z2616,Z6955,Z2616,Z2616⟩,⟨Z3716,(R Z7835 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4104 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5252 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,Z5826,Z2041,Z2041⟩,⟨(R u127 Z2866 127),Z7178,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4383 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R (R Z5397 u90 90) u112 112),Z1391,Z1391⟩,⟨Z2221,Z6774,Z2221,Z2221⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7413,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z4639,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1734,(R Z5526 u93 93),Z1734,Z1734⟩,⟨Z2402,(R Z6867 u116 116),Z2402,Z2402⟩,⟨Z3566,Z7596,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4959 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z5699,Z1857,Z1857⟩,⟨Z2655,Z7037,Z2655,Z2655⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3822,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5014 u78 78) u112 112),Z943,Z943⟩,⟨Z1919,Z5755,Z1919,Z1919⟩,⟨(R u20 Z2676 20),Z7068,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z247,(R Z4268 u90 90),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5310 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u112 112),Z5866,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2940 57),(R Z7255 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4485 u112 112),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5444,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2245,Z6802,Z2245,Z2245⟩,⟨Z3380,Z7492,Z3380,Z3380⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨Z1764,(R (R Z5569 u93 93) u112 112),Z1764,Z1764⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3635,(R Z7732 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),(R (R Z5036 u78 78) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1963,Z5777,Z1963,Z1963⟩,⟨(R (R Z2744 u54 54) u61 61),Z7090,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4298 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5356 u90 90) u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2131,Z6739,Z2131,Z2131⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4555,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5470,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u12 Z2261 12),Z6822,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z5665 u112 112),Z1818,Z1818⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6930 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,(R Z7801 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4068 u78 78) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5215 u86 86) u112 112),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,(R Z7150 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),Z4339,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5380 u90 90),Z1375,Z1375⟩,⟨Z2189,Z6758,Z2189,Z2189⟩,⟨(R u64 Z3088 64),(R Z7375 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4594 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1694 65),(R Z5492 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6854 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3509,Z7578,Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z4942 u78 78) u90 90),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1834,Z5684,Z1834,Z1834⟩,⟨Z2623,Z6965,Z2623,Z2623⟩,⟨Z3733,(R Z7846 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4192 u86 86) u90 90),Z180,Z180⟩,⟨(R u7 Z1137 7),(R Z5269 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2051,Z5835,Z2051,Z2051⟩,⟨Z2878,Z7192,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4393 u93 93) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1396 20),(R (R Z5401 u90 90) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2226,Z6780,Z2226,Z2226⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7442 u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4650 u112 112),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1743,(R Z5530 u93 93),Z1743,Z1743⟩,⟨(R Z2425 u63 63),Z6874,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3572,(R Z7625 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R Z4967 u78 78) u93 93),Z864,Z864⟩,⟨(R Z1867 u116 116),Z5705,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5018 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z5759,Z1923,Z1923⟩,⟨Z2680,Z7072,Z2680,Z2680⟩⟩,⟨⟨Z270,(R Z4276 u90 90),Z270,Z270⟩,⟨(R u20 Z1189 20),(R (R Z5320 u90 90) u112 112),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7270 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4490,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1564,Z5448,Z1564,Z1564⟩,⟨(R u12 Z2249 12),Z6807,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4686,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1787,(R Z5582 u93 93),Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7746 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z984 20),(R (R Z5040 u78 78) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5786,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,Z7097,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z4307 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5360 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6743,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7309,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z531,(R Z4562 u112 112),Z531,Z531⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5475,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2276,Z6831,Z2276,Z2276⟩,⟨Z3449,Z7523,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4922 u78 78) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨(R (R Z2586 u54 54) u58 58),Z6937,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3694,Z7809,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z88,(R Z4084 u78 78),Z88,Z88⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5225 u86 86) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2013 71),Z5812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2853 127),Z7158,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4344 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R Z5386 u90 90),Z1379,Z1379⟩,⟨Z2204,(R Z6762 u116 116),Z2204,Z2204⟩,⟨Z3107,Z7398,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z556 12),Z4600,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2334,Z6859,Z2334,Z2334⟩,⟨Z3524,Z7588,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4946 u78 78) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,(R Z5689 u112 112),Z1838,Z1838⟩,⟨Z2632,Z6978,Z2632,Z2632⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4227 u86 86) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5278 u86 86) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,(R Z5841 u112 112),Z2055,Z2055⟩,⟨Z2888,Z7207,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1403 20),(R Z5409 u90 90),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2233,Z6786,Z2233,Z2233⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z609,(R Z4655 u112 112),Z609,Z609⟩,⟨Z1750,(R (R Z5544 u93 93) u112 112),Z1750,Z1750⟩,⟨(R u127 Z2441 127),(R Z6881 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,Z7633,Z3591,Z3591⟩⟩,⟨⟨Z882,(R Z4992 u78 78),Z882,Z882⟩,⟨Z1871,Z5721,Z1871,Z1871⟩,⟨(R Z2663 u116 116),Z7049,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z972 20),(R Z5024 u78 78),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,Z5764,Z1931,Z1931⟩,⟨(R u20 Z2684 20),Z7077,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4283 u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u96 Z1228 96),(R Z5325 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2115 121),(R Z6729 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7287,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4500,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1584 96),Z5452,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,⟨Z3425,Z7502,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4696,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,Z5655,Z1793,Z1793⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7753,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z988 20),(R Z5052 u78 78),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u7 Z1984 7),Z5792,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7108,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1349,(R Z5370 u90 90),Z1349,Z1349⟩,⟨Z2166,Z6749,Z2166,Z2166⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7322,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4575,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5481 u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6837 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3458,(R Z7537 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4930 u78 78) u86 86) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,Z5675,Z1826,Z1826⟩,⟨(R (R Z2610 u116 116) u122 122),Z6946,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3710,(R Z7817 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5248 u86 86),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5819 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2860 127),(R Z7165 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5391 u90 90),Z1387,Z1387⟩,⟨Z2213,Z6766,Z2213,Z2213⟩,⟨(R (R Z3121 u116 116) u122 122),Z7403,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z560 12),Z4616,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1723,(R Z5522 u93 93),Z1723,Z1723⟩,⟨(R (R Z2345 u110 110) u125 125),Z6863,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,Z7592,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4950 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,Z5694,Z1849,Z1849⟩,⟨Z2638,Z7012,Z2638,Z2638⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5292 u86 86) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,(R Z5847 u112 112),Z2062,Z2062⟩,⟨(R Z2901 u54 54),Z7217,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4415 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1410 12),(R Z5415 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2237,Z6793,Z2237,Z2237⟩,⟨Z3337,(R Z7472 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4660 u112 112),Z625,Z625⟩,⟨Z1756,(R (R Z5559 u93 93) u112 112),Z1756,Z1756⟩,⟨(R Z2449 u112 112),Z6886,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3596,Z7669,Z3596,Z3596⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4997 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5733 u112 112),Z1893,Z1893⟩,⟨Z2668,Z7055,Z2668,Z2668⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30737 ok30737)
