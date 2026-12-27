import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s39720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 720658406167543830) (lf 90117)) (node (lf 10671579287) (lf 981868287690801176) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 720652908340805640) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3187075) (lf 909811792090546202) (lf 95118293082253)) (node (lf 129204227498147) (lf 7379508363183486566428) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 954873079682203720) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 130849265975304) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 900819990092513334) (lf 111055640854564) (lf 1220629)) (node (lf 12550824083) (lf 963864884029161516) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 1117012562409291866) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023615) (lf 675616915825278988) (lf 2023615) (lf 2023615))) (node (node (lf 88520954929301) (lf 1035951068658057312) (lf 130849266401328) (lf 88520954929301)) (node (lf 35738356244511) (lf 954862084565925940) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426767385) (lf 1103486372645683226) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 7231799298206673846292) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3408215) (lf 82466593619990) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 8265060162915189489688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 954875276826345536) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911047) (lf 765693303332175880) (lf 16040911047) (lf 16040911047))) (node (node (lf 385035) (lf 83567178874891) (lf 84668301312026) (lf 385035)) (node (lf 1351106279510458404) (lf 1026906483658850332) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 9150620998433449492552) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 107756703318024) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 109960223064128) (lf 93464394285094) (lf 117110136283283)) (node (lf 65425170161703) (lf 8265096202707324796972) (lf 65425170161703) (lf 65425170161703)) (node (lf 8043744303020015894674) (lf 134700240912392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3482023) (lf 7305631306099873546252) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 6715317487938654404632) (lf 936856480538820676) (lf 102814874558611)) (node (lf 4362592305) (lf 837769593765707830) (lf 4362592305) (lf 4362592305)) (node (lf 15101305051) (lf 16442064932) (lf 15101305051) (lf 15101305051)) (node (lf 3326251) (lf 8781343814799604269076) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 936831191234248726) (lf 4630814725)) (node (lf 1335331) (lf 8634040080386325397528) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 1026938369496236096) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 909809593067159560) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354318982) (lf 1008892087498440732) (lf 891800691847495712) (lf 927837191354318982)) (node (lf 7449485359) (lf 8412679153700431380508) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 9150548947436481200212) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 909835981346619400) (lf 2007269) (lf 2007269))) (node (node (lf 47830836387863) (lf 136347495432203) (lf 130849266401318) (lf 47830836387863)) (node (lf 2039989) (lf 9150611975841031946284) (lf 2039989) (lf 2039989)) (node (lf 9003002017000365523092) (lf 1103469879031496716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 7305676342096147333132) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 7379472332187444281368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 1843359) (lf 134701583302698) (lf 1843359) (lf 1843359)) (node (lf 3522869) (lf 7674611227969055965204) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143287027277830) (lf 3342703) (lf 6272613645666841002010) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 8634112137980363456536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1035953265466703936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 87963480621064) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 114359947894924) (lf 1008900880973791243) (lf 7674728328156437577760) (lf 114359947894924)) (node (lf 11215908654132681342992) (lf 7822230229749414133804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 8412724221582542372950) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023607) (lf 666609713886167052) (lf 2023607) (lf 2023607))) (node (node (lf 7896026202252887867526) (lf 1008922871206674443) (lf 1071950177185234986) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 1026919677798383668) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603545) (lf 1103490770289606676) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 7453376395475658784780) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 7379517368183718068248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747289283) (lf 1116992771199991862) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709823778976) (lf 1103492972534120516) (lf 123709823778976) (lf 123709823778976)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 7231844335302459260950) (lf 548871)) (node (lf 1302679) (lf 1053925882802470936) (lf 1302679) (lf 1302679)) (node (lf 47834058006599) (lf 9150639005135377612858) (lf 47834058006599) (lf 47834058006599)) (node (lf 195719848542276) (lf 76969035268104) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112710479093893) (lf 83571943604235) (lf 765696602269892634) (lf 112710479093893)) (node (lf 129205167055019) (lf 810733702350274588) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 8634040106774604464200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943791) (lf 111055640772616) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 1035927978913873974) (lf 891820483057057828) (lf 29139004497941)) (node (lf 169328347856932) (lf 1053936877918748716) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933443) (lf 1035951067114553440) (lf 5704933443) (lf 5704933443)) (node (lf 991329) (lf 6272586616372495335436) (lf 991329) (lf 991329))) (node (node (lf 87971199107220) (lf 1117015861950873696) (lf 7453376422963449479230) (lf 87971199107220)) (node (lf 96111964126363120197550110) (lf 963869283820683316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 103972048137830297449857048) (lf 1103512760925143066) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227941) (lf 675621313871790100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3359067) (lf 82469277974550) (lf 1597603)) (node (lf 123705863954589) (lf 9150503878454858579992) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489772093574) (lf 112157702848576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846534) (lf 909808493555515400) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 954846689523597323) (lf 7305793443383040573466) (lf 647215)) (node (lf 103915460059277) (lf 7822320292945868685340) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 9150539935839179931724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 5905973256) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 117656804573248) (lf 114354578391078) (lf 117108257235077)) (node (lf 12819292339) (lf 8043744281021662281772) (lf 12819292339) (lf 12819292339)) (node (lf 48933972254741) (lf 16441982984) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 76969035464716) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615122) (lf 7526974227183351070744) (lf 1071965570348023878) (lf 981871590655615122)) (node (lf 4765294659) (lf 963870381587300406) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 134703730999332) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 7453205263087864905748) (lf 3506477) (lf 3506477)))) (node (node (node (lf 107762072780933) (lf 3457383) (lf 855766398478565398) (lf 107762072780933)) (node (lf 6644097059) (lf 8412697165899917639704) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 1117010363385823296) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 720660604922314760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 837764097751072812) (lf 909815090625429536) (lf 3288473613)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 936859778536783880) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 1053952273028038728) (lf 93464394334250) (lf 47832447049751)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104419557713788998) (lf 1103489670241091596) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293455) (lf 8781415867995595816972) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638235) (lf 8412490000317058220056) (lf 103914654638235) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 963870383332311094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1794207) (lf 134703328297008) (lf 1794207) (lf 1794207)) (node (lf 3522871) (lf 936830091722620948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 614411) (lf 3359091) (lf 7453205266386399789082) (lf 614411)) (node (lf 1400875) (lf 9150638986443679940632) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1117019159478976576) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726117) (lf 891800691847462920) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 94567060602924) (lf 891800693055733792) (lf 1812127763)) (node (lf 1466419) (lf 6863008545114027376684) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1035945569556414550) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1117009264881107028) (lf 891820483057057840) (lf 18143619768341)) (node (lf 846779546229620890) (lf 1116991671687970868) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426882121) (lf 1103512760522489876) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7674755338759085572108) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615890572) (lf 8633895965198249279512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907840344261) (lf 102262098100282) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806307) (lf 1103492972668338246) (lf 6778806307) (lf 6778806307)) (node (lf 3457347) (lf 8781587009179482718228) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 8781370837496880168982) (lf 286739)) (node (lf 35736342749213) (lf 7822320290746845429784) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630687883331) (lf 963880277192015936) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789637) (lf 936825693675814920) (lf 15369789637) (lf 15369789637))) (node (node (lf 918820095555379332) (lf 702645113813434392) (lf 7453250302382673575962) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 819740901605031964) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724082829) (lf 8412697192288196706376) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 93461709930504) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004465157) (lf 900822184887795723) (lf 936857579513495588) (lf 29139004465157)) (node (lf 12685058227) (lf 7896107278036934131756) (lf 12685058227) (lf 12685058227)) (node (lf 14698586323) (lf 1053967664647323748) (lf 14698586323) (lf 14698586323)) (node (lf 794689) (lf 7305604284502109274124) (lf 794689) (lf 794689))) (node (node (lf 50031738724379) (lf 126452897808486) (lf 909831584239665214) (lf 50031738724379)) (node (lf 105015911309471) (lf 1008905280094470196) (lf 105015911309471) (lf 105015911309471)) (node (lf 190221619183642) (lf 1103486373048336416) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7305676347593705472022) (lf 1409359877)) (node (lf 123705863938193) (lf 8412670144302153367576) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 1008922871206674496) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 693636807732150280) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 7674737332057157451802) (lf 1433745)) (node (lf 129753983303820) (lf 9150485866255372320796) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707854109071898083468) (lf 1026932872743518284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 909831583300042760) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 126452897726528) (lf 104459510726694) (lf 117110136283269)) (node (lf 16577388695) (lf 963864885774172204) (lf 16577388695) (lf 16577388695)) (node (lf 1531272257522401300) (lf 134703328296968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293449) (lf 76971719819276) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 8412417942723020161048) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 1035927976698970166) (lf 5570650179) (lf 5570650179)) (node (lf 14832803997) (lf 134701583253542) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 81367081975828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3441003) (lf 882787996242837526) (lf 319495)) (node (lf 29140078338083) (lf 8412724187497681911832) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1053962166686400576) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 84665616777224) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 900814492534374444) (lf 7453250305681208459296) (lf 5435957257)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 9150611997831264501844) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 1071971067906097160) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 954875276826345483) (lf 882798991359115306) (lf 84023517546408279848181766)) (node (lf 1414162721943142426) (lf 8043600170231632674868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134471) (lf 134699570364428) (lf 14430134471) (lf 14430134471)) (node (lf 3195157) (lf 909804095509233676) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230797) (lf 6715425574329711493144) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021443) (lf 8486511180285328752694) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 16442392624) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 855765298966937620) (lf 3473723) (lf 3473723)))) (node (node (node (lf 42334217674757) (lf 3506547) (lf 84665616859162) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 774704902110019612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576194228418) (lf 8043699260418551283784) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906676909) (lf 1071944679626637320) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 98960341893131) (lf 1071944679627096096) (lf 12013707411)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1117010363386036310) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 5682272791614206427148) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233367) (lf 117656804786262) (lf 909835981346619440) (lf 48930482233367)) (node (lf 12685107357) (lf 8265042163909842763828) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769429) (lf 1103486372377247766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 8781587004781436207116) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 8264979098121896673304) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 8486403096093294919738) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 134703731114058) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 6272586621870053474326) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 891795194289356822) (lf 1204357)) (node (lf 53330676293661) (lf 8633977029991542095896) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821732469624815622) (lf 1035937872303685696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808365607) (lf 693635708220506120) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 819738704125280280) (lf 882790193923751962) (lf 139275)) (node (lf 26941055131685) (lf 954848888547180572) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792661942320) (lf 936842186350477320) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980840614172431630340) (lf 963872580610506763) (lf 1071967769371164708) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 8633995055385167888428) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1117019159479058534) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 136347495825415) (lf 7674737355146901635140) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1116991671688364084) (lf 12819292335) (lf 12819292335)) (node (lf 14698569931) (lf 134700912541728) (lf 14698569931) (lf 14698569931)) (node (lf 3195179) (lf 7305604288900155785236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 8781415873493153955862) (lf 2483134469)) (node (lf 1008894837821505688) (lf 9150539907251877609496) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 48933166964745) (lf 116555749425216) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 82466593488904) (lf 2040037) (lf 2040037))) (node (node (lf 1695879) (lf 810733703893778460) (lf 8781559990880253329434) (lf 1695879)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 909834881834975240) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 9060614208) (lf 108857557303334) (lf 7822230218758660702340)) (node (lf 1499289) (lf 1008900882047959084) (lf 1499289) (lf 1499289)) (node (lf 121510330671253) (lf 16442392584) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 936825693676027916) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 900819988549009462) (lf 13624713411) (lf 13624713411)) (node (lf 1843419) (lf 134703462531110) (lf 1843419) (lf 1843419)) (node (lf 3391797) (lf 909808493555662868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 7674755344256643710998) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 8486529178191163850776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 1035951066443415616) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 936833390257324040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 82209907429036952849055752) (lf 963864887317676076) (lf 7305766425083811184672) (lf 82209907429036952849055752)) (node (lf 62125695688749) (lf 9150638988642703196188) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 9150639019429028773972) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 5903624713299868942348) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 963886877550231636) (lf 7674755355251759988778) (lf 118209782161559)) (node (lf 103916399583387) (lf 954862082686713908) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108003719927611542) (lf 134700106825748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211543) (lf 7453340366678639755276) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 8412526029114077249560) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 1103492972131467326) (lf 15101305041) (lf 15101305041)) (node (lf 3211583) (lf 882786896731209748) (lf 3211583) (lf 3211583)))) (node (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 765696601867206682) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 8486276978811053899804) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 108856349065224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 98963563118603) (lf 909820588183601188) (lf 14161207443)) (node (lf 12550856883) (lf 7896044227642150830124) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 9150612001129799385178) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 675616913140924428) (lf 1810621) (lf 1810621))) (node (node (lf 48929945329673) (lf 1053962166686400523) (lf 111056580591664) (lf 48929945329673)) (node (lf 851282596235411612) (lf 7896161325630509187124) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 66526426865689) (lf 1103469879971020826) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522845) (lf 675621310382129172) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 900803493190172696) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 954865383100809274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 134706147213400) (lf 15772475619) (lf 15772475619)) (node (lf 3408201) (lf 7453178242589612261398) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 720658406301761558) (lf 155653)) (node (lf 12819095707) (lf 1008889885857677336) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 76968229961736) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3219847) (lf 936833390257422362) (lf 112710479126669)) (node (lf 129205167038635) (lf 7896017197248293535772) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 9150539933640156676168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503516619794991923246) (lf 3221536776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 15944596496403) (lf 954863182198259723) (lf 5905973284) (lf 15944596496403)) (node (lf 6863008549520194945170) (lf 981879282807078956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 1958079) (lf 8781325796003048243212) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 1053965465221333003) (lf 7305793463174249873470) (lf 10268893333)) (node (lf 35738356211743) (lf 9150539922645040398388) (lf 35738356211743) (lf 35738356211743)) (node (lf 103971162662587912732344344) (lf 1103489671180615706) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326241) (lf 7305586274501646270484) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3424599) (lf 891795194289373206) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 8412634115505134338072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7896134315035445444742) (lf 963882476215304256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 81367081844744) (lf 16577781959) (lf 16577781959))) (node (node (lf 647179) (lf 900803497418096664) (lf 1071941381091885082) (lf 647179)) (node (lf 1351106279510458380) (lf 1035913683047809052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793800333) (lf 1053952271484534856) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 108856349163528) (lf 811059) (lf 811059))) (node (node (lf 86321931657349) (lf 112155286831115) (lf 1071950177184858150) (lf 86321931657349)) (node (lf 65424633159703) (lf 8412670155297269645356) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 134700509380616) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 7453205258689818394636) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 6862891440528599253016) (lf 1071964470836396100) (lf 120409073885339)) (node (lf 4362592289) (lf 9150422830154240180278) (lf 4362592289) (lf 4362592289)) (node (lf 14832853205) (lf 134702925594660) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 7010483405318030360596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 82469278056470) (lf 10000375941)) (node (lf 2617548835) (lf 963853890657894424) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 1035945568885194816) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076801067) (lf 936831191234035720) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 85769423388683) (lf 909815090625413152) (lf 1187857)) (node (lf 3154468903) (lf 963856089681149980) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8265123246295321624660) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 936857579513495560) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 954873081225707592) (lf 891806189405732906) (lf 47832447000599)) (node (lf 2039961) (lf 8634112148975479734316) (lf 2039961) (lf 2039961)) (node (lf 1098999269653250196) (lf 134699569938444) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305586188) (lf 7822194189957278826520) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 954863184077553718) (lf 15235342531) (lf 15235342531)) (node (lf 14698602703) (lf 1103489672254357546) (lf 14698602703) (lf 14698602703)) (node (lf 3359031) (lf 765693306419363860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106507) (lf 3408241) (lf 7010483408616565243930) (lf 106507)) (node (lf 10847144907794593103878) (lf 1035911484695953432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 125351842578496) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458493610) (lf 87964151709704) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 882793493800976416) (lf 1204243)) (node (lf 11216124826914795126800) (lf 7896017206044386557996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 1008923971792142422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 7010429357724455305228) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 1053958868151468043) (lf 891817184522125360) (lf 7896026205551489900678)) (node (lf 855787295844221098) (lf 1035926877187342388) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287348809) (lf 1103492969312894996) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408153) (lf 7674737324360576057356) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939732) (lf 7822239225953552613400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840311491) (lf 900822184887844922) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1103496271069052996) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 909808494495481876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7305631311597431685142) (lf 155659)) (node (lf 1564831) (lf 83570400428056) (lf 1564831) (lf 1564831)) (node (lf 56630151028807) (lf 1116994970223247418) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542244) (lf 882782497342062600) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552835717) (lf 94567060045835) (lf 7010528444612839030810) (lf 112711552835717)) (node (lf 129205167022243) (lf 9150395794262824747036) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 963880278936961096) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 114354578309128) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 100064618741814) (lf 909834881834975268) (lf 46731190542357)) (node (lf 169328347856916) (lf 94565516705836) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 1053965465624068192) (lf 6107619411) (lf 6107619411)) (node (lf 991297) (lf 693631311650439180) (lf 991297) (lf 991297))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 7674737351848366751806) (lf 1269787)) (node (lf 11732417495893935570974) (lf 9150548929844295155764) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1794139) (lf 134700912115744) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 8781325800401094754324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873787397950718084) (lf 3391835) (lf 1071939182068547606) (lf 873787397950718084)) (node (lf 123705863954585) (lf 7896161310237346398232) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466157489704943750) (lf 1117004865827602496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999717) (lf 936830091722391560) (lf 16711999717) (lf 16711999717))) (node (node (lf 81605370723245044590002182) (lf 963853892201398296) (lf 882790195266093082) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 7896107269240841109532) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 963882477960216652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 130849266073608) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 119852807749643) (lf 5905973286) (lf 99516339626117)) (node (lf 12282388631) (lf 8265105209906579554348) (lf 12282388631) (lf 12282388631)) (node (lf 1531272257522516036) (lf 134701583253512) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 855760899175383052) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952629915) (lf 7822122132363240767512) (lf 936859779073704010) (lf 981886983952629915)) (node (lf 5033730115) (lf 981884780365217846) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 134704133701668) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7674566191972782178324) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3539303) (lf 7305793441184017317910) (lf 1105927)) (node (lf 12013887651) (lf 8486484142194890063896) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1008926169741606976) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545428901930) (lf 84664811470856) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 936836688792305696) (lf 5435957261)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 1695947) (lf 1008922872280514644) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 111056580591624) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 109960223391816) (lf 7453340383171314171946) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 1116987273641852972) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104419557713788950) (lf 1103490769752735756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 855760899175481356) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 8486276976612030644248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 9150548930943806783542) (lf 1613893) (lf 1613893)) (node (lf 1761487) (lf 134703462531120) (lf 1761487) (lf 1761487)) (node (lf 3359035) (lf 81369766428692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3391859) (lf 7674566195271317061658) (lf 1155085)) (node (lf 32438747504683) (lf 1116976278525575192) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509461699) (lf 128650377510976) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726093) (lf 909815090625380360) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570256915) (lf 94565516541963) (lf 7674755349754201849888) (lf 5570256915)) (node (lf 3691421747) (lf 819749694476828716) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 9150621006130030886998) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 7674512144379207122956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13745439023113) (lf 981902375571374166) (lf 909834881834975280) (lf 13745439023113)) (node (lf 855786745484361882) (lf 7822320306140008218676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48934106505241) (lf 1103469879702585366) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 909804096448970764) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 819738702581776408) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1116994970222854202) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1103496271203270726) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 5903651740395191353366) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 82465922514966) (lf 548899)) (node (lf 53330676293663) (lf 7896107267041817853976) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687948871) (lf 981894675969933376) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 76971719622664) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 774702707851493400) (lf 7674611231267590848538) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 9150404801462079504412) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793849541) (lf 981894677446475848) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 882798990016725000) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 954865384644313146) (lf 108857557303332) (lf 46732801187861)) (node (lf 12148170901) (lf 8043681230626878980140) (lf 12148170901) (lf 12148170901)) (node (lf 14295916739) (lf 9150639028225121796196) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7453178237092054122508) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 126451354222603) (lf 936853182003937342) (lf 50031738740763)) (node (lf 12819325111) (lf 9150593965840568942644) (lf 12819325111) (lf 12819325111)) (node (lf 190221619118106) (lf 1103489671583268896) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309863) (lf 693635709696950292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 123705863905425) (lf 8486457120597125791768) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 1026937269984591936) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 720658405899026440) (lf 2040039) (lf 2040039))) (node (node (lf 1695889) (lf 83571944325144) (lf 891797394520850458) (lf 1695889)) (node (lf 1062952877763674252) (lf 7896125283639350624284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 936853181466918920) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 126450682822667) (lf 891820483057057830) (lf 6641530511650192507012)) (node (lf 1107989974220161174) (lf 9150548925446248644652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510330785989) (lf 134703462531080) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326217) (lf 765688905285812236) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 8486204919017992585240) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 1053942375476887606) (lf 6644392003) (lf 6644392003)) (node (lf 14832738461) (lf 16442064934) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 909808493555646484) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3457387) (lf 7453376400973216923670) (lf 581639)) (node (lf 29140078338053) (lf 8486511163792654336024) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 119854284357696) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900334283) (lf 882790193923571720) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3288604689) (lf 900814488306286603) (lf 891800691847594016) (lf 3288604689)) (node (lf 16040583343) (lf 1026906484464451612) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 1035944470044786772) (lf 1958095) (lf 1958095)) (node (lf 7986667575) (lf 130849266401288) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 981896874993221643) (lf 7453376411968333201450) (lf 84023517546408279781031942)) (node (lf 105016045559987) (lf 819754095744565300) (lf 105016045559987) (lf 105016045559987)) (node (lf 14430134423) (lf 1103512759985618956) (lf 14430134423) (lf 14430134423)) (node (lf 3227925) (lf 936825693676109836) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 810731500105793560) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 1008906379606097974) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 134706147213360) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 7305793440084505690132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 891797393312612378) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398221003) (lf 8412634141893413404744) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906480301) (lf 93461307228168) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 900818890580885556) (lf 111055640772644) (lf 14161191059)) (node (lf 12550840499) (lf 8412535047308448284716) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 8412724223781565628506) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 675616912335618060) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346057) (lf 1117010364392734806) (lf 936857579513495600) (lf 48929945346057)) (node (lf 12685058221) (lf 900818889037381684) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332377) (lf 1103490770423824406) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440925) (lf 1071933684510818316) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 8486340027006813945880) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 900822187572265018) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1103512764146368586) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 693636809208578070) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 909809593067274262) (lf 1335429)) (node (lf 53330676293657) (lf 900803495874592792) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768226848774) (lf 1053952271081603136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 720657306387382280) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 837753102634795032) (lf 891797393312710682) (lf 253969)) (node (lf 26941055131661) (lf 963856087936139292) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1026930673720262728) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 93464394285064) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 981886979388424203) (lf 114355115524132) (lf 117108257235091)) (node (lf 34638307680295) (lf 9150503889449974857772) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 1117021358502314090) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 6272613637970259607564) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957988797898440714) (lf 136348502524016) (lf 891820484265033796) (lf 85232590957988797898440714)) (node (lf 12819292319) (lf 837769590544482358) (lf 12819292319) (lf 12819292319)) (node (lf 14698569883) (lf 1103512761327796256) (lf 14698569883) (lf 14698569883)) (node (lf 3244331) (lf 7453178241490100633620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 882787994900496406) (lf 4630618117)) (node (lf 1008894837821505680) (lf 8043744270026546003992) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852101) (lf 1117009263874179136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876169) (lf 855766396733407240) (lf 1876169) (lf 1876169))) (node (node (lf 1433759) (lf 85766202163211) (lf 936833390794637338) (lf 1433759)) (node (lf 3288719403) (lf 954848890426392604) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 936856480001851400) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 7516717067) (lf 936859778536783910) (lf 7822230220957683957892)) (node (lf 2039991) (lf 9150593961442522431532) (lf 2039991) (lf 2039991)) (node (lf 1098999269653364932) (lf 134706147213320) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260685) (lf 76971719835660) (lf 3260685) (lf 3260685))) (node (node (lf 10477894764999764770828) (lf 6641602569237720039448) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 9150485880549023481910) (lf 14161584323) (lf 14161584323)) (node (lf 15101288607) (lf 134704133701670) (lf 15101288607) (lf 15101288607)) (node (lf 3424565) (lf 81369766346772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 909809594007109654) (lf 79791760533807327459983364)) (node (lf 10773348923200854310916) (lf 8634103130781108699160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1053965465221333056) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 84668301131784) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 963864884028997643) (lf 7453340377673756033056) (lf 10805715085)) (node (lf 35737416605713) (lf 1116978477548830748) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 1117009263874408532) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 666609713080860684) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 963886874261880843) (lf 909820589123387434) (lf 100615985488019)) (node (lf 105015911276715) (lf 963869282075672628) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 134700106907668) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 855760900920426508) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 8486313005409049673752) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 9150620988537844842550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 134702925807678) (lf 15101304993) (lf 15101304993)) (node (lf 3244351) (lf 7453376399873705295892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 84665616875546) (lf 81000834017453136398098442)) (node (lf 102816082665643) (lf 9150359765465805717532) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 8043735289215570313288) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 111055640756232) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 93464394285092) (lf 12013756563)) (node (lf 12282388643) (lf 9150422824656682041388) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1035947768579670106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134156258083004) (lf 7305586270103599759372) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48930482233353) (lf 119854284357643) (lf 1071967769371164720) (lf 48930482233353)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 134700509462554) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 675621310516346900) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 918817891968090136) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 9150539925943575281722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 666609712007053320) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7674539171474529533974) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 720658406972850198) (lf 286725)) (node (lf 1302683) (lf 1026904284635594776) (lf 1302683) (lf 1302683)) (node (lf 43435608825923) (lf 9150593969139103825978) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876069) (lf 76968364179464) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3416479) (lf 84668301230106) (lf 112711552868493)) (node (lf 102816082649251) (lf 8412526031313100505116) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 8043744296414825070664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943847) (lf 107756703236104) (lf 16040943847) (lf 16040943847))) (node (node (lf 29138736029715) (lf 1008906381149601846) (lf 891817184522125348) (lf 29138736029715)) (node (lf 1482805) (lf 1008900880973955116) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1026943867859796064) (lf 5839167571) (lf 5839167571)) (node (lf 16510730430) (lf 693631310845132812) (lf 16510730430) (lf 16510730430))) (node (node (lf 10805780631) (lf 123154362925152) (lf 7453367415764194721854) (lf 10805780631)) (node (lf 34638576148527) (lf 8043744285419708792884) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048106303450790821912) (lf 1103490770692259866) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178789) (lf 7453160227091591118868) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3277145) (lf 909809593067290646) (lf 1335443)) (node (lf 87046201075363972785569808) (lf 8486421091800106762264) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8486430125394151096454) (lf 1008918473160097856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 882786895388639240) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 918817895927611416) (lf 7453340374375221149722) (lf 385055)) (node (lf 1351104630041640972) (lf 85769423683612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 1117002666804641864) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 111055640854536) (lf 679987) (lf 679987))) (node (node (lf 99516339658901) (lf 116557292929088) (lf 108856349163558) (lf 99516339658901)) (node (lf 11437512784544503578662) (lf 954857686519414828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972369477) (lf 134700912082952) (lf 48933972369477) (lf 48933972369477)) (node (lf 3547567) (lf 7674566187574735667212) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 702645109048705048) (lf 909835982286176326) (lf 120409073868947)) (node (lf 4362477601) (lf 900819985864589366) (lf 4362477601) (lf 4362477601)) (node (lf 14832853197) (lf 134703328296996) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 7231844334202947633172) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 1071939182068629526) (lf 13221601413)) (node (lf 2885984291) (lf 9150548914451132366872) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 1053959967663112256) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076604459) (lf 82469277843464) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 87966836097056) (lf 1140957193)) (node (lf 4228243499) (lf 9150548916650155622428) (lf 4228243499) (lf 4228243499)) (node (lf 1712335) (lf 981901274516242516) (lf 1712335) (lf 1712335)) (node (lf 2007221) (lf 108857557303304) (lf 2007221) (lf 2007221))) (node (node (lf 30238650327059) (lf 963880280480464968) (lf 909820588183650346) (lf 30238650327059)) (node (lf 136351657132184) (lf 1035922479812231212) (lf 136351657132184) (lf 136351657132184)) (node (lf 1761367) (lf 134699569954828) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7674611223571009454092) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 7895981166252251250712) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 9150539923744552026166) (lf 14161633475) (lf 14161633475)) (node (lf 1794263) (lf 134701583630378) (lf 1794263) (lf 1794263)) (node (lf 3408183) (lf 8781415872393642328084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 221195) (lf 3457393) (lf 7231844337501482516506) (lf 221195)) (node (lf 10847144912193109417990) (lf 9150620972045170425880) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 1117018059967332416) (lf 129206509478091) (lf 129206509478091)) (node (lf 1062978719843958954) (lf 855771894291628040) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 7453376406470775062560) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 810742498443296812) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901283135817486237712) (lf 9150593984532266614870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 116557293158484) (lf 909831583300042800) (lf 7896026205551422750854)) (node (lf 855787295844221082) (lf 1053941275965259828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 1103496267847827476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522841) (lf 891789697939456012) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939724) (lf 7896026202248525037592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182403) (lf 963872580610555962) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 134703328460868) (lf 6913040483) (lf 6913040483)) (node (lf 3391811) (lf 8781559987581718446100) (lf 3391811) (lf 3391811))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 7453205264187376533526) (lf 286731)) (node (lf 1318945) (lf 1116976278525181976) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 918844280247222336) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 891789696731021320) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 100064618266635) (lf 7231889373497756303386) (lf 112711552966797)) (node (lf 837765199746654370) (lf 7822239228152575868956) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121510062301387) (lf 9150548940839411433544) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 5905891336) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029701) (lf 100063074762763) (lf 107758045659172) (lf 29138736029701)) (node (lf 1387137825643986964) (lf 1116987273641459756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151171) (lf 1117015860944175200) (lf 5839151171) (lf 5839151171)) (node (lf 925793) (lf 7010456379322219577356) (lf 925793) (lf 925793))) (node (node (lf 50029859676187) (lf 125353386180708) (lf 891817185730150462) (lf 50029859676187)) (node (lf 11732417495893935505438) (lf 981883682330198068) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 50033349713947) (lf 134700912132128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 693635708891643924) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3440987) (lf 765694403246637078) (lf 1089541)) (node (lf 88521223381137) (lf 8043735262827291246616) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646665) (lf 963886874261880896) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 81369766199304) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 8781532969282489057306) (lf 1187975)) (node (lf 103365704237196) (lf 8265042150715703230492) (lf 103365704237196) (lf 103365704237196)) (node (lf 8707854109071898132620) (lf 9150548943038434689100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 882809985133166600) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 123151745286155) (lf 130849266073638) (lf 117108525670533)) (node (lf 12819292311) (lf 8412679162496524402732) (lf 12819292311) (lf 12819292311)) (node (lf 1531272257522515988) (lf 16442064904) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227913) (lf 891789696731217932) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 7895909108658213191704) (lf 1071971067906162768) (lf 981886983818403986)) (node (lf 5570601027) (lf 1008906378532094006) (lf 5570601027) (lf 5570601027)) (node (lf 15101304989) (lf 16442392612) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 720657310145576980) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3359083) (lf 7453367393773962166294) (lf 73735)) (node (lf 15235113123) (lf 981868289167409176) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 1026940568519524416) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 84664945688584) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 94567060209708) (lf 87966836113440) (lf 2214731785)) (node (lf 7449600047) (lf 1008892085954936860) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1071967769371164680) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 109958679560203) (lf 7305793452179133595690) (lf 84023517438318590189256710)) (node (lf 1414164371814629418) (lf 7379517383576880857140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511405016791359471638) (lf 1103492968776024076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440913) (lf 882782497342357516) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186389) (lf 774702706307989528) (lf 103914386186389) (lf 103914386186389)) (node (lf 42336097181763) (lf 981884781841825846) (lf 42336097181763) (lf 42336097181763)) (node (lf 1761439) (lf 134703730999344) (lf 1761439) (lf 1761439)) (node (lf 3391803) (lf 1071938082557001748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42333143965709) (lf 3424627) (lf 720660608680460314) (lf 42333143965709)) (node (lf 32438613270563) (lf 6641602571436743295004) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314768067) (lf 1117021358502264896) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 936836688792256520) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 909815091565248544) (lf 10134659219)) (node (lf 3959857203) (lf 7896026213243641315372) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 1053959968065929302) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 666609716570521612) (lf 2040055) (lf 2040055))) (node (node (lf 48929945346069) (lf 1008923973335646294) (lf 936856480001851440) (lf 48929945346069)) (node (lf 12685107381) (lf 7896107282434980642868) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882073) (lf 134700241027094) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 8781559983183671934988) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 8265042167208377647162) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024067) (lf 134703462678598) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 693636808403271702) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 765694402843934742) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 8265042148516679974936) (lf 35736342732825) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 1008916274136809536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 1071933684510195720) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918828892453732493) (lf 774702701744422923) (lf 765696604954247194) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 8264979100320919928860) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871749) (lf 9150566955237920948296) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 891806189405683720) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83417800140907063963435012) (lf 954865381221548043) (lf 936859778536783908) (lf 83417800140907063963435012)) (node (lf 12685058197) (lf 900814490990870572) (lf 12685058197) (lf 12685058197)) (node (lf 14295916691) (lf 1117018059967430756) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7674539165976971395084) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 128651921064042) (lf 1071961172301512766) (lf 50031738707987)) (node (lf 12819325103) (lf 1053941276368257076) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 1103490771094913056) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 7010456383720266088468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7674611229068567592982) (lf 4630585349)) (node (lf 725166411895472272) (lf 8634031073187070640152) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 48933703852103) (lf 1035944469373550656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 82465788182536) (lf 1892553) (lf 1892553))) (node (node (lf 1302663) (lf 83570400100363) (lf 7674755346455666966554) (lf 1302663)) (node (lf 1062952877763674252) (lf 9150503880653881835548) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465227) (lf 9150639015030982262860) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 104459510726664) (lf 2023603) (lf 2023603))) (node (node (lf 7822122132367603810436) (lf 128651921014848) (lf 107758045659174) (lf 7822122132367603810436)) (node (lf 1499317) (lf 981879284283686956) (lf 1499317) (lf 1499317)) (node (lf 121510330785941) (lf 134703730999304) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178765) (lf 891789696731234316) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 8633778871607937433624) (lf 18143888236557) (lf 18143888236557)) (node (lf 97322144410151951708749891) (lf 100063074844726) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101288663) (lf 134702925594662) (lf 15101288663) (lf 15101288663)) (node (lf 3309873) (lf 81369766330388) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3506539) (lf 7674737329858134196246) (lf 1237127)) (node (lf 55528894341157) (lf 1008889886931681304) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1117012562409111616) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 891797393312530440) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5436088337) (lf 954857688062918700) (lf 909815090625511456) (lf 5436088337)) (node (lf 130854635823274) (lf 9150611967044938924060) (lf 130854635823274) (lf 130854635823274)) (node (lf 1712209) (lf 9150621005030519259220) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 100615582834835) (lf 1026932871938015243) (lf 7674737340853250474026) (lf 100615582834835)) (node (lf 105016045559979) (lf 837768491032854580) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577650887) (lf 1103469879568367636) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 76971719917580) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 7379508360984463310872) (lf 103914654638229) (lf 103914654638229)) (node (lf 55530505183301) (lf 9150593966940080570422) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288929) (lf 1103489673596534846) (lf 6510288929) (lf 6510288929)) (node (lf 3522875) (lf 7453367392674450538516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 909811792090529818) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 7895981168451274506268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173263995074) (lf 918844282663174216) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1067481769849749676) (lf 3221520392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403111059) (lf 954862086109429812) (lf 5905891364) (lf 10403111059)) (node (lf 12148170915) (lf 819749697698054188) (lf 12148170915) (lf 12148170915)) (node (lf 123709085524113) (lf 1008926170815397978) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941725) (lf 675616912469835788) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 1008926169741606923) (lf 108857557303344) (lf 18143619751945)) (node (lf 12685058205) (lf 9150485879449511854132) (lf 12685058205) (lf 12685058205)) (node (lf 66526426865737) (lf 1103492969447112726) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693))) (node (node (lf 4228112411) (lf 837753101091291160) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 9150503897146556252218) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 134704133767248) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7010456384819777716246) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 936831191234150422) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 9150485864056349065240) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 109958679560256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 81366276538376) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 837753097467133963) (lf 909811792090628122) (lf 647185)) (node (lf 24741897609229) (lf 981870486714056732) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 9150611991234194735176) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 1071950177184858120) (lf 974931) (lf 974931))) (node (node (lf 99516339626131) (lf 102262098051083) (lf 130849266401316) (lf 99516339626131)) (node (lf 30239992635415) (lf 7896161321232462676012) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 134699569741832) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 7010483400919983849484) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 136347495825419) (lf 8781541999571487998020) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 7379535399074901999670) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14698504347) (lf 16441983012) (lf 14698504347) (lf 14698504347)) (node (lf 3260715) (lf 7674539170375017906196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 891795194289455126) (lf 2483200005)) (node (lf 1008894837821472912) (lf 8265105198911463276568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 981902372551442496) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 882787994900283400) (lf 2040009) (lf 2040009))) (node (node (lf 1695903) (lf 954848891969896476) (lf 8781587012478017601562) (lf 1695903)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8634040113371674230868) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 107758045659144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230220957885309060) (lf 136347495432199) (lf 111056580591654) (lf 7822230220957885309060)) (node (lf 16711606425) (lf 8486529189186280128556) (lf 16711606425) (lf 16711606425)) (node (lf 1098999269653364884) (lf 1103463281961631756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293453) (lf 765688905688498188) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 6715389545532692463640) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 918834387058524214) (lf 15235326147) (lf 15235326147)) (node (lf 1843415) (lf 16442392614) (lf 1843415) (lf 1843415)) (node (lf 3473717) (lf 765693303735009300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 936831191771381782) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 1026904285441196056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 123152819290176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 1071941381091704840) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 855771896036704288) (lf 14026940557)) (node (lf 62126769446957) (lf 6715425585324827770924) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 981902374027870294) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 666609713215078412) (lf 2023655) (lf 2023655))) (node (node (lf 6715326495144419672198) (lf 981901276059746388) (lf 8781559999676346351658) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 981883680853590068) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 1103486372243030036) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 7305793435686459179020) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 810731503327019032) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 1053942375879884854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 1103512763341062206) (lf 15101206689) (lf 15101206689)) (node (lf 3277119) (lf 7674737328758622568468) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 882790193923670042) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 6715425576528734748700) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 8265096218100487585864) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 114354578292744) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 100064618348598) (lf 104457765781540) (lf 14161240211)) (node (lf 12282388627) (lf 900814488306450476) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 1053962167089184858) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023663) (lf 7453160222693544607756) (lf 2023663) (lf 2023663))) (node (node (lf 10330573015638421454868) (lf 1117012563415990362) (lf 114355115524144) (lf 10330573015638421454868)) (node (lf 35738356244535) (lf 8412670159695316156468) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287234073) (lf 134700509478938) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211553) (lf 6272568606372032331796) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 954846689523925016) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 9150548933142830039098) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 675616911396012040) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 693636811892932630) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 7010483406417541988374) (lf 548869)) (node (lf 12819095703) (lf 1035911484024553496) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 9150611983537613340730) (lf 56629748359235) (lf 56629748359235)) (node (lf 55531981545509) (lf 765688905285599240) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 3383707) (lf 1071941381091803162) (lf 95118293049477)) (node (lf 129204361715875) (lf 8486313007608072929308) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495237412451287052) (lf 8265105225299742343240) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 108856349081608) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 1008906378532012043) (lf 909831583300042788) (lf 29139004465171)) (node (lf 29140480991253) (lf 1035922479140831276) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 991345) (lf 693631310979350540) (lf 991345) (lf 991345))) (node (node (lf 10805780629) (lf 123152819290123) (lf 882809986475393086) (lf 10805780629)) (node (lf 34638576148511) (lf 8265105214304626065460) (lf 34638576148511) (lf 34638576148511)) (node (lf 103972048137830297584074776) (lf 1103492969715548186) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195173) (lf 7674521155976508391444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3342681) (lf 936831191234166806) (lf 1597587)) (node (lf 88521357631641) (lf 918817894384107544) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466154191170060422) (lf 1026932871938015296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941383) (lf 891794094777597960) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 954846692946640920) (lf 855768597501820954) (lf 647199)) (node (lf 1351106279510409228) (lf 1116978477548437532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132676) (lf 954875278705459276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666396739890462770) (lf 114354578391048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525703317) (lf 116553870213131) (lf 111055640854566) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369429) (lf 16441966600) (lf 48933972369429) (lf 48933972369429)) (node (lf 3383707) (lf 720652912099065868) (lf 3383707) (lf 3383707))) (node (node (lf 837756402579759250) (lf 7379400274593406222360) (lf 936857580050448454) (lf 837756402579759250)) (node (lf 1597507) (lf 954863182198341686) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 134703462531108) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7305631310497920057364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 7453340372176197894166) (lf 13221666949)) (node (lf 2886000675) (lf 8265123213309972791320) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 117655261069376) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 1071939182068416520) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 810742499986800684) (lf 891800691847512096) (lf 2214731789)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 1071965570347876360) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1008916276754251848) (lf 936842186350526506) (lf 47832446984211)) (node (lf 1531963) (lf 1053936878321745964) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 134699570036748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 765688908372852748) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 8264916047727113371672) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8486466144289054965814) (lf 15235375299) (lf 15235375299)) (node (lf 1794255) (lf 134702925594672) (lf 1794255) (lf 1794255)) (node (lf 3424567) (lf 909808493555744788) (lf 3424567) (lf 3424567)))) (node (node (node (lf 352267) (lf 3482023) (lf 7305631313796454940698) (lf 352267)) (node (lf 88859811120685952352403462) (lf 1053925883205468184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 126451354222656) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 882793492458504200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 1053936879865249836) (lf 7674737335355692335136) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 9150395803058917769260) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 9150611998930776129622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 7305577262904345001996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 116555749425163) (lf 104459510726704) (lf 1253401)) (node (lf 855787295844155546) (lf 98963563216948) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348761) (lf 134700107235348) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162395) (lf 8781541968785162420236) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 8264961083723387158552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747322053) (lf 1008908577555349562) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 1103512763743715396) (lf 7181475939) (lf 7181475939)) (node (lf 3424579) (lf 936830092259754004) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 720658409657204758) (lf 548875)) (node (lf 18144022470681) (lf 7527172385566955733016) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630151012419) (lf 954873077803057216) (lf 56630151012419) (lf 56630151012419)) (node (lf 195719848296484) (lf 909804095508938760) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 774704907479523460) (lf 112159246352395) (lf 7305676349792728727578) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 7896026204447548293148) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 130306155323595) (lf 8265123239698251857992) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 130849265991688) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 102258876825611) (lf 909835981346619428) (lf 46732801155093)) (node (lf 169328347742228) (lf 7822320301741961707564) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430150867) (lf 9150621013826612281444) (lf 14430150867) (lf 14430150867)) (node (lf 925761) (lf 7231817308207136849932) (lf 925761) (lf 925761))) (node (node (lf 50029725442067) (lf 125351842578443) (lf 7674755366246876266558) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 9150566944242804670516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 190221619183690) (lf 134700912214048) (lf 190221619183690) (lf 190221619183690)) (node (lf 3227943) (lf 693635709025861652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3473755) (lf 7231889371298733047830) (lf 872488965)) (node (lf 123705863938201) (lf 8265096191712208519192) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453701) (lf 981901273039798336) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 1071938082556772360) (lf 1892581) (lf 1892581))) (node (node (lf 1302673) (lf 1008889885857349643) (lf 7453376403172240179226) (lf 1302673)) (node (lf 129754989961386) (lf 900805694897848348) (lf 129754989961386) (lf 129754989961386)) (node (lf 8707854107422429315212) (lf 9150593979034708475980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 891817184522125320) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 125351036977163) (lf 909831583300042790) (lf 117110136348821)) (node (lf 16577454263) (lf 8634040091381441675308) (lf 16577454263) (lf 16577454263)) (node (lf 1531270608053633044) (lf 134702925594632) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 909804095509135372) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621714) (lf 8264843990133075312664) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033746499) (lf 1026920777310011446) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 134706147213348) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 765693303332306964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3391851) (lf 7674728322658879438870) (lf 188423)) (node (lf 124256760709283) (lf 9150566928849641881624) (lf 124256760709283) (lf 124256760709283)) (node (lf 114362699792580) (lf 1035947767908483136) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407546245323) (lf 765696601867108360) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 94562295316491) (lf 7305676353091263610912) (lf 3288473609)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 1695943) (lf 1026937270790029396) (lf 1695943) (lf 1695943)) (node (lf 7986798679) (lf 114355115524104) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 1117002667811340360) (lf 7453367404769078444074) (lf 84023517546404981246148614)) (node (lf 1414164371814629402) (lf 7822239241346715402292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104419557713690646) (lf 1103496267310956556) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3178773) (lf 891789696731316236) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 9150359763266782461976) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734143692867) (lf 9150566945342316298294) (lf 46734143692867) (lf 46734143692867)) (node (lf 1008926177661403294) (lf 134704133701680) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3440955) (lf 7453340371076686266388) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217707533) (lf 3473779) (lf 765696601867190298) (lf 42334217707533)) (node (lf 58827831877675) (lf 6715389547731715719196) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 136347495825472) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676941) (lf 87966836064264) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 936836689329520672) (lf 10403094675)) (node (lf 3557187619) (lf 8043600165833586163756) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 9150639020528540401750) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 8781316788803793485836) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 1035945571099918422) (lf 107758045659184) (lf 18143619768329)) (node (lf 12685107373) (lf 8043681235024925491252) (lf 12685107373) (lf 12685107373)) (node (lf 53332287332425) (lf 134700241125398) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 936825694213242892) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 837753097870065688) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 8412616119798322495546) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459523) (lf 1103496271471706186) (lf 7181459523) (lf 7181459523)) (node (lf 3162439) (lf 693636808537489430) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 82466593603606) (lf 1106053)) (node (lf 53328528777241) (lf 8412616101106624823320) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 1026930672914726976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 675621309442588680) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 810731504870522904) (lf 8781415875692177211418) (lf 918828892453707908)) (node (lf 1417261) (lf 900805692213428252) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1008916275210747976) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 909820588183601160) (lf 7583965233) (lf 7583965233))) (node (node (lf 83418980732527781374738436) (lf 963872583899070522) (lf 111056580591652) (lf 83418980732527781374738436)) (node (lf 1098981675319574676) (lf 9150485875051465343020) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698602707) (lf 9150639029324633423974) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 693631314334793740) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 128650377510923) (lf 7453376426261984362564) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 9150639001836842729524) (lf 12819325087) (lf 12819325087)) (node (lf 1558295504352788506) (lf 1103492970118201376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 7231817312605183361044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 765694405930991638) (lf 1409392645)) (node (lf 8264866511433774596240) (lf 954846691403137048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453641) (lf 1053958868151468096) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 765694402843820040) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 909811793030365210) (lf 1433735)) (node (lf 129754989961356) (lf 8412670146501176623132) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465223) (lf 1117004865827897420) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 891820483057057800) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309074) (lf 128649974513675) (lf 936857579513495590) (lf 7822230220957885309074)) (node (lf 16711606453) (lf 9150566939844758159404) (lf 16711606453) (lf 16711606453)) (node (lf 117112149942421) (lf 134704133701640) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 909804095509151756) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 702645112269930520) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1116992771199598646) (lf 13356277955) (lf 13356277955)) (node (lf 15101288655) (lf 134703328296998) (lf 15101288655) (lf 15101288655)) (node (lf 3375413) (lf 1071938082556903444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3539307) (lf 891795195497594902) (lf 1630343)) (node (lf 55528894275589) (lf 9150593950447406153752) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 1026943867054456896) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 909811792090447880) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 87966836195360) (lf 5436219409)) (node (lf 35737416622125) (lf 1035913683719208988) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 1053958868554301524) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 112157702848523) (lf 891806190613872682) (lf 100615985504407)) (node (lf 105016045559963) (lf 900818886352961588) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430036119) (lf 134700106809364) (lf 14430036119) (lf 14430036119)) (node (lf 3162391) (lf 7305766414088694906892) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 7896017195049270280216) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042054213) (lf 1026920778115612726) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 1103490773108179006) (lf 6510223393) (lf 6510223393)) (node (lf 3162431) (lf 7674728321559367811092) (lf 3162431) (lf 3162431)))) (node (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 84668301213722) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8264916049926136627228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 9150503904843137646664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 107756703219720) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 98965107114036) (lf 891806189405683748) (lf 12013723795)) (node (lf 12148170899) (lf 9150404810258172526636) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 9150593986731289870426) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 6272568601973985820684) (lf 1941693) (lf 1941693))) (node (node (lf 48930482233365) (lf 1026940568519524363) (lf 936859778536783920) (lf 48930482233365)) (node (lf 12684992669) (lf 9150503893848021368884) (lf 12684992669) (lf 12684992669)) (node (lf 48933972287513) (lf 134700241453078) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 5903633724897170210836) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 9150422813661565763608) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 8265096210403906191418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1103512764549021776) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7305604289999667413014) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 82469277958166) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 7822338305145354944536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023060679) (lf 1117002666804314176) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007367) (lf 81366410756104) (lf 15504007367) (lf 15504007367))) (node (node (lf 253963) (lf 83571943931928) (lf 936833390257504282) (lf 253963)) (node (lf 26941055082509) (lf 1008892084880932892) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1035937872975020104) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 104457765781512) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 1116994971229945914) (lf 909820588183601190) (lf 117108525670547)) (node (lf 34638307581975) (lf 8043735273822407524396) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 134700106678280) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7231844329804901122060) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 909834882774548548) (lf 102815008792731)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 134701583253540) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 693635712381304852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 909809593067372566) (lf 4630683653)) (node (lf 1008894837687255184) (lf 8412679151501408124952) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933166948361) (lf 1008923970718318656) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 891795194289242120) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1695919) (lf 963856091224653852) (lf 1071941381092212762) (lf 1695919)) (node (lf 4228259887) (lf 8265105201110486532124) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 963886876006727764) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 1071964470836232200) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 136348502523968) (lf 114355115524134) (lf 30238650343447)) (node (lf 1482905) (lf 1026915280557473836) (lf 1482905) (lf 1482905)) (node (lf 1098995421161226388) (lf 1103466580496564236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 7010528436916257636364) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635340) (lf 774702703086764056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 1843407) (lf 134706147213350) (lf 1843407) (lf 1843407)) (node (lf 3506485) (lf 7453250299084138692628) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 1071939182068957206) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 9150611964845915668504) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 1117015860944044096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071986469458690250) (lf 87963346403336) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 1008900883591462956) (lf 7305793446681575456800) (lf 14027071633)) (node (lf 62125695672337) (lf 810742495222071340) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 6272559594774731063308) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 1008922873824018516) (lf 936842186887659562) (lf 7895918115861830975622)) (node (lf 105015911211163) (lf 1008905279020466228) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1103489670777962516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 882782498684698636) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 9150395792063801491480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853827) (lf 9150639002936354357302) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 1103490773510832196) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309887) (lf 891794095985967124) (lf 3309887) (lf 3309887)))) (node (node (node (lf 86321394720901) (lf 3539321) (lf 891797393312628762) (lf 86321394720901)) (node (lf 102815948431523) (lf 810733699129049116) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 8634031099575349706824) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666798638) (lf 5905874952) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7748434236364146507923) (lf 100059853537291) (lf 108856349163556) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 954857684640202796) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 9150639022727563657306) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577847487) (lf 7674521151578461880332) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330573015638421438472) (lf 1026943867054456843) (lf 1071971067906097200) (lf 10330573015638421438472)) (node (lf 35738356244527) (lf 8486457135990288580660) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769369) (lf 134700509560858) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 675621311187435540) (lf 3244321) (lf 3244321))) (node (node (lf 1319071) (lf 963853888912883736) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 8265123232001670463546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 693631310173929480) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 8781343815899115896854) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c41a87190e5a1d0c3d7873d002a017405582e300f20f3420284d9230a46248ea918ea53f420484e8f1321220144164806305364a7a99cd2cf04ed4cde74b80cf266b4984999c17322b54b3e967876ca66307d4032805105920c7c81f8e4120663bf40678349048e00bc14d82770f361e643cf8875110620d439687430f5e1cf402c805d01560b8c170807500f2085421684b309b211e4806905925bf037c27d47df906a1f7a3c9d2df0f254cbe16481f50692493c996c38f0f1e21d43ed532b8e6a4ca64408766a5930af4064924f05364b22993c4c709594c9603180c9053e00e403a532381ca05a40a55321804e0ffa98fc1fb01814ade95b8276a63b014413147478e8e02aa97dc01525f601d298dc4c501814bee97d873895a32b4403c475590ba1d5298cc437262f1a54272531580ce4aaa989c16b00b14c463f78728a61f06c411a530d8c3a21ac423530b800a016293fd27f01554c26161924ea60f1fc43ffc8830ffd4a0602680ab0e822204394805d000a494a3f9c0ab250205323a2c0ab0e821d1444088750e521fcc20a800700b94c161d082e0a6070c7c9305301863e4aaa97fc02f00f14bf6956879a8e971d2c05552fb90ea1c6297cc0ab0e822204394805ca5ef01340b7814ca5eb4ab440752f38e8202aa929d25304c521ae442886b0d4d4b2603a92c90f254bbe02692eea5e34ab43d84061809a0182977c03300b14bb60b780cd057a4982975c39f05c94986026928f106a1e4c1308011000a4982947c04d0e621d7c947527fa4fe0992974c1b1043d1f7642e87dca5cf4a0c3b55265802a02ac9328716a5cb20d43cf52e3817e13fa970c0ed25711fde3f087f6a5bf20d43b74ad195a202aa96ec74301554b6e1a492678156499c0cb52d9a55e087296bc04d018a01d402d92d5a55a1ce2969c0e9029509c61a48270a5a3019c13847cd910a1f32967c85d0f391cfe40887e10e7d4b3603a92cb8f3e4b2641a873ca58f216c341523b815648ec02d47238e46206a415c88510551d263a480aa902b221440a52c585da0c2a961c2ed069d47f63cb91fd05c14a7e123929f249d4b0643a878f249d4afe1768308a4f3036c93c52bd8ea2220c39552bb898e0302432c0af10c94ae602a8207065a0572954c2ed25514ade05592650f314ad64408796a56705bc02c52b190ea1e3a957c77f255b21d439652a580a24a92955c04f01564a040a952a9861221f41a747cb910e1f2a953c79925120b8a952c03100b11cde4418736a493492417152a38c16495e353925710714a860338051048e4a4494fc2730f1a4a764418798a4ff49fc3c7529b80a24a4294cc1ed036a49ee055807715a31d04440873494f3032414f82e28e3f29e4543825515a11c563c587930e2a1c7c39487f524f54a5e3a280aaa4f749ec02e529590ea1fca949c793106a1fd2948c24704c54a3e02c800302954a3603a82e125171cdc944c8830f5d4a1e26080c0a50b4a04055527da4fa02aa941c8750eb54a063ad927f90ea1d1293ec74723ee052a3dac71f0f6949ee0038416a4f3074c432527791021d5a93ac04f006603340b7927380b249c6055923ba4761ca2937c85d0ed9497692e878aa4db07cc0a5526b91021e2a3b4c8830ed11fbe44087eea4d3066405592678ed249964418742a4c703b40ae475d8eba21743c852618296016492fc75724bb2204394525b8efa49664418750a4af221c43452558e3e1e4a427c885109d494e3c980ab0e3e1d22928c2cf0521493e1238260a49b03d40d7524b85c2492605587ad247722043a048658086023a390c72110c91f2636183e70b5e14ea392c7250f9121f691d87ca8e471c8c43e5247810612c2922c1910379490e43c87b9910a1ee2920c6cf081a15223e1c8870f8548fe3528326a47b1b0c28785b1024e14f291dc8870f6d48e6283852ca46f050c193486d90da1a9a91ac773102f21ec40b52339052221c3b852318daa1c12393c7271052163a917c591069e48b641888370fa548ae4099229910e20a2913c19106a148962c892238d4e20b443d886ca443152490fc813103f221c40f521d8ee61eee43d87baa437142c2c85219804a009c30152178b66020c11881e4a42b0934909c2d1051d48460a1854a8a030b3c14644f789ee02cc280520f8aba4836282852aa417006401383f8a4133d7c14f916ea40f0b3c14752058aae154407f51d9877e4762901c4c9077e11da900c2e323ff1e2c8fec8810f5947ee1b78368a3f302bc05985cf0dbe15628fbc85d0eb947d621286238c3e188c35e51f3817200aa8f8c0570992108a8f7c4cb08ed47b65a5836f181547ae26980c0a3d303cc29051e78b5612b28f2c4c523c707fc2e7423f8b5612c211cc23f015e08e28f0cb0d06de2faa8efc5dd098a13fa8eec0bb0475202e27187ef1102202a8edc6d50dba18fa8ecc4c908dd177e2ef86faa3af176437d51d38772474a8eac4c300ae111c1db8424a3a7122c8e8c4c108dd473e33986ad239b16cc1bb86faa39716cc37d51c98ca2471e1688290a38b115c32551c390f220ee442883aa3831ab433991bf8b561bea8dec4570b2913b627684f5018146ee07e81a8a37346e4665855f19c546e62b28571197d46de2898515005546d6178837d069946ce285858ea36346c42b28569182946c6608857b187d46be26e84e1195d) (ReplayFast.packedGroup 6 0xafc02a8067081e3e6c8408e571e2600c40288247019e0a6c139879b0f321e7c43a8883106a1cb43c787af0e7a4d4492782e100ea059c081838302ba009c9a3440f905207ec15f805503ea0d24931840f252306140ae440f857e019c1a4824704ee1e6444187430f3621d43c7872d0e3201440fa802701c64a3c9aa80cf01564a44259861726b606dc018801500ba103c21684251ec14d6e30b84b31dd200bc00a805d081e10b42128fdaa6ab38a40db8e0ea4c7019c79b8fb90536039c0db8275259e065a414c1fb00aa06049314751879a1d4484e9127228a01940fa83490592091c13b879f106a1dbc41490d5261e3f1c0c1930f26aa3f1a987c06501ce06cc0cb482980aa07ec0c2815d01c64c3a3a8c3cd1052424488f8e9703ea1d44868839f267a3efc9acc18326a94d5e2ff802aa6ab03b49a7c05525a54d360bd915aa683127427d533d819e05d40d992d925491d460c2875093d319ac37d475183f6036c88f805502ba038c07693451f7e06c43a889e923c705e48ad49e9819e01440fa8065057e4a9439488810e821d9c055819709660df406089e905ab1a2416a475183f601540ae80ed1f7e06c4071802702c601ac8ad81790062033c02881f500ca0afc95287290e561cb43978881110621d442e87410e261d9c3c587510f6220940558197022a0b84172826304864afc15287a78f7a161e43387a684c712cc2a2805100aa0054131840f0c2e454c212870d0e0e456c216858690530f349a0882923c6462472b9069269a060c7cd5189848e019c15f805506924d5413b879911061f640c1834903ea0afc8c451e382ce3a2484090c9057e033c0fa8349073e013403391e304ee001402c87290faf22043eb838ca3c70e7c15f91e290530154414934f1cae41a49a6933d1f354d36067824700ce0afc0ba92a50e5222043cb934ca69f01549aa933d269d4d5615f8067048e0d2413b879911061d0c3cd88750f1e1cb438c81f500a2039c94781b31cd6033c01880ab2522005402e84b30c2e0e9c203842d084a43929a7c2bf00ce091c1a482770f32220c3ec81f5231346247d44829857e420486481f5069220a28c2c8830f3246129a0c3cd268206149a75351819e4a929a7c24703f60afc02a815d02c6009c07180ed261e395c7cd80cf00624d449a753538be619929a8c24700a2019c2ab90af216e10e402e872911021e2c3cb924f070e09da9a7ce570062033c1238067057e01549a3934d84e64d2e14c9074a69312842ef5347848e0144033879b0f3221d444187190e5a1e3c3a1801500ba4a440558407085a185c2598425215d4d1606d8234a61f036c987928ea6830afc1e68e892102013406783492682059c0c08fb90062016439488810f2e46129a0c34903ea07ec06d805502ba038c0768fb90062033c02681fb00ce4d0411a53438cde1bea9a0c1b1032e1dac43a872d00b24cfe0bc913c83c3019407180ed032e06dc7e341df83c21be40ef533d81da4b4a99dc673055d4ce6139879911061ebc966533181920a6c0da930aa627038c076928f262606d40d98ee8a6273c8c0db8fa8a617019c1a482770f3e20d439e928f000601d2966c2bf25994b4e104815ca59b034c1cf82e0a56709cc3cf88350e7a4c3c03a529f85360a64797528f80ce07d41a49339032d4a269448798a3cb4b3413a510783ea014418f92d2a08f17748f2475b8e1a088a1e6c3cd225e4594852914b1d621d6c823476d83e6033c39688750efe0e9410e475b8eb605cc8c8475b819e091c03282bd080a09cc3cd88750e5a4bbc88344058532441a1e6c3cd080a449c88f8e892102409415f8067069207d4074876d033a065c3ad90c910530e7c41491e38f32220c3ec838c90530afc8c2475b8b16033c0268067057e01ac10691850f361e6443a88830e5a1d6c3a180ab09664cdc0a685450a16478c2c785dd105244f489d888708821dc402d8031038546160338277048a43ca3b6c0cf009a0d2403382bf0ed61db443a885d0e5a1e7413b8275000a0a5c8c292b321914616026927926263ee23abd33703ea033c0268349057e4b4c3ab88810e520134033928f106a1e7c9858276880b0f341648405063e3fe481f8e41206601940fa8349048e09dc3cd87990f3e21d444188350e5a1f643b79185201a46261cf838ca30b033c0fa80db03fe461411a8167030e4a947c2518580ca06c40e9819701ce3e12202c2c900a2101472b909d21223fe40678067048e07dc976924f24c241a43c7816b10ea3e6c3cd9279052e09ca202c2c900a201948c481f5059210148a243cd879a461494f9127223e3a2484090251e6e0afc0338349009a033c017829b04ea1e6c3cf8875106a1cb439e8075036206d40db90c91f72061c11c85dd227a44ec0b9844100b54a7e18f93311ff146161e6929f079a01940fa9185224e447c74490251e6e0afc1a4804d053609d43cd88750eb64b4c99bc173227946160fa806500a20b248c28ea5228a40fc7a88349048e03a4062802f04ee1e6c3cc887511061c643ad878f0e8600540a9826701564b061d3840f0a8a185c259918fa2e210ae02b842aa30b0b240288065230a46261a4824704ee4b043cd5185859207d4202d33720650f368979165214a452c75890471eb2014415e8065048e033c0f980e9005e0a6c13992a10f361e643cf861710ea)) (q (ReplayFast.packedGroup 6 0xc1c1e886090a12495a7dcc075000a09ca744c3470739101620290c901563ee474450f3a55a01627dcc0d3057649d47dc8767204a4a6414c90f2a53305bc94690f2a5271c94353529181ba1274049528f876e0ff23b6c16f0ed94a36122803324ff09cc97e8058a4eb07b40d98175006249b61d2872ca4c700e4122925380ea493e9658272a3bf019c14c82450e85101620291dea3fb045c2ae814ca3bf3cdc8ef90f2a3eb0b8c38782e0a3e3497c02c51e5a5fa01728efc0c905360aec033824504e61d0c94e87af0e1e0b8a8c8c1d703b21bea8c4c5ab047546161de83bb0d79459602c925f0f1d452e34a84b909c9101674480ab03fa10148794ad1830e3ac23ccc5bd02c5101606782bb00660a6412282730f364ab402c81671d624cfc7dc43898f121e6a055c0ab06320e2420287988fb30af4207c0c900720a7c568440581560e2420287d91e86103c8a5513ba4e24d42207c40f21f2032493587ad057a0a7c982440f857a0c64207512f8a0e0f4c29550eb8bea00aa7e7c54508511f661c480ab06321e641c480ab080a424474b87d921a24d3418c82bd1f9e103e20782609f9f033c92a873125de43e23ecc0cf057a1f640c282bd019e1f6418c840f1f9d436e27f934909f53f3e0fd8eb11f7e0af413092550e62478c9a88fbf1d63074c9a247d9a29607d418c9335206510161c482bd01560c6412387d90f2e1e3494e840504e51f6612382bd06321e5c3c6929d04ee09cc1a4934a8f33459484e9145058a0d2412382770f364ac41304757a526105a1c4c0ab06324204897911f224e0d2416281f507123cdc931829b019209d43cd879d253a4b9495692830fba1ebc39e8799073e43240c38e89005e217403a81b10eae40940fd823501be44ec17184dd00b91d5e99b878e8713420489781f5223e0b141a4912701560c64744875721920e7c1c491850fb11d5e8408757204a06148408757204a07ec9a28eb103a63ee2758d0810eae40940fd93450062420407380cf03ea0d240d881970ed64ab499f80588e870aec3a14ad180c64a32443c063259122160318ad091070144929488180a249fa43dc0c7253121d602b91f490e7035c98c471580a61c52438c1ef24e921be028932e84e3019c138486d857e4baa434c06325ad219e0f7932290c307bc97b485f83de4bb242ec06325fd216616192a080bb013402e4059809a016202fc04d00bd016e026805a832f01940cb426180a2098203cc06300f101f6031807c84e7019c139419980ca06620cec065033910660298418882f014c20b407580c601d222ec06908b910560298414883b014c20e441b80a6106a133c05104cd0996028826482a7013c0a9414d809e05320a7c04f029d054602781508297013c0a5445f80d2117a03bc06300ed01ee031807a84ef019c13b446180d2118213ac06704e9066e032819a90a721ec436471d90f61c72411c87b10451f1e43d87c6907b21ec41e474d910a1d32402c88510091c6643a87188f1321d43c4475390ea1d4a41bc88125e51c4e44087128ffb220442c47e391021ff23eac7e30fa91f063f187c08f571f8c3d547798fc61de23b2c7e30ec920c641b8830903720dc40d4809906e20223bbc8370eed0ed643383b4909b219c429484990ce2122403c867100d1fee43387fa907f219c41f479f910e1e7a422c887109920d644388448fc31f8443048278fc2209a408c7e11021209641a885e8fdb2174412478190ba1e0238bc8830e2d1fa644187ec8f0f220c3c346a790e61a9a3f3c8710d4d1f9643786a68f3f21a435343b58fd20ed23a6c7e507691c763f383b481b31d3406c40158e3a005238dc71b00291c6638c80148e2f1c5c00a47138e260052396c0cd009a1cb23ccc34903ea0b141c4479780a24c223c7c0e9009e49b23c5c1ed261d1dbe06f91de862f1b1418b453d8d8614f2212c0570849057602a815c82c701540b1416580aa05920b0c05502c1057e02a815e8c2b1b0430a45438d86150a29fc6c30a7d14ee361853a8a831b0c2a0442780ae109a214c0570851108e02b84228ecf060c9704751877e47c21e6c4a10df5078616992ba81570f34055912f22ca078486d90a51d621d049ac8fce8e8747f4139474183da0e9499e41e190523f3c8528eb122ca452c0f0817923210786067824700ca0af4952872911021e5c202827281570f3402a87510156427489391451ea201940fa82c90692091c13b879f106a1dbc0f0810321aa4c3c7e3818325a5098e0bd821e820701540fd929081570afc08180ab21023c4c848906900c60a6c1239338815707d4131805101563a5c7a190d1019e00bc1cf81b5269a1cb696c8058815701440fa8065057e01541a4824723124c4c13b815d0f361e643cf80af017a21d444188350e5a1d0c39e8767019e02ac3c5928f000601643a0878e8f17033c02880650f161e3c017829b036a017497f842d08f2135c27d90ea8f1f3c8c0bd8f6a8f1701449778059005e3cba3b3c2bf1cd64cc4707474185364c2a131c065057e447c74490c91e6e0d2406781b5005e0a6c8f24103820642447a18185223e3a5c4148fbf03f601540ae8163004e098c207c24321f1098e8f181b7019e01440fa80650062039c15f92a50e521cb4397888110ea21743a087130ece1e2c3d888250156065c130837d04c60b92081c82903f6) (q (ReplayFast.packedGroup 6 0x3cbc1238051015641640698fb31cae42d491f8f9b00861d9c7fc90b703de11042e9917b00c20a5c397808f0f024ba27d9c4d920b2059c79780ab060e47ac0218fb2a3d7059c94c876723d54a7e2208060a533059c7d9505982ce005482c8e5689b302ac56884d91cae48fc93fcf9b0ece3fe40b79058a47f05d482cd28d20e913665688f2f01560c1c26c801900864ae47d9817502de3e1226cc1ed01a6091c0288fa90ece47ac0b7905920360aec0338299006609cc964879b253a4ab496e84d900b947ae1238051251a07b40699115203645ec14b808f03621db40308441222d45ee15d806704e64b243cd929d255a4b7426c80609f533ea47d9d28d25e606cc7d94fe38d7e1bea7d4c17502f63f8a568cf2f048e0aec055837b002a395c83481fd047a08d456881b11f361e640188ff902d6039494693510e521cac95a925904ee4aa408a4f69829a49dc3a74f2f880a4202766c20b1d993c8e16991ea9d9b12cc25c80c105a645ea73dc20b096612e406082d322b91d0e3ea86a687a314a408b4307802a10140558307016202bc06e8ec901a607b412380510576019c94c874924aa4b9479743078156101400a83070ece39041e8867b82e23b2a1e6c297011e024c0ed81dd07990f460558405002a0c1c3b38e4101d234d402180d303da091c02882bb00ce1d0c1e88ec90cf606c40ed81dd108e09cc14b83cd012519ee0558405002a0c1c028824703da1d0c02180d3011e0a5c42c867b25911d0e06982bb00ce1d24972874287a312cc25b84b91d823b34105805707a1211e0f6879b0f3a4a74941926f0f024b740cc821f0966162c2e8820b0e06173c7668545097e053476085571c811d5625c86950e92209433f4307860e38a40bb8eca8e874a84139471b822e1d5438d43079c5206cc07383071cf50ac61db842a802b10141238067002a033c4238f23108e005420280ab056202c406f8f69247e033c12380670ece1d0c7d4523f83fa091c15d910b247e3ba40bc8f6aa47f1ca439a80cf053600bc42e8075259201740db84dd1fc13da60fe80cf0576442c394805900c200bc7b484411ed5442e123926b256a3cbe130827706323a22158c847002a101405582b1030e3cba876c29b005e49fa797c1fd048e403479787671f533bf40b98f6a9e5f091c0fe900d1cd74a3479742b1908e005420282b102ce033c12380510576019c0c28e6b05363ba477e8f6b01ce00c49a881f30e5220dc93b926b0e2612cc0a6929b074e15142a3861708563d82158c405002a02ac42382b11f51403606782bb00ce0a6c01792b2856307f412382bb047a177494f900d05613ea60558fa90809403697e82729f5307f411a81b125e5212e2c5923e908f211c05580151096442c7d48767201a05cc876523f83620662885c17921d9430e0cb92cf04ed3f6e2d786fa9097211c00a928d2185211e00a84050156442c0b380db03fa08f411a81d30f32101e203816b02f2416a3a6d2ad00b9101e7c281731fc50ac6067837b1fb6039c018816b02f20174158843d080e0a6488b4407848e014415d806710b209cc964879b25621c6413085ed080e1b4434a861d108e212c3a68725247d0ac615891149fb7033c1238fb31fc20a6401988592592017430b8695085a10f421b8fe51faa3f6c976c4d1076e1092885d10b25fd452e06784412295443e08a92ed022d442e94680db019e091c02882bb00ce061c0c292f31cd63ecc80d81b1052e039c9a8803103e6023c3948713106e0074022927724d612cc885814d25360ea42a286170856443a946c0cf05760a6494652ff81b607f411a81b103a64bca97bc6c50d7e0d12979c24700a20aec0338e6b05323ecc073935100621ca4395926b256a1c4c92c8261253609dc2f68115022e1b441a592eda57e1424975c79f0f6d39ae067824705764a341398fb30f364ab49a84015880a005473580c91c1d39ae12380670e86383a00ac0151cd5477e2ee823c802b02ac0fe801502ce3ac471480db03fa059c11e91df1c821e661968798a3bf05b476542b1848e0a6415891de802b00540648e0f002a39ac20280ab03fa091c02882bb1cf60a6442c82730f364ac4130831925d62b4471452eb857639ec14c82730f3a49bc3cd87892506185c06b8ec91a6a026c03380e7007a1c6412c83a7060a4bac0c28e41029a15142088ec1098610aa975c1fd0136030c11a823d068a06c40eb863d032e4d2427d92e1868e49d605f839c802b1014123806724ea0054791cf230e870a6c3a14015848e014415d80671c1e0a6c42c82730c2e1e6c972928325621cf4130831925c220a472081f301d205343a48545082612cc760842b074e0edc00a803b1d714b8670793551c5200dc03a47438e860ac638792c8855b0ac437b82aca4eb02ac93a92d71cd54b6607987c8a5af07f456852d383a6061c11a5275a4ea39aa964c2bb254e09ca183c24705760a6442c830704e549d6202927501554a961db844907f949d6714927525430a6473d529989724a6293ac0e7048e014415d806710b209cc94e92e50f5e0b8c93a81851c8207cc3a4867b8cf64a663818ecca4eb091c15d827310b2036c0fe8235036239ec183c24705761e6c95882610da21e243a992e500a2019c1834d759aea0f3482c50c98f2e1d743c743d185a60302183c03d002a096412d81170bda) (ReplayFast.packedGroup 6 0x6a296bc20101ea069a969c673095d4b3e2cd91ba8eab01d43aa821ea593060c0ae52c1873e07c439652a986720592284c1f7063e052a08cd28d0586091c026806700624d4407287290e561c4c93592b524b21e5c94d82770da20c7418f85ed25520d3c08c87cf0a12214a876c0cf0586091c87652b781de07e40e281a6a5670edc2ab80aaa54319a49a94fb98e6e4a747dc52998e52017293fc03300b9189e30093568c4b189431386bca4db16c437d5263836a1012929c3c307821af291fc7f7082947f603382c525b5478e03382c506924ada8c7d25d263945ee18f91070eba09828bbc7430699403618f900ca2e346141fc516b83ae1bea8aec4c308494566287853aa2a707f4969514f90a620b42c751458a0e163a89dc24325de49741305127899e10aa88fc61b086e1c5494d51198892109288ac4b91ed94406017843d0902016c86dd2d500ed43560c18132a1a319ac33250c9865a0e72806c0e502961d7c92a87969f9f015498f4fbf88f201da7d9c5e50c193ea6062802f00b13d462ee823a9e5f082c1ce4f23869207d40cb4e7b84163c8a1c4c24504e60e2412d4e6b8ba6138a42cc03100b10786103805503c11db630b84248eab1cdc3be43b5876a1f9226cc7530e710c1e34a867e84934abc10f40ab899e108a00ac0ab060e00541249126880b0a749314249a28a42747a88ea5018a00bc1248fc70ece40fc0f98e7b02e645e2124c24902f245e21e6d2ad0ea64a0c8fe805a849306dc073802f018a091c03282c300a20164394872b24d64ad438992590f2e4a6c13982770da217b414e834b221d005618380ab079a0af400a80d3080a42447898247053609cc3cd92ad04923e6c3b38ff91cae00bc0b780588493034c0dc80370491101626c84051e861d540ba816f1f7e1d9c8194755805e06d40f6926c8e830bb41a64405857a091c3a0802f08091d063a08ee90ece3bf40b78e6a89b3136474b467b890201da26cc75509b219ec3b6484786320e723ccc5af0a791d563aa84d90edb383c72080370ece38a23aac247057a0144074806501a6383c14d81b5108e09ca26cc247057a383c202c0d3036a092614d9252802b0f3415e8307015600548488f1320d2091c14d80c903fa09cc3cd92e5255a1cf472b802f00b2017442e92c902ce137480680df216900561e68307015600547a190d11d2e092499990330ece478c7df42499d2e00bc06482bd00b21cac39b824920661d9c7df81b700ea0a7c87c4249805e016439592590e5249dc0fe806500a207cc0749165029a20dc191831d0eaa456406f87990492090c2028fbf030e477a202c1b7022a045c184850525d50f368408405223d0c1e0558307224e42748a28ea509b243543b683cd10b245da766c4c3084521663b680cd03da0194161824700a20dec42c80590e521cac994926b256a49643cb929b04ee0bc43688e7b207e0c9c3b387c51f8e20ac07381b3022e1c4c0cc85090b1d39ee03280e91cf5216606e82c3048e0144016803522d61274049829704e621643cd929d0c2e4ab496e91d500c2102c8b84e7b8586091c02880590e5249dc93588370e260534960929a8edb05d40b78fc70ece40fa1e6c0cd03da1db481f82070ece0f347e34d758ba6087a1e6c031019a07b403282c300b21ca41e680b122151db607480650eda00cc880476d8586091c02880590e5249dc93588370e26053494d84b3096e0e9c2a28e7a89b342748a284d925ae40fc7e3816b006201940f9876d01d207f4161824700a2432418c8d7500be1ca493b926b22161c4c0a6929b017e0e9c2a284111cf7185c8c74d7583fa37342168d750362075c86192e1109535d673d80451ae939ee06d8091093a35d68bc843f22d5212e06d90da8edb036c0fe9177079b0344161805100b21ca48858837016e3b32183c0ab060e447c8488e97057a019406783cd1f7e1d9c81981f301d24b5c868876d21f11e662a284b324d6014498e86170826454c21591d5074e453c01a87128edb05bc028824325de00cc43887290e561c5c259927724d60e9c0a6931d0a8a104430b842b22a50f36848837b01ce00c41e690d103da06cc0ba93510e521cac99492590f16066408a811705da0d3428387d31062163a1e6c3cd22b2037484880e703fa136481981f302d64d443949277265205342a285dd208e212c11d43cd819e424403282bd00a20f3486881ed02ea4d4439488370eab12e4381915c879b033c8488065057a014406d83cd09b240cc0f9816b2275136606d81fd030a1e6411e43cd9cf612dc02b9152860f136406e8f2f01561d541838d871cae48fc7cd80430ece3fe40b781ef079a3f3a183c4d901ba1d5479780ab060e3ea43b391150ece010c0f680dd09aa3f3c14b808f012606c40ed81dd093a12846ba80d30eda3eca7e7c0d301ba091c02882bb00ce09cc42c879b253a185c956928325ba016403084b3000600d4216840b09f6127482691971f9e218282cc03500b13ece6f086fa95a308340c44755a0b22b4226cc4d901b63cbc0558fb30eaa395c93f80af01620aec0ba91188eab136406d8fb31e5e02ac3aa83068edb00d43b68058a23345ec9a847559f521d9c3aa911582f605bc82d4755a51a44540f680c300a20aec03387030eaa446288ad28d222947ae01483faa2f7442c3944fb3802a41a226cc4d902ce)))) (q (q (ReplayFast.packedGroup 6 0x76411d43ad80ce091c02880590e5249ac389929b074e17b430b86d1084a0c9c3e2844910d60eb481d472583fa1aec35a8185079a156402b84cf030e059c3cd82b9059e1c947bd8ed51efa385c06788691eeb16f411d48698e063e2c26782e906f6071c7ba886901d70164075872a90d300cc7bc40eb80ce091c02880590e5249ac94d86170da2186419387c510d603ac38b83a7075a10942248f808e4b061435d86b50ab2133c02b83cd0f360b3c15c81fd0e06059c1bd88690b7a171411d923d0e4a3cf607d81ae8e4b06c435a86bb0ab20ba479e81d71f1a1c9279ecdfd1dee0ec477a472583621ad435d8559099e1abc0ec86fb0e4a40dc71b8ff100623cf4073872b24b2045c294902f10b70edc02284a5012619c41ff47258d6a1aec2ac84cf05d2216c1d8902b1e7a1cac39286410c8a480c8124f3d8062216402d84a1085a13e2392d29d274e404a1d8c031009a4d4412387290e564ad4935925925361b4419387c50e4a1ee43e683b1251a09dc95f811501ce0d3a1d8c0670c8217ac9018f3d0c8a3ffc35380e707621c4a79ecff920b61a9c0738527022d216e35a86bb0ab2133c7238f3d1c861a5425c885b0c8219149018e4090b719fc42d929d274e38d27c6c6b50d76156426786af01ae033c7218dfd03b21bec79ec4a1089613e2434c6b50d7606142ac8057099e0e543cd4859a6a2016c813844120511e6e0fe80c0879b1aec35a81850ab2061c0b3854503fa0c6405880c301be036c1ce85c50e060d1c1ad835d1e7a0f343cd8ed51dee37f477f8f030576216434a84b90e521ff433f86410c8a480c77e479b9f1a00dc3cd90351ff60aec14d81b700ea1cd495a923b20391e6e01b879b206e38dc7f88441036e21a414f90148f3700dc15d829b1f8209d43cd92e5255a1cf402c8075036e38c27e0c29b0c82480c7e08e470c8a39027e0c03700b21cac39b885d00ea11f40db8ff89f1b3e247be8f871c2e110415d802f00b61ca495a923b1ef10f362a283cd2656018c7c68fc11f3a3fa415d829b03e603a40a687f30eb212f494e93af1fc13e360318f8d1f223f140f980e905824a9a7c6c06305760a6c7f28f9f1c321104017805b0e524ad491d8f8c9fcb07cc074814d0fe61d6425c84b5253a3f949d7c2750c82480a995cedf1dde3b5c7758067057607cc07492a789721fca1e6c54501ca0f349538f491e8a3c2416084b900ca07cc3f952a781ca019c15d92a703e605343f991f70e5e216470884b91c294a9e15d8dff1e2a3c6401880590d2a12e439487fd0cfe3f36320864524063c4a1e6c545079a3f3497e8e4f1cba0aec14d8695254e392e91d8e4a8fe7013c3f952fd81ca06dc973c1f3032e4b9c0a64fcd806e039474c92fd1cb10f3601b80e50a8a3f341e690bb22be4bf60db81f30536065c9958074879b0f3485e909321060b0414d824726a24bf496843cd806e0f327e6c03701ca016439487310e664ad493b87b51022053405281f31ea63f3485f9097275b0a6c933c24725a142fe34a914b05c611e423e829b23b242427e6d087229611e423e91d921013d4e85f90950d2a0a6c1714f3d9f9a3d4c0268f3d2302410c8a48f5522fa428425c82c701ca019c0db81f324cd3d4e7288e091d4e38e47558e9100ca06dc07381f3009e12e416392669e7b00c47a9844100b61ca499493ad1e7a422481681b701ce07cc0cb4f5380623d4c820909f079b03940db81f3079a1dac0cb53ada56a4eb482282c71df248ec80b53ada4ee4ad4072814d014a07cc85193ad04ee091c83d53ad8c821914901909ca477091414e92d09f9b388c7e58f7f1f923b847e68fbd1f2601342208063005e12e416381f324754eae2de823ca5130aec170928925a14ea630a866f0ce2025a9d3c2bb048a0a6413953a588fa0a7c03c928b05c54e8e34a82e4a743080407a8164a73f133c214538b89924e2a942c1ef250a05429cec20306be0b3c1ce539b86be14023bac07309121dd40e053998b6602340f453978bca182a9cac83510714a8e2f292a2a72716a437d53918b5214ea09ec0ef034d04de09e8019026d4e3e28887c8a71b144429d538b877e1092200c609107a21421fbc3f7003a10029c4c0dd01254e1e022849707720fe29c2c7c106114e0e35c8614a703168c9bfc5110a794df640a883b0c121a84295537b8a2215029bcc50f0a7d4dde287853ca6eb0fbc30a537390fa4b129b8c28323f54dbe40b87cea6db17cc32f536b80ca01a499b850726d320b440b852ca6cf0fa42585365825a1502875c5f721d54d8e1b786faa6c308c411480c0a6bf04bc18b535d824e14f29adc2dd0545165e285859693271eac152493393261c3c49953578f961dc29a9c2830cc14d361418362a697201c417534985da0d4299fc06900c64cfa9a3c06900ce4ce299fc4df09094cf63808364a673179c32653378a0e16523bac8070ee94cd602887f5252a495494b800d26394cce03484bd106d4cc606d80c0a65f1bdc37c84a6a64716942cf531f808a024298dc349071d4c662398477077208fa7a8c0df1ea14c4e06880c5019e3d4a987c41726174c4402e530983fe037c98d5305806e013c06392ff10ce49dc39a52ff837201d2979c5f90cbd4ba62d681e8a5c34c4402d51699eda45d421f91689edb10cc21c916e9ec33db430d8f60a5b716fc2dc80c1003e) (q (ReplayFast.packedGroup 6 0x6c40db823b1f123e2c2e884410972138a075c0c5005e1ae435a86bb0ab21c0c7e080eb206e40e4819844109721a5423e805b25ea1392075c4d50d761ad43818559099e0ba41bd829b0576031401783ad1f1603ac7bd43ad818a00bc0db871d10b107661e680d9014a05140fe86bb0d6a06142ac84cf00ae3df42e280c1018a00bc35c81fd0e06133c02b8e051f8206140c3816705d20dec15c81d91efe40842f6902c83b3059c1d68f51036207647c29033076240921d6cf87206a409c0db83b083b30314017816703620764879873883b3031401784cf00ee01d423f829b205e40d422381d8828b1ae435a86bb030a15640fe8703099e015c7028f7d0b8a3f040b38ff91ffe3fc43228fef21da3fca052c0d9018a00bc0fe86b50d7606142ac84cf00ae0f347028f7d0e06059c1d680a5028a11f425a85270572016439587310e661cdc3da881100ee06c411d85d109c611047a990a08a4f1aec35a818503fa156402b84cf018105161d680c5005e1ae40fe8703099e015c7028f7d0b8a3f0485c90b70882016c39887330f6a204484882c7018a42fc84e40a582ce061c35d86b5030a15641e680d9075a1ae40fe8703099e015c7028f7d0b8a3f0420182e90a8a186405280a71f0206c40a286431f3642e400a85272139051620184cf21123e4483c9093028a4d44223872b0e6e0762321c0c5005e190c38d8fa12146421c14d93510e3b4b5403a471b818a0ba4322840520e203142018145053647547dc8617258d190e85e9083213e19148764619818a013403186190c861ce439a9283029a03947d08f911f360b1c99946439ea206c4062802f099e0764216844700ee016c3949277029a03947cb847f1f3518667ce90b5212642f407282c70c310eb62a2802f018a03a40f991f102990766062802f1ea2177427c81b11f7d03660fe86b50d7606142ac84cf00ae0f3470283191efa1c0c0c381670d7215141d6864300ca07cc074814d0eb24a743b4871b26620ae40cc80d903b23a7438e8761019e1fcc25e845b1f8a4e9c7db4761899e21a47e4471d82ce015c0fe84cf26620ae474e814d23ee1cbc3b088270ebe49543ac92590062383c9a88e810eda45f438e916c9d3b034425a87f28edb059c1db805703fa133c99882b91c0a21a48a3805f253610b43b64e0f8062015c0fe84cf26620ae40b3814d2506013c3818e0f225a12f494b80d110d244a2707c14d23ee1cbc7a6471d806214a421f81170b0606c42e8823a8c3312f43f941d981b21ae435a86bb030a156418c81fd0e06133c02b83cd1c0a190c1d681f301d2059c2a2814d0eb21da40cc858b1f82061c7be871b03b214f48fb872f24b2019402784030d5e0ba41bd80150b7a08ec0d881d725ce1bec42d86190062045c08a85070b1e20b441987bb0faa0c241a682450e2e17bc429871d064614a489e46199f8e3f54067905881b30c640fe86bb0d6a06143818559099e015c1e68e050d72190c1d681f301d2059c2a2814d0eb21da40cc858b1f82061c7be871b03b214f43af882524b24a7494180d91c523b2c0fe81d90d5e16f411d81b103ae1bec42d83d11d7106660fe819903623dd206cc05703fa133c99882b903e601940278e050e060ba4106858d1c1e3a0c7488eab0646191425e92970cfe1a0c30c88530d220362707c05703fa133c99882b91c0a1c0c707929701ae3a0474c8ed10c8a4e9c73e4e81899e21a2707c1fd099e015c7028703097a116c74e93a71d010f4601f83d09c0b0b3c060471b82ce151407481f3029a1d7c41287590ed24a749418065009e07f43818f8103624b9c0cc83470b160e7415c8f290e363e3c70a8e051c0e091c7e08e0f0c8a12f4139867f05be4a5a7e0d20323b23e4e33586609f1f03a40f9814d0eb21da40cc858b23ee1cbc03280cf0fe63d3401a80311dde3b9425e91d31dd13d3606780589e5305343ac92591dc23d547048031022e14a47a68f292626111c3b74f29829a47dc39792ef1e513e060fe8f748e3705348fb872f0e36385470880d7254d1c6e989932b00624d4402d8f3b08823ce2321c3ad0d761ad40c283cd0ab2061c321835306b607f47be870302ce1c6c7c085b504763e362d381e68e3707f402b84cf072a4cc2321c04f063207f47be87030806059c35782e9073a16f415c82cf0b8a08ec0d8923d1f0207640eb86fb10b6190c7bc8145211241ec7c990a121324274033824701ca00c438d4f79809e386472b8e4f1cb6393472980e500d2091c01f871b8a520eac38d4643893247620a2c0cf009e190c7cb8f9f1f423e447cd8f8f006a10fc1d58067048e016c3949333028a1c4a321c0cf01ca00c432193510e5649647bc908d022e14a484a4f79819e039432193510e5200c40278067048e0464293871321720eac85646438062421483e843f0a523de402d452780ce00c4072804f0c86191484090b726a20c8c12387290e561c4c92c81170a52149c1da4f819e123c2c76b8dff1e323c1c7e681189efb03ec1ae85c5035d1c9607280e91dad0eb60c281870e4a3dfc77c83cd0d6a1aec0c28559099e38e41d680d110d241027bcd2bd022d21a60fe8f5103ae17740ec86af0df6128427e43ad830a1ad435d855900ae07f42679331204238e41e68031059e40b415c816705d20dec2de83ad0476039c0e38ff28bdb039c1d641d98bb6) (ReplayFast.packedGroup 6 0x43cc3bf4e21a14e43740da8f5a9c2b06e40d98f149c1f3e540dc8f0c90d306cc0da8ee290b706dc793469b8d361a842a4424b8496093435e485980ce0aec3a447fda7120ddc048446189760ebc20e930708c11c4e02882430e251e861db91188edb12f41d7861b08391d8630d841a8e7703a43f947358192034c7004259848609620a8c17302a11c6e101835f034d1a0e2d584950df5190e2688428882303a40f9804f25ba4a5c95587172562104413343c38a3215541e186bc8c3307f49d545ed8bce1832293c70f1a35135e3878d00879b205c42843b38e1e2eca1d8c04f00d2191470a8ec71d1e38bc064803705360ebc12380e525f50b1e77681731da903ae333866b08dd03660b58179208501ee06f80db1dd5005625b84372616106a004c1fd0632005403d80d92756019402686bb0d6a03ac179830102060d6c1a386b90186037c06d82c70e0616f42e2823903620024820912922fe451c0f980e9032e0b0c123876b24de1d1c86192b10cfa4a6a004c545001203a40cb92e724de05cc39d85591f823d548bc8353805e11f403b4009a05a3be48109045005e0b0c25c8009207e3f0488f903c858f0d1406d80df018602cc08180eb068e1c0c2de85c5047206c41a982c703e60ec2163d0271dfe40d415e82c683b30a6c0ec43b1809a1514074819725ce49bc0b9873b076200bc1d943b1832e1dac958926f01d201947b88f391e8a0ec4123929b0e8e19f486143b380ea0a6c8af4353836201940268353005e0ecc0f981970ed649bc3b492ad0e76017403b807509ae0a6c96e82bd0582448a1d9c02f0ab23f0431e8633084a0edc1d6805d0e561cdc03b807508fa0a7c80d43ad888210f48284353836201341d681f306a63f042ac43ad875a0ec4032929725ba4ac43b481971dee3bd4781835325363f0430d8efa875b12dc25c83ad1f823d9a1d8c2bb057a3cca1d6c4b522290d4e77b8ef51e063bf415d824709721a5432282770cfe1f843d040d980f60c6435d86b5002a03ac180810306ba0d6c1a386b903fa16f411e82390186037c06d81b101b10b1e017829b048e076603a92cb25a1036638185c50ab23f040ec80d91e164274844907b214641c416186450809036606c82bb057a41e206cc2c71e12425c849906f212200bc06c42c786a600bc16343539e323c5c7898f050c8a05cc94642c7853601d439c8735255a4ad402c923b02e641da0eccef11ff23ffc7f88ff31ff63fb401782c701b31a549d2407b86321aec35a801501d60c04081835d06a60d6c35c86af03fa01ec06c8dff1c62036c8a98235047a38640d885ad0df614f472d855910b605b438185b51f823de2075c1fd073a16f4058823c81b301940fe834706b616f411e82390186037c06d81b11bfa38247038e11009e07cc0cb82bb24de1d1c25c87031c290296322845c80f716f418c8015014a1ad435d81fd047a08e405880c301be06c41ce834706b60d4c18082ff020603ac0ec83ad00f638e47508197007649bc39d807680f7030c14d82bb00f6036491d87352652065c71a43ad818606c418c80b1073a0d1c07581d9075a00b403b8735256a4ca40cb8e391c6a0aec91d419783e603a40cb43ad815a00ac1db855883b338dc74881f301d2065c937873b00f6066614f8e7281d706c405980ad031601ac23c80eb1d3211f42408e971d260ee4015846f008e3e32075c14501d60aec16387031d55051614d829d1ce903ae23c80c30166036496882750022001432080750e6a4ca40cd81970b16115c0f984731c81036606180ad0f3a4b94937873d00ea00b4001803b0056066c0cb858b03e638f41db91f8814b07f405285bd047a08e405680b10186037c0d8839d068e0d6c1ae830105fe393c72c8e5108fa120414d82bb1cae394c72583b925ca00ac39e802d00e902962de81fd047a08e405880c303620e741a3835b06ba393c728829b057601ec9658e4a802b1ae435a86bb03fa061c0c28559099e015c1e687031efa381406c85c51f82029400a8e571c32393c72e8037058e19140758e4d1ca2091c064829b249e01e2075c4cf08f211f423f8e5903b2394a00ac167030e061435d86b50ab20f340fe87031efa03642e286b9099e015c7028fc1014a03ac174854503e603a40a687590ed2066400a8037075a38a200ac1f301d205343ac873700d607f426780571c0a0c643818145076238a474b935525fa01f41378014876307cc074814d0eb2496439b87ff075a4bf40db807700fa02740648e911d060a74137832308ba0ecc88743ad83e603a40318e211c5e0b1c25e87f30192388a0a2c1fd099e015c7028479028a38a423e847f1c5638940ecc5dd088e13e20a2c0e903e6018c97e81b7068e0e7415c81451d223a5c06484530fe505160a687590e6e4a74031814500ea1fcc14d84531d49051603780c91d4a3a0c22b824704e503ae0fe84cf00ae38147208e451c2e391c71b8e31006e039c0db82c70c8a12f40048e430bba03ac0a2847908fe13e42238e3c828b01dc0648e3881d71ce439a87530ffa045c34185290c2e475471e4009897a191416380cb08fa01dc39a92b50fc6117422f800900264ccc0c98276814b1ae435a86bb030a15640fe8703099e015c1e68e05030e03642e28fc102ce00bc06280a5028a0764075903f08fa016439988110e561cdc062802f00ee))) (q (ReplayFast.packedGroup 6 0x17747ec8f891f5a062489683f902de12749858eed03be3e7c568c1b5112121ee5688e19114638b421a843127a238ac43d8e249c334ed45688e191c3a10b485f93bc9c3b01549e581889c3338b421a84311c5638949e8887b115a16044c4487b9a3e10b40258023002e16d479993cb23a644b41fc8e1b1c52387423c849d261601a425d8dfb10f63862568c42d15a24f4c4a38e2ca7a7015470b93cb1c364f3471653d19c3e0af471153cf8dd61e7c43b53cd82e2151c45553cb8bba4ef671684351c552b4602a8e17276a2b4470d8e2d086a151c71585dd12d92b4602a8ad0a76b17449de842d017202b427f93b490f700e443d53c9853e22129e3c01f002e04e409a93c58d8a22e29dad2c711464ed476753c388164c729e0c243057a00cc066816f10be016418e87290e560c2c935878704ba47e498e53bf85924c0a9ded3bd08724b1c21680b9015a13fc89f911b0066090c8be80cf057a4efc02c913b0e5246b4935931ca77f015482e80b5015a059c0b7823d21dd4ef645193b5258e10b49de517f8dc645fa9dec0b9015a015c27f91a6a7771ee418753b98b5e4dda9dbc023002e1b0c36083fd1abd4ed62bd856f0ac625a49838972a767076c04744d9837213629d8d3b120ce06dc79053b1837206cc78853af892e077a9d5c16f1f114e9602b8055201605ac7d3539988d2197a942c31f05924a129c2c0571d0e0b2c1648ec70e063aba995c673011a12c2963c4e111464b1a990c5110b9d4c3e12190bca61702d400f81a9244b40e40d74f299d1a012c769922505963ca2484ce8d00aa391437086fd0dba1c0491289091d694c1e36f917ea5f70c540938344a5cf1c24388893ea5cb37fc70d8dfb036a38626ffcdff1c0206dc7244dff837206cc6ff52cb84aa183a963c7091335136603b84d9022d4af60098005261d49063f4872aa3f3179430451538a0a4902896c023002e184c1fe4909863e2422891c6710df525be087853091470d0c8a991f911460cec05a80ad047a18f402b80550046005c31986392246471495e8e451d8a39bc217912d1d7a050c18f83fd1d6a4a9c381922512dd4af602b8055086e415c0b790e8a24722b427088b2914718f41a19153016a02b402a801f002e228c1a0833b047a448c480900f1cde050c0b586d5128a3eb48bf813884bf4bbc394825f106d454e1a1863d22a61b644a352a78db245fa946c057086a1104743524fa5d60c228fcc34323f148de7c69396a44b015c769861b1d89487e97882e2a35b015c02a905d234e0c7c30d91930e0646b28fcc6d5017202d4056805700aa08f431e863309fe454c767905d227e469c88d90ef22fa05bc89182bd111222c42058870a2a747e44a3917f22a547e64568947114645fc2b788a6a3e701548f8d01f1cfe05bc86251cb9c7205b471151c580aa3a34814816f2199463e3689256928f463c4a3896d0afa25124a3c5670ad6251a8c7c8ad1146158c455517f80ae01542878558a2a7454c2bb8573128d454e4af857d12851d7600f8017026a0dd409c415384ce1d740a95147816a02b411e513d86ee4e62896c905043623f2894c7b90615448e4a388a30436248245cc3752395225e45c8896a23f169c37d5119821e4b143df881b1d55445672792c4a21f01541c982f9066543f618f8898a1e722c4451840d115543b63688ff0a18718e41fe50bf817202b427f50bd857a220a38ac715263942e635b86bb049d42b614a828f05f2429e1b78364a1470ea42188414a13f090c843c2cb2639420e2d8853aa103105c054931ca0fb138c3a6c74d101d41ee00e8023005246dc29f5077a3e61092838c4d10849416624b9045877211ba820c6e10e09166e2cd81aea07f0a5c14d828f1d3140ee047809320730dc48e541d98576076281ac0db038e023a819c519205f0f1c35e502b815a0ee4023802a830306040af50258b3a4762810c58b03620d1c0c881ab1cb140760e6813ca0370ddc0f292e9202703bc0d74fff98ce1a146354ffb899a195c1e384709ff347147f9c84d105d2df63658ab78e121c1c3858c5d150b16f462349d98f8221fc37548f591ea27644d8810f156d27660848113146123d64ec8a8502162df244bc891114e044c44b48b991ea22e408788bc91eb042c08488f49fe30bc40c892249fdf164491981be9fdb143c37386bc9fd314f42a18fe58a260fea7eac3d70d3f179c304469d8d3a1a7c7404fcd87aa18227e4c1fd1c093f1e1eb937c9f8b1bdc37a81e503c6010c0494fbf90122102200c5e70802191a7dcc2f702420c5a7dbc6790bd6191a159c3770ce602341594fa380324c827d0c045012d3e562f38f8f8c163e369c288429f17463c02e4f85903e152a7c0c10b1d553dfe2fc86850ccd3df61bd87049ef70b0c41b4f79875e49927bac4ef0bc13dc63f38f67903614aa7adc81b0fcd3d4e2d984ac9ea3182c7a5c83f0f793d16175810906153ce6175830a9e6716a49bb4f298d0220943a44f1d88a611549324f0d9de23c1c18f8f0c9e2b0a7414c8f4a9e173cac14d90fc9e0b115c3234f038bce09bc3244eff88ae163a77ac6d3246d3aae28285610a593a7636981430ac2042c2a5921f0a593a5e2f3826f1d1f115c3264e818a5a39761858e4f8f822072726c50b2379392e42687d09c1f20fc30448699c1e21a47d181b71e39383e70790629c6f) (q (ReplayFast.packedGroup 6 0x3d9425a8eb891670b0c94d47558332015402b875520ae3e0c2ee90e902de03349da88b3233600d402c805500ae415c2ee90e903de05bc0669139017202dc05a80ad0096008c394872f0f02087c11181b122ea0af41cf918d0e0616e496d91a921664ccc0da91a51eca124423748b380aa015c3aa90571f0606642ee90e9227213541e5844322261fe441d87b9278245d23fdc0b9015a4eda3aac199087e3e0c43d85dd0bb210b402b875521be45a402b8055209607bc066913310be0c6418f918300ae44cc15e8ddf015a02e427d8479016e02d40258021073a1c0c8ce87fb0df643f4339866b0942465c1478f5d097a453444fc02f26811fee02b836f06aa221c3fd914d05363d723aac0ad085a02e427d84791f0621ec0cc85dd0bb24ef424d848b093a1bec3aa903f06ee235474f83ef254e4f4c2b588b3113e0b7444948d5885a008c00b812707fa259446a83430aea23b24b2c9650aea18e48f94965924a0b744b2503f885a21ec18a801f002e04ec09983ef254e0d0c31f903f0ff64f4c2b491f393360b7449f503f816e00841b782ad052a3f4e34292f28eab1bec18a805700aa40f48698f4f21fe05cc066802f25de1cac39b885d00ee0a5c14e81b1036a450c1bc8359213506667c1887b085a015c0cc87551d8a3894761843b1d6e015c73c8e8300aa38fc6998ec30096008c00b85e1030e3a9474f86fb0c260fec9538ea308f21a0c252867301ae0af47608e0d096a00e475cc29f11b222123aac42d00aa012c01180171d7234e47228e8d1d9e10bc75e8e831cfe090c2f081871d4a3a7c37d861307f64a9c7548479094a19cc06b82bd1c2600e414f875511b3224c0a088d89d7310b402a84350862390c75d85471d0634dc05b8023002e00842f081871d3e3a9437d861307f64a9c75384a50ce619ac46c903f1c213a960c3801f002e0c540ea81329d3f008c00b8fd29d07008c00b85391ceb16ac1fc4199885a02e4056819909f5394e72a88e386de069a463c42d088b02b405c84fa84af10c475141999f0621ec2ee842d016e02d402b80550096007c00b847904ae231c0cc8ec51c8a3a347378e7f1d7a07bc0208ea9057a034c22291d7062a2324709849103b6221c7658133052e0dbc03484bb0672492c1ce839f1d69232615e8243053e1d52443c0ad002e4eca3aac88500f2102c39c92b12639111674682bd00ae3b1423c80b70096008487e86730cd61284765828f1c2612ec4434199a76a21ec7c18257118e17742ec80b700ae015401088c91c7e39a473c8eb702e2010475184450df619cc33584a1051e38340cc87fa888b015c75180d31d0e0af402a8e3f03de39e412188e31ca606c40ed83711c1a11143aa4e5380ae3a8c0568017011e3834728c29f0ff5238e18a80571d0e015471f80b7016a007c00b836f06ee40740998e55067245ec1ce8eae9193177421680b7016a015400f801708623a1471e8e671cee090c2a3817103de3a8415e80d31192475c18a88e306de0ddc80e81331ca60ce48bd839d1d59238e056801711c60a7c9d98e0a91c716f446c48c99d0a0af473b8479016e012c01090fd0ce619ac2508eb9051e382c25d819900722212463c0571a7234cc2188d30910f06644424445816e008414b828d0332380c14c8e0684af21ec21693bd093612742458f830bba015c02a801f002e475c18a825706e20dbc09d813307de059c44387fb254e4f4c222829f1cf238d42a38e7e910f015c02a804b1d463a0c7548e631c723a9470481ef0a8e01a425d80c7250a3a7c1ab83551ca23a44161873a84af21ec21693bd09363e0c8eb8315016e008424e801f002e16f412b83ef02760ddc14687fb1cea4f4c0cc84448ff723a438788cc888b015c02a8e131c1a151c6fe42579f0621ec2de80b5203a0c5405b80210796177426a842d0046005c1fe93c704ae1fec1468379088a049c0cc93cc8ff70c5400f801706ee0d0c099444586f24f4c46488c7024e4b1444987bd0ad61fec2224257816a40749e391db062a02dc02580210c7e4f440d8812706ee4bec146831927a64f340cc8893118e238c476856d238a47cc12b88871d354f3602b80551c26383470093cd1bf9066614d8198a7a725c449482dd11b14f4618a80b7016a007c00b802102660de419c82ad073a0a549e5c6850e094f1e02b80551d463aa47318e391c1239449e68547036a049c45f52a7a2fe4a9c31f4e759c1239d414e8e90a77b008c00b86c30d820ff29dbc49b09f54d0614d8884a51b1b8488750fd817202b424784faa1c3437c21b90e09fa70ff41fc866f278d22e6360866f11713e0e9da8e29914626164c289889c4b015c89c928d226d2b46889844122212616383898490f721ec02b8e2715a23f742208fde95a3015c43d8e2700aa3e0c21680b9015a38642ee8fdf031205cc21f8fd31c5222ac2ae88a7270238949a080571f322b447d34e2980ae389c02a8f831fbe05cc2ee81891f4e008c00b8f330b6a0fe4712849d1f322b460ef8ad11dcd386621690be90f721ec2168e19217e10e470ec4371fcd3866216887b086610e421b8e191fce015c02a85d90bba3f647dd8f891f5a06240b790f31c3a14f435986b70d7618a43818fd1066643f2712c0b9016a02b400f81af03520dc49a092e89c3b008c00b862f07f9386679985b51fce4edc02a8023002e) (ReplayFast.packedGroup 6 0xc141bc474f885a127c2918023002e015c2948eb707f211e4896856f00aa38fc0b680e5036216cc3a78e0d006e1df43a98e5503e605343ac873700ee0324751477d80ae38340808e6903d2031c3be475380ae34cc0e486fa8e9f10b4011801707f2015c74380551c7e4e1c24e808d1d823b0c03484b51d460af406b87f303de07cc73490351ca9127e02b80551c7e05b408080b5003e13643a78e0d093e39540d481d1038e062445393771155127e02b80551c7e05b408084d90e9e383469980ad002e1d4c048808f0ce622f424f891312d606449b18916922719cc9dc895d03224d8c489449f80ae127c2518ec308763ada45ec8bf277222f24afc05700aa38fc0b681011cd206240d988908ea7015c02a8e3f02da03940f9814d0eb249640d88117007a39e23a7c05700aa38fc072874f1caa07cc7b491648e9f00dc02b80551c7e039474380b5003e06a40d781b1022e1d3c3a992770e7214240a68eaf01360d7c03a8f831d2913669c089590b6a228c1d8c95f0af625a2138c19900ae015471f80e51d0e34cc080842d016a02b4011801f002e43f426c8ec31d8a05b42b4855d08763adc72985e107621bdc73a8eaf0a121d6492c8fe904e2395446381a7270216741b7903b23ce0fe2138c05700aa38fc0728e870a121d6492c8fe9253a0b24056801722ca383404782a91cf20a5c74a824304e1459601b81b7022d3fa602b80551c7e03940d881d7022e00dc7064e7591ce015c02a8e3f01ca02dc05a804b0f1639540328e75073a0c642dc93850e063b1c7f484b903ae49f40658e0c9fd302d40568235067a25f44628191123d39d637b805700aa38fc0728d33015a005c1a3836f2076383401b81b7032e045c3a9876a8f1702d400f878a91cf015c02a8e3f016a007c0fb81f31d5e39543c5c1c906ae069a1d8ce5300ae3a1c02a8e3f1a66040405b80b5015a005c01086fb225a184c751853d1fd20af48e0866b0d0612943c5828f1d8238340fb81f31d2a3abc72a829b0e064b6c47381b10761394e01180170b5239d23c5c0571d8634cc08080b70096005c01086fb225a184c751853d1fd2035c8e084790cd61a0c252828f1d82383474a84b5006e4d023bec05700aa38fc0f780e51d0e02dc05a804b1ca6087c3bf877d25061da4433850906323abc1ce834706ae1e2c72a4e5380ae06e470680b5015a015c00f8017036206cc729808e89b3066402b80551c7e43f42ee8e6902d20394080842d017202b427d84790b563b140c4855d114e150c24e8e0d006e031c26c51318d6e150287ec0571d8a43d62b185692143228c4c450859cce39b42178e68a07f3d7c37d4f8385363a8a7afc0b9015a128427d4ea5857a3a9275cc42f1c853a961618e909d0706c47174e51863e217a717c16f0493092402c4e1f853e01e24c6c3191101259626e8e2a9263387c30d8e2e91ef090c13048d584de46d2463c0b5003e06bc44fc3710351222e40e87c1061d1c8e391852a90f734e437d475da77a1bea3aacdeb087a377a0ccc42d10f63e0c0cc8755086e10cc21c875d1d0617648d0475d83321d5443d8f83113e1d7475285e08ebb21ec7c181990eaa227c21c8433016e02d402a8ea50eba438c82891351eda03340b781ef10be0af49818319230e0e74381835706aa468c8559151097e186c0328887848e220a3aec87b1f0606643aa8439113e3a9402a875d201e410c8148315057a407c44588871ca23c02445c055087240a412180cd016a012c00f801706de0ddc80e81331ffa059c03281ed25de1ca493593c3106d1d7643d81990eaa10e475293b5085a02d401180170eba44ac86b8315019a05bc0f791030066090c97787290e561cbc95a87870f02087c445829706de096c80e860521420fec0da849d1ea9222e0d8912b110e0de47aa8347036a42841ac9149058648ea3aec87b03321d5421c8ea5276a033c3ae90cd238a07bc87a803300b21cbc3c0821f04460e7c898888b06de0d5c4439085036a3cea445c0b7016a40741ce9085063245923aec1990eaa10e4463847909161d7424e829712ca23540348f6a8ebb06643aa88c7091621ec443888b0eba10b4011801707fa4a9c0cc8755086621ec18a93d3081a23dc16e89310c661c1c8f948f791ee263474fc255061e26467a5860e8ebb06643aa843910f602e405b80b5003e005c010861107de1d7418a813b06e20a34868862f0c720ce434791f3073a1c1c4858991063e186c8ca488b885a02e4056888b09f6259615e843908f2122c46a8f271ed612ec4388f3091ab0af40678439009600bc03c8739255a4ac402c816f218a090c464813f04c1227e21684330872236444f88d491b34ef46f2489f887210cc21680b9016e02b402a804b00421bec3fd9051226a3db42ee90fd019e0af487184fb233e07bc23c86730cd6128425d828f1ebe227c8a848d5887210cc21b842d00aa012c0118017227e37d48d0905d22fa178437d80cf030e184c896911b07f64a9c01984790ce612947b7829f11b223223aac87b1f060664216805700aa008c00b875511aa10fc220919920aa37ac74181730bc244440c38ea50df6184c8b983fb0ce61294449829f1ec523567128057085a01540258023002e415c8d38ded087a03448cd8e830bc2444c0c38ea500663a7c37d861307f64a9c8ba84790d0619cc25282bd234a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c425b8e8d01ca02dc05a804b0042075c0e4837706e2384c72d828d00c600dc06581f31d360b0c12391fd0822211c75a40d98bba451a03ec7fb017202b400b849d09f21ff472986fa80f3046403e8199085a02e4056805700aa089419180d922ea11048b984fb00ae0d647a780c5006211e403c83b58e56016203cc0c500ae015481e91250062007c39b807700f206c40db90ff21360a743a9914322761c6c18f9162864710b411293bd0232066403e803100ae02b40118017076a05ac072832306b2389415e93510e521cac93592590f0e2b44121931d0c2e0c7425184a5088a0ff4302825b052e45ac0474445863a02d4056852307de045c0d88235068618fa18ec0ad0046005c04883f903620c721e7c023002e122c8e9938107f10c8e1da816b019e00c421680570ede38949a887290e5649dc39b878715a20c8c7b184411ec90c8e1218023002e0c8c14f847904b618141fd432380ae008403b8079036e387c14b829b064641cc9cd90f6876b033c0188057085a015482b844102f2415402c872b0e6e0d6477d844508f201e414f901886b34ef405c80ad002e212c24e87fc84b30a7c12182bd00ea1ce43c492b104b209841828319068901d614f80748647015c02a9019220a03942844225823201f402b822504e3177470c4225844a110421f9198844b466c21e91a68233015c08c822521a509260fb93be844b066402b80550232402c07290c7020201f49d280b5003e4d4415e8729256a49dc28490d9044a06c41248f2127621c6c0d390cf068e4eb2124c19900fa046402b8225036204049d290c726a21cc43da82bd019e02b400b808f052e47d2112c05700aa402c0728101274a431c9a8872924ee142486c872b0f0e496439b80cf006210b408b8523044a439c12490df07a60f3c03b8f2121821c4c034888f09224392124c0570046005c1fc8479093a01dc790422580ae431c067842d016e02b401180170042135421e90e107f20ff486084790c0a090c03b825b1e420a5c14c84a3011e433c146939b06e2078a08cc19900fa015c02a80cd02ea09c408c824903de408c82a903d04224d443978781074a0892124c07d033205d4066803100ae0154124913720aa45cc07293510e5238bc93b85d110c243d48d3424980fa06640ba80cd00620844124431d8a46045a108c5d1258d0466138807d033205d406680ad00ae015400b81b1037206cc08c90551ec642c40f7808f052e007c05a81a7068e015402b9055226e45cc3a9935126061ca48c592b50e36499c8aa4119833206e40d8807d02ea033402b80ad00aa012c00b843d0e7604648118efb209602440478497052e414c81e875300d212d49a887290e6220dc3da821105c104661388e2503de066407281b1003e01f421e873b036606e40ba80cd0062015c02583591e9e1d4c9a8885f26061ca43958323063a3d5c93b871b10c23d040338119093e20dc28684590bde0ed21acc35904e201f43ae80ad002e02440478673016a007c0d485a500ae125c3aa86fa8ebb02b400b8091011e19cc05a801f03521694216875d094d1d4e02b801f057a0b2416191630e36450a39dc1b3036205d40668057015a01540258017276241fc7fb90a9012207bc24b90af00d212d484d85d9a6a20af4938435984e21be42f0827106b201f40cc8175019a00c405b80b500ae015402580590e5249dc99485d9226e415485888670366065c8838319068e0e748c545d980fa06640ba92c7115a0d0c4c2435980fa06640ba80cd00ae1cec2ec81ef06b23cd47a7885f06321d3c15e93031ead1d3e05b80b506ae0e721acc19903721cec2ec81ef00fa05d40668031016a015c00f874f258e44dc3a981a706b20d5c8aa918b05864c0a3a9c057226e07bc0ba80cd016e02d4010837106ee0a348aa82c326064984423918a8e9f07bc0668e2e8bb3066402b805520aa3bec96385d88e7702d4056801f002e073c471808e8bb302dc02b8055004206e4460837106ee0a3446f9031053640f2138c42d017202b402b805504e207bc0f68ff70bb2231c2dc84fe8bb309c40f7805500ae35cc03e819902ea04042168e1923ae176439d81891ebe07a44484271885a02e405684ff00fa06640ba80cd006238dc2e8807d033205d406680b500ae015400f821f036206e41388f3527623bec0d3873b06ae0d647ab900d1e811cee05a81b1003e015c0cc807d04e24ec40d485a1037210b439d87fb1eba10fc7b2473b80ae352c37d42718362015c21680ad002e02442d5849d092209c439d8ddf207d1cee02b843f1bda02b400b80910b5610b481f4271815a06c400b808f036605d40668031016a015c02a804b003e0aa41b781a7215e41cc84790a920fe3fdc1d592ef01ca127c395407d80ae0664138807d1d890e3e0dc838e893f019c1238716871f031c03b407d80ae015471f842d016a02b4011801702da127c291856f0a523adc1fc874f071e462403e438f80ae015471f816d020202d400f818912be22ac4568e550b6a06a203ed12d00ae34cc37d805700aa38fc0728e87016a007c473814d0ebe1f7c03e8e55034e1e2c1a38eaf05920c7c1c7407d80ae015471f80e5029a1d6492c87370046005c1fc84791d0e02b4032807d1c1a4e1c24e808f1d823b0c15484b51d463a9406b873a80fb039401b92fd036e01f408a8347052e) (ReplayFast.packedGroup 6 0x25dc91485948fbf19c431587fa8f571e2c034885510121c3c99f883100ca24b42dc859312551d76034806300ce1f7c325885710aa1eac404875d05451f7e03180670fbe1a4c15147df80d2018c3d488090d2212123c5c78b0cde212c4ab478b8f16018c03389550ce619ac472898f13161f7c15182dd125d1f7e032806900ce1e8c91488450c9a1c34350897f0b2a16e44bb478b80c6019c3c587df12ae19ac4cb88eb268e09544c988568fbf19cc4ab478b8f161f7c339884b8e1e248a423c6a306111e2e033806304aa0a943d18845268e1c3c3c547df8fbe234c31e87fb8e0e23ba3f9c10f1d551f7e3ef870f119e19cc49147df80ca01a4031806704aa0a943d287a30f7620f491488450c16183c9a386a10d460f5c2ca830d02021f7c3358963270225e23efc953270225423c5c9370cd6248a3bec3cb27211d7634b84848eb323e438788f08eab0dec820475386da0d8a3a7c36506d60dbc90a40eb81d6198239dc17500624b02391c2f306da0d9238ec3a908311c6e06e80948e2b0a6496645ef899a0b4432d868e8bb34af438a40b98172216c836459b8b5214f2222c02f0889143607e859a8a13090c164826089f31af48c284d98bfa00aa24fc3b71d9911663109070888b031438e80588823080c1af82cf21910f3e33585ff08ce197a1d8c0311e990cae076832b25910d6614182ae865f090c130825d0f0e1e320ccc045011d046603280e903e6499203ec5610ace15b466640798c36421a00bc055085a066403c8017065e10e421b905d217e015400b807903320cbc21c9029085a10dc82e843320a2410c03e8f01018a1fec6bb8031020217748eb8189201e06e40ba92c1203e0464824825906761d3a197c055085a391421a84311c8638f43fd807d1bfa38e470c80551c8a348408085dd23ae06247198177037238d4448829f06ee224a191c5b303d101d60dc8074863b1ce43c4825a84e316bc2a042258a0e14aa108c58b0b9d075e2ce81a881b307bc06987f2816b0c649ce407da77a01f2056c5070e45012e29086bc802f066403c80d9087210dc0b58017227e45f40679351057a1ca4935911b2276090c8d6931c802f005c0cc80d902d6040402a80ad0312012c2de88aa8097066406c816b00f2040402a80ad0312222421984390096102405a913521c63db406681ef0bb102d603c8409081a005c0cc80d902d6040402a80ad03122224216843908662364025807d0ff6475c05a8f27219a031486b9351057a1ca493588370292099205ac10100aa06242e8816b006204644639381016a226c1b8836d112d02d60f780cd016a007c1a38e83034d046608080550312077c44880b9837206cc78b40ad8bba005e00b90a111464b9a00bc42d017202b427f819901b205ac03c8437086610e421691a102324c1c38488ad227e008c00b83fd067218bc48291ad1301046603c80d9086e10e421991a10332040421680b9016a008c00b8119081a173c9c083fd0e1218bc4c041198e1225b206cc0790332040406c84350862151c08c8ebb03ae08444b6857b044908462168023002e084498383f8844b10b4112894683af01e406c8431086a046475d819902da151c080842d03ae09c418e834311550c7601180171e66430a138ce531a6e040405a8055116e25cc0c4822f1e6616d44628969225a25f437d90210226247c1b688fa83af10b403c80d9086210d408c8ebb1ca606640b68547020215d426c85bd020202d40568055003e005c455895912d60624117853d117e06a48108e59122e4bf4708808f01220dbc8e04119833203640b680790a8e040408c81d70bba10b405c80ad09f208444b6857b044b0d0c4b94211a772228c1d8856f0aea26220ebc5dd042104660b68547020210b402a81891156084479985b50232008c00b93bd00fa1fec0eb930b07f1084645688a30af622da0ebc1011bfe077c4484119915604049bc88a70ade16f445640d98332039403c8101085a015406c81191cde06240f781d7096e102c20484bb1d9e22c4455814d1d9645fc3ac83cf114e1cdc75e83d3007e22941c784911c25075e06c81990202015408c8189111239bc21681d70332040402a818900f210b4767842f04223af44568e530bc1075e0f78e8d017202b40258ea9057a034c3a3878109fe02dc05a80ad0ba2087c0d881b325b6396a08cc0d900f2066421682711d9e10bc25b8ebd044a04640eb831d03ee0c8c75a431d81ca012c0a5927d0eb2018c034800124b2384c765849706390c8e1ac832f064602d400f81f31cb6443c2dc81ae86b3046403c82711d9e0c8c06c84b7016e02d40568899111a08bc96d8ea90e06396c0f98358823301e41388ecf064612dc74680b7016a02b418f8eb50e06046496d8e5b00ca07cc75483599da6035c34a8f288233066406c82711d9e01e4746831f1d6a0c8c216842f1d7a394c2de89090e06040402b822f023243cc43d8629225a1adc29e432384e23b3c9638e28844b3a3415e8ea883af035c75440d980f2066405a80ad02ce05a473780d91d7a10bc8ef8ece81b306640b48e6f02ce02d405680d90479050635986bb066503662168e5300f20664080816702d239bc06c8ecf096e3a3405a80ad0096008c00b82350362046443d912d0c263aa429e937707f60af406b91cf08f212949e98e130282018c01b927a8233)) (q (ReplayFast.packedGroup 6 0x45de8bb895ca32f15c42ba8579142946262fb8614a2ff16cc337801d01120fcc6fe51778ae615dc64c516b86e20d941b382ff016d2dc667b85071999228e4518b75172615bc5c148a396e2228c2bd8b6a96e32dc42ba8b7a92bb295c50e856f147123ce00b88f2915b45dc456895d22d545ee010824f050a03028bbd17f22f645da05bc0b7225945fe65c8ccd0ad231f28bdc55f0aea321a8bbcc990aba33928b5ccc10ac6320a8b2c4cb08e5458e2f586790c9102de05b828ea2ab0dc487c836503fa078a8a3c57f0aca15ec50951438a1e387a896c371220200ac892c1a120dd441e1b890c10342441a887d10f0ada1604643510f942a15a451e510786e2430486f819f02bd44160c290dea2030bfc180802aa1ff17dc12750fd8d9a1b2c5d450f983c6079c06d823c9bfb37f425750f5895e037427f50f38c72265a5e9cbd30e1e2eb2872c2d10e09437e17c839321b31b8419950d389a61c12867c3630c961af2864c3b908e1431e36082ff0bee1af2854c5b12151426e360866f20711b6e36d82f906e20d940cf81a12135430e03582a2a1830be41c98364a17f0be41c9836289f31b7427c50b18f722082411c823105942a60938542a143168c9c6509b86660cf40af508787de14ea83fcb371e2e2f3a83ec5fd0d7941ce2d7808907e212c2837c369240e0d9281fd1c30dd540f61dc903b808e0fea81ac711159d40ce17c836aa0631a7c7b38840a05f141c811c50519bd4086683871118c9406e2d99246a0330f644ab500d87b24df27f6c0db011d3fa613493389cbb39742984e539ca621027c6c5e50da23e0e17592eb1e713db61bd83269ed317ac7afc2eb0da21e7a4a1c01712853d3605d8234934f043c4d34f359cba1fca794c143103a1d940be4f1785d609541844f1584aa17941758f8d0c193c2e17583089d830f148174ce18abe15c46704ea58f820c3274ec2eb06193a0e281852c9ceb210442187c110360c34352852e9cb303740484e53903614c271bc4c108e138be683855b19cd38a61ec920c9c4b0d8c10181a89c3f1b7c35e4e198dae18a26ffc219042a2942371c6e30c5137f623b84c1096122f645e8aa09aef009c23b4d738b5e0fc49b24d0b90a220f434f4cd781de04ca464c0c91191253e00b894e98b7005c4904b97a45a0d42568cad10e1a1c1c6664ad199961c2466d4997932e1c3c38587111a19265e4cb87090e0e31724cbcc6f0e1a317a4c9c5eb1225262e5c9871116d126265cb870b16c92616013801d0271260e42693389303393c295497f82020c2a4bec70b18d513c627880c0844f089c060497b878e11da4bcc0df03c925de2978973903621024b5c4cd05a225aa4b6c6dd0c511d5633b875492d70a54014847692d308044b3c0f50351258e43c87b9102a0c2c352852c92c3037c27f43cd879a14b24afd03308ed236636888d8915715cc455495d8aca15ec63c4959a77621e24abc507266e48ac29549558226043c4d249538f7620b24a8c6a90df525369a4887d257d251e66b870f186d247e5ac870f170124762f58742922f103430e491390a62144326490987ae483a482c8ef11f71c3c3888b9091df2d7c3868b6691d718a4318842291cf239c388870f1a15239e62d870d18d5239617686cf0bca45da471c3e90c2923861f9861491bf2b6c0898cda91b3214c42848d396ca1c3c5ca48c783f20302462c9ff081a281a460c7cd236922fe2b78571193922f610b8a04916f08640de48b1816202bc14a8025034d22b62b785710ab63232455c56f0ab6284a453c565145522962b8855b1715228e2b7857116e9226e2b8857313bd2266068907c912f16b480d489383ea47f2448c1f523c501d6069807483b303240ec488f9e2a3c2a446c0d72745098e0668262802b034400a42c5858a4c6a444c2c922f521ce25c88728e9f1ae43a743598cda0d6243dc0391c3d21b63618fec8ec312fc3b0467b819619ea433c5051d39217601b92fe90b7032c880485781a621b20ebc20503ad0e3e01b838e909716cc995418183f6060239ac0cf0e691ff606e87fc8ff7031442e47df8c3624ca3a9c2f30ea51e8e334936c8a1b08142864655840a4b3a325c659242918de32a86370c9619a44c7875900d2019c33688eb04aa43e432a86370c9619a44c7875900c601a4033866d11d6095415287a30f961e2c48e922900ca194483a835f0b2625ec91887df1339195631b86550c9619a44c7875900c601a4033866d11d6095415287a3245201942c9897b0b3a41ba3d4c61b0bb11e2e0328067269118de32589970eb2192c31b475d89a60b4406046378f161d7423c806500d219d43d4882f0b2618dc4bd47a980d2019c426864d0bd618bc499463780d2019c3ef899d0c6e200c422864d0bd618ac49946378fbe26740348063090a1ea426d863712991f7e38487a98b72261a3aec6f500ca01a40318671131e4d1c42a88091062121c2c983cb07b225ec9c689668c971d64387864b0f16019403489370cda19a43ef87a30f5248a44048593267e24ac2dc875c8fbf018c03388cf125e1eae12a82a48ebb1e2c37a806900c6019c4c1866d0cd223844bf8255054a1e8c3d492291012121c1e583d912c214ec03280690a0614442ca89748c971e2c3ae806500d2018c03387ab268e192c7db864d12661a843ef870d0d2225fc24285b91006) (q (ReplayFast.packedGroup 6 0xf3636a93ef09ae500448586dd13021c3c1e68c6c93031b544c08b9893130dc41cb819f06c9260636a86e117c233c4a0088e90316208c9a048e986e24cf21e6c5e716720dc42d68b6918de31a433c9031079a0f2c1eb818b183e4c2c27784510952071c2f04553967216b41b8855318e223a4a0089891216260488390df217e0e4c882904105a20a3c00d81830bc24e249744981a42e2d2465a8bdf07b2260478b52178bce255c58d8cad12f62efa4c4c55318e223a459c83710b5a242c4c486c5277941fe1eb8c7693132ddc4ab898898e32ce41b885ad0cea3f8a49ac5bf280924961ec8c708aa7154c4749401124a1b1449489350e1e485c0cf8995251a25c25b1c5e712f5265668d8b4b19e24f945f085e7274925ee36993dc926b23a4a0089250d8a24a449f8c6d1892179c90b818b033e25c449a8bb692e32ce41b885ad220e42fc1c9910520820b449f885e0926b4df4416859092532da43878b98924b23a4a0093ef167244941b892db27ea4fec35e8393072a178c492830512521c3c5a58be119e24e949f249298bc6067c9f78b39161a2edc49f8c4904aa1b4c17593fd0fca25ec41f939718d124964858371167244949f792db27ea4fec1c9818b11d25004492870f17320c5c09293fe924b1af42f1837116724fec1ca819f03164fbc2d68c6f127e31b45b493fd27e225ec6348679062e40c498581cb26c9242e61d88fd8e1e336a474d3ef09af135c62a48cd979e4e9483f4553a7de2ce489283710d7e154c96d93f527f61af41ca9407124a2d8c5ca88cd0e1e23a44b8899517a6242a466c8cd126a23f45e98928972b067c35f93ef16724ff44bd863d0c06006c1fe93f896c7141c5b1870f0682502c5ca523b8042008c30186312475502e1a0863d16e650261eb903096c71afc35e93f306822d9c5b18b64a7e7008401186030c62316a5b1c5070d7e1af42f1837116724fec1ca819f03164fbc1a093fd12f64fcc5b14925a80e1afc2a99409124a4ece592870f15fd249659c8371224a4fbc96d93f50d7a178c12a89250e1e2f0c9d98cbe924b2ce41b8912527de4b6c9fa86bd0bc64fec1ca819f124a2e9c61693fd0da60bac285897b0fca30d441f9396a81350243878341170150261a08b58a80f4fbc35f8553280e502467e92eb04aa2c0c3878b3499fb31443878cfca5d7502c3878cdd25d62f32a05cbab25d630f2a04d3ef28121c3c1a08b8ca8134fbc1a08b5ca80f30bc3878cc4a80b4d842f04c7187ae31c2a01cb17045e3dd290bcb3906e20d948378369242e0e5c01085bf1c094fce33c903126160f2c22893f292f72ce40cf83710bfa44b404485bf26c225ec191804727e55006283850b19814ffe66d8be114d633c42838822a7fb46141e393f2a7f7433c38253f9a3de4fca9fbc1c50bc14fd60cf83710d6614840119185078a4fcc872c39521ca0d8a9f9c5ad27e212a404185bf01814fc627984eb01814fbe2dc8b38a67f1aec99f51bd8b6214f27f9cff3237932ee2b28cba8bdb17b418453ed8c8e3fcc2c944d98bf613629efc6cd27bd4fae1f08540a7d31a942c853e782020f2c2a153e597323c5c5f053e3a452475a1e6c2f306d20c5c134810107994d0619f8a6a9a17342c9a053e181ae1a541609248a7bf0bac9e753dd84aa493e175924ea7b709a433b8648a7b315e42af8a3ca6a321e440a93510a59208e369882296732ce44cb53d79c9e14ba9ead22b0f6d208e0a18822a7a71b4c17587e6a7a30f641eb8c74a79b14142f38f70a78f0bac36d4b39a1e62ce49e38c570e1e34129e3d0f316721c343888c62a7870f4c82845ed9e9617b29dbc2551e161ef441f92ca97a7095497548239046164259cd3b70d7e239c2a985e717a60d0448282eb27861c3c7c78b38a7874edc35f855317a60d0448282eb11ce179c5828f8f84aa3e3a975c2eb0bce141497553c1a696120a393c72710714ef633a86faa7771c3461c53b78e221c3435f8b0b11ce154c5da834126722412858c30b2162152a9dacf5b0a5d44961b8802522494ece12a82eb0a164bae36992eb1e154eb699985cea74b1b4c17592eaa7470224191539b87ae3dc29c6c2eb021e0c2a9c2c50b26fb0bac3698852a6db062c0f1536587961144254535182020c5a9a3c5b122b10f361e693418bce19223d3c255054a1e9c187533f9ae60f84880533985d63e5612a8f94a4270bfc1ad92128ec71ee43b1533389a648c2995c183030a078a411c8230a954c6e26585ce89e313a4278530ba66e4c1e7f98646a5ff0e5491882d10ea54bf629789730d3d3fa622b848292af115c1ec822512ae20640c5884d1fd20da297dc2eb246d4b6e8378369004a4b6a973d25308554b6e014852104954b2611289730c1d4b1e1ec9030a427484c91852bd85d63a062838e80a54f010c09c529b821e397290ac6cf0a0a3dc2907d20f18f2159c5084c87a42a321c2b08a14a50b15f4641527d81f20582933c6dd0e09492e05e84fca48f19dc1bd92308a33146470f523b802e252a915d2290b2148562ae85771479483e2b1857d1455481e26f84db18393cd602281e69293005c4a446db821e3cd22a9c37105f20e4c86f90bf24621b6c32585531c3d47f62658470a3e70f4c90751e38906201c40c51d78a0e16428e7c1e303ce036c04951c58a0e46f28e1c01b00520fe28d6c3e30c29) (ReplayFast.packedGroup 6 0x24041178f7511e5240648089439286157c2bc89c492872c742b689c29203250c48089458e1630b24a1c55f0af22904490c9d726722792480c56d0e0e28da2a9c2f30aa624044908eca92032ce42de855311e71c1c476c70b183a311c2ae8c3891a3303c2b48c2c8aa70bcc4c48371167216b427785e10b7e08c448081c5062d123e24786fa816f4e3c67e40218042076459c85ad016e154c47688f30b7a2c9c2d68b3300461574a014553816e2ce401081d90b5a18f42de88d1068631fc4798b0f163a15ac1a189c2816f00840ec85530a4e2ce42de8b39016e2514277890b0b5a0dc44a182e90d5e16e449486fb171e09542509401224a08bc0f281e9031604042c889530619250e59c80b7128a13bc4a784eb09e6242c2d6837127de262448093f1171e062c1ca940106c6411c16882850b221c144a186b30d521ac436e86fb273e126c24784a1079207a4091912c928b2ce42d685bd0bc216e4117904f280224a489089951419250e41687bb2242277c78b89ec92030d948378b5306d102de59c85ad016e1aec3e4853b129e4cfa2a9cb390042076431e85bd0aa624044a38343123f2c24520855d1431240659c863d129216b4479c0b70d764cfc29d4553967216f4010863d06e216b47f185e71286247c479855305d2484c2dc8f9516a2141c48085e1094207940f4818b0202164497e882d07ae214c5a686d316d9240628385e70b5a0dc41148bcf072a48c41b386770316071c823930b0b22114441684a9107a3dca479c8f3002e24045e9894492872ce42d680b70d760ba417f8d730a763e541f088f3225902de5b180b6923f2ce42de863d1286154c174891e8aa71b5435f837127de44142a992da98ff31fc4e2855d138131fe2bb856116212c262bb8561191128d665e8a350ad631fa010cb390b7a2ce42d686c506e21bec1798021161207648af85e1094207940f48125224a441436a85530d7a48ec38793f2a2bf0d0459c822f00422c240ec91259216448450e855d1489008659c82f30d8a2c242d684ef0b7a441401085e1045e44948adca0d0e1e29aa011cb27166615844e7402185e6262436286d525fe18c435e8bcf0042008c3015125967207642de8b09068244864858561223b33c488bc70f189144169f7912506e22ce435993f525b5413e6638cdf0ac2293a4c8c9910611412e8278e3d086e412a86fd34f0ab141fe5d98a09028631127b9c3cb0d3d3dae2f38fcc9d972ce44c480b7072a2f3a67ec5ad07ce13bc3e485430a2616b42f081d323de12a2468c01711a125f6383897c96a700847024957893617821e6c22f0bc1076659c85ad079a1b0c1b886fb0cea076405b86bb0a7a14ec6b983e109364fdc8b540b7967216b41b8898906c61a0c14282d10e0a1acc29d8d7307c202da341c957179d076659c85ad079a1b0c1b886fb0cea16f45a98393072e2d8c180835b06ba05943818b390b5a1aec3e483710d861bec29d84a509361a0c23c81b1068e07644a4933e98e317944bd41d998e233f40ec8645097a448484a903722be3a6c7a3914900a20af40f980d700664f220ecced3228246048b08f730066090c0ec4cfd9d9645e48ad8f6b006609140ec4c71a1f6445c322911c96c70e5c1ca8393167216b436183710df616f45e7802120de31c40e2859b0a86140c1f38b6298e316f42f084ef093614ec2818b6391e6005c4a48901128a2d8c4684bcf8b5a4fc449a4b85876e109a490c0170e1624825b2c45719592d4e1e68b0986e20bcc9af497190f21baa4abc021051d0f361e6895705e60be44b8870b161125c64ab82f905e60f3459c8b530e161c1c5da8b670b7225c42838c5296a72ca41e64b0996ca2c245d9825505d61b344ec830892e3179c9ef4957a7de2d4c1e68b850e162ce45be898906e22d9c61c8c5318d62c2c49c82550a0e255c2f3924f18522ed42de8970970b1c1c1e64b53879a4fbc5a94b6f8e161c1c5854b538e0e1c2c5be8b2906e2314c28393510dd52d1e283850518792ca63838aef8e1630e2466c3d920fd0f361e68aef0d5e2ce42d68371277a2ce42de82f905e60ba459c85b9119a149a589c70f18d923364948b130b5a179c4669401165208bc7ba8995179d2ca659483090616095408789ce96531edc3cf869d132a043c50648cd99be14144664b1399822c9c66c8bc5198e142c5b14aef967216f45778b3905f20bcc2dc863d128e234c67e8b13168e1c3c5844b1384aa2c4c6518bdd07ae3c5c727822496271c3c60d83d725912bbe86f85e716720be417982e90b7218f45778507162631c43878b31162a2ca457a4b138bce3e3c28385e716262e245b98b5316531b4c9cd4b138e1e50245ab4aef8bce44145948aef24122c4a5a8c5e7170a2d445b792098a0a1b4c92b8fd4a20b441412a92eaa20b2d743878b8ca1bf0bcc17490de922f19e448b50dfa766247e2f38f8f123d2d26615870f196d0f365a483cca0632d2c12a8b98979f31545e78c1e98e32c0c57e8bcf8a0e50225cad2092219149e2938c6c971f2cdc5c78bcf192a095417583d70bd92d262de8b3893371c3c4cd4981a7121782411c50b1045154e1b886bf0daa4fec1ca8b950d790f3659c85ad06e2154c35486fb0cea1b7437086d50d8e4fbc26b9401079a265463685e713012656182870f132926065868bb718d209541759257272d)))) (q (q (ReplayFast.packedGroup 6 0x145e28b904e8887110c3fc8224a8930134a24544b819e034c06b8e6ca893013c0298e3ea88f07cc0f68e32a88b0e7c15f840ea8871bd437b81e4a5e34bc497753bd8b624ef286ac50f26ee14ec02390d48e4f141c2f383d90c12115c3935441808e14ea910d20d0a0a4882a1fc50b1dfd50f6336828306ce0d8c35c80fb03ae1992a1dc29f01924ac48fac7b123e950e60219388a86f16c42a0528585a24a12a1ac4ef132d50ce37986f103c51ea625f87a8a0cb031402e4fa789a61a3a78fc2d1052910a626184288d4b16bc2a1454d8d4a15326a0cd411af206e469f4d41836e06cc6a04f0f9e1e06dc0d98f1e9e1f3c3c0dc90649f333e647734fa59dda3e7c0da8fac9f2f3e5c0da8fa49f333e9c0da8f988eaf12fc3ab5431897e090c3abc3a908621d5aa17c247097e1d5a9aec5e51fe10c7601c829f063a2172110c2210f671e043d94e399c7205ec0b790429c7350bc71c4e359c6a05ec9ae542f82e23aa271ace7f02e238d2a16c025026503a6074814ca8571c1c557542981e204caa13c24b051950962659044a847162c0d4542184961402978d2f105c1505ea0b8e5b02de3ff27fac1f11fe9507e7188ffd08723fdaa0ec2c9106d435607690d4a8370ebc25d8416a83300bc02d541782f605c47185415815e02f427d50c989824322a05c0192815504e01380190cd619a41fd541185e20d3aa07c20902c5503603380651e114a2612282992511502e01383faa81300a401383032309501e30b940584864c726bac3770cda2d4a565cacb1366086c55140d581aa35d28a3c0f5228d0efe26483bf0855500e99a8417001f003c9ffc01311054ff69fe821b043226b29fec9ff042e2a6a735c4351cd54d963349364a7f7060c9fcc0ed02c1081e1038162a253043c89453f782263ce290fc0cf243e01729fac4b509c94fce1b68316a7cb1adc2cf83c723f94f762e293c9899611ba4a1c943138e15c44e14b21964e2cec2b989ce928715fc2bc8b208047250c01153bda36e14ea9d9d22d0b214eae144827b16714e960fc81a6838f071c0fc81a7003e4cc298bc0d7262d15562aa855104954be602692f8a73712dc2a390a2a71f12ec1d78414849b0a44146824d0cbd4dd607a81d6a6cf0ea4218852907b54d962f986608ff320543fc535d82de407a9a9c0cf00b94d462fc8074a69f48740de48e98d6a068c474534d897e090c3ab534184aa4e5a99fc5050a914a66176879e8e2700cc3899298a67b0dbc9a6530b8ce24c16898861480eb19b49a94037806e01d2446c2c111190b160fa82c4a5ff05a497f4b11811a2c427bac5ab1ee9442e2d8935c91c319cc470496b8cb625aa43dc66f26e90d661b7835890bb032443d40c7818e21720c0c0ed03010966062825884bf014412f48c980a6232278ec0691e3912ae161910a895312ac37a84a88eaf186c3ab8078a5ff07bc89052fd887a00d402d52eb8f221cbc02c800526394b6e2d485e0a5a7011c905813497bb085491a43b387662f72964c6dd0d1a1c1295dc26905594a4608992c4a51b0dcc37d43f9808e0fe2942c0df2575493e922921d258948d6283810b0a5a48d49224bb38e162eca91dd0c51f6a3cc4982901ea42f011402381dea4274e2c8ae84a6a2d745ac61d45c38b860302907c5070a5d48262888515035d45e60fc81aea2ef011c09c517385fa06ba8b6c127045e077c286853ca2d7307c2ae8c48a2c30cc435e514984de0a82468c8d10abe15d4608510386e2270287dc3e50a2615027aac20b06c93d1e7a391491eaa0a748814f47a1f60a6414f8f46a1f73cc414d90faa2bf09bc1a651478402057a33dc03b0cf533be10080f502b9337e10181ae96cb337c5b28ceea25b0ee40154a1988ea17d450c510fa21e3eb49d58e2ca24303940a6510fa20a39140ba900ea20b05a40b58e6ea0ef0b3c14a504f878a11ba811c4cf08493a9e753916d086645ca7b9d1fd0b3d3b2ea009023198d35ce1db907699fb451c8874cbd81f21af2644c11d00552f3e17a82f700550bee17d8bce98ff01149484b17962e2cec2b78b2697a702f42124bcf85fa00aa5cfcb9f142215fc63e4b9f8af215c450a495da2ee25749428ccc929f3ee418b82f50055251e4a789468dcf1b9c28d82fd0d792e3e2d891b70056047c29e4b63811a3d4a455c8ab241d2d4e2d68fe281e303c407986bc96a319b437d4b4d816602f411e422d8b664d9a113c22d044d2cce10281ff03c52c462d992d296130bb41758b9e948303dc2ac4891848e22424f2c4db13c928d69b080c10102225a50cc3b90c2927961e9856f234127863368377138316b437d49958dd2265a341c9950d0615dc2ae89fe932b30b4607856b13f9251e4a38c3a929f253c2af894f0af227fa341c9f90ac23042010c6830041255e2b68a36929f30b42b689fc923f247c51a446388c6479a4a4ccdb14d61584678494798921584506468386e20be459c90bf072641044c482d10d05154e2568463a632118c8f7402183b2154c0104921924215d42bc89c092432c3c2c089c2920315d42c08a2a8aa72ce42d683710aa6240436185bd016e1bec4a48921128e2c442c089c4928f15a42b689c09243251c4908c890b022902490c94f0b0224824a7c70b1821251e2b4856d128d25262d68127045e255c2a149479432278499c89d49203154c59c85bd0b5a) (q (ReplayFast.packedGroup 6 0x1c5c26180150d821bcc35f86c30dde18fc31086170f0636dc6d985291902303c2c182dd0ba2170a3c1c6bf0d861d5c98e8243071e36923abc2cb057a374a38bc0c7043a00540f081670d821afc68b805f0e521fbc935863f0c2e0f6c6dc8da71b9613a6121841b857a4c721edc71d083610646db80a900264c721c7c5290e1100560f080150ede1b0c36083f7093a11e41e5816709d210e438b83db1b2a352c3958737071d1c5e080875689d31b0c36083f7093a04040c4848b08f2059c02f87290e561fbc39b92b309d20e3c40444e99a964e3c6a640158d861b041fb847902ce13a400a84410f061c5c9c388991b2d1c5e37886ef0e2e12b23c1c6a90d7e1b0c36286ad030a15644568c7916da08bc0898aaa8e2f040437886f30d7e1b0c36281890bc207a44518b750e2e15c49ba8d41155100560b381e1079613a41ed872b0e6e1ca436186c107ee11e46f58439002a36ac6e7880b10ba353a274c6c30d820fdc23c81e102021bc4377946d008a12b49c584e90eaf4acc0c4471798fa044c55644e982ce0614274844100be1ca4395873324ee49ac39b88110e2e35b48908621014e36bc98b8da08e2f185c31087171b66427c6e9471790ba452c6a944e98c2e36ac6a786211b7637dc6e782cb2876427a1edc6c10d86017c02c8441087203146f58ddf07b6352a00ad26b0fde1b0435f863f0c2e005420d84190152004c98e876f1b750876063821d1a6214a469386c10d7e18fc30b81e10de61b0c37783391a5234b402882bd04864c743c687950e6e1fdc2748757087634dc38b8d1d056e0a7c42e83d516451c5e26180dd09f6124469a806907561c5c07280e71a42348c2ab93a08eaf1afc361870999021c1c64145c3961e13fc27b8585810a0ada274cd311a66345c38e421d9a4e031c36086bf0c7e185c36183f708f234a469682bd04864c743c687950e6e1fdc42e8d1d008a08749528d32843b1b04361821d086210d46988d3707b712741fb421d8d821b0c38e84191a620e9c1fe41e1806200f469340c782ce370c0808189018e13a469f842d01ba112c22681e1007e08720f0cd311b2636dc6e48ddf019a0af43d4873b1bce07846ea421d8a5208742c28d32843b14a406e83a9043a11e424883db1b061fac02f87ef271e34d210ec5c300be34946948d271a5a090c3ab80d31a7607842638d2f09fa07c41cf85d1043a160c41387828b871ca439787ef0fda428c2c184b30ba213f2274c1011b86031c31a8339031210b40b38d791b5211342748d931a4a14a401f858580be1cbc3f685830e121612274c0dd0362015421686ab0d5e1ab40d985c308f213a424883c91af6080496b80f522f600ac0168d8300be34c469a8d331afa4e3c3f787ea9b071ca439587ef0fd235f46ef938f1bc135f6294936707b60eac6f44d7b9b06348c6c2803f12cf4d9c920805e8b87037437986ef0e36024414b82af005a170c6c18d7d1af6090c4b3805f1a45259e39487310fde1ed46f7938f1b0e17bc3ab8d888b87037402a820127424b5c4b3827b0b8536a66e181010672031c6bc81b1031210b40b386c10de61b0c377844f008a08246cb81b310164c7c7d08fa307fe02c414b82af02ca36a4018805f0e521cc43f787b528ca37be6e58d85259a4e746eb4da980aa1bcc37794531a45202e6cb8479092e22646968d371a6a34cca2585d3096e202c9c748998062017c39487ef1b524e3c6f585d3096a22626d4cde91bde174c25b88989b2f011436086c31b2a3494018805f0e521fbc9c79465088a365a6bcc44b1a7f1afc3788ad38bc2265a222c49707fd045624e931e818f059c2168dc302020ce4222803100be1cbc3f6872b0e6e1ca43f780c70de61bc40f48189022a350410093a112ce16d4a2d48099b2a4e3c6cb4115806210b436181150a5216143ecc70b1531045608a8809018a1f62404c42d1a923534224938f1a951f6603b93250fb104562168da91b4a4e3c22481148fb310b46e48dcd089a11249c7847d1bd511166928d1d037234a46938d2d074a1f6208acd4b1b4e4c946e540c788a21bcc6e181010de207a40c4937502ce10b4018805f0e56496439b86f31b86040437881e90d82350406380e7022a516c1e885e109aa34fc062844500ee120c404884125962b4c3878aa09a7f11346a440c79af234fc0638d7b053e35faa37c5e51ebd51969c783a70772105425b8dee9e6b1bc436086f30d860ee482283ff0b3a3cd2a2dc6bf132d370e35f8dc3132d43b62f290ec9b8708bc2e885bd28b61c3c36186c528ca32fa5bac6bf0d861b146418b7502262ac268bcd171bbe10e46984d17886210fc6994b178dde1aac33086bf1b8636dc6f08ddf1bce191430d8d16917f1b1435f86c311461b0458b825519a222fc683546d8d821b0c9474a8b957a043c545546b98d21c3c68c54698e1e3192a33caa702262da2a32cce3171208bc0898ac2a8c7043c535546181ba1782a2fc4f5145708cc2f049d793ae26b40898a2aa8bb00fc9b3545b8d861b146168b5b02262a6aa2cc6e506654fb622b93eca8af19b42fc866086c30d8432a90cea8ab17e43428660a8a708042e585c50182259c04082b6a8a31b0c1bb926ca2230f142cc84769efb19dc7be4e7d9cfa10e488851eb803647aaa27c043012d51363878a02a10f1c1c52a4f558b5e421a3fcc2051ea9) (ReplayFast.packedGroup 6 0x26343a3801f03f212cc060879106f6009469e8da91dce12ec774915d0c2e22cc76f865b1cd5457634790a38cae3be637e86bc9b5334f4312915d20e1263600f81f901864b8406084c71dd513c600f81f909e21e7606192e11b520302278ceef01ea3b5c0fa8edd00a201943bd84f10f3a4a5c94a898d0a8a155c773861b27fe10724c6c79d004e449c7738edd0c36014407a8ed700ca1dec0fa9297255a4a544c6940f02ce1d849598dfa931b3b7430d80f51dae01943bd81f513191e7607b80f5097e12f47738ee9240a0efa278c6dd0c2e3bbc07a8ed703ea0dec76e805101f203dc3bd80251a7a1af42fc8e6b1dbe091c1a4879d04ee1914774888701ee03d4013801f03f212cc25c84bf08e23bac77384f1240a3b323cec0650ef6038c3ce929d24de4b740ce84bf097a162c77392031dd139ae14a90a7051d379e9708da9898a3baa3fac4cf1dcd1dee76e85d385923b8c1658e9089a312e4166929685fb1fdc772842d0ba64b840fc8d3d09a23b9c02984b71bce0ea49cd90a31cd61a5420b8ed50a8a11e477786171ff617bc3818edf1dc6019c0f8839f22621dec111816702be503c17e80f922c1134677285d309a237ec777803502f61a546d444d18ba6083497084d509a2015c31087a11bf60384772817b25fa1cbc3c08ef91cf61fd4111405b819a05ec02d52e181a237ea959c05b000e105a739c31f0a1107e66fd92b303f2082476a41f99ce63b7418f82c925c207e476c80cd22763b6a970c75f24aa3b7418f85091db54ace1058ee2a4bf497c03052a984960a52952c48b09f549761638dfaa483033c6fd478f819e4bba0fcc1fb03f23b543c78ed6a2231c747724e739dda0b1c0bd81fb1db103ae2cc80eb2221107e268842a84cf0d240ce41539dde12e406b8617057202fc2a2841f1ce63b5476e801183ee013c18f8153252e4aac958801104cd054e005800d02a547fe34a80d705720b3c76e8edf1db622cc8ff8fb09ce7108473952259dde02fc05884b9097e12f47758ee71dd2108420f92250bf203ac2da84fea44b17149014cbd81ee32f28e6c16702de465e0ae8ed4a2f7155c0c44e8985760a6474492d0a2bb10b4061807b1db237ec776817b00c1452e008931ca26307c415f883682af06140ab4159a4ba09920abc15902aa055c6bd512188963b32864c6951d21421e104815ea0fb1c0c77150178a8e3bb27f0c0d100b93ec614c82e29f4b132c888488780ce221a7ccd39d1dad3e2e30d84bf252a4ac420b801300f13de606b82cb086e1ea27bbc48b21913c162ce92028fc34c3c76d46818fc21a0277cced901c207c473d8ee29de700040068f8a99df3b54163930290e707fc2ce922503ad1fd61cf8ee28fe310d477647619bf6104621c8eec833707ac2088ed90206061401380e301ee03d40b18ed71dc215140fa8ee3240a18647738eed0e0602c4059807b086a3bbc1ce8dfb0d2a16f42e28347047206c48aa85b308de3ba49c787f10fea4a543b48825101e066c33f845710e510460f681f11dae3b8c76e93a10aae104476f8ee719de37ec77684390a8a059c3b08e918e063bba3b0d42f0ec2001c9704e738aae108a704c61b075212fc20e4221a59a0e7c0f882209c0f0d541bb850088b3112422c4e0386ee02040f44df78a7a442c09e4b9f973e3af421b91a0973f10bc2198ece92bb25745cf91970b0215ec5174b2182e605e40bd8f7695c32b8414e82991df12b86779829b202d29ce696839f1a5d29b6a338c3a9287250c59049bb93762b84539810f14d92b86084810b15c126ee4e1899f022626ea6f7c50b1ad937a62d984a69b87370c7f0847f1dd5370e240847b1dd11d36068874d1b85379e25b85d3086a139a6d4c4b91b51378e021813a888b011436086c308893786023813a888b0ee42224dc388f64fd26d4c0d10882139c97a805a9b2f005468f473f8e7e13926c4c04528d92ae64d98ab9021e2a1a6c3c6b906260bd417b83c9009200aa6c2c50726d2163a2a4c40d0a1615226c1c01b00520ff26bec5eb1e0935ee95481888a5b14142af852c9af3141c085852c817302e47d24d6d88ae4c1c2c74d53853a0a6c7d84d4d8ce647326a0c0730911345e25d8f7896db4ec47cc414596da051470182991c112dd623e8e2a96db381c739829f1d212c8e9c5915d09592c3e014802706052b46285845726fa21443234aad8b5e0fbc898887a95571b7483e49e38ce20fd430a49d186e60aba4a2c6350ea1228e1ec869e91374b543fd48998e1e2da2413c6bf0d861b145cc946319b5202e3838b6690131c1c50547eb93a2278c08989a08f07119432f47178e0e311a2e1c0d1019e373a1d8c70b188107862448fbf0c1d005600a83b103c2043c2e185710e2e1c1c52147178b7a421a2e1c6bf0b861c3453545c38d7e29142de8a5687b7124406e84c109f5078635f86c5113607845c585bd172507862bc81e087630ec436186bf15a10ec635f86c30b7a2514660438f8bca087692b860883c31b1435f89df0e0e2772063c707187100560b3821d018e078400a83b10b06017c394926b0fde1b0435f86c30c7e185c1ed838f0c2e377c6db8da50c421d5ca024583887e11046f143b1818e087400a81670d821afc38b8583087e18fc31086171b6e379c6d28dc9213e49741d8458382ce087406381e100be1cbc3f6872924d6))) (q (ReplayFast.packedGroup 6 0xb449428fcf00ae005c76a8ee71dda0b1c2a3806126224e3c77485ef0cb6185c7bb911082970edc22c40d98aae057a04ec66d056d026e0d78ed680f30c640cd401f9db237ec7708edd1ca241f2007cd3d004e026c77380791dae03ec07e800f096612fc25d8eef1dd216748518476801f099c76a877b01c6007c0fc819d0642003c777809d09a603040a5807b1db23b846fd816f01b1052e04d8ee70fe2003c7778dfb04ce3b543bd804f033a0c840a5809d034a1d12007cee101363b9c76e861b0642052c0ce82671daa1dec00f800f03de3b649848dfb1ef23baa190c19d1dba026c77382671daa1dec20e832108c23bbc30d80111dc60b3c7708edf23fe22cc77587950fee1db47048ee923a63b92230c19d1dba099c76a877b01c60b4c1688ee31dbe07dc18f9314883b067476e80791dae099c76a877b01c6167477480690642107477782d31dc607dc980441d864201e476b859d1dd2162c0ce8edd01363b9c1338ed50ef6186c00884611dc619141678ede8643490477041a583ee41f20cec09b1dce099c80b8ed4813b01e476b8027004a019c0348edf013a3ba20a7c65b1e3d0276266865b052a069423b400fa66a003c20e407984ce3b5476e809d063e3b8c03c8e90813b3b840a78edd01363b9c1338ed5003e07e404e84b3096e030403d8dfb10be3b6204ecee1248202720a7d24100f23bbc76e82671daa07cc04d8ee70ef6038c01380bf05a60b447718edf063e0d24190809d033a12ec2c58ee90d1211da03ccedd04ce3b540f9809b1dce1dec30d84bf00f23b84920814f063e189477140798296026c77384bf1dba186c1338ed503e60194027877b0e921d2c92a87f7029e01e46fd8013000a10740a19272829f026c77384bf04ce3b540f9877b00ca3b7430d88808297007c0fc879c813b026c77382671daa01940f980e30ef6405c955409b9dba37ec0a7861702960c641338ed5004e34f418f809d1dc6026c0f9813f1dae133c07d80fd273a3b7c459926b0e5213c4030409d9dc21dec920809d029e185c4438edf04ce3b540a5831f1dc60c643f080651f3118961678ee11dbe4904443409d9bf6099c1638747013a029c259814f0c2e099c76a877b01c6009c030842d08461514312814c8e8f052c1338ed50e8e3bac25c8eef1dba0c7c83e4747804e12cc07180a704ce3b543949277029a151422584228c473b8c7028ede829f009c26784250c46009c2678425085a099c76a84d525c237ec163814f014e07dc0f98ee31dae3b842248ee525fa1ccc40890c909ca11e48128dc28d0300d4970874d09ca3ba423c9024829f009c267842b04ce37ec16392e1084a10b42a28ed501c6497c0a6414b899e37ec7709241004e052c21286170846099c3bd82c7029e18968fb92eb1db9052e76e8dfb029647dc397875f24aa10b43bd8ee1071b4d4c00282608297099c76a814b014e07cc76b80fb01fa37ec76e814f071a188e2258eea829f099c76a80e30a8a0b1c0a7438d9dc21dec0138d3d0856185c31282651dde1e5434a86808297099c76a80e324ba052a190c76b2562091c18dc31f04c1099e013838d1dde0c6c13387911dcd099e133838d1dde3b8407a8ed705a63b8c1688edf06924904190877b1bf6188c0b38761030a018476c8729073e1f5a311c267071a3bbc76e862305a23b7c0588ee105a63b8c3cb831901ea3b5c1a4924103f2058c76d9289073e16f411e8ed88c47099c1c68eef1dba014407a8ed705a63b8c1688edf0692091c7709241064202fc032877b01c6009c3c692b1253a1da494b8277033a12ec32086228637099c1c68eef1dba0b4476f82471dc249041698ee3017e03d476b80f901ee1dec69e86170c4a3b9c18d879326390e361c68ee08c47162c23b8ee8871b0e3476e44f1885a21d2208d28125f2185c01a87a11dc90e360138411097212fc775838d1dcd10469208dfb0642014407a8ed700ca1dec94b8267017e009c2788ee708223e2a278c5570856108c30b842d25010c8613380bf016203d476b80f901ee1dec013801f013607d47718e7b1dde37ec76e83211dce124e20887a8864334f4249426781f203dc0138d3d0642099c77384938aae124a1c6c5572241099e1338eef003e07e419080c101863b7407a8ed70ef6186c25f84f11db207b41c644f1818601ec3f887a91bf5124e311842a871b1d84a01426784ce41f2190cde709663b743bd84d3099e13147778ee71dd637ec30d87f10bb10b1624986fa84cf13c4269874724de13c44c680f51dae0dec76e80f901ee009469e82670c2e1894773831b058a3b7a18dc1f50ef6038c01382470692221c459819d09761e342c58ee9253a11dc3208276858b1a1473542678e8e49bc278898d01ea3b5c0fa837b1dba03e407b80e3004e00946d482c51dd2457473591ef1dbe162c13342c5804e13c44c680f51dae1dec0fa8edd00a203dc07c8da90e8e1f74937837b01c6009469e88911cd63b7c37e834911260b1435e819d071a0c8418d85e30b1a214c3b983a3038522460288d3d0c821bf435e86591121457602886410cb622464488ede9b5334f43c88ee722ba12ec77447918aae107a3a3c4f1131a03d476b81f51dba014403280f901ee1dec69e87470f2212dc25a8ee71dd2155c31283be8f23009c07b80f909e21cbc07a8ed703ea01943bd8edd00a2) (q (ReplayFast.packedGroup 6 0xb1c930401f800e3b5400284b7097e01ec009c01f1ddd004617993f280133b746fd81f91db6090c00280c30162002402a872924d6098418c8013256a3b847448edf263a001c76a8011273a097c0f98ed680273b6c12180550e5249ac1308009000a030c6fd804d00f2004c41b40559db637ec0198007000a030c16380588027019c032800d1dbe3b5c05a82608023001c76a8005018637ec0338065013e3b7c76b80b524c1003e6fd8035000a030c6fd800f03f2026c02c807b0955002676e80071daa3b8c0fb8005018637ec9df925d000f001c0ab8ee11dba0af4003854500121ca43f7926b0ec2004402a931d00261062008c0070a8a002439487ef0ec23b8476e82bd000a49ac0078eeb01c212dc20a801304c20c6408140099bf60014776843905fa3b6a003c00f03f204fa002c0071dce133c6fd8005058e001c7738ee11dba05340028ed503ee3b8c0fc80571cf63bbc0088eeb0d2a381476f82bd2482054c39887b51f623b6a002c00900223bac06c80071dce015c7708edd057a37ec00781f902ca057c18c816702a61ca4935879704c2099476f80050c2e0efc15880c11dd23b9416884f11ddd054e00480111dd6001c7738dfb1dc2490404d80611dca10b40a8c3b7084500260088eeb000e3b9c02b8dfb1dc23b7492081f902a63b8c7028edf0012185c459926b0e523bb40a8929e8013054c77180111dd6001c7738dfb1dc23b74920819b1dda0b1c22080610f4200220cdc00702af155c7734153829a001c77381f708b105360088eeb01b2001c77380571dc23b7415e8dfb2482003c0fc81571dbe05347728035087a026c97c8ef30e5201a4006861724d63ba41df826109920c647028ee3063e3b540ae810322f505360ab8edf00223bac06c80071dce015c7708edd057a37ec920804d03f20edc0a6929700d23ba42648e0501823b8c168819b0c2e054c779842d0ea1066e0038ee700d23ba426487a0829b055c76f80111dd6001c77380571dc207e40a6819b084a381406084231dc60b440a9419b800e1fd20abc0111dd603640038ee71dc23b7415e8dfb24820134033888710b24a5c30b8825255a026c77283b7029a4e2c8388ee91dde1914183414d9bf63b8476e842d0299026e01a843d1fc100460cd80071dce130c02b8dfb1dc23b7492081f902ae099c0d28e051dbe026c30b91d51dca00d40088801255a4ac402c80790f2d00460ab80071dce130c04d8617084a0e9c0088ee91dde07e402b8267034a381476f864501b2117423c84fa813700447748eef000e3b9c26181f900ae055c13381a51c0a3b7c3228edd048e036477082bd001e22cc3c6929d0ffe09dc1a384fb08f2117c2c581930135099e0088ee900d2001c77384c301b2015c7708edd057a49040fc8321110e099c31143219dc23b7415e924100223ba40348dfb01b2001c77384c30822185c1908eec84cf03647708edd057a37ec920804d001e07e44418881000a0c6418f927308c23b520d2cee303e21dbc76c4157800e112c7734011800e3b9c7708edd057a37ec92081571dc600441df8557083900460038ee70c2e112c0038ee71dc2055c77180d91dba0af492087510a8a004422c4157800e3b9c26180571bf63b8476e81f91c0a3b7c225938b0c2e17544598ee524d600d43949353087e3bb206cc0071dce03647758157034a3bbc25e8ee908964e2a06ccee11dba0af49208dfb01b2107477180071dce015c25c8e7b1ddd06960fc80071dce015c0ab8eef097a3ba494384b31dc23b7415e92411bf6036420e8ee31c0a4894225875082af3b8476e82bd248237ec06c841d1dc6001c77380571cf503660038ee7001e07e406c80071dce003c0fc81570aae059209fc15f02ae059203cc319001e07e40b3813f232d015630d8078800f001c775805500f3066c77740559bf63b8476e82bd2482124a003c4031dc23b7415e8dfb248207e47bc838d086e12dc77785d90c2e001c76f82d10182015476a81a500f201a41334079809a20dc94b92f90e8a1ca4958800500c2050c13040079dba37ec7708f791dde41f476e824700ce12dc6fd84371dc20af4920804d001e07e40038837252e1d1439492b10a8a01841308167063e057c76a4007896e37ec21b8ee11dba0af4920800f03f207dc76a807904c21e54935872926a60184003816702be151491f407983ee3b547708edd057a490403c462585763ec22eac44d254913c626a843d1b861d341d58fe10cf21ca43f1845c8957473476c446182ce057222cc5571da90e367738edd09a63bbc7bc8dfa85fb00cc061805c82a3003c0b392b9058d053615e9241001e07e495692b100c20e340b382c706320572004cee5006a1104864874d1dd21ccc408872924ee110415e9241001e34f4264938b077e1e842a28ee505fa3b642ab85511daa0b1c20e8ee3219211640a8814d00121c9470f90251e0a194c4394459814e07cc3408ed6883b3b540fb8cee864310e421f8ee723aa3b920cec5f30c29066e770819b1db249046fd8edb1dda05ec977872f0f02067483e42678bde3ba20cec17b03e20e7c2ea822283373bb492084c70336099c76f8729033a3b72133cdfb098e099c02e80331db5099e21f84391dca3b9c31087a0833b003c0fc926b11661e5c30b831902063b5418f8ee305a61a3c32084aa833737ec06f84c703f2) (ReplayFast.packedGroup 6 0x23bc7748edf0b7a17141bb837306de1be4379853118962a7c62f8c591c1e30c42838113114e18e462b48a78bca18f460a83d7114e14ba298c5c506ee23bc7748edf06e60dbc37c86f31e0a315454e8c4f1c1e30bc7968c4d0a6218f460945318bca044c2b783d7114e14c2796cf050b8a3b7c31c8c549e0b3b7c782870d18dd3c163868f049e4303c46f04f058de61be41b7837306ee3ba47828e0f18713c1638688ef06ee0dbc5528be911f7064494893e30f6d23be2de837311f623ba779c2171de523ee1b985bd11f5383e7078f049de715cc91a4e0f867a1b6428791591c1e50247794f058a1e4ddc8ac8e0f06423bce22490229ddf419c724843920d93bb604283a78df21bdc1d34eeb840a06aa774c63316e316f44cb487d9e7221f473d48b7916e33dc5b88590999b4ddc6664ccb8e1e332a773d3bb18613b96470837705524ea49c390d09dc71c3c56649d993b24b12770c3b70b96109276fc5bd13293b7642e928b14f111f6065847c9db70fa40ce4ed9954a2d9c0848a0a9c2f05c470b489f83224a4490e889e9daf064428393b328211ece06982e10f66088a75dc1f503e6412223ec47d1d751a067d68f9f1fa23ed47e186811f953b5628793909d7712d44424eb7837a1dcc3b887bb24524fa41854e91a22a48e2545d2c5042a4d3a4efc9df1516042c0848b8293bf28e44dc811313bd3a2607f84d885fb0bf45354e7b86fa5042735c3d70299396614a82ac9c6f502c2a04e0f8db243542ac48b191620ab2704c37706e61bcc4f194289bf729545058219136d379e631870b1a29370e35a86af0d764aa23c8c7910b3d36a608d812900552aee4238aba86370b2418d4d3d86de50f268bc1ff23bd08b6337822c8043181401041d98c0a076203cc37300f133be2d793ea99730314a0c4ca7805e4192278c1d309e1321e031940c84030804926411581ba0452475c5a90a851b5e25c93e082331b5c475404f809e046263ec5ad22d931e60b69104912322448924b9f876e0f042a04b7f81b64c7a13bc59d04ed2d8e0998137008e4282074c1f301d12c7e2d585e08983130495241a5834a2e7c21c843508623aea0d2c1a5163e10fc21d8ec2963f46642208eb6834b06948cd4b1b8b5619bc27783e9094d25ce4b9920c8fe317943f8897308392b861be8a8895772ce455cc67320712a660a1905c95130bc477a4a13893247f24edc15f067a0592484c8a71211264628392390b2204049b6498d8aea44ba480c67326c522ae3619392914f383c40c41a5834a469a44fc113037921863058f4b10c1224e2fc85fd05292246448856912012246448856d0af231e2448ca110abe284a443c8ab190e31f4517856b1971220e2d7853a8edb1db45708ef691030ce419a813690eb156407690de8993050c26448738516093a430c2ed0619217e0c8821506fa49149ab941090b3115c7f986468657143c9bb853b008e0fec01383bd076e1564104818302ba0cac43648478cd640e20cec669033920de178886a9003163c58f47f584aa20ec3dc88470c151fc62ad8e288fc716c40f481df06e248223f0d3d119020f5465347dd82de05c4709421f83de087a3ebc109021e2a62301c3210c06486400d81328f3b179436786a68f370bb44c847939fa23f2c7c48e2d1f5a39447dd4791840a069a004c4bd00111dee023898507f91db60358ae1202a0a7c816476ba4a6108a3b1c01b004a04d23b0c0b11e991d36095811d09b11d2e7968f4f1e223d5c79086811e811d2655c87490216044c4ed4749946604245bf474781b602523a2d1d923a2113a392d3fb030617340ae468181a60e7c1a4928887a305dc06a925b07a1194e0348d168c47013415e92728bb309bc8b145d5a1d602d22e9c0ef035115fe0218e5889e3036c048c04301211326084817d0ec63ce2255c3d502ad04fe37a86f9027e4e0c18b449f8cca0ad42669058879f19ac9cc429380520a3414982d1079d124e1af850c88c319b4141836f0569117e5be86ea88bb04ac008445986e62f3c18b441d87b21822138c3f104e110661bb81e288230dcc18b43ab8ce60ab415b86f906de25ac25643a7896212b41dc8476871b227c1b14321804e00740994307860e042c0878a88860f2aec0848b8085632d2c59d84df163501f603e82b10af215fc65c42fd95b604245cc42b180fa0ac467242c789de08fa158c07d0ae6330212fc25f14ae28e42ad8a4484ef081498d4267840a06ba132c2f922e5097e12f93d9145d097e2b888a683f31b0489141a5973e10f4762419b8ce613ea0abc457278250fa0a9c2c3110d053608991150a6104fe1f283f50a72253a081c6c5251903661f386a4816b19c430a40a786ea4d7a052c55f1c51026e33682830cc901ee23490d080f304c418b405981ba023a02bc3710d8649b202ac67316c5007e169879a802706e4a22400f89224e2400e8e3680130eac052400789220252002c66b25e5000e76e85d3000e00140618dfb0012000c03d84b91dde3b7420e907c8007002400280e1001e3ba476c801f1dce001c76a8dfb1dba000c394927724d6112c3a8938b0a8a185c8a58860801f001c76a84bd0025000e76c8edd000e3b546fd816f000a038402a8009003e3b9c0618059001e112c0018ee523aa127c30b854525d647dc430405580120c6476e80a7000e3b5400280c31bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143466f8f3d004e1af49e486ef0cbd15568dc8709078e062c64e88e507b2324c64f855523f124963878c1491cb2fb41ec818b23f232542aad3e310710f1e1e386ad0d661adc35d8ff51fc223943428fd323aa3dfc70c866d0a02494c2aa84cf02312396920921d078e3fd447291fd0a0648146428ca12449239690e8ff5078e140c90288e5240a3fd46498c9f1922179449248e587b22fbc6489224878f23943199241243a239490291fd078e324c2838c84878f48941e388e5240a32861ec8c73a4aa141c8fc870f10821c3440d8c150a5e16b41a18a97021627e25cec70f193523961e386f50c7e17e43428fd323b225b21e3c8e518e61afc36a84cb08de0f1c35e82e90c6649045ce921c97e31c3c64049258d7e19b408186fb06ee24925cecb9d247d24962988924973b141c5ce9205190a0f642838c7b17df1afc33681030df614c484c4b9d8a0e2fbc5f883d90bca0874368833b173931ce47291d920e218fa5f6c707194123964728f7f1c0e2fb47c78c7518f631ca7c7cf7f17da48fc7bf9205243a32462838c7b17e6321664f85e506762ee420e82f1231d31ee8fb83410e1e306457e8b570bca0bb47c74bed8d7e19b408186650df6178c2988377248224965f68c9118f6324c64289250a0a42625f6d205243a141c1ec909917e6327c5578b7319160bb43678beca13347dc92a924d0e1e0bb45ab4e0791ca3dfc31f48e584d2381c8ea92450d7e1b54918824b0d12194432c828d0df61af4081853106ee0ba492083f7247e48148e888e5243a141c1ec925717e630740c883a12131495e92692558e1e3062926c5e5043a1c3c3678c10a48b381c31f91d58dba4f2a703c26906f6381c8ea86bf0daa508433681031fa61bec29888e5248331d43878c0c91cb239491fcc93244b1c3c60948e5a40a239490ecc810e1e303a472c50711ca1c3c5f98c9f16e6322c36785e505da2fb2472cbe316ae30644728c10a41b1b3c2f28742a40b326c8ffc70f182d47568ff82cf051a1804381865f0dde47528ffc66d1fa618fa8fecbf323ef1c3c5f151df81ba13ea703c2cf1c0e1bbc33691d58e02509a8dccc770e0e31d264ac7071929327664e87071935381e1678e070e060932703c28123721afc37d8e0723a32a5c8e6c70f155d46e68dc86ab0e06197a8dcc2810df6381ca158a94a3333e840ce519786e2447a8bdd2310ca20d9a8bcc255246d233664188cd193945ce35e8627802e189a8b6c68526a145861aa8662a2bb0e54666c6890e092ffe6668bfea29745e40f44de3802e378c01591b7225f0f84441512589e2074c09992d9026d06ae1af81aa9913005c0958c88997b32f40af4e198bf2386248bc5eb122d448e1d4934c927324e418b5121825e029c35d853ca22b19b433050c9a1920c5a888ce45063e3ad2882c43321cd4356137903692130f5c2f28908854f01cc15350b182860bac85850cd8d8219a437d50c98d76166a802c5a326f5398e731900502e6435a62dc1451e8e05cc3b6499ba4d61ca49a94415896e10524a5c58b08dd24e635d8540802f24e462d899b0c7a005c4a58938a147078c3fe81dea0fb0ddc0468673056d316e385893892971c3c4a542579d42095c754493f9c6610cc80549399272316c31e8707127d41c62fc868512d941b60808542a0cf157c90650658d763e7c831c28b06d140d628891baa05b1bd4812c65f0cca0b44a134dc3859e370a80cc5b10a85405e085852c9f571b7c792cee10ab106ce0d981b7036a3eaa0d9c00303663c9280ac07300053fd67fa8c1d0e0e307a7fac70b1fe71c3c6524f1380c601a47894feb8d7a3f862cc84cb209d3f6e1c681ae9fa331943878d149f9f0dbc1b1425f88ae406203ec07d04bd3f362858c2e83af009c0eb4fb18d7a3e7e28f8f9e883308bc2d684189f3f14740154f9997c231bc1be8c0a9f171c2c3838c289d131adc74440d583de03527c4c4b90d2a139a7bcc1ff0bc13dde2f586791ad93d3e6f086149e9b1bdc1c990bf27b61c127a0c09b099a01d2796c0bd08dd3c162f980b4858708cc0704273a3723434678855b19b5091e12382c304e539260f681f3201538c6a238e4903de38c2776c17321e13ba60b990cc9dc73b8c0f981ef03ee418a771cee303da07d48034ee39fea3faa1c6c38d06d5255e2af89569d0301949344e6b815e02f427f4e0f8d863f6a6a9c6f50cc933de18389b702262772679cd53000533362a28cfd1932159c50e4cc38dea0f32647c6bb014d30161ec8e5308392ffe67e8a45191a15f46724bf7895a06642534bed822614141ec93b49783142c0c8885896131a1496493f11dda0302563cac70bca495a563c5e51f992a561bb8aa70e1e2b6a545c399259127c63b5862891df145409948b79eaa1adc43d48a785021804127453186ee16f476f8531114e40d42de8edf0b8a229c29888ef06de27c460286f9116e2a2c0808ccc951733dc523c191258a1edc3df87cb0eee4b0c1d19244916f33dc0c8852302264a443db87bf24521ddc45b49f18e2214c2453c5310e2217142de83770de61be41b783731dd2383c29888ef114e2b1c6618bff0c7a323c4f88343148d27c62bb8e6b0c7233ca453c6f30df2383c4538343152a2fdc08989f10c7a0cec5f68b090aee3a02453cee3032223ec4538109068628ba453c87d17820cf45458a2e8a63) (ReplayFast.packedGroup 6 0x510429e4fa7a28e1d3a7cfc20b01813e3e2df8a8b12493d3607781ac9cbf1c2c6234e378e162d9a71ac70b1549214e42992c49c5304840154e0585f20e4c19985c1228e057c1b58025215924962e084ed1249328e3838c9f8e16318a649ce050b8213b260cd14706651a2e346868b0181305628393d72589304e2d58c1497db412475a816f21b92e965f692f2973b0bc45abc26f16ad2e5e17c8209066525a64b4833296e746ec0d485d31c6d2d5e22b850b03222e5c2ca4a9786e238a24fcc12f191e166a2b3c2170ace1322429c19127a90d2e7d38704861b3fd41a1885319462d5c1868ff5183a0d2c2dc8c130b7a30442858c17152e27e4319833b18322e942f28f451ebe1eda515c66b1c1d214e7fa834310a5249651580c090a724947fa830d0b7a16e45ce91cd0e1e286c6458c930a16328c5b981090c660cec4298c9e99470d047fa4c9b8162477263ac1fb02c531c605980bd0469306e3ae8704981b172c0604be38b624e0429e851515f92ee671a8bb9218a05cc8004bb99c6a397a58ac5c1035d2bf68a581e693b304044ec430d924a2f8c1868ff500ae1b541b885b10d8616e42de8afd1936322c64988470a16386463a8b73181a328c6ba8c7b162a18cc5dc8c71193d303628585e7287e20b4417937d109a3d345dc4afd9fea0c345f1805706e216c4361870f182e211c70c8b57181a2bf433a825518f618cc5d292fb183130362dc8c130b621b0c4238c0d0b7a304428580570cda306c7bb863318313e366488e049c53049c2d8822f03d2178463f901897c70c345f18c7d12492f8e5f1892497e750241fd4be3a40a38a47fa830d0b6216e42de8bf317c63044609850b06762d5c1768ba50c661b4c60c85e50f3a08743e083cb20da4b125f9cff50b7a16e4902870f17e6322c649850b0676286c5dc863306fa327c196c5e506593dc671c90d69d131b4c8584e299c320c32492c34b124938662d8912093e31adc35d89f098fb16c463e910b024e08bc80c85e1008a127428690a2934f27544d34e078ec60c5a702c5ad1269005e00b90648ebb005c3ae48c7802e231a6d4c0171f61361e00b8f9e9af3005c7444cdf802e36a222cc01708b1175600b85d489b3005c26c474d802e1d3209fc017027d007e00b801e9943005c8754c9d802e361a64bc0172779089e00b8226992b005c8964b8f802e2e3a5e7c017179d324600b93f0929f005c4a742fb802e0bea51ac0171469321600b910089f3005c27c4aaf802e3f22472c0171c09227e00b93309117005c9b04709802e4c22060c017018113b600b84ec8057005c015433d802e46da186d21d067a30741a5833d182e3fd4186834116ae1c241a1834116ae2a5c0898c170d7e0c344fc889f0b5616f44808c1115fa1fcc12a888a913f0d044fc8b57182e0c3460683d9113e206441f91f91832239460d916d25962bf2384c7090b7a30441b88b530fe620743e08aaf1aea31ec57e8f1717492abe35f85ad108e303460d88e58e4e16e4609489f952e042c755852f1822141c2da8c1290a73e345dc433d91ca32147fa86bf061a1c3c64d8aaf06822dcc089833d0b5624042de8b151916095444f888b0fe50cf6642870f1fea0d0464d83f70fc2214c5578b7302261414297881d0f823ce45dc833d143604dc2b08fd893ab044c08589d4990b3214472c70f11c914662ff8518990b0c341b88ff50d7e16b45a98b9d108e1c3c3f0834116e632146ba8c7b162a4edc5dc4c858d7e16b44238c7519461c9c2dc8c9298f70e4c85f8651246131ce1ec8a0e982b19cc0814bf18c4e01d249ac0171269211e480884700412fbe40982f10f3d2fb63a886288fcf179c40d82f10da61f9a584cc0d014a3042196c2f115121b4c9494207865a081a186c30d161230742dc88e496130c342dc834a930740344b8487d852a3c7c1678704878f17e4314434d86f6475219bc1911af24dbca08430da43a3fd41e391fd066e0d341868c1d16e621f444fc343143521f63888c9705da1b6c429c5bd19150c368ff870f06962bf45ab8255061a1c261a189f8861b0bb4087830d0f7e206c3f985bd18210d3691f86bf1a9a0cdc3848c1d16e62abc089834d032221f450d833d17711c2600b86bf066e353490285070ce6214c384870f069646fc76b853106f6304491893330da617047f88b090bca3062429c6bf0a0e19cc42981910e1e0d2c5d28b57067a46fc4fc853118221fcc915881290a71afc6a687098e1e2a5a1a6c215113d0cde384923f0a0e48141a68c1d162a0cdc5dc837d10a6328c33593c51dae2aba429c2f10bce09bc8da87110f9e325c42985bd0da6322a1a6c50713061c3c1a58afd069a2a5c0c88bed18363b5c1bd92310b7a1a146088c190da64d725f6c2f10bce09bc1a887cf0b7a214c3698c10869b0bc49e285bd0cd6304460d86d30bce09bc42987cf10a20d34923864893071c3c19b8ba48e131afc1b98673237e1c24492cc1d11cb1c4464b47098ce61afc1b991bf06971c34492425f8bce115c28383d904be38a47b888190696260a1e3d241247e48141e3872724390f1e1e38ca30e1e306a2aac193032a49921e3d241078e303c5f883c7a47e141c90291fd078e15543848c850a0e48141ec83c70aaa1c2463d8c7317dd1c2636a86bf0bf214341028f3d0d7915561e385550d0a17e436e87050416)) (q (ReplayFast.packedGroup 6 0x104487d83f5179d031e0ec833f03b2265440580c716121b3429688d10dd621e43fe866f213627542dc88150d9a2d1c43585e30bd6305c1128c218796185260bc62f189d1ff64ca81d91612031c29686cd11a21bac43c88150b7223443748b470e0e14ac7fa83d3185114b606386cd0ffa1c5c08088790f72205479c852d16b5031e0638b09984e20de1b88c7c9017076419f81d9132a20dc4058523045e1b343fe88d10dd621e441d8815161244f41868fd5207d2c262918c171faa2c22405c101024a1b3438b880b10f11c5e375855f0e2d202e3dc8f39101520de0ec833f03b2265489486cd0ffa308483f88370ad20c3241bc6cd22521ff461086eb10f220ec3dc883720320f2c34f903f95922d82610c22f227a3f94468903f18413f9611785ad06ee07a4043913d22163f9480c4c21984230ca3fec5ad045e06249d081e303be3dd42f082090ffa00640b25129824e031a613c5ad045e049c0f193a10311305e6198c41182e47cc6134c2198423dac6074f738a223dca83fcb5b16024ce46204f698ea6286a0ecc8090e1607642b68e3693ab0bac4ea4e378dd21c1c5b88c469bff085c5824cf7842a27c261bc67113813036502870f14b920263858808976730e44c18c28972f0f945e747d792aa1f5c4fe4b599096325402a4b558e161c1c5da430799ee0c1c51b4aff8dd22a064e0899693ab0bc45aa41d99dbe076241bcc3315fe3c5c5ac45058b9a30320ecc9d503b22f1c41b8b970dd61c2c43b881f178e30dc83f8c450a0a152a4eac837172e2ecc46986cd05d61bac43c870b225120de3858836934f27544d38a80906f1c1c5da86e9106e07641a248378e0e311c87e86eb10ee21e440a8707172e37fc61c85050a5a040463385eb106e00445f44dff8e0e30e4282925b140e3da44e94b9792fa1c1c3858bb5172e38dc5e386eb10ee207c383870b0dd218ec7fa8c67141637fc6234b978e0e1c2c5da8e37172d37fe0a1840d0a9d2e5e5e386eb10ee207c43c883b0e0e1c2c4ca8b9707961a7c6314b97a722140c383870b141648446234acd89de4e447d2932e955b159c56f433190f60cc455649f1954a086c56645d586e63ee42ea80b50d7201e245ec9f11bfe22f462b43c1884e0f0429d439187222e5a423c5b3108d31ee37b8c7a9f13035c7c44ee19dc22e12075c4cb01d506ae10181aa879b16b41e64d1781be345a789c0651e25370e1ad8dc299df144c6774c9d857a50ea24fc49f0cc1232635d8c9c84b300bc12c432b8db20caa329c0530ca5188e0678622878b00e446440d381a644c2075c3c501d5088606982209bef48246fb5245819e4bc23d4c2cb0f513cd62658f34922f1b3c48b5129986e44a45044e3783b24952564c70b0e0e318c3fa8b6e93e32a844d8821b159116063838e3686c316041b049718d6627c20ecc33f03b11616339858490cf461c8b7822121c507663178635061a25c40ec862f0c6a219c00882f306e61b147dc8131248a13648ed86bca4df46848b78695234549b68df8996a1331c1c3858b7d15de30a44c18c629f8f46141ffc04707fd327e44581e2943f0f5c1ea8a1e92e31c1c4b84c6b8dba3f1a433c62f066a26542de8707213113e629b84f883b318bc0ec46cb8d7a461429b83f887bf0f7c9c8454d8a0a4b1a1b0c56913fd076619f83350e0e3b7c1b089570a9a1b2c0ec8c9e8d971c1c76f83610e162bbc5da8a0b188e219c552454d92ae1b2c64f8aef0e162ed46358c4717d2179c28282f1279d0d864ca85a90b7e1c1c76f86cb0dba1b1484c836d05e643943fc86fb018219d4279870b18c62ed46358a0b188e211c2b683610dd60dec43c887710761f0c40f869f0a9a0f2c31a840324d3069418650998d9616e43858c63176a31ac5058be9188e314c2f382f10ada142c9e74fc789b242624b8cb7d0ea62bbc3858c631f8e25c23a9c5750b0228da391c5e100f915360a1854d1de90d8636e836d0d8a1d4c39183610e0949961cb9261872a03027e6cfcd18590f7e1f683df1c520cf42cd4e839d061af292fcc410a5a30ca92ec37103d1496e5b393c7188d495e28a859aa4ab1ba41a2524d84fe093a922d2450679491e2af850527bd255e4ab8cbf0af2290a5c3c5710abe2e1a5e4c457229d1b2e36586cd179147ee81a91fa97430bac5d0524584fe42e2920c6e9247f1c2c4a3522b857a487a90ec3e7096148163918753033e4eac0604ce18d6e1ae410480fe9977338465d4bc78d922f1a77fc5071dfd47fe1f683df179d381e17a8e068d431a843064bc78d961b345e351fd822639728fbc6731c1d330e0938cc32031477636091d18cde46fa8e6c5b91629330e37b822f198631fc974426584ca0cca8ddc37703f146e63858be89c6b1c1c71a51b7a6ca4a848c7c68708dd452e0788134844f089c0f4512d8b7e2492890c33d0a75440633882b6866317d42fb8e2882b70cc40ad8cbc89fb02c405f84fc8dcf1b042f986e6a1d70efc25450dd9596085410c8a52a1af26c45118073139143161ef8b8ea163168437d46038c0650a2126c24d0cc542b628885a30f2203bc2cf5099867a1af2832c6c30d79412636185110d7940367d8802a9993143435e4cbb99763322800c399018138a60988e2887c316bc7e4853d0a760f8466f4fc98b5e144c19e8cdf07e2150a2fdc5fd0d6e17ec66f853c9f63) (q (ReplayFast.packedGroup 6 0x31c1e3894505e60db436286dd0bf2491c82586bc928b0cd419f870b0b7a2f1c3838e3716aa282c629850b0286117c7c28876878f0cd42de85b91946031c1e386dd0d0a17e493385c1073a0b3c3148fc11efd0f1e38583c70e0e2fa21e3cbc70e0e2ed46298c67188e0bc428585e5279d001636e8685000a25141e34a85866a0cfc4ca8ca3150a464c5d94a85818e1ba433593c5150a16f491f4a858e0e2bbc3858aa51416117c43c8815202e2a12920c5bd24814936095811d0c4e0bcc36286dd0d0a4954929896ca3271c2c3838a0b0af230e25d9c70b0e0e2df45d948e98cd646fa00bc8e90346005c35e4a77842a29da882c21b042a2b3a1e1d02307864e7a147d06f051e174a1b4cfb90262412c8b9420386d2080c2e950e1941a464c5535085a10a438421e9104851f02ec1478202a47b28347b88b0ca00f17cc127918892ef0f644bb841c9ccb011c02191ac8bfb17f49264e3b9cca05ec0b88e3a9ccb39940b990069aa70bdc91e846f1aa5496e37a86f70a7a1aec18b420386c6080c1b452559912491e2fc887292af255c4a45243a7164bb432f51f18cda274204ec3730139414e63f85df25d10cde6058adb17c229ac66d83371a01413652f8cd119f2301c56a8bdd18c926e64dc8a6a9c83413482984331c813dc63ee91f1053e3dc291ec3750126011457e49e593ca32a48d04c8d991a384a639ca1118e6285a908c6f928bd48267bc82350bc1481609883dea24304c48904a57a412481452b4a618d3e47e45305209a3063ab421c9186972f0fd45cb5205887e10c47575203980e09bc5a051e3928e3bc63878948927f24fc8044a1b976e28345868a1b1891024e17b8afd1de2473c04980af035d03861798365240a072c0e280e08c17179430e93950c150f2635d83c8a3831b144f44f278bfe0a4e1498f26995332a48e08cd0a1a319ac86891310cbd47061e983d7196532a61ea83d7195146b6277866b047d464e10b821518bd0f7e19e83de93732f840a18cf08eeb273c51487751371459e8c98eb5086e4632895c70f14193bc61798bcf052644aa4f3c56313cd299686e8a0694af3ad4219918c948b01cc0c88ef08fe3291452b8a3914be29943f88a28a15b11b4856442b8856113a895c6b91e4e2f3a7b7ccdb17c22b6c6808ed718153c9e23390d09e0332dc68a8d19182e336a779c3d919b53ae656d8cdb1a02302c5358ef31a19391666d8be11a2a302c6808d191a363266368825e8a9b29a45228a5f1452153451c482990521562646ceb91edd09268b3904322563dc41244c77a5ca10e45b64bbb887e4b92490c921164e15dc4e743fd804e0ff2296c13f0a590eb682e83ad1c89137e27b84de95333aa48be843722e91f7678087dd1e4d137e50e8c8d17762a646528c7709be326284fc5b10b660fda50dc1430ed9285684f931d057a4602507ca1b141e137c50a504b8d76144c71483169da319ac7434eb9888210dc7b24cfd886a38fa510ccfd14aa137451046438ea2190c3d14ce5a0963b4475c8e3e97ff33945ff4cfd89b613845134ce599fa3392743c5af095d3a1674384311d0946260ce8c9525412dfe1fb926893cb46bc65b8cdb13ca343222cc45916fe440289bc7510c421e8a898c2d1051944a63138660a0ff286c3838a1ca07f39fc88d8437222540a602383fc9fcb3eec0b590289d173f9474584351d0d3f9621c8441226d3f367e68e8c9fab3a3489c8437227d04d6013801d02693a0e362810106263a0a7e6d135086644e211bc0b1017608da7e4c67926193dce3868b3a9e533a842178ea29e3f10c471f4ed1887a10cc82a4e539da23b243228e9899cb33942be85631489339652b856b19c932861218c9d08350f2635c83c89907115c8f14c33948a29945148a4f0887103426e83d30885309e1eb8e531fa92ac64438c8d1562320c64c8a1d1776085c7c0810b1e512b165228ce5042e2b1255ecabd19a22fec5e28cc70bce1b4ca008ff0983b042c60bc5e5180921b665082fb10d92b367bc9344943313bc50c47fd87ce2b343e480d923821ff25c3c1271fc92b361f38acc96f714447b983b90b3d031e0638b54961348f45844b79a4f2023c5b0c4f30bc1286622786730c6a0efc253498d8bd64a624c1c55f1305031e063897c88b319cc18b84590d7246b222cc31708b21ae447048d18d822702435cc39183a30a44c68c52818f3b7c38580c68ffb13bc7ba92790b7221ac25447178d6a3c7c6e187048acb1be437b93048a5b43ec49c83f5129d0c9e5c38b790aca2dea0ecc38302920c9a063c7fd018e1b340ec870716ce30e4552871724864fda0ecc9950b52076429680c70d9a1ba431d88d113aa1c1c71b8b6f1fea16e45b38aa51852314c2b4807308ae1bac43c87b9100a3ce49f3848693ab19bc1f78f5523123f22468c1d9018e2654296863b0b521b043748671116e1c1c71b8ff526c616e45528c2918a617042b48be91432064422b8df7216d21ae901844e90172d1c7e6452d8a5a1ff619f81d88a5b14b4063880b16c22a8461987fd02261efc40d925e901714b43838b670bce30e49238c468ffb2d8455093f7186514b64ca87070b521b34296859b0a86140c1e587fd18c6179c10e47fd85d62d9a296c1010ffa318c2f3869f079614b23fec8430f823ce45b3452d820216a429d85031f062d9a208c13f0baa) (ReplayFast.packedGroup 6 0x1b7c517c1011443273c4f6c9491e01273e3878c65128e31a46158c1718751e460ce863b200e0fe48e183b91f81190e38086428dff2c3457d89cf15ee29ec42f8b368c870cd41a080950d6a0c5c7a6944f02021b7c9fd833f007a200412e870f15b6302c535854197c2217c6804095812a1bfc00c8335067e0db41ba803d06821bdc37c83150a8217140b0801b0c861c142dc850126ca18fc3b683ed2009190e04a86ff00320cd419f836d06ea1b1401e83410dee1be418a854100360c44344828d0c861adc2cc86648c871af47fd8790812b1bfc18a837506da006c37b86b1007a0cd41a0833f0df200642a086fd0cc20a340588095009216e42e281610c8618ec1f6876c8a83007400d89ed0a821c149e485010cc515063f886b70be62dc4a078019035a1c0c2158fa10e361d1c2a08723209a28847cc8f6e94431c3c5538a0d141f31a46158c1d187527b600e86b120951fc600e801b0d121a1c146846f0cc91bfe37f83150df21fc49bf8335067e0dd42e2940f062a0c441a0803d10d216e43b6c2390ed91fc637f836d0dee0cd43f8870504160e7405f82cf0bff198433185ff08dd1fc619a8341067e1fc45b8940e8fe31fc44b6c34116e121a6362819d0c7645c23f8c3350d0e1a241b683750dfe3bac04b831506221bdc19f8341007a1b143f8842b073a21a435e904f0cc921a667086268fe30db419a8689051a00941ba81ad067e0d0401e870308551bfe1ba8097062a0db437c86f7066a0cfc1a0803d0d661b7c4f6863b0dfe503c2dc82390a7a1db63f8807d221d1bfe36f86b10dfe198432f8869281e1db2434c501059e0e740148f2c8edb1ac4330865f0dbe1acca12904b0a8200a4013828d035a1d84434896d161a2bec4e78a7b166e2c9c0118bdc8dff1b7c35886870dfe1994237802702c21db24f6c375012e190e19a86df0d621acc18a837506da1be437b834123b60674321853d03711db636f85ef0eda286a4d1c9f706fa27b23b6c76d0e1e2d2a3b6c76d0e1e26e237fc6df0d121bfc146802502c206b4215496d8e1e0972434cadb1f3221a212ec25d185510ae215880196961f663878b0c88572d2412e870f15b634044dc8a45181509765538bb717d63154039825c88433f4c2fc86dd0d0a18d45d2896d08424f7201ec03d066a1b14063866d06e62bfc215446b88d61a1c32f442b807a0cd406383590fb22652048c63f056e02442bf80b308551f662de87d9176a00f419a86c5018e19b41b990b108be47c443c826923251f6601e8335018e19b41b986e90d8a1e4e9c98996878f3cbc38243b5a3fe18fa197c4a303f10b1638390ad26de04fa0eec1dd03f10a4e5108a0e827f1c2c435403d878e18bc19a83c70d8a031c0ce86690be604fc1f183f3179e00f41b6801110e600ac07780f106ca1bfc162865e807b0f1c09f88b9067e00f212ec1911e1900f61e380c7033a04fc1f183f3179e0cc41e585f30c761b1401e86df0b8a387c8a585030a3606b437485bd12ba08e422f8879102a14ac3ec80b9011e02bc0ae910f146e1c34517403d878e031c09f83310be618ec374889108be21e43e6803d1f260f3c02cc269215900f61e3813f0662031c2f98669033a1b1401e83150ec60b14868403d818e1a241e3813f06621ba431d889108be21e44158815033a0f8c1f98bcf079617cc362803d004a43441468451092e11a47a386fd0d7a140c2958800807b0f1c063819d027e0f8c1f98bcf062e1be434483310dd218ec448845f10f21f342f9866924861814182829302c2401c12082690cb62e5c29085b90472443c83f89a300b2023c54c903f1faa02bc06182bd073a1e4c01e825d065e1e1c1da9110934708e425689a31cd6069a5cbc0c7078e067409f83f307c62f3c803865b04d20c5c37c83310dd218ec448845f10f21f343c890ac827f0f1c06385f30c7619a40ce86c5027e0db4179833f0022011c439814f24164b4c8b88c9513821e8c27b868701c31bfc070414f87ca38a209fc3c7018e17cc31d8669033a490c19f813f029e470c9058517972e1b7c330865f051a437c05f8516972f482c8e186df0d121a1c14692a10a2e437a0a7c6c5172e450a09fc3c7018e18ec0ce813f1c32470c905814f0256405a0a7c19d0c7638648e1866906ea17cc18b86b5029e19842808704829f1b141ba83170d6a1aec81283b9029e1a1c88f8d52827f0f1c063833f0c7619a40ce86c5027e0c5496985390df5394687891411da6417c8c08e51232904fe1e380c723320cfc2f9863b0cd2067492186e903722e5c1fa813f200e09a49c0856d2371268e88780b91342268c8da89a4a373117c43c91938f9a42b6383870b16aa2bbc6298aa505e2489a09fc3c7018e1ba40ce86690c7617cc9219199037204fc28a853c9f5f33cc7d741b9867e1b149058161037209642dc804b0dfa509432f404ba30a012a12cc6bb0d6a40942dc94248373224427b8239221e41fc510903f191a3f5454c8fe721de3b3c0dc8258a0971bf49e4865ea02f462464a8fc1851a3e1634487a28527189c149802a94ef42b4714421b843629da253c059094d2ed6383870b1872157c6234bb387b20e3a577c70723712a1636e86850bf2499c2de85c10c520e7431a8751059e3dfa4a2d4210e090f1e19f83c7132a16f42b6c7070e16282c2b68c46878f26542dc8335150a)))) (q (q (ReplayFast.packedGroup 6 0x1fe1a08b71007a0d0419f80ff01220c4c03f80a7145d03fe048807f01fe0c540ee910080ff25b401e8341067e01fc048810114420d0403f80ff01220c5419f863b220215fc0a78ff480ff0d044cb809101fe16a40dc807f055906e6278857f0bc101fe19a833f037216e431d803d00fe0d04048813101fe040413483df04fe09e42a081fd27221acc148c34b04bb17041ce41fd87961c3c6328c6d18d219e468541b9812203fc1a0863f0ce2175429c8102835b23043e240ff92da0d0407f8996829f04d49698427034903fe0a7833501224fec01e807f06820c5419f86c501fe270433a86130c7622442dc81ad0e1e31a46158c49183e31542218c3a835b224465b8ca519b626e49e140ff866a053c04893fb007a01fc1a08313062a040419f8e0701fe18ec51040ff826a513c08092d30b72109c147915b1e9a03fa0a7c33501224fec189831500fe0cfc1a0803d0d8a04bc0a781ad0c7607f20d6c5a3289e04041e185b909ee2ffc11c90a1247a137c1e58b7b035a2a640c591af05ba43bc10d8774835b32dc68c89b919e22d2c56d8073081a3bea0a7c091068201fc18a86c503fa01fc0488315025e0c4c362803d066a0d0419f810127f60484a27814f051e00a423a863b22b609740d684f717fe08e40dc9105056243ba0d6c03d06820cfc048863b22b60c5436293930c260cd403f8091062a04bc18986c5007a0d0419f810127f60484a27814f051e00a4213847504ba3fcc38781ac84bb2c345538bb718da30ac6248c5500e6050c22b8efc835b346c65b8d011372115c720414f835a053c0fec6750f25053e2a0912b0dfe18ec0a781b997fe08e47b8414f8a8244ac9c98613273e03fe7fa86ff0a821e441489251016202fc3b0825d09f60b7467290851d4e05bc79440e187ee22447ec8ebd0a9a05d40b590e318ea414204ad1c724a21c12048c03d066a0d0419f807f002202440708095132e16b42de85b92376478c0a780ff0e1e2edc5f58c6d18d230ac6248c55193230ea0a7ccb71c8a33c207fccd1196633e46898d0f205e3dda04ac341012a265a070c373062e0bd4008925b0e2e274204ac09106e60c5c17a86bb002201fc19a833f068200f42dc85bd0e2e2744338859b12890246008807f06821b140488375062e0bdc04a8996813b0e741a540958b5a27048e685bd0b72473c33a861303c6007431d8427208e06947fa40918682265c04883170d6a004403f8335067e0d0401e85b90b7a503c04a89450c7603843b0834b03fa0e7204ac6c5272616a433a861312710246008807f066a0cfc1a0803d0622265c04885b90b7a025431d8944812b3baca0780e10b821d1c3b0839d085502462dc85bd012a18fc2cd88eb0d6e144c28a83ed012102562de86f90aca184487d83f501223baca07851501fd0246048824f005502460d681611f424944215407f868201fc1b980910cda1b145404091813a0cfc03f837323e20a0404a866d06b20d040a78a770b8a04d41ff8090829f00f419f807f23e20a0404e809506820cd40dc899706b204042a085bd139d027603f8373062e0cd40a785b905ee1ae48f8827d013a0d6419f8341007a0ed41fc85c506d10fe619f82390cda0cd41a0803d0c76067427b895d24864c7c2e280af02c22ac41ce910f22ce268c50643b588220ed4802414f8682053c4cb436982c21db20a7c33500fe06e41a0814f06b20cfc01e85bd128906e6362807f06e619b49c98341132d053e03f8373062e0bdc35c86b50d7602743368359066a0cfc1a0803d0c76067422c841124864c7c057815d21be03864488337221e28746198a38812b067431d814f25a501fe03f8341012716e44cb407f8d8a01fc179801101261174053811d0c4e21cc6448519012a21a41a082f3014e00f400881010371025601e834100fe004408082f30126029c04a845d023a189c4398c8901c21b1428c81b9867e2882070c45d0022047431386c5033a19a431d83b9138211ac3d184f701c1024e03f801105e6025419f8341007a080c14581b906d204d41fc809286d3004417986c506d106e603f801102020cfc1a0803d0dbe06e409a83f913da04044e743f9833a18ec1fc41b980fe0bcc04a801104060a2c71481b9068218fc902899683730f940ce407f867e0d0401e8643037201fc189812f025621a4049cb71145d01fe0dc86c50c860d0404a833f062e1aec35c82f700fe024c00e85bd0b9a4f240d7902d21f101fe1a086430372025418b809305ea140435c801d00fe4f24333407f803a0bd428086b90d121a1c20f87f108de354c37a88c900fe2ccc0604501851a140466640938126145e2d6899683730d045b8803d066a0d0419f86430a2e04042a081b9141e273a50dc64b0e09150656d8c0b14d615046374a0f8a2e0cd49fd803d06820cfca2787910a2e04c404a8fb9066a0c4c36286430c4e1af419e8535050e1bec32883c68a2f0d0419a8643037218fc01e8095067e145c5b88945866e1c3c5538c65141a251c50743379f32252419b452d8ca2251228bc3170d7647fc29f41b9812a1b140ce86690c7617cc92181b906261b2a0dcd1990be618ec334819d066a0cfc1a083170a5a06e417a82f70a2d190e1a0803d012a0cfc35a86df062e04043218131008e067451047918e1e286a321c0950d6a0c5c1a0803d067e190c097811d0f22) (q (ReplayFast.packedGroup 6 0xb5212cc1fd0cc5080e6158c6d08ae31520fec6890d0e03020f9c5e7105e213495d864c83bb09a409ac451254104c605380c6825f18b489b412b81c22f82090c4ed0bc100f601e8bc4823b38bc668403d807a2f2a070c70f176d01fe03f8bcb0d9e2f6a03fc6d10da633aa03cc6b90cd209640ce404b9a0e2b5410c8c64807b156c5ea401795b61c345674011866a0d0419f8b7100fe1b7403c82f306da1b1400880e10e9a04ac01e80171b5217f49f7403d8d8a01e403f86dd05e60044070874d0d7a0474097836d007a012c2908ec1024218bc58881310c6a0772098c62f052e26240d886dd0ba216fc4e090e50182222c061808128860ab49ce8c931122137c4334121826201e40908b38826301e4926807e82431b1403c82f300fe1b74760802900f20bcc1b6807f0dba439436289c1131218bc926906f0cea072c64884a881c3024c4cb807905e60db4008820301c21d8c03f86c50dba04d48f486bd0bf20a3c13d85f127f2185c01e85bf18261fe47e385d30182030c31a847711221dac26f919b221a4144855919f22de12ec0f98065261e44d2070c6c500fe01e41b682f3002204c40908c6b005217f4101828b050a2aac29b85350c5e265c2df939308ee1fe433a8c9116f212a2008c01100f30d044cb85bd068201e2053c68528ae499c13e825c80f301e44cb4091a5262b8203cc079066a02442d9807f0c5e0dd419f803d0d8a16fc4e0940f1c32242c2dc80e1014e3f4417b8b1515fa327c25284a10d1a18d4186889107ae0eb493789b881c301e41ba8317014f00f419f807f012218bc03c833506ea1b144748e19121604047e8902f22b61b743a680a710263a0c77881fc814f17543e180a70e1e2edc6248c6d0da60bc42f3879e814f3e645f08a8919e102464cb807900fe0cd419f803d0b5a09c48dd8091014e0c4c70c80e0814f00f4138809100f20cd42d691bb067e029c2dc8fd104be1c3c6058be119e2252468d8cdb08ea0bc436993cc84bf2edc6158c4917d63154636894718761b4c12f427180f201fc19a83750d8a2704542862f0ce901e603c899681230bd403f407980f20c441748335067e01fc01e86c50b72024431788e922b60cb4485833707f240bc3878aa7176e312463686d3062a3e02048c07f066a01e419f8313007a09c404882f50662038631a84df01c10cc603c832d86220c4c86442f58cda108203cc9970b7200f403c807f066a001419f915b04e20bd4485833707f240bc3878bb718922fac2a68c6d0fce07f218ac5e71eb50bd619a807f0dba3bac03c8c13000a02542d5833f281e0bd42a1888322421adc12742f580fe1b141f882f5024213e217ac53d1af203fe127833c80f316e401e807f066a0cfc13880910d8a0bd436e8373062e01e409a8fc7020216fc31a83f908e2137c1868891233e0c545b28c27157901e6362807f066a00f419f827101220bd41b98317020216fc36e85b91f7201e42a080ff09b231ac35e80290a6e18d41868423034a13543878c2b189231542558c6c85eb1b7433685f91fd63f4a048ca850b720242138c62f00ff0d0403f414f8e1e26da092cc9123cd01fe03f86c505ea353409282f5029e00f4138807f00423f4217ac12505ea1b141b683c285eb265c19f82f504e20494179836d065a16e41ef432d8022049217ac997024a01fc0a780110262173431f42b199222c7a138c6c500fe04941b688e9132d053e092836d00fe47744cb412596e2053c03f907d066a00f4321814f04e20ac409283c90202024c485915b065a40bc2ea82f50e1e2edc1988c688793053c45c807e865b319422c8e4b08b90ac64cb814f06ea0ac418b42f59a323e645f0832d19e10ac6138807f029e0dd48ee86c5237e0cfc2d9803d0c860ba435a82f505ee16e4a07809515fa0ac4817860b01121264252802b0792100c2ea871712921bfa38bc70f176e31a463686d10bca3f2237fcb4b1372435468d464380fe053c2d98375238109c603f814f06ea04bc6478cef04e2253a158c2b11875182e6328c071a1e33445ec84591a2640bc36882f1123903fe07f8a5e8bab2fac3878c0a8b9b03642d583e70ffa2de48d64565881a2b121e1c07f0ce649b218acc6d15b2302467f8cd917ba29a20a7c9970b7a053c18a833f066a00f44cb85b9066e0fe43878a0d176e31a45f58c3b168e1534198c1fd0da217945f7431580fe1b1419880d9062a265c47487fc866318fc0a7c14f00fe0cc431d833f007a17142de895d07862a9c5068beb21c230ec91a8c54829f265c03f863b067e0cc4448866f066a00f436291bf062a16e49cf85651fbe053c6348c49081a307a2b2c14f0a9b2a9c506810b18751406206860a89bf32a446644759de632da22ecd131a2a343c22e91628887110c387846b8e22341222ed2031a2511665ec8d13180e23545a0444398ae1c3463141dd87ee0c3445684f713c902460ee870f012110ae8db83b92541107e3868a028823463c33243f999ce297c826856119a10f7e3b1828e87871c3c75c43b59e1e3e5c00142b1978a331c6608cd519a22fec158940105e248321b4c26f08ae264a158cbc519b22c9c46a8bfa83fb31247558c3a83bb2c345538bb7185631245f58c55173a31b20dcc74311a9053e387833681ff2b546328bd919f2217c60340919a3632dc5f08cf116962b6c6808b9d1815) (ReplayFast.packedGroup 6 0xcc6445827d056504fe3748011068a04fc4ca8131079e18142e6830d00221c1c5be86eb10f2205429a87f5066117364ca8131045e3dd2233c46700550cc659a8331164915e66bb81ae8ad304b49d14555867a45ca2a6c0ef22ed048e09193a28a930f2c475441d802216021aac66b03fa1e0a098c01116aa16041758079018e19ac32086e9026238d4383870b132e16ac20e86c314564d8c5b78255246e319c7ff945506aa499a098cb550b020bac36680c700f21ba471a87070e16265c2dc8c53083a2adc515850b06f204c463385e50f3a08743e083cb1e720404352441d8dd2265c385870718721074197454189de16ac1f3939111d617847d29279095114d65c68b8106630f5c198452f85da2e82296c5a90a5913b617f84ec87931adc1e4407980b201e4651452da25a02c41c8c5c103fa41042df9000871b0f64297415b8dc21a1431a827080f33e2c00886e90a6a14b42a0899700f21b841c8839320821b0c17c85b90a92056c2cd86bd0ba61d3a0adc5a907261b8417c8515071a0b44896815a8a9301e437085b90b520e441c990410cee01641868b7307aa40cc1348d0b12f91506383870b00f21b84374835922ba2dbc4cb8b7116ce1fd42d4887908be0fa4896856c8a6b1c2c03c86e915de1c1c5b389971c6a2adc2dc8c530a16214c19c8ed88a5b01643748997213210762de8bb485e7162c8ec40a7a2da029a03cc9951f1601e4383870b018e16f462391d506f61b740088b6716aa0bac3668983165216a41798b6f150a1fd48ae87c510f23bd43758809225a0fa2179c0c706b204c203ccf8b00f21c2c179407980221b242f2870b16aa38d43838b6705d610745948ab70b72314c28586a7043a1f041e58078883b4fdc7a5841c8a43288c51883d3142d141650f8c7289f314f47d8853b281604ca201c605080513b6300887281d71adc07544df8a2644ba26cc0650aa9056e2de8e0482ab05540ad44ab8086378a24fc5f31dc911c6021912488bb1bdc8bd44599fa63dfc377852c8857115c469442184aa4bea04dc09b1e8211ba201c3d506190fbe5878ec0860f1c1c18343e98dd21c2c71b85691fe90166317805886830dc485f431186ee19c44684059932a18ec02c428d931a319a02cc34100b20a3418883e90b5a1b848dd86c10b8216f41e783ef012a0fd41f28b8f05f643fa1f4c5ad23761b8436085c10b7a0f3c1f78095203214ec09686bb21fe0cf21e7ca9718f90c462de85b906210f0e17c8c1906c90a361a080590d8219a40ce85f307d21b844e085c106e20ddc31d828d07860fd41f28cbd05f60ccc1e786bc87f313142f043e9867201621a0c99507d23b7c2b68059068216e42e0801107be1c1c4be870b16fa2bbc71b8c2916ce319c62982ed0a1617ac5e443e98dd20fa44cb43ef8dc20be41c9904121b23e9c65e43e98b7218ec22f8877103e1ba4383870b16fa3fd471b8c670a92314a1efc6e105f20e4c82090d906960554168838c8683016437083df00221b04374819d0be60fd41f282fb0d7a412419e842b05020d021e1c19d0dce0f0a1efcedf00222ed43838e350e1630e41978b66862323cc18843cf8e060f267f0865e84cb080413243c387ea0f94436439b8b6200640968afc86eb03c47a7428d8b720a3202cc6e9132e0164360837506ee30da1bac0c700b2004436086e90cd206742dc89c106e20dd41468b0906890dd62d6844d284a3e1449a432f82261a744b186ea815b02b4375432d82264f5c9fb4093879613546a040798b5241b479c4059812601e402c85c50a62031c33485f3033a0fa4317924307c623843608313065a00aa02cc0c7033a024c1f78bb5018e19a42f9819d01260f8c03c88e10d820cbc1ba80590a62161424f827d0a090dd61b78283093d0cbe23483cf00f60a040158d87264603ec77c4059818e01e4049819d0cd2016419782b686e7226c7d44059818e18bc5e386eb10f21f342f98079012606741f783e91dca0164156433f857e0e7c3d9432d8a360cfa162c6f9056d024e09f8079018e067421582830c76031c0ce842b012609a4162409380f2031c0ce83eb01260cb42e285b90e1646c2196c3e5018e17cc4f186690d8246dc140833d00560cb44ca433f8dbe290470f432d8b36412c0784093812604fe2dc8994812701e40638359033a0f948db8269237101e61968011018e067433486c10dd201e41f183f3190a0de493640798c7601e41b980790dd2117c43c88150e0e024c09f40798d82031c19685f3033a0fd41f28c850dd221ec03c8996865b0cfc19683738c761ba438587071fea15d461c4341932e19a42f986c1272616e41a08378865b1ba44cb80c7067e06741e585bd08be21e440a87070e16311c8338c38851b19a40ce85f32386482c19686890fe20a348c4433f8dd20cfc4cb436d853e3d9219fc33f018e06741fa83e50be621ec33486c10b720d068db828b067a412c35e433f80221ba43608379018e19a43c9433792d2429a19ac7071ed21d4c2bc8c80866315d4112432da6ca1e8c14680bf20890c5e057924a862b02044bc43138502127a188c45f10f22054385870710d50bde5fa8457180103fe07f86bc85eb1b8405d839b06950bce3838c6685e30e6c80042d596de2002147c7470e361782142ca4f08ae28a2138c5f91749097e6598cf908ae344a12ec3950512))) (q (ReplayFast.packedGroup 6 0x17d431d86a70ce21b040a085ab23a2484c45b8531002204dc4ef8ff511223f647ef84331c59050600886390c5e03e4a35801f0c2217d435b863b0d4e19c411c81410df214c49098bff0a7604dc4ef8ff51f5a15947ef40f981f214c400f85f30d621ae4317814d21ca0d2c1c980c6829b03e42988141803e17dc2f986b110fa4cea07cc8b70c5e18ec00f86110bee17cc35886b90c721a9c06382f5002202d482090d9069602c41688fcf0672220496b8891046a0c1c34040b584160e4c1cc9077055a4cec042894f0182132c997401f8c7618bc33886c111c221ec05a83e3094608ec0aa849f0552021400f80c705f643fc01582f50dc2030435e839901f2050200fc0b502aa127404284970d8219c425182a910f618ec11d862f0a622e141e586390c0a08ac00f853122d63fd40a682798e1e33c20a6c55d11f9007e54a946b06de14c400882971fea05342069175234a444c8d391570576035c25a82451d8a3f5402680330712096c322878523524ad4935848f003e4b443cb838722cd08ae05a863902aa127458f8996829b05346604155847618e48798155045505365fe814d171508ae00886c10ce202d4251834505860ab429882790456030413e85b9208e0e9a13cc2c3055a1b0433880b509460f8c43d88e10c761a9c3178011163e122c2dc836f0a620a5c3608eeb08ca1bf42e087010f460304063827928d62a5401585b70e8602e407685528b6f47b47cc8cdb1a023b5c5f04553818e3884728896d0cf23e62232c31d04123c840c4431d91ca306a0aac6c10ce202d4251853110f618e431d8155067222420aac0b507c621ec470863900221a9c23c82970d82181419c888102aa1dac001831d1f690556120802b02aa119479882431e75119623282431cfe407c7da816b06e511967468fe506e508ee3608671016a128c1b785310df221ec31c863b0d4e004414b8605017e02cc05e8989055a119414a80250482069c7a78553018e2a542db823b115a02e22dbc0bd017e32442db84628aa70c6405e80b3002211e42a9823b115a0ce40af876b2476000c18ec31d1f95154e05e80bf192216dc2a9446588ca4c9c3d148e391c638b24c4c0b5093a1b0433884a3017a02cc37c86390d4e2b4c2df823a9307237c5cc49798e1e29b2251c6fb09460ada4b6c0c718da2f7c1be8c088d4f0ddc35341dda5221edc91487cb266e07749a449698a0e044c7c1494584d204d42ca44c18916474c26091eb07ee502c81593809097459c4a2884a92c72a4c0898bc492bb16749e4494f898a3e7a214c31902ce050c1d6905718ea4fec76290e902ea3f7a1d6c42d170a109c214802702c20eb2331c6631f5d252600d942c928b110421c918a92733a2c7ea469d8d3a2b9a49ac12d067923de47b8ff487e70fcc0ce917e923b16c419543e58a1e1b649a391bd07ca408c43a48f78c720c32479cc110e1e322a477d03f1cfa110421a8e7891c738747ef416d886a389c0b68e3e91ab396c21a8e5491a316fc2e08a8b018123360ea83788f9316a436187c909de2c7c3fe80d913d21aec73281d506f2229e453833c919332141b548c180a601a425d929691730af447b48a58c2e328210bc1671596437410b8c58913727c410b8cf718b921ce33788e290db09547d9486b824e20dc11792e890d313bc90e4867816202bc1ce430386ba0c0a247c0671ef51236246848e82ef443c590886718f205dc71948679642385c70d48619c762fb23c8c7911399217e580870f1661214e9fe8a3c90973abc21a8eb290033f0c74d816b206d1fe60bc844102e63e1a3face9b22ae10cc8a846858d0a09c23f8c4311d411f9e87190e9086639ba1fec01907f91f36760846e8f2715dc2b58b1c8f231c3c4df4783938615744e242918daa0a423b6c2bd0ed91dd632e82ac8edb327447b476b860e277a353c6c10d4d06ce0d9906b036638547ce47638a760f9466f47538d6e278c19e43f587ea0cf23a6c32120f51d1e2e085b907bd1d0e387916a8e2f328ca3446ff8d7e3532090c5a902411b9e403872109120a7c34c46cd909a176222cc15b20e21bbc26784588d93085455f46a78b664d0a34ecb27022629ea346c9b70e1a26ba331c00319e60a7c7de464386422e7a314ccbd2432057a305c12d07da50da280c2550a0117f63878b5e88b31b840ad90710d0a18d4336875112e2116229ac3d70a69177e26f8b8f07e204b42a145cd8f320fec29f45698aba48522a6c5e510c114d620686cf2441129e5c988a517050e6e2cf85ce866b0be41c9933c866316bc2538e86858713cc04282c28627021c1cd42c7817e0b4c21186288093021c1f6812d009104fe8628c9682471f2447780d880ab2654063866b02620b1c1bb813f02620b1c0918995018e14d402a84ef06690156008884b00aa1194198808d06ee16cc89e854d03c90b1e16383e902450b1e09880c70cd60c4c4ca83e701b20b1c0ed88aa86270c4c4ca924102450c4e4ca80c70cd604c418985350d86049c352883720a514d60918605132a0c4c277830d0aea2ca2189c995026208bc58f413f8d86137c09f85df109601548398469171e1804189413f89be0ddc2b48b8f05020aca091c0110dd20d14098813f011a0ddc4ca80c70b6608bc091913d03ca03bc313853509de029c37486050c7d14d61bb866b109601545ac84690625) (q (ReplayFast.packedGroup 6 0x35ca0fbc51b004e00640fb93788793143c7929378875b0c848114295803200745e9815c84bf0ed45dd80b8847f21d409b41f7a0ca18442e641c78bf218848ec865e82db13dc1fb91a082bf1b649a3850f237a112443a413382ce050c206856b075a415c9fc8fde82073f34742843f087244ca078c0f12352468c2198ed281e303c48ce84391d7d03c6218843f1d8d007e078815f0dee514411c86f90a62040c638825f003e1d8436181ff0daa227c2ee812511c20692078c1ff02be1bdca28823918e2007c0e38761046a227c06f86f728a21b0c37c86f702060c842dc86d508de08fc02381330eea03c20afc6f728a208e40e3859b270223ac35d815f284a0fc4453415f8df214c437b810328a231c412f82390b361d840ff889f046a037c06181c702be0dbc28a93a50a261adc14b865f0cca1c0c14083c900560c34016884b11de24e414a816d03ee390c21c905483ef110467e416d84860b240fb831b256249ac39483eb07da05b444488d487db3b0c4608ec887d71fe497742958486212c16494491532323414a8c9d06350a5682d8ffd20ba3aec23e4271859207dc18f932d0635097e3218422803f09c437b801f28a208e43b08c7104be0a548f34271803e1bdc0e38fd30c7e09c437b945118e24b7c1e4c1c70dee514411c86f924121bf406d82ad0502196470487530b3509c637b9451038e1be408187a3079213e200fc1c70dee5144638823904e23c1400f85b920890a562e0889e84e30a5429886f7038e196c1a2863f0dca09c214ac25f055a1bdca2880db0df2482411c42858c7a0d120e3c6f728a21d84638823906de1be408181c70b76227c1569381052a00945b141c7838e22c437b94510ec20dbc37c81030b4a006c72c425f8dee51442ee8238838f1bdca2882390bba0f2c458836f0dee51446388761038e08e437c81030a62118c98c8079050a0fac1f682ad052a009484381330b36140c31e8a950c6a51ac8ad82f716ca080c322825f0d9e47e42f2870f10724a6444d42f7880e4d5472b42858dee5144458836f18e21d840e382392632118c298820d02a20a1436a82ad10fa18e48f542858dee514403c836f0df2040c2988a9511ee0bdc14284d685ef2ff460482f717ea27dc2b591ab09ba302a142c1910ee2231c142810908562dda463ce57216a10dc8574771832206f4927877116ee2e2c46992291c9922c637b94510ec231c40ff889e838f231c0e388b082bf07ec0c2818124ae057a4dcc707113526be11984f325b51d1e5da89950ada0fa406386e90ffa1d1c1a38c7d00f11d1e2d48f8f0e8e17524d3d0a30bc1268e18c8344933f410c0b58ea893371c3c500498da4ca3f3a4c5c70f1a1126263888c6690eb143c43a448f891e400a4b8c17b02e238f24b6d0e31cce05cc80449219ce23bb480849098e1e281210dc21b133e26fc10c89c68437086c6ff8a7091fb16bc9dc850f22b24d647d54257a2d2095a30cd31301ae032470842078c32081a479c9ef0e1e27d22d2c2bb0a8514d63c888fd0c661afc2d5890111ee23cc37f833b10ce0c142dc86d50c0a482427585c1063a0ab40458115057623ac2d289090e1e1a0c29a89fe921327cc51988fb136523f63c888f311ee1afc2d58d4d060a1b542dc92312666170431988fd011602149048115057623ac38789ff140e1a0c29ac53513f923f615683ab09e60c72479c6bf0b5619cc29886fa91c3011c19081332076184407848ad873243621a9c6ad12e10b4601782d08197032c1a9430381f60c0a189c3770625177e2d885de862b0ddc18a45d595de1752003c0dd000d0c9e21f8326913716045cc47ab84862852326c04316f117f60769086855310b449041d98da6076201dc03b055117b6019899b1171164e2fe8b9088ff0e4c17c90cf259e4302166c45703224b143db92290b2500fe12a85e705da09bc95f894d0bda1ef43db803f0b0e21343e587ab229219243268741019206dc23f82cd097a07d493d4519961e1462448cff9287d22067818f7d22bd21ee0878c048faf1f5c6014429881a15ac21447d78e1e2f9a3d6c13119450d1600883448f2f1f5c53f4785a81240ea3a1c3711fc5129e25383908e7f274c38789dc8e0316ac480414182821d2420689d68d7310342144285850a29a2340cc7701710cde17c833684930924754464585ee3022144c28906f107760c881dc8bef137c80645b78022262a2d2ca3b149628b44848a488acb042c0848b4e83af075c4ae45539db60162253c4f32035072e02180ef039604ca251c711092d127e06793a70066479224bcccb1861123e7748e6088ef0d7c83b42638062016c957826288cb013421f80cd24e20c9a069c85701a61eb2217c58b08ed0f8e1bb8b50878f07f45f843898b520fda154c4b7090210bc15443878b16474a193c03500b50b4665c80c521b50b0e19384a6857704dc09980f30a750aa6065873f00ed08ee2c5904484571b541e342178d7e2aea0aac1ff047905064d38a11155204245b540f98abe15d447940b5913637ea03fc21714c9007e07c86390d82265c8e88a950c5e02d44ea85bd0282175400f85e3052e16e4765833900fe16dc3878bb71fe231520a6c55d22a505061b791dd21e502d600f86110bee17cc35886b90c721a9c00886710d8205049b185a5068a02d419b41418c7218bc07c801f0c22) (ReplayFast.packedGroup 6 0x2c006802700020cec008800b0e22241c2c9863700ae125c0338343115d019e0328069266e254c9c640278e2225d2007c10f092d003600880010d7e0032005c0010d7e002c4958011001b18dc8cb400b925a000400888f10c6e015c493857306862282000c027001a000436a86bf00ca019c04a800b2462422c007833b0131003e03380652116321c327800e813300441f7806500ce321c509800fa3224184844839f03a1002e0138001001a025464384cb0daa004435f820b0016003c2e2916512be47bc0419001161d003e0328067004e00040068095190e002c00790930e06425c10584cb0daa004435f85cf0b4e02649f284992322418484486950bae261a04cc0eb0d7e1af4194806700ca425c5879079023224cc1df861b211d002e0068001004e0254381806700ca425c008800b013218dc330409980ca019c2fc8933077e423c30d90788017025464384cb00221afc0d8800b013e019403385c520b2423431b91910bfe41842d989e90922076c8498f9107a2425204ac4cb0daa1afc0328063012a197432d9231041650844728fe10b32020c2e78f071e32154437187df1e21009e00686d500021afc01380950cb648c42499420804f003405f84cb0daa1afc0d880990146028403180670b3a09dc102850d0402099c79e85790f9a151470f8ef701de19042d989e90cae000c0e48f491e364bfc0b4875f250620943bf867f0e1a087a006c01100021afc0068027039e000436a801100ca01a40339091012a0b3c13f8637049909fe38181ce83a324ec386892c839f000400680110d7e019403480672462073c84890a52392464483a9069213a0e7c46788f104aa1b920e7c001001a02fe00886bf004f073c0e884f0801b1b5435f806900c6019c7a18f13012a0034918850d2392192c812400d80c601a40338f431e260cec9ce400184fe119c000806500c6019c006820504163c4c784896b2461003623386d504fe000435f806500c6019c37f800d099645949e485cf004e3b0419582671e1225ac1949230801b1b5435f8f131e7a143435e80bf0b9e07e4008800c817f018c03480671e8602fc26984cf112624cc7b08f3684ff085c000806300d212c40338f4304fe0a0c7898477033e09ec23386d5275a48c41a581f90c6218ac31084f716fd13c631b86fa8963119c00084cb08c211ca233c3770b7500061bb86bf0022119c0008011096202341bb86bf00ca01a4033800d0b6251445a882ab22ca4242006c06500d200344ba87d7092e164c99b922d0f150036278800d0e2224aa006c06500d2003499b44f18e22249a006c00d0e2223c2006c8330faa1e2c388890e800312c40408087011a0ddc14b86bf0132003400080a100ca01a4180859722ca13c483a909d0c0a096c3c491f489e31afc258859709e2110a2cbc08106ee17248cb82ab0b8e49841b344f186ee021c0408301011a1afc032806900ce459484882ab28a246442784301a6e20a0c1808367072e0f1a278c06500d24594834909d074a248c49589270e4e24da258c1d106ee1afc25886fa81eb03d41bb80110c2103d600880f484c713c44c040f58c6e190c2cb863116a60dc432a85dd04c60734102864506e203d410085b513b5098e1b88631085a17440d8865f03b631fc9c48019003a1914131820913b616d43a24263813e019403490b71f3641a41318e568c8b06240bb86450e7d197e499806500c6019c7848f130bde3c1c78c861b08963c4232acb53126616b435f806500c6019c2f08f79046246440e48f091e261d7478c8f070c363c441df85b523b1190e31b85971eea08c42d684ef1ef21afc032806300ce2d4c8c881c923ce3c2426585f78eba239491845978eb218441a183710c8a165c08785f7122215dc32a459786e2019403180670b2e190c49388d7122a1e2c4a687d104aa161c9ad865e8c8716d41b885ad26ee3b5446681db039a17848e98f128b2f0dc432286430b2e1d443b889190ad624422cbc06500d2236c465878b0bee1f4c08088312702165c46e47718ea218cc1b88911123201940318933273e10347b281cf21651d46032806300ce1e2c4a687d104aa161c32f935b0dcb18e4497465f8c72263a32ac6550eb1196638788f88cab1914087936b0bee16e448d464580c6019c4508895113a1e2c3e8858726b622d2321c9271152256c48a878b0f9e1f1c570833b1205184631b8b528217042c39f4573821e15cc9b545f7a6e61e2a2ddc6bf223e12c6008863688cf18dc88f409b8d6e145428885130b76026c189802a811316cc3358de90962022423341bd837a48cc90d45cd8e7e4b144794219956a30ac10c8cae8a330edc81d432b802214620fcc5cd0a1e14c45b891f703f216c431c82958dbe00441a18633052907e629891f70b9a07e419545cd8c7a2dc22ddc0290cda180414084108acf40ec29d45658b5e17da208c4110cc1146e06782bd240222e223fc47f0e09143e19d8b708857406484190b9126902ae21580aa88fb1124055446f8caa3ec466b853c88c7112c875442b8c62449a203c7511d9a12a21f2c0b125c50f2647b856b13cd0eb62b393c7092d0a5611f937901ef03dc1e4940b23d60a5211fc3ad047d057e0af891d0c560f9207bc50f21be03dc2ac43ed80a250721f5d2c51e722ba20fbc7eb0aca2a340878a7c81ef03dc0fb4295852a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4117912d07be15b41cc808704ca1c1c4d3899116fa16044ec8bf8815b019c092801100ea117c05080f910f209f4052cb29102a48e4404810f0b01027e2e085ad0b722a2c2df8f8f013e28d204cc12500ce01d42d691bb061a0ce404c4075824a019c2d680c7014e46ec374863f018e01d43448c9280eb16b41f186ab00ea17040e4409980ce026404fc5bd013d026609280670b72170404c88d1085a04942d6806723761ba431f40a1866a17042dc80990721019e38380670b720282033c5bd029a031c3838b29014a2df42dc8067033a23b41e580ac814b2ca40a68ca30022160472f80550e162dbc5aa8c291e2e393c052414d824a117c43c882b029a16f41b890c103161c1c13e85912436141c65f427d8b720ec20a6c0110b021c1c09580590b7a1ba42ea812b0c5e16e45be845f10f21ee443b812501c24b1408083f3029a1c2c4be880b0519053636083910be63c9c118808305f633240ef412b8022126422f4125824a00442de8e35165216041f4832e824b1eb400885b90dd218ec7fa87070e1616045aa8e351652314c0898575257902162df8a8b0ce617042dc88d11922021498c812481f316f43a340e181c203e436a8011125103e600886d51372038607085970af216e436f86c70d6204ac0a6827d01f206741e586eb10f2205411283b18e0e028207cc87301f109f63548579029a04ac2cb85b90dc21b7c13e8d4d02620ec42af870b189a2ebc2788aa0876304c41d8414d829a04ac07085790dc21aa42b489e10f5915a60a6827d82561b8436e8ca30e0e1c2c5b78b550842319a0a6c059025704ac31d86fd0dbe1b5488e812b01c21e8c22885790daa1b74a3585970b7209f40a68ff484fb2084415914509ad04ae8ed86d50dc204ac2cb85790b7215a436a86df1d961b74a3580e10d8e1ac435480110af623a427793c722b6170490883cd0ae609f22bdc2eb16922ecc7e845698daa1b7c88e40e18dc2031c2b485790b721b5436f8ecb0dba165c00886c70b6a226438b80c728d615ec2dc80e105d6087495183cb07b20f5c12a830d0fb217142dd8cb48b8b16ac50c40e1818e03822dac6d50dc2031c36e946b0ad215ec2bc85b90dbe3b2c2cb86c70d52171401385b50ce646fc54a81131f062f822dac6d50dbe1b7437085790b72031c7658569004e51ac2bd85b48b8b1b54008889b0af21b8406386d50b721b74a3585690af61b7c76586c71a362f846808cb705d62f222dacd1517c233c44bd8b4a8ad315e42cb85b900221b5437086dd0dbe51ac76585b51a36226c5f08cf10bd63d7c4098569196e47cc31d88f68ad31b5436f8cf10022226c2cb86dd28d61b845f082eb0d6219bc31d88f7184215a22ddc5eb05d616ea2dac6d50022226436a86e10b6a03822ddc7e50e1e21341018fb68b6b1b5436f91170daa1b74a3585b50cf22c4a2dac5790dba1b7c31d82eb0b721b54765946b0d8e3fd4206870f261a17ac63645998e1e133a2cbc6d505132ca4485427d83fa03047c9827d051115ee2f285eb1a2515e636a8996850f0a1c894454d9a2a226c60590310a9915ce05e83548adb079480981e88aa7131c96f45518dba1a120dace55036a38322a7cefb036a3fda296ca070e22294a280cc430e1e33a2278c1132579133e7738b2918760d0c26744d18a8a1ae2267c9fd0b7a30b419d8ba70c7a303c34186330d7230d2265caed1ebe2b8a258c9bf0e22271a24cc49110f1124e19c914728b11246564858088ef15ec24b43e98dd20fa44cb445f8dd2265c22f85bd07d32ed43a3856d0a5a0fa21bac6c106e90fb685990ab0866396a000c00107d9034e00080d288cb000423244678002188a214c00109a10f4600092f8877f0004389432b80021b5a194c001261d0a5600090bc84ff000496e427780024a5a11bc0010e31087e00092488403000443841d1a2d23a8a0e7ce391cc507261bb866d0b5a16e44e0895101321aac88a81c18b7e0c720ddc7cb245206444a2934882d31d4c3b1853c82bf1b3c280411984aa3d4478540f5903e1b4c0a1854e817f1c3c05f4095867604640088b8d012a03d466283d7179a0bac0af83431499057e2bb929a82331c3c07a8119012a00446178b5d16060f5c12a92cb10861f0419d8f0b1755046662980f50232057c175833b1755057e04a8c2f07ae0d0c5008577021e47f454e870d184e312c6ba8c50823300445ae40f581ea02fc1a1899a81eb0cec0b38605012a10b408c863301e9046619d8095017e18cc3878c3d175610a462740f591fa057c14a40bf98a602fc3888cf4817f02542de8cdd068629342b5833b0c662f3435c8cfa812b02540508d01014718f447b40a18e16314a033c55300ce01642fa91ef1635027e1b786e107260f0a04cc0b1016628d204ac0950e0e1c3c62a40958c7a4892034c29b053e43da033c87300b101969149144807f000401f4063924205c40bd8e46801708dc384400180021c2c00540278022226a006c1370d8650a2005c0010e0e24ea000c00d004e228400888f10002002c03187730f763d1419d88fe80c7003401388a1002223c40318001021201940e0400d80160034387834311690036006800100160194031821502121c3c0dd87730f763d1419d890c801b004432c40018002003445d40278686002a006c70f11850006000800b92821c3c4ce400181ea) (q (ReplayFast.packedGroup 6 0x17e06f8aae80171ca421693530015012e2168da71b4a0ea420b84bf0e0636ba01ec44b0011004e004844b00021b0437986bf0d861bbc3628013009601f408e82c304e60ce44ca803d05d645e47b982b7055e0374046404b8002002422687030d521ab42a28559002a1d9c6b08d571abe3564a188d68802700040048037089a0104381842d09de13d410585dd11ca253c2de86ef0d56198436086f3055e174430b86bf0d8a1d1c1cc83950b7211cc97b8b1702ce017c39787ed0b1214a42a6804b0d26004a025c6bf1ba6366c6f983a5040500de00087030012112c0a680090d7e1b0c31a806728d5002600086c10d7e23dc31f8617006e34b469c8d27009634c42188d330986188469d8d2909d232843c68d1d0ffe03741ed84fb1a6a11e40048d2b011b0b3c4a7404b9a4e34b436086c307ee127423c8d1d10ba1ce495884e91a5100de36086bf0c7e185c47b804b098600dc6d6843f1b4a054415a8545008e068201bc6c10d7e18fc30b804b0c42130c00080c5006e054415a8d890a8a011c00a808d1ab500de47b80010d821afc31f861700961884062843f098600dc36180a51b6e13a493587290f1e019c2de85770ad63302062c4c3009a37446fc8dbd019e0b043d58ca10f1a4ac46a887ff01ba0f6c6c484fb1be2379423c8009097a371413b81eb11c9012e47b86c10d860314066804a80a7372c2748db88003000431a8052801710b4362805d00b6017c0058d8f02ce05e42388d5a80eb090c840405380ea000430b86c10d8623dc06280531a72012e6e88ded086637941fb849d0095014e47b86c10d8603346968d2f1a660afc02984311a620fdc245849d08f234d468e84bb0072032414f888503e21dbc69240cd91ee1b0437986bf0d861bbc21f84391bbe372c1fb849d08f20adc6a5829f06e6059c15440c59a4e369c21c8dac814b34b421f8dc8811b3564650800280eb000435486210e0900de37984ff09ee161406e80371ba2012e6de8ca11aa100de47b86c300ea22fa009cdc91b9636848918db28017033c0628d46800f061c238400185f61b0435f863f001650d402086c10d7e18fc216844b000200dc0098007009634c46928d2f1a66349c5398053075234a4121808d0f624ac411b85091ce6038c18c87251a41023615f92cd014a0a5ca1c8d1c80971afc360863f085a033c02e872f0e621e043da804b1b46362c0f8839f10ae05ec3ad404b8d821afc31f842d019e0174394926b009636446c685ed1ce60c646b5818325ed012e36086bf0c7e10b4067805d0e621ed439787810e5249dc22586af02f6012c6ea8dd7075236d42f687a9057a0efc18c8ddd01c64bdc0c18d710402051c07484bb1b0237642ce82050bde3f6a025c17b019e1b0435f86c3057e07c41cf92c10446133c05281b10ba215c4146804b043214943038976806f36b469c8ddb1bda366406782bf03e201741e88731097e12ec3da8df91be21c542f78dc4802700dc6d68d391bb6366415f839f00261cec0ba924502ca354201bc0410d86023401b8d311a4a14a453984ce811b1b0c6d28da31b1614a41cf84ce806f033c00a8545006e364c6ca8547075235ac104808d1b1900de067805d0e621ed4395873702f21b0c01b828d0a520334267839f1bad0a366ea8d4925824b340b2c1b1052e1c6a066c0150a8e033c2a286c3075214a4267839f1ae208246da808d8bda0efc18c80e302c9001e0208d571abe35846ae8d551a3e359c15f81f1073e05ec23292450e5a12ec14b829f0362358c00380028003112c2168dc91b9634b46e88d8f1b8e36841d480cd064e07c439487ef24d636cc12185091ce6420400083191ade104c97b80150306356a005c6bf0d8218fc225842d05f6010438485dd09fa11e41468dc91b9634b46e883011ab602346a380c5194e4b54005430182f2259a146c6c10d7e18fc22582fb00820a341808da6851b0bec02086c10d7e18fc216828d019e017439587370e12177427e847908962174186832f1a950c3638485dd09fa11e417d80410d821afc31f842d051a033c02e872b0e6e2174186428d8d821afc31f844b05f601041808d3280830a3469880411a4d0c0638485dd09fa11e435f86c10c7e10b417d83011a4e36946d680cf00ba1cac39b87e928ba355c0058d43011b023493c400b8bba01dc0d8818700150c0638485dd09fa11e415c82fb06020c36186832f865e02362ee8709011a326a197c5dd132a1afc36090210d7e1b148188f7304aa16da186c4790d7e1b0431f842d0de61bbc36282b71a9234741d480cf00ba1cac3f483dd132a40c47b982dd04aa2da2180c85d1dba1cf43da870f01490bee36086bf089a18fa15ac6c10d86111c9474159857a05649a9428d806a00cc6d2427d9bd610e46fa4265887634e208eccbb02390726033915a834300546ab41698d86019a0a6cd291a66186c69d41258b5a1d0a07cc5a902d102b61c985c10dc211fa052c0c9053e0b82050c4cf0e1e333a04fc56b09a1026617f9062810f0a0c1b8866d056a0dc40408087060206840cf83c680cf1ba4033899680eb15d423b406781c20044092806706ee09f403a845f014221e407c8099013e02b405286af0b8216b42dc912d07be0e644568265265502b6092806700220ddc03a8099013e117c43c882b102a028407c85c104fa16b42dc80e11a9a) (ReplayFast.packedGroup 6 0x2aea029c00100a62aec029837107ce42a405b80d909de27e48d6811f0112072c04c4053932e00041f385af01b21ff447491ad06de1932028c0070ff901360009362809700049b18b38808322dc033403b8e16019c65181310dd200ec09383448077004447b8ca30002265479990fd0262031c4f083cf06c212643754023804618e401d8c4d012a008a01ec57d11ed00ee05f8022807300044234037950a16f422c403589ba23da018c3d711ed008e1d884d6802b0004380400b87b21a841c640098c02009414582ff013201ec712400787c21804012801b0cd617044d7835503fa0a1c0604001800e1c3c004800b030e000435f86c30d8a133c00a8d651bea016c0298a6d079a317a004c03d000200546dd800900821afc6d589a30bd9005601e8697000f00f400080410012001c01186bf0d8a226c361801525ee0c642f68d8b074a31bc2678a0b08be043c4ac4015807a00040208009000e0054011402f96aa2f8200ac5c3057a059c03087310f6a0b9438585c3057a059c03087310f6a0b8c14b86bf0d8a1b0400a40238b8636ec6c6802300ba1cc439987b51022215c6da87031b7e0b0425c8f89111a084c1e8402380663672003c0010012170c02088f7007a008c003805d2456487c39887331b7602a43da881109ce1c4417340078d8a00c401780331aae001c6a140238d821afc3628297004605a400acd1520620052011c6bf0d8a226c3608d9d04aa379a00ac6bf0d8a226c3608d15002a008c9a981590e52046493585e90835008e01880351d3d005636086bf1a2a1b1444d85e5272e04644218be10f820ce4413830e8013005468f8009030e002e0008d3e8013005468f80091a6200f469482bd00a2000469b80d70d861b144c281370362002c69d84b9004611e423d84811a6a34749e4895d254e074c2c58d2301c603b4a238e808017002c36186a90d5e1afc01b8d3912ae155c381833325ed00de0008d371a52014401e80091a62002c00a8d1f0d861b1409b81b11a6612dc01d87031a3a34bc0e980d31a49008e005803d1a52000469b80d70082139440792b11a4e22e418c92f6802b002c0048d310d7e1b0c69c85290027019c66d400b800200f434b8d368013000401e8d29057a014469b80d7008223dc35f86c3089234e469984b7001605340048013002a1514011895705ba251a00ac4451a6a34e447b86c30d8a00549c78d1f252a45dc0e5800704ee03b471840238de21bcc35f86c30dde15142a387230046348406d81fb0eba0aba009cd391a4e34a401e80010de21aa437986bf0d861bbc35682b71a3a0a7c64e8943004622e42f08545063220a46cb4009808223dc224800b029a34a4699861b000234dc25b86351a4e0f2c01e82bd00a2035c37886c10de61b0c01b8451088a17bc26683b9028a34746958c9d007222e400987af101a09fc53c82e10e1a0e0c2718d2f08f20b4c1ff82270011004e121929d0f0e004c12340378672000469b84b71a7200f469482bd00a2035c0208d35075e012c00a84151a3e4a540c38183006e09da025cd390de21ab42a285471a4206149d0820909a617841cd400b808223dc2248d331a52349c121803d083632843ca8d1d0fee002a020c03d00021b0435f842d008234dc694804b1a62349c31f8617194234746c48d33086a34e2025c0010082099469b40418002010402585831be9012e0008041085a09f436086c307ee00046dd803d0de21bbc1db8d891646353c4528daa808310b401e86c10d8610f421b80411b6e36e41fb8d89029611e46a28d9d1b7e0b0434a8edc808300f4220842d0d821afc31f8dad0c2e10dc220843d085a13a43c687371bca1b0436183f708f221746f68d891aa100f600086c10d7e373c6968db30b8600f4394926b008210b421e84371b92372c0a5863f1b421d5ca0340418002373c69685c3007a1cbc3c086bf0d860104025804d036207240c181871ba235bc06a8d8e809b012c00086c30d8a04dc37886bf030e2b4a025c0011b9e34b42e18041009601346ad86c300ce017a026cd47007a1cac39b81b110b60b440658dc908f23cd46e6404b9ab600046e78d2d0b86012c0b4804d00bf1b0c36286bf13061b0c36286bf12f10136000804c80b7156c00a404d879a516a025cd5b00821afc36186c522b60c1c35f915b1ab600c401e872b24b21ca4956804d0362012c6b780e5022e3744029c55f0029012e6ad804b228e151400a8dd0809706c46ad93291afe50cc07380db03f6081c6e381f51e4610a46e0875d1ba5010601e872b0e6e01046ad81791ba101060b386c10d861b144c28137036201046a3802f0cf601dc6e4847907fd01060b386c30d8a04dc95381d301da363c0b78d6e807b00f493f8da0807b11046e840379a4207bc69240138802096a005c445283634d2004cd271a5a347414f86ef0de60adc36086c31f461afc3628de100f21a7468f4001898a00242168001001636b4226844b1bca36f46f691230e0637e2005c037001210b40008013007a1134020804b00be002c37986ef055e1fbc935805b00ea1afc067935309d2014c3988db71b621ed438e849f053218942a286410e1a17743a38b3a80b736744598d9e809710b402d87290fde49ac025842d00fa01d66e58db31b920ea403a407d885a13a40298db70752105c25f87031b7d016e02d93531b1d))) (q (ReplayFast.packedGroup 6 0x1a7c2f38839245205142b5943f029505162658500824b23dc39f88f305da049c0a28f4704aa110451f8a2302ae296a075c061050a18cc77086d5023e17742de85b903fe16fc118831d0362176ca0788f7079641f40b3805d00f60e9c0ea80c11ea619040fe82b901d6166c09288ef18b61e4c54c8c8d100218642024167802241f423c8061050a18cc77086d5023e17742de85b903fe16fc118831d0362503c47b88ef127218e41e580230cd6129414882b9024a316c099814b0ad6217a0a5ca99191a32842078c9d1dba17948fc88b9107213443e5884509962be45978e7b0b1a3eda092c011050a23dc47786330c7216e4011873f11e60bb40a58126823f1b5408f85bd281e0494030823103fe0a1431986390b7e0c740ba816702d600e4606417583fe1bfc156898d07ee3ac435d91bc82cf23dc0b3816b8cea097406041678072129462d8133967a2cb404f8af2823f01840ff828511ee00443198ee10daa18e42dc80230ec231c411a889f01be16f449c88ef281e176c08f810101b2011c04a80e7001a19ac256865d02ce316c099815102d61c3c56f416b8a1615ac54c8c8d1d121db2099caf5168a04cc5984167802218e40b5411f80c20a1400886331dc207fc11a80df0b7a503c47b88ef127231c43b0889f041a18e42dc80230bb6047c23c809502ce05ae39f816b14ba09544e6416b850a004439f863902d2095448441698a6a27220a3c9ad0a16051a0b3c16102ce1c7c0b4856b09a22a64646829f14dd05a65608a8f084229d20b3c10900063adc471818d0ff2472c1e28e2682c305a40b0856b15323234471829f036e208c56e411f80c2176c14280110c663b840ff823501be16f4a0788f711de24e46388761113e18e41e585b9004650941fb84f908de140c08f815902ce05a65418a7d013e2a1a0b3c1610ad6323447181b7283e05ac72d416182321c3c5c4415982b2057c17b81090006238c2b587f916ea32aa0afcac31522027c56b4159848605640af81510ad6267c64682bd19423274268826082bf238c2b587f912ca2aca0acc10911c615ac0a8c70f0231047e14288f7002218cc31c873f023e1e440a5c2551819047e230811f13f61c3c513411f823e27ac52e8a6302470bac3688ac6823f1374387811902ae2822074c2ad11de05147a38255088210e486b8f6280d323d40fb8749084226ea030c285002218cc36a8639079616e4011812323a603a42d5849d09e6126c27585bd00ba1704a07831d055a01841bc806902ee1cfc12c811f07fa06a4648839506d60ba40938f470cc6247c7ca88f4823f0fc43cc86b70d760332034c011008e047c12e80e680c30a140088639024603a424e85ab0b7a16e436a84f309d6170418e82ad09360174a07847923a6135447b86331dc20f2c01185d1036201840a58151020201a41bd815918b6057c1f587bd107e21240b083b3165e04cc5a141618d3e2cfc59e89171659057e56f870f15c9056639f88f30b9a0bb43db81270f963a7c8af8a5a82a3077c133850d0b360ff2034d2310cee004431c82ad0c66040480e8ee302a2059c3a5873f0b9a23cc3de82ed107e1c840938a6100d21a6452e4151a46219dc00882ad050a23dc319863902b221845dc81cf18b6088424783c50fba10e4700414b8b820962074c285002218e409186331dc21b542dc80230ba20fdca0a85a90b7a0fe427d80b101ba052c0a8868f0e0635d407487e3237903a600886390daa19dc0d88285281605848f583f70c663b841e58101008e038c074834700ae0ba4328815f02ce1cfc0938e9f1819049e4e289c9139626f4285812682cf21840e78c5b044243a4805816582e639a20afc28511ee0044319863902b221845dc81cf18b60884247824304e2403c21c8e3282b323dc39f88c50e1e27345218a5d02be298a0a8c6d5246208ac1b881e503d20d740a6c0532075052ea05816107ee23dc1e580d908de13e40bb85030e7e1a040a3c9a1135a26c44d982eb024f1b4c1c74123963e0e242f0411f8562036208ccc47024e047c1a1811f00222d6c08e8c23028e3104319850102462c0421081188247047c19d811f002a2f944ff85b9281e1bfc0118eeb153604240c89417249d0476091811f0c7a1c3461f8147188223dc26e83d50b72008c08e8c450d3e3efc7f4411d988223dc1ea84dd08f2047c08e8b0104aa4b2c3cd81e110862f9403987c115363c5c0928c7b175104762dc8023060a047c6208d750cda2a6c08e84cf0b5201345f283430c660cec27c85011752140c87641478c72047a093c70d187d048e0088b5a823f311c3838c48823b044c29185b90046019c62483430c7a1a0c95e811986762ea208bc5b9004500060008a80815b000405640ff80022782076c00107dd03a6000855481cf000430140e580022fca071c0010f09036e00083e281b3000447040d78002123206ac0010c51034e0008b50819b000407f40cb800223a2064c0010d95031600089e8817f00044e040b7800232f2054c001237d02960009024812b0004480408d80022ae2044c001281101f6000942080f700048c840778002440a03ac00125cd0186000903880bf0004125405380024612028c0010d79010e31e899700a6014402140538ce619ac2a0404381b216bc434804300a60044091405380a6265c4fc87c880bb000437d405b8002) (q (ReplayFast.packedGroup 6 0x31e01d8c0a813700ec5d1407980762bda033c03b154d008601d802121363f4202cc3930b721b8419b40498076149a020d0c303bd00ee02480410076016465140558a22008a026c2f900a10126651803b809a01e404d80c708be21e4427883b00ce00ec28880230d761adc3598055022a179c7b58e8f11ee09a402480cc813700ec0338115009a026c4be40c780ce00ec0268115018e026c098403b82560454026807906ee019c302803b018e182c336812505020aba095c067009a01e42d8811506ee117c43c883b01a6019c4be89950efa1a7a092c605027e00ea02ac7070e1630a4026c1150ce6019c2d7804d00aa0ce437485d500aa117c43c87b9083a4b140928e3502122022092c1150ce61ba4091c377000104563858114823f19ac2534115883a2dbc4ca811504aa1c1c5f482ed257e48dc3e08c6710fe117c01b80c6810716fc54585c10b7216b4468888b1922020a08ac995023e1ba408a85bd220e0d1208fc605025604c208ac011022a04c422f88790c0a124208ac11506e2265438585ad099e330c02e41158a46019a081c651208103c61e988f681d7157447b40d7868a1b841c985bd0785020e04183a70ad902fe285921b0d9e488a055c675017d027e29b9028805b0954187401f822a0d0c00f802d0b7a18f447b86330676053c045809f02460374078409f968a2bd4598809f139900b62de8159029e007c05584f309de23dc1a18257067618e4319940f01e2050409984ef11ee040c15e85ab09e6047c23c8343003e16e401186d50022345c2e08c9102ee2ee40a5873502be174c19082bb01d600b406b81250fce25b42188144824b505c092816112e205c40bd8f1e82c31cd415e94490fea1f749318885078a116c8d2415f977205dc01c842b0ada1e4c4c286f7039a1fd43f383ed0fba37f43209262829716ac25080a903b619320a0c01f002205a439f411f8daa028a078c2570daa028c0a540ab815618f40a788f70d26095a055c0ab036205041a1801f0ba218f40a788f70116095c07884c70aa6047c38180dd14ae048c11087e70f261e0a0a0c0ab0b5a06c41a1801f0ba2150c09685fd04c618f419d814f11ee022c0918257020603c42a9870314ae08843f3893f063e2bb42b589bc8157007c1a1801102be16a43a68543051e17f4055846f0116345c2df801f0686174431e86330676047c47b80c30246040c07887910e06295c771814082bf007c0088343026e056438d870f0c7a0cec0a788f7281e03c4091855302ee26fa0acc08b029f18f4319939e8297052c0a781590532442421c910c82b3453421c87f4829f052c21f84330fea0a64889414b829e052c14c8e9b08623a520a7ce7705323a4a091c2570246053c73b829f1c15053e0a5829f1c2610c4706414b9cf210c473f4123824610fc219836d2225048e5ca843922120a7c7ae40eb80221bdc1bc915d1bf902ae2de80aa81d324c4713408b834a113c47b401f8daa022c156801f014717040e0401f8c7a23dc1a180af0162022c03085bd055a16e436a833b0c664e7c00f81a501be028c07f8897062a0d7c1a540a386860cec00f863d11ee18cc04585bd273e069406f8103281e030c05780b1052e16e401185d101d20dbc775839d14ae3b8c0a088f301d6048c051824882832ee40e7814102b2052c0a7850108120ca20acc22102a215ac3f3414f829610340a8414b828a06d40b7854e828b24fc0b287e68283090c164944902be0b8c10f87b1256213a418d840b0a9e24fa074c3430676007c31e88f70c66022c03085bd273e069427980df0206503c31c86d5018602cc05882ad052e16e4011801101a60d2c34781ab01e203a427c85430a0604040a08bb9039e052c1d988d305d63ce434987c1028a34443ce8cec82970b2ca2481450cf2186c33e815f043e39241078eee828b3284280856b0fb905062dc8023028a050452c8a5d1eee288a0a2ca670e1e28220a0c14108ae289433c8a26828307cc2c740e9826e097c0bb89b5136226ac39389a88117022c37a86f90b5616a415780e90c7a18e42e0814101ba2dfc2de939e828316fc2fb40e98c6216fc31583f723be18c447b85bf0b721b540d28621038e187c2de923106a6370c028408b8b7a1b542e085bf01d202c418e808b0566045408fc63d0c6623dc27d939f0349045619d8343003d022e1a1808a81d3227ca3080c0814707448b487f0811716fc2e085bd052e00440748d17022a037406080a3085a066c02684fb0116169415d8633023e0cec0b1411f885a4e7c2dc8eeb0572008c00885d102ee23cc08f81410fce3bbc3418191029d050609283a50f6504960f781ed283d048e0f8833e823f10b40e891690282388a075c93f1dde0c7c0c889a081d32b342f040618dea0b1200fc5b90c7218cc14288f700c207fc08f85dd0b7e176c075876104560a4444f80e901a60eac00f83f681d3018436a81ff023e16fc0758761113e00443198291045616e477585db050a3b842ee85bd281e23dc47789390c720de402e80cb2392193c06c81230e7e03a43c841238b72008c008815902c103ae0308285002218cc77086d5023e17742de81ff281e16fc47b88ef1272022431c83cb0b72008c0d88231063a03ac1fb80e501c646f40608313008a2f8c28186b705721bdc208812518b604cc0a283b311a62c640918b42828b) (ReplayFast.packedGroup 6 0x442de889b02ce4afc0d5803b033a18ec1e580eb0a5501460808145002608bc2d6804908ae01441b881f903d220bc0358807090a13541e64051828a012422b80130a0e040406380650f6e004407085bd1136059c17692bf0432062c8e680fd01f64714028882f106620c42f1884d0faa4f4c323834f0eaa00ba10cc89b05da106409581ab04de084e01d81e5015501960a2845700c907e603b837100920a7c0f141f386722c220f2c6cf1325078608b829705da0c1423c83470dee1be41bc862f036e1b3c0ed83690091076e08b83910be6067405880b3046208ec12686652262006c01291cd134d074626781b501e214aa03ec07d009219e4055407d88f2045c33b80110f460bcc83881b708f219dc1a3867900921e8c334936503a201741bc81db0dc241047f0807c83b7076c63e834483b70ad40708867014506961a38117006e3a5c024407780ee19a400040ed802207ec10982eb01da00ec0e881a50092052c26784570a0e02ac0ecc5eb11b23eda076c1d304260a2428380110a2e0f6438780ed0306012490785e710364f4c2de8118834b1c3c00885170df205140a08013113607044cb8213148e141c2ea80ad005e0cb407881a507b200ea0d2c1d1009218b40db85eb03e502b602c80ac82c303b40e8803b0a2e1c3c0a08013022a04ac0d2821311f617540ed8d3c81db00440e8803b0a2e1bd40a581d902c216a410980e10306133c28383d9071a206441f91f916e207840db825528aa056c092828301d90766386815e83a3265c08ec5a9023a074437a80110be6145c070837500ce060c0a5816306b2466480a812483a304740e883590ba907460a986f5002217cc28b85a901c20dd48cc870f039705140a081a9202a04aa0a9c01103f5047600881fb042616a428b811d02a61c3c0334153842616a40ee8288823b05040ee8012820719dc34581fd036e35f402440ab8c5e06da03bc077132d02360578229033e3f1203bc01100ee0084046803b00960dc408b80ab0206047401781451136057c0d58f0b05d61ef43db87c116e2161c91487c302ce076428586d312f61e742f481b70dba47542df820b22ba0dec060858f064a030c229829502a60a8208ec04b06e201dc01080ab007604740fb807706e2012c01080ab0206023401d81d30e1e04c426783d9276d040e1a0839302050476046804b0b7a0f3c0e4820f03ee07443878255023a04c436981431e160bac21087b7036e1f0c7b691d4829f00ac14591290cca13344a5412183960462010c04b0cd60082046c04b05a9021e387812481030884113802280030dc4000404b809602041b890c10346062c3708393057200ec04385e70575012e1b880870c8219cc2d980a9009502064cb808d072e0e541b885ad0b7e0484060808103ca0d7c2df80c101020ab2090c5bf1115023604682b304f60ae40a782b5132e17042df888b02422e1c1a241e7822e265a0a7c2b304d20ae401d80870bce00440fd86770c92214442a883103ce062c0d181f916e2053c42c870f0a16059a0a7c159270a053a0fcc13102962b4415f41e7857200ec04385e7056609a433b864910a21eec00881fb06e20d9417481f904320174155897f03cd07e62f382690c92215441881f916e2074c3878def02cd07e6098814b15a23bfc0fc42bfa38a07e2159c2b90076021c2f3837106ce0d8c0c581a30d6a0acc15dc7050cee4fb40e94087810e01220fcc4cf03f2046215cc3710ce2000215bc67302450a7e0c5829e856b038438242b18bb206da154c2551ea200b20b2c1170a160bac79c86d30f6e1f0ca37879f1dea06dc2f38164853f47140d14201840214820b2c34d009104ce9db860f026625cc0b24291a13e4972147d333069602ec108428d80aa085c29e406380c6248482f816f1da50a1e0168f4b10d90a16262821081db16fc7e980ed129509f621684e284f310d447b4273886623da138c43711ed099e21c88f684cb10f447b4263887e23da130c57711ed097e27088f684bb10c447b425b888223da12bc56b11ed092e20688f68493158c47b42478ade23da0d7c58b035d008e2cf8022846b11a4011422788da008a111c5c90045068e0d1802284431474011421f8a3e008a10cc5a70045085e2d1802284271684011420f8b7a441a0aac01f02a9027e1dd809e840f0edc23e4203803e085a100c6050a0907ee44d81f78e1e04fa0fac137047222f447a8fac83e71b444b441f184aa4afc3de87b7109a1f2c176888081370bb4175809a81231b4c04841ef8c6a022c8938463003a3fb201cc4ef079a00e40e481eba23217520f0ce75241e183440e86a31d4902a633980a883b7265c2dc80230a0e004444d81c10282305419685d5072600ba0e9c14503a31c3c0a541cd89b623da01dc03b1fa1005e01d8016839700ec13c41c98076456a0e3c03b12c5070601d8982836f00eca3541b5807645aa0d5c03b206106a601d88de834b00ec23a41a180763e620cdc03b1529061601d82fc830700ec5364179807650020bac03b23d905c601d91e082d700ec4cc4169807624f20b3c03b19e1059601d8b8a82c700ec5f541618076317a0afc03b18dd056601d8bbe829f00ec656414b807630aa0a2c03b196d050601d8ada827f00ec5b4413380762e0a098c03b176d04ae01d8b4a824b00ec586411580763432066c03b15f5)))) (q (q (ReplayFast.packedGroup 6 0xde0378037132e1c3c0388b71023101c602480710076074c08b85e70a1635b408b80490cf21a440db81570c6a100a03ac2311c0501c60e98311009202ac00b81170bd619e43878067178201ca037c037132e021c00b804d05da012403881c900de0a2436d80738b7a0482037c049002e013408b81d308ae09bc17680c70242142c0f281b70dba01ba038c0170022045c38781d305da01c40338b57059a0484063818280e3045c00b834703a609bc2de8c7d02420384037c1f1007601f4448404d802207da01bc997006e005c1a3804d0b7a1164053404d802207ec0db8037022e005c176804d00de066c0c8807100761c3c2f28117017e0462038c1dd0c760a24387814b023200d428581bb0f6e200c07c92c480df19b414b80d311560582026c297018e14c40b080d2806f00440fb8997002e013403792bf0f7a1c84387812502d200dc0e9807d022e0bb431d80350d320b7c16c807107960672038c7b70f961ef440386690be60d1c2448483053601c4228845308aa0d443d1866509b20904898406f802e0d1c387812502d2145c01b81d300fa19a408b82ed04a609440ce863b079600d437387bd0fa24b1408081db026201cc34c8863100a1224241806f053a114c22a83510e820e1426c40738dce20bc3e8825104a6045c00b82ed05be0b6414c83510326065478e85bd2366048201bc01705da0d1c01b404d802e0bb41a3801106f2265c0258037807600dc0db9179010d012e08e90cc802f079c2ea8b71009a054c00b804b03a604840a0807706e2012406b8051067200bc79c80598f6e48a4a1f404b8baa013400b815300961c3c033814b0002023403b804908ae2dc438781190a1616b41b880d7079e0ce4144813105d607640db85bf012602c4492803503a203c46414017844e005a026c04b0baa2dc40d880590dc20be41c980f3022604ac0a2816702be0454039850b015a410486986f70cee025c064818b031a063c1b582690c96224402680491fc2056c03a804b0256057c16b82db028a01cc008889b03620e8407687a70076466409a40ed8022226c0d880ed030904d67ac8f2b1eae094c128865281930e947f740978baa01641c980f3022604542e0804b16e2059c285812b028a01cc0af81b1019240cc0c594231fde00641d18097111e3cfa064c5d500b20e4c0798113022a410433b804b16e2059c008889b028a04ac17c86e1036209a43258891026a01340248255051600ec0ce91990c7603241fa81ca8227012c04385d5036201644cb80ad0dee0e4c82085c116e2054c089882d105e20f42c38807109a074c03981030162053c34b84851a82115c1e5804902b606dc0ce93410075053e03985d503620e4c37082a705460954134803b206618bc0eb92a10695044e0e985d500b20e4c4cb81b1015a1bdc37090d32082170417c831900962dc4039870f023205a490d91b3287e062c0c6818f08a61154024836b03fa056c13480c3036e01d40898135054a0b643d282770f760c3c184811105de08da09ac07305461e943dd830f021203b40e4411384a60954128823700761f6c31d91990716092c7ab40f38ba2265a02cc01103f607a402c899681333c742ca40938dba16fc34580c1072a1c1202cc1d3009617545b88059039203b416a807302421b4c28582eb1e721ef43db87bf100e48a43cf8777103650fc90d85e30092062c0e1820d0126071c1444093a5b6024c475939101e604a4289833d029e1bdc04c40ed8362175408081130512166c2e086b30d7640d407680b1072a028c1b540ed8b3616fc28a85c1047e030202cc1091e8a1edc4cb8121103e059428586d3028600ec31d82570a95012e09a85d500960124076815900b2031c00881fb06de265c0e98121022e22ac28584570ce200ec2f3824d0e1e04c417586d3229d093601786d31f05056607680c7002207ec1b7804b009204040ac899703a6045c45584570ce200ec2f381210a1609ec387824d005d09ee08b850b06de22ac338803b0bce040400881fb009604c4126c2eb0da6244c134859b0b821aec8fd41598096016602c899681db079c4cb804901da19c401d81d308ae09ec416883d11460a22076c04b00b200440fd836f009201740ac84570512141c076827b105a205c0e3d20f01e218ec12640ed8022070407681c684f716f40bc858e82b305140768158826b0a5c008866d0baa07ec1b78135132e17440b0805c826b19b41b788ab132d03e62d4810102124c2c0e483cb01f2120c1408134849b0e3401d423f8466031c6bd422780ee012c59c4221a1a6084210cc26721cd07e67378e6d04f239a20f4c02f0e1e04c20f1c235004503b62d580ec81fb07c402440fb8c260172063c0c716e103de01d81ab11363a7401740c7868603dc31e8633018d03de31c86d90a1e18f41a1887501f603dc28c40fb868618f400886d90a1e4d1c319823e81ef137c28786d9068621d431e86332045031e9dc93790c721b6428780f680d702e4972825b036501963868a9e80a3045c23c8101045e16b4032804900a2115c41b886b221642a40f1806b0a060f2c0c5848726961652032c101045e16b403b8065002620dc885850d03c5019611785ad0a0e01948eb818b018e178206dc6cf04964882063c479045e04042d690a3031200641048b711af5019603b80c70b5a20b43dd881701b6) (q (ReplayFast.packedGroup 6 0x841bc80490dba004c2ea870f0029004e00580370b5e004409f81250026058a010c017006e0d140428996802f002c06384590689000600580370086031c000866b0aa200dc003c00b008618fa000c0010016031c00383450dc20bd417c839301aa4362003c0010dba002c063834505f20e4ca2c8493041241043a780b6800300dc00585af012a00dc00580070076000436e81b70bca002c01b80430dc21b1c35980110b5e031c024853d0a7604041e5869f024220e4421824b106a1f0430e867901ed000600580370002001e00389968003002c00b80370002009c35283f1132e26bc0518020804f002c00b851300aa1aec01b8001008604a404f8027005a40d41b28039072a00ba01cc5130086031c059808f080e1314045402f801600dc06089af132d00b605e85c11cd6219421784a8804f1bdc7d283308043144c4d785c1206a16fc93088c8802f00dc000800b0b5e14f426f8fb10236265c08b89af0b823214a1180a30b7e49841b5401583f607c40954013806e0174062866f007d002e017802700160a5c0178013132e012c01b400b802e00bc00980270352002c02489970072045c2de850702ce008419c824c801700bc0958013002e0c140d4804d007606ac01687bd0f7e20fc40d800b028a265c5b881170196059c907923906f203ac1e58014809b00bc009819d079618bc31d81b7132e16f40b380eb01b500be00b8051009a0c1438784cf00ce060c02c8997006e038401c8117019616f42d583790242457489680eb247220743e093f7005d016614b80170e1e019c267804d00a2265c01b8117019623ec0b840518e1e014200ac03709de00540f78f7480a3005c00880370092133c033813f030600e44cb81170b7a04840108051241e48e41e581b51eea13bc10681bd0322175400a81ee80a3265c08b8507002204fc40d93d3005f0ce409840218bce17ac0384017806e00042ea80e1005e005c33586730cde01240a9803b03e2021a00bc011005e07dc000802f002e00e401092bf0f7a1efc426881b132e0a24387907d022e16f41178f75024a06d411283cb023e012404182b080430a241768039005e048c4cb870f022e16f41178f75024a141c09081b504aa00ec31781b70d9e0162000c021000100be008889b00720ce400bc02f068e00040108016805f17540a9803700720144009806d00760adc01780370256265c5b88f17022e08bc7ba81210f7e141c07580311ecd01b60d0802f02be00dc04d86a70256265c08b85bd045e3dd409080eb0da63a4408085070cde01b44098225079618540ce85e303720122036c66f0f964a648af87411cf6178c0248269031618549d792a080a30a240a98039006e17544cb870f20fa16f41178f75026204940da8051006e19bc09885bd02321b4c08b850720fa04941178f750136016602c83cb0c2a06742f185f100921f9436681b680b314ac409881f0c5e06dc125933e80a30c1401d8255006204ca025c0a9022e066c47d817480570204011821f005501065b881208073265c01c8072807f03f401d4039932e00e42a280370392038458f84f301460d1401f839305f240cc8a390d8807f07ac1444039839200e401f810f051100fe2a28041007e08c408b8179039203842df80a31d1200dc1148f8d046215141a2820f05e22a2c0db939f04963f7c89c918d22ae4adc43790b2807f00443b581370ede3f9c716827104ca3f7c1038fd88073012c01b84ef007e00ec01c8288809700dc277820d022e01040e480110ed604dc7f380510096004a028c5d108f244643f98d851026207422884b524521d943bc87c11636486c0be817f00760344016827d101a1da439b81970ff6070a025c04100221dac01b84ef026e3f9c34b8fca808307242b08288807f19bc03d822c806f03cc01b81150b7a00dc0b3806d006e059c02c812b022a045c008889b028a005c037810100a2057c0e48105021a00fc024804104d2012c0178ae10f8a1ee478b803b033a4d9495086870475012e00b803700b204ac136826b02be045408b850b028a004444d816b0722030c02587b724521f2c03a92c303263c742c7407587020d2404c4041806e057c02c812b022a004444d801700ea00bc1c8823100961ef43db85870f964d243a0818b07420102025c037002201640958115022e142c44d8145002e4afc0d5803b03c2012a03ac1ad15c100fe0b3850b05da05ac22b826f007e084a038c0ab007501be01b8167022a045c00b80111136051496287b7245201bca1f804880df01bc01b816700e206dc00880371136005c96287b7022a045c28586cf2532051431d824b00ee004c0f9807480ef03c460a4075806e005c008889b258a1edc40f81c904ae1a6a038c12f20e101be01b816700b204ac08a81170a16005c008889b05da051401d802d0f7a1f04426879d034a06da02cc037022a045c00b80111136051403680ff009201bc02c92c480df00dc08a806d01fe0124188803b0bce145c0af81170a16005c008889b05da0514080805100ea07240878091002600bc46881b70d9e152410e406d806e00440af8115022e142c0a2801711360bb41a3816b028206445238111020206140e081070b3616a42e08df71fc2486c917882d105e20cc1d1837b03420e041bf87bb109a1de43ea81bf20824afc081934900da08cc1228f1d20d1) (ReplayFast.packedGroup 6 0x78c00a8041001201b40088017018e4e7c04583f1001a178c0738101000a08e4032940f003e02ec03586570066016445e804f00fe02d430486cf0a16097c41c92990fad01b60098065000a0054063828d0a8614f400f83f10d6e1aec05d80af017a39ac19e824f00d61a3c32885ef05022fda004c0c700ca00540208017281e4e7c002801109ee01b41e580e301120fec1468045003e07fc10281770012485c0a3406d802601940028015018e14ec0458055062e007a02ec019009a017404540698a5e1c3c5cd405d808e0044034805d00da075400980fa80db061c002823880d3061c0e28cd680bb006400a8069002214dc0238187002601740118495046a383c0ea80e680bb031c00a8069030e0194002806d03fe017411c805b10cd01a600980c70a6e061c00884f9207a07140028023169a07fc108405d800a0882027c11910a64ff4364404384be0734614403d8e22262a017c7111a0500a608787111cba0bac5e840258e1e298a00dc70f18b1002605c8b6d04f206ca001c003018e00bc00880b3015e00a40048017000a0844146805300de2522004c003005e031c05980af002a001499090c68007010c02780b300520064212803f1b06022c06e802f002200f405780b1004a006c002839309ee016c00b805d08f21614004813b02ee1a3c39f8069000601d40fa8a51048e028203ac00511ce179c29682a906e603a2021c04f016600a400c8425007e360c04580dd005e004401e80af004a006c1b8835700ca04ec021805d000a06240bb868c809f00bc00c80b1009d017600b815c809f0054276834a805f019405980290032109400d803f005e0fec045800509ed00be057803d007e00bc0638017002600440598b61009e2524108828c809f00fc01780c7015e02c400c80250036005400f907d009d00ee00980c7002a007c707828d203a001a017c0b30052006421280251b06022c0178005007613da017c0b300520064212808b01ba02bc058839d005e004401e80250036069c09d8043002e05740bb88f313420df44d2405983f2096c13890e8807b037c05980af016200a4012801b007a031c2118019011600fc1fd8015000a005c032823920fa016c00f804f813a01543358627046a029201ec0df016600a401f8d8301160064212403b802a00fc26284ff1b06006473580b100ca016c1ce80dd12c216cc00d8011002e04e419181df0dee06bc1a58235007500ce045801100b2005c3bd80c7000a00f40278ecf227e46ac8be905d2236469c15e84bb019e00cc016846702a2052489d404f809e0544124944c809f095c0a8403d800a005c02e804f148600f4671405d800a019400b8ecf227e46ac8be905d2236469c25d80cf006600b423389eb0292290a027c25704922952016c03300b2017412182bd005a099c0b99054805b005c02c91ab20ba469c0b783af097643bc027802d217501ce736821921dd01c6002890480030a3c000406f84060002036c155000101ae115800080cf1174000406586760002030c62b0001017689f817b02e6432c0c0902680b3000402e863d0c6638ac2e5805880bb00041a180051fce18f431988871c5601341338fdc80b33f9c13182671fae1e847ee4053802601542b3828c80a3098401e8496801f125c2c9800f04c23972026c013018e2e141e0404b8c620002024c4cf000a128a021c3b516da09cc97240418c7a000201fc6390001003e0078592807743d427b403980b613da01bc1a3004500be01780371d5e098c8c6403784ba09cc75a402fa30e3ab41339182805b071411c402180421c343878a9e80431c34a2680210002085408c802f06762eb401381432085008600080110042086c16e8065005a04643868a030b260cec0848bad1e721edc31e863301ea092c62c402f8e1a000408c80111406164c1d6833b175900b600080650022031c267870d0b260cec5d6863d0c720bac0fa803123f9009e00993f924fa14f2010c011047200840638027005a0b7408c80650002004419d870d175a13242c9402d8002004419d80c7005a29c408c8aeb155a2c12016c00104720cec063802d14ea29bc0a1940f201d00b600080110676031c3888b2b0b261324578402789620b7420f4021826e3eb44dd82dd099e1e5c4aa810a803f088493a82108027000431e8001002e18e4009401786860002009c5b10026031c008874d0b5216bc00b40198c660002009c5390b5e502c00985b11f420f2c2d48239042e031c00c81770002004439f84f704720cec319814700d6007610294228033031c2d7940b210d004e00980190a2616a42d780c7002f13dc00e40138a66004c00082170b5216bc37c86f5018e004419d863d0c721bb431983fb01ca014c00b82ae80330004063853b210614fc441801100320d0c3a6801d800218f43198427011500662bf8060802f0d641ad828e8027000431e80011f6216a400d80190aca007406380170a7e004c3198426802f3ec40228060802b1b540004013808e002e27b808a800f01540118f550982220a002c01f000300dc00588b7006e001c0208013000241f401b4001932e00ec000800b018e00dc00280490bce054c0098117079e142c0e4808301363e5409280cd012201e2009c013132e00dc00580430b5e26bc26f85bf0b821b74063868b0bf60304163926680270044000803b002e))) (q (ReplayFast.packedGroup 5 0x3c472e400d8002001c005800300e2179400684cf10f630a2006c07105d60014000804100161f840038711001d001e000800b0006010401f8065002e01c451b89eb14ba001c17580311e2a17448fe89cd136e41f4149800c8017000c0208071001600fc00f400d800200fc00b800c801700040058598801b0fdc27b82012341002e01891f91082206c4b7870d0015000e020800304c2091c003800b802e0014a264007802e001452a40038002010400b8003146e001402840038b3200060208019009a004400b801d000a00040118007000603bc66b9423008e39ac0454007802a036400540038046005c002800104720064026803f00ca031c008801300060254006802b070e001c02780b5004e0082015c0c70046001400c804d011639ac14240278492095c1e48593138e29442108a52801b004c0018095003a005c0088001129200fc00686bb0a2a027c25584af1da21bdc837400d8026000c04a8011003a005c00083211292006401f80150a763ec42b2800d01ce504c5158003004e1c0c8b040278006286c46440238022007400b80010642252400c803f0026005402a80531f62039c66b823500550006002801d0032013401f8013002a000c01c805b011640f404f8023006e000c02b80c7044200040cf80668047000c00c804d000a00e40458015003a00fc02d814d05d204b41fd83bd00ba001c04f903d23d6015c08080c7002e019401394490022004c1a3835b06061c0c10580230cce084433a84b3052e00cc5dc81cf282e018ca2582c103da0cac13f802d253a3a6472982748067022c1e580110e7e0c2c3de883f08861a7c473401d803a001414680b3015e031c108401d802614f428986bb0a8600fc00b8003003a001402d915507f6067c022823d0521007600280130a7a1454146801d018e004400b8065004e08e40bb873f0026150c1e5828d0032013401f8003006602540cc814725ca2db413380b88067004439f823907960a4c27b931f0366051a001c03f000500260218c25006a3172001c011000601c2003c05900e5000e00c80c700824e7c004803301160f2c00480c700ca005ca07800720fa01a400181ff0446007c01d825517721e6c479403b824e05dc080830b0f7a20fc8fc8b450e1e2c1a00fc0050885000e002806500820024003907d00d2031c00a801f00aa0a342ef81010006017c01d830b0f7a20fc221869f23f23a7c5a1406985d60bb4034403b8cd608d412c403380ca001400a8e6b07ca0274335803a800f0024020801300ca001400a80c700da00cc735813d003e001a019c041001201b400b8013018e4e7c008801501160fc404f80e719ae) (q (ReplayFast.packedGroup 3 0x6400b80650082281c5d8803104c20bac9db91fd160e41f455140098002001c2678003000a00246338c2918ba012c1ec9207048e05b2004c00500060024025870d18b1002600084cf000a001c001803107ee002427b91a1048e006462c4007800600646304003800200fc032801700e20104001800b000e00345eb8bc30bca043c0188c05050e2ef457a907d026e3f2c7da8e2d0a363eea006c001000e002c0018041007e01c4175800d001e133c6318031276e47f4585907d1549003e175800f002a043c009401580020122009c0311cb9003e002846a801b000403882eb000e002c0018041007e00346678cb1021e) (ReplayFast.packedGroup 2 0x88001007e001a000c0010096000c002803c8007004400140018022001400080610006002400d8d088013000403080030e1a2622000c0190006002c00280010e1a0022005c0070006001400b802f00ca001400180710062009413080288003000424b40098002334a003c0010012001c267800300e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39720 : (runProg 6 (evenMask 217) (s39720,get4 s39720 0) p39720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h111 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s39720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7188 u82 82),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4830 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R Z6716 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3866,(R Z7326 u83 83),Z287⟩,⟨Z1056,Z4940,Z1056,Z1056⟩,⟨Z1937,(R Z5669 u120 120),Z1937,Z1937⟩,⟨(R Z2850 u63 63),(R (R Z6805 u68 68) u82 82),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4322,(R (R Z7516 u82 82) u88 88),Z440⟩,⟨(R u121 Z1280 121),(R Z5238 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),(R Z5835 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z6913 u108 108),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z573,Z4654,(R (R Z7729 u88 88) u108 108),Z573⟩,⟨Z1556,(R Z5379 u120 120),Z1556,Z1556⟩,⟨Z2262,Z6258,Z2262,Z2262⟩,⟨Z3472,Z7045,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R (R Z7216 u83 83) u88 88),(R u65 Z26 65)⟩,⟨Z782,Z4852,Z782,Z782⟩,⟨Z1805,(R Z5598 u96 96),Z1805,Z1805⟩,⟨(R u116 Z2645 116),(R Z6736 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3999 u96 96),(R (R Z7349 u88 88) u108 108),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4985 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,Z5700,Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R (R Z6831 u68 68) u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,(R Z4422 u96 96),(R (R Z7574 u83 83) u108 108),Z476⟩,⟨Z1359,Z5270,Z1359,Z1359⟩,⟨Z2131,(R Z5962 u68 68),Z2131,Z2131⟩,⟨Z3335,Z6939,Z3335,Z3335⟩⟩,⟨⟨Z631,Z4736,(R Z7808 u108 108),Z631⟩,⟨(R u64 Z1615 64),(R Z5428 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2377 126),(R (R Z6358 u82 82) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3525,Z7067,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R Z7243 u88 88),(R u1 Z45 1)⟩,⟨Z811,Z4872,Z811,Z811⟩,⟨Z1836,(R Z5619 u96 96),Z1836,Z1836⟩,⟨Z2719,(R Z6758 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R Z7404 u82 82),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),Z5023,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6863 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z500,(R Z4463 u96 96),(R (R Z7629 u83 83) u108 108),Z500⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5301,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2187,Z6042,Z2187,Z2187⟩,⟨Z3382,Z6975,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4772,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6450 u88 88),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3570,Z7113,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3825,Z7295,(R Z166 u20 20)⟩,⟨(R Z938 u20 20),Z4894,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5638 u96 96),Z1897,Z1897⟩,⟨(R Z2767 u125 125),(R (R Z6780 u68 68) u83 83),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4227,Z7463,(R (R Z386 u68 68) u88 88)⟩,⟨(R Z1203 u20 20),Z5198,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6890 u88 88),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z543,Z4563,(R Z7684 u108 108),Z543⟩,⟨Z1490,(R Z5346 u96 96),Z1490,Z1490⟩,⟨Z2246,Z6142,Z2246,Z2246⟩,⟨Z3430,Z7016,Z3430,Z3430⟩⟩,⟨⟨Z700,Z4801,Z700,Z700⟩,⟨Z1743,(R Z5506 u120 120),Z1743,Z1743⟩,⟨(R (R Z2506 u108 108) u128 128),Z6606,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3613,Z7158,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7194,(R u1 Z11 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z4834 u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1770,Z5582,Z1770,Z1770⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6720 u68 68) u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3895,(R Z7332 u88 88),Z291⟩,⟨Z1064,(R Z4949 u120 120),Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),Z5676,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R (R Z6812 u68 68) u83 83),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z452,Z4350,(R Z7539 u82 82),Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5243 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),(R Z5844 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6920,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4666,Z7776,(R (R Z594 u68 68) u108 108)⟩,⟨Z1574,(R Z5387 u120 120),Z1574,Z1574⟩,⟨Z2268,Z6290,Z2268,Z2268⟩,⟨Z3491,(R Z7049 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R (R Z7223 u83 83) u108 108),(R u65 Z33 65)⟩,⟨Z788,Z4857,Z788,Z788⟩,⟨Z1816,(R (R Z5605 u96 96) u120 120),Z1816,Z1816⟩,⟨(R Z2665 u83 83),(R Z6742 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩⟩,⟨⟨(R u7 Z316 7),Z4011,Z7370,(R u7 Z316 7)⟩,⟨Z1110,Z4992,Z1110,Z1110⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨(R u121 Z2949 121),(R (R (R Z6835 u68 68) u88 88) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R Z4434 u96 96),(R (R Z7583 u83 83) u88 88),Z481⟩,⟨(R u92 Z1368 92),Z5277,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2151,(R (R Z5978 u68 68) u83 83),Z2151,Z2151⟩,⟨Z3351,(R (R Z6948 u82 82) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z647 u69 69),Z4740,(R Z7829 u108 108),(R Z647 u69 69)⟩,⟨(R u1 Z1663 1),(R Z5434 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R Z6378 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z7076,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3789,(R Z7261 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R u1 Z827 1),Z4877,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1847 116),(R Z5623 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6764 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4198,(R Z7417 u83 83),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6869 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,Z4498,(R (R Z7639 u88 88) u108 108),Z512⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨(R Z2210 u47 47),Z6070,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3388,Z6981,Z3388,Z3388⟩⟩,⟨⟨Z681,Z4778,Z681,Z681⟩,⟨Z1706,(R Z5478 u120 120),Z1706,Z1706⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6502 u88 88),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3579,(R Z7123 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7301,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨Z1905,(R Z5645 u96 96),Z1905,Z1905⟩,⟨(R u126 Z2803 126),(R Z6786 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4242 u120 120),(R Z7470 u108 108),(R u1 Z398 1)⟩,⟨Z1235,Z5208,Z1235,Z1235⟩,⟨Z2057,(R Z5808 u120 120),Z2057,Z2057⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4582,(R Z7705 u88 88),Z547⟩,⟨(R Z1498 u125 125),(R Z5350 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2250,Z6166,Z2250,Z2250⟩,⟨Z3443,Z7022,Z3443,Z3443⟩⟩,⟨⟨Z704,Z4809,Z704,Z704⟩,⟨Z1750,(R (R Z5518 u96 96) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2516 57),Z6630,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3627,Z7166,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7201,(R u1 Z15 1)⟩,⟨Z761,Z4839,Z761,Z761⟩,⟨Z1779,(R Z5589 u96 96),Z1779,Z1779⟩,⟨(R u116 Z2589 116),(R Z6726 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3974,Z7337,(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),(R Z4963 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1954,Z5681,Z1954,Z1954⟩,⟨(R u64 Z2886 64),(R (R Z6818 u68 68) u88 88),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z457,Z4375,(R Z7547 u82 82),Z457⟩,⟨(R u92 Z1315 92),Z5249,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u121 Z2115 121),(R Z5857 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6925,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z609,(R Z4698 u120 120),(R Z7783 u108 108),Z609⟩,⟨Z1591,(R Z5400 u120 120),Z1591,Z1591⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6314,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7231,(R u1 Z37 1)⟩,⟨Z799,Z4862,Z799,Z799⟩,⟨Z1820,(R Z5610 u96 96),Z1820,Z1820⟩,⟨(R u116 Z2700 116),(R Z6748 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4030,Z7378,(R u71 Z321 71)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5000,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z1976,(R Z5740 u120 120),Z1976,Z1976⟩,⟨(R u121 Z2955 121),(R Z6850 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,(R Z4450 u96 96),(R (R Z7601 u83 83) u108 108),Z486⟩,⟨(R u92 Z1377 92),(R Z5282 u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5998 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3357,(R (R Z6955 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4745,Z652,Z652⟩,⟨(R u1 Z1677 1),(R Z5438 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2393 126),(R Z6402 u83 83),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,(R (R Z7084 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R Z7268 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z4883,Z869,Z869⟩,⟨Z1871,(R Z5628 u96 96),Z1871,Z1871⟩,⟨Z2749,(R (R Z6768 u68 68) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),Z4206,Z7428,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6877 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,Z4515,(R Z7663 u108 108),Z518⟩,⟨(R (R Z1472 u30 30) u61 61),Z5319,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2226 111),(R Z6086 u108 108),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3413,(R Z6986 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z687,Z4784,Z687,Z687⟩,⟨Z1720,Z5489,Z1720,Z1720⟩,⟨Z2454,(R (R Z6518 u88 88) u108 108),Z2454,Z2454⟩,⟨Z3594,(R Z7141 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z266,Z3840,(R (R Z7309 u82 82) u88 88),Z266⟩,⟨Z1044,(R Z4924 u96 96),Z1044,Z1044⟩,⟨(R Z1920 u69 69),Z5655,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2816 126),(R Z6792 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u96 96),(R Z7485 u108 108),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5814 u120 120),Z2069,Z2069⟩,⟨(R u126 Z3205 126),Z6901,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z553,(R Z4610 u120 120),(R Z7712 u88 88),Z553⟩,⟨(R u126 Z1536 126),Z5356,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2254,Z6198,Z2254,Z2254⟩,⟨Z3451,Z7030,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4819,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z6658 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R Z7208 u82 82),(R u65 Z21 65)⟩,⟨Z774,Z4845,Z774,Z774⟩,⟨Z1789,(R Z5593 u96 96),Z1789,Z1789⟩,⟨Z2626,(R Z6732 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z3990,(R Z7345 u88 88),(R u7 Z302 7)⟩,⟨Z1077,(R Z4981 u96 96),Z1077,Z1077⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z6824 u68 68),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z464,Z4387,(R Z7556 u82 82),Z464⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5866 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4721 u120 120),Z7798,Z621⟩,⟨(R u127 Z1597 127),(R Z5415 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2332 111),(R Z6334 u108 108),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3519,Z7061,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,Z7237,(R u1 Z41 1)⟩,⟨(R Z807 u96 96),Z4866,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1827,(R (R Z5614 u96 96) u120 120),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6753 u68 68) u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4058,Z7387,(R u71 Z329 71)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6857 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z490,(R (R Z4458 u96 96) u120 120),(R (R Z7614 u83 83) u108 108),Z490⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5295 u120 120),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2180,(R (R Z6014 u68 68) u108 108),Z2180,Z2180⟩,⟨Z3375,(R Z6966 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z663,Z4749,Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5451 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6422 u83 83),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3564,(R Z7101 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3818,Z7278,(R Z162 u20 20)⟩,⟨(R Z885 u20 20),Z4889,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1883,(R Z5633 u96 96),Z1883,Z1883⟩,⟨Z2758,(R Z6774 u68 68),Z2758,Z2758⟩⟩,⟨⟨Z360,Z4218,Z7454,Z360⟩,⟨Z1186,Z5052,Z1186,Z1186⟩,⟨Z2036,Z5784,Z2036,Z2036⟩,⟨(R u121 Z3047 121),Z6886,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,Z4554,Z7673,Z529⟩,⟨Z1481,(R Z5342 u96 96),Z1481,Z1481⟩,⟨(R Z2239 u108 108),(R Z6118 u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩,⟨⟨Z693,Z4793,Z693,Z693⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨(R u111 Z2482 111),Z6578,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3608,(R Z7148 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z270,Z3859,(R Z7320 u83 83),Z270⟩,⟨Z1050,Z4932,Z1050,Z1050⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨Z2826,(R (R Z6799 u68 68) u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u120 120),(R Z7506 u82 82),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5226,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z5826,Z2078,Z2078⟩,⟨(R u126 Z3209 126),(R Z6906 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z561,Z4635,(R (R Z7719 u88 88) u108 108),Z561⟩,⟨(R Z1547 u96 96),Z5373,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2258,Z6234,Z2258,Z2258⟩,⟨Z3458,(R Z7039 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R Z4826 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,(R Z5548 u120 120),Z1760,Z1760⟩,⟨(R u121 Z2544 121),(R Z6698 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3653,Z7182,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R Z7189 u83 83),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z4831 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5569 u120 120),Z1765,Z1765⟩,⟨Z2556,(R (R Z6717 u68 68) u82 82),Z2556,Z2556⟩⟩,⟨⟨Z288,Z3868,(R Z7327 u83 83),Z288⟩,⟨Z1058,Z4943,Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),Z5670,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),(R (R (R Z6807 u68 68) u83 83) u88 88),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z441,Z4331,(R (R (R Z7518 u82 82) u88 88) u108 108),Z441⟩,⟨Z1282,(R Z5239 u96 96),Z1282,Z1282⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6916,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u92 Z575 92),Z4659,Z7769,(R u92 Z575 92)⟩,⟨Z1559,Z5380,Z1559,Z1559⟩,⟨Z2264,Z6262,Z2264,Z2264⟩,⟨Z3475,Z7046,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7220 u83 83),(R u65 Z27 65)⟩,⟨Z783,Z4853,Z783,Z783⟩,⟨Z1813,(R Z5599 u96 96),Z1813,Z1813⟩,⟨(R u116 Z2647 116),(R (R Z6737 u68 68) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4002,(R Z7352 u88 88),(R u7 Z310 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4986 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1968,(R Z5702 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2946 57),(R (R Z6832 u68 68) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z477,(R Z4427 u96 96),(R Z7577 u83 83),Z477⟩,⟨Z1361,Z5271,Z1361,Z1361⟩,⟨Z2136,(R Z5966 u68 68),Z2136,Z2136⟩,⟨Z3337,Z6940,Z3337,Z3337⟩⟩,⟨⟨Z635,Z4737,(R Z7814 u108 108),Z635⟩,⟨(R u64 Z1616 64),Z5429,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2380 126),(R Z6366 u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z7073,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R (R Z7244 u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z4873 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),(R Z5620 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2732,(R Z6759 u68 68),Z2732,Z2732⟩⟩,⟨⟨Z334,(R Z4111 u120 120),(R Z7405 u82 82),Z334⟩,⟨(R u7 Z1141 7),(R Z5026 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6864 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,Z4474,(R Z7636 u88 88),Z503⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5303,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2188 u108 108),(R Z6046 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4774,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5470 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2438 111),Z6462,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3572,(R Z7114 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,Z7298,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z4895 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R (R Z5640 u96 96) u120 120),Z1898,Z1898⟩,⟨(R Z2769 u125 125),(R (R Z6782 u68 68) u88 88),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,Z4230,(R Z7464 u108 108),Z387⟩,⟨(R Z1205 u20 20),Z5199,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R Z5799 u120 120),Z2052,Z2052⟩,⟨(R u121 Z3058 121),Z6892,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z544,Z4575,(R Z7698 u88 88),Z544⟩,⟨(R Z1495 u125 125),(R Z5347 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2247,Z6146,Z2247,Z2247⟩,⟨Z3433,Z7017,Z3433,Z3433⟩⟩,⟨⟨Z701,Z4803,Z701,Z701⟩,⟨Z1744,(R Z5509 u96 96),Z1744,Z1744⟩,⟨Z2507,Z6610,Z2507,Z2507⟩,⟨Z3620,(R Z7159 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7195,(R u1 Z12 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z4835 u96 96) u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1771,(R Z5584 u120 120),Z1771,Z1771⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6723 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3907,Z7334,Z292⟩,⟨Z1067,Z4950,Z1067,Z1067⟩,⟨Z1951,(R Z5677 u120 120),Z1951,Z1951⟩,⟨(R u127 Z2868 127),(R (R Z6813 u68 68) u83 83),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z453,(R Z4358 u120 120),(R Z7540 u82 82),Z453⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5244 u96 96) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5847 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6921 u88 88),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z599,Z4679,Z7777,Z599⟩,⟨(R Z1576 u63 63),Z5388,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2295,(R Z6294 u82 82),Z2295,Z2295⟩,⟨Z3498,Z7052,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3735,(R Z7226 u83 83),(R (R u65 Z34 65) u69 69)⟩,⟨Z791,Z4859,Z791,Z791⟩,⟨Z1817,(R Z5606 u96 96),Z1817,Z1817⟩,⟨(R u116 Z2694 116),(R Z6743 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4014,(R Z7373 u108 108),(R u7 Z317 7)⟩,⟨Z1112,Z4993,Z1112,Z1112⟩,⟨Z1973,(R Z5722 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2951 121),(R (R Z6838 u68 68) u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,(R Z4439 u96 96),(R (R (R Z7584 u83 83) u88 88) u108 108),Z483⟩,⟨(R u92 Z1370 92),Z5278,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5982 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,(R Z6950 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u69 69),Z4741,(R Z7833 u108 108),(R Z649 u69 69)⟩,⟨(R u1 Z1666 1),(R Z5435 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),(R Z6382 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7077,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3792,Z7265,Z88⟩,⟨(R u65 Z854 65),Z4878,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1850 116),(R Z5625 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6765 u68 68) u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R Z7418 u83 83),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5771 u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3021 57),(R (R Z6870 u68 68) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4502 u120 120),Z7654,Z514⟩,⟨Z1464,(R Z5310 u120 120),Z1464,Z1464⟩,⟨(R Z2212 u47 47),Z6074,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3390,(R Z6983 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z683,Z4779,Z683,Z683⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z6506 u88 88),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3589,(R (R Z7124 u88 88) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3835,Z7302,Z247⟩,⟨Z1025,(R Z4901 u120 120),Z1025,Z1025⟩,⟨Z1909,(R (R Z5647 u96 96) u120 120),Z1909,Z1909⟩,⟨(R u126 Z2806 126),(R Z6787 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4243 u120 120),Z7474,(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5209 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,Z5809,Z2058,Z2058⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),Z6896,(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨Z548,Z4590,(R Z7706 u88 88),Z548⟩,⟨(R Z1499 u125 125),Z5353,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2251,Z6174,Z2251,Z2251⟩,⟨Z3445,(R Z7023 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4810 u120 120),Z705,Z705⟩,⟨Z1752,(R Z5519 u96 96),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6634,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7173,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R (R Z7202 u82 82) u83 83),(R u1 Z17 1)⟩,⟨Z768,Z4840,Z768,Z768⟩,⟨Z1782,(R Z5590 u96 96),Z1782,Z1782⟩,⟨(R u116 Z2598 116),(R (R Z6727 u68 68) u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3982,Z7338,(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z4964,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1955,(R Z5684 u120 120),Z1955,Z1955⟩,⟨(R u64 Z2887 64),(R Z6821 u68 68),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z459,Z4382,(R (R Z7548 u82 82) u108 108),Z459⟩,⟨(R u92 Z1317 92),Z5250,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2117 121),Z5858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4699 u120 120),(R Z7787 u108 108),Z615⟩,⟨(R u127 Z1592 127),Z5401,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6318,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3505,(R Z7057 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7232,(R u1 Z38 1)⟩,⟨Z802,Z4863,Z802,Z802⟩,⟨Z1822,(R Z5611 u96 96),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6749 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4038 u120 120),(R Z7379 u108 108),(R u71 Z322 71)⟩,⟨(R Z1126 u88 88),Z5003,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6851 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z487,(R Z4451 u96 96),(R Z7605 u83 83),Z487⟩,⟨(R Z1393 u83 83),Z5283,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2167,(R Z6002 u68 68),Z2167,Z2167⟩,⟨Z3359,(R Z6959 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z653,Z4746,Z653,Z653⟩,⟨(R u1 Z1678 1),(R Z5439 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2394 126),(R (R Z6406 u83 83) u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,(R Z7089 u82 82),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z7272,(R u7 (R u1 Z101 1) 7)⟩,⟨Z881,Z4884,Z881,Z881⟩,⟨Z1873,(R (R Z5629 u96 96) u120 120),Z1873,Z1873⟩,⟨Z2751,(R Z6771 u68 68),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z342 7),Z4207,(R Z7437 u88 88),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5044 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5780 u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z3034 57),(R (R Z6880 u68 68) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4523,Z7667,Z519⟩,⟨Z1474,(R Z5324 u120 120),Z1474,Z1474⟩,⟨(R u111 Z2228 111),Z6098,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3415,(R Z6987 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4786 u96 96),Z689,Z689⟩,⟨Z1723,(R Z5491 u120 120),Z1723,Z1723⟩,⟨Z2472,(R Z6530 u88 88),Z2472,Z2472⟩,⟨Z3595,Z7145,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3841,(R Z7313 u82 82),Z267⟩,⟨Z1046,Z4927,Z1046,Z1046⟩,⟨(R Z1921 u69 69),Z5657,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2818 126),(R (R Z6794 u68 68) u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4266,(R (R Z7495 u82 82) u83 83),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z5817,Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z6903 u82 82),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z555,Z4614,(R Z7713 u88 88),Z555⟩,⟨(R u126 Z1544 126),(R Z5360 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2255,Z6206,Z2255,Z2255⟩,⟨Z3454,(R Z7033 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),Z4821,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5529 u120 120),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6670,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7177 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7209 u82 82),(R u65 Z22 65)⟩,⟨Z777,(R Z4846 u120 120),Z777,Z777⟩,⟨Z1790,(R Z5594 u96 96),Z1790,Z1790⟩,⟨Z2632,(R Z6733 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3994,(R Z7346 u88 88),(R u7 Z304 7)⟩,⟨Z1079,(R Z4982 u96 96),Z1079,Z1079⟩,⟨Z1962,(R Z5695 u120 120),Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R (R Z6825 u68 68) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z470,Z4391,(R (R Z7557 u82 82) u108 108),Z470⟩,⟨Z1352,Z5266,Z1352,Z1352⟩,⟨(R u121 Z2125 121),(R Z5869 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6934,Z3323,Z3323⟩⟩,⟨⟨Z624,(R Z4722 u120 120),(R Z7799 u108 108),Z624⟩,⟨(R u127 Z1598 127),(R Z5418 u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2334 111),Z6346,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3521,Z7062,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7240 u88 88),(R u1 Z42 1)⟩,⟨(R Z808 u96 96),Z4868,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1829,(R Z5615 u96 96),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6755 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4071 u96 96),(R Z7388 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5018 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6858 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z491,(R (R Z4459 u96 96) u120 120),(R Z7618 u83 83),Z491⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5296,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2183 u108 108),(R Z6026 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3376,(R (R Z6967 u83 83) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z673 u30 30),Z4768,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),Z5452,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2431 111),(R Z6430 u83 83),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3566,(R (R Z7103 u83 83) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3820,(R Z7279 u108 108),Z163⟩,⟨(R Z887 u20 20),Z4890,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z5634 u96 96),Z1885,Z1885⟩,⟨Z2761,(R (R Z6775 u68 68) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),Z4219,Z7455,(R u71 Z362 71)⟩,⟨Z1196,(R Z5054 u120 120),Z1196,Z1196⟩,⟨Z2041,(R Z5786 u120 120),Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R Z6887 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,Z4555,(R Z7674 u108 108),Z531⟩,⟨Z1484,(R Z5343 u96 96),Z1484,Z1484⟩,⟨Z2243,(R Z6126 u88 88),Z2243,Z2243⟩,⟨Z3425,(R Z7005 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z695,Z4794,Z695,Z695⟩,⟨Z1734,Z5501,Z1734,Z1734⟩,⟨(R u111 Z2484 111),(R Z6586 u108 108),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3609,Z7152,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z271,Z3861,(R (R Z7321 u83 83) u88 88),Z271⟩,⟨Z1051,Z4935,Z1051,Z1051⟩,⟨Z1925,Z5664,Z1925,Z1925⟩,⟨Z2831,(R (R Z6800 u68 68) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R (R Z7508 u82 82) u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5233,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),(R Z5829 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6910,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z564,(R Z4639 u120 120),(R Z7722 u88 88),Z564⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨Z2259,(R Z6238 u82 82),Z2259,Z2259⟩,⟨Z3469,(R Z7040 u83 83),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4827 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z6713 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7183,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z7191 u88 88),(R u1 Z6 1)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z4832 u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1766,Z5570,Z1766,Z1766⟩,⟨Z2560,(R (R Z6718 u68 68) u83 83),Z2560,Z2560⟩⟩,⟨⟨Z289,Z3875,(R (R Z7328 u83 83) u108 108),Z289⟩,⟨Z1060,Z4946,Z1060,Z1060⟩,⟨(R (R Z1948 u46 46) u54 54),Z5672,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),(R (R Z6810 u68 68) u83 83),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z443,Z4342,(R Z7532 u82 82),Z443⟩,⟨Z1288,(R Z5240 u96 96),Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R Z5840 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6918 u82 82),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4662 u120 120),Z7770,(R u92 Z578 92)⟩,⟨Z1564,Z5382,Z1564,Z1564⟩,⟨Z2266,Z6266,Z2266,Z2266⟩,⟨Z3488,Z7047,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7221 u83 83),(R u65 Z31 65)⟩,⟨Z784,Z4854,Z784,Z784⟩,⟨Z1814,(R Z5601 u96 96),Z1814,Z1814⟩,⟨Z2651,(R Z6740 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z4006,Z7364,(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4988 u96 96) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,(R Z5705 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R (R Z6833 u68 68) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z478,(R Z4430 u96 96),(R (R Z7581 u83 83) u88 88),Z478⟩,⟨(R Z1363 u28 28),(R Z5274 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2138,(R Z5970 u68 68),Z2138,Z2138⟩,⟨Z3339,Z6941,Z3339,Z3339⟩⟩,⟨⟨Z644,(R Z4738 u96 96),(R Z7819 u108 108),Z644⟩,⟨(R u64 Z1626 64),(R Z5431 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2382 126),(R Z6370 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7074,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R Z7247 u88 88),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4874,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),(R Z5621 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2735,(R (R Z6760 u68 68) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4114,(R (R Z7407 u82 82) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5027,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5765 u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6865 u68 68) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z505,Z4478,(R Z7637 u88 88),Z505⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z5304 u120 120),(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨Z2189,(R Z6050 u83 83),Z2189,Z2189⟩,⟨Z3385,Z6977,Z3385,Z3385⟩⟩,⟨⟨Z679,Z4775,Z679,Z679⟩,⟨(R u65 Z1703 65),Z5471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z6478 u108 108),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3574,Z7117,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,Z7299,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4896,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1900,(R Z5641 u96 96),Z1900,Z1900⟩,⟨(R Z2770 u125 125),(R Z6784 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7468,(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R Z5205 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2053,Z5800,Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z6893,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,(R Z4578 u120 120),(R Z7699 u88 88),Z545⟩,⟨(R Z1496 u125 125),(R Z5348 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨Z3439,(R Z7018 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z702,Z4804,Z702,Z702⟩,⟨Z1746,(R Z5512 u96 96),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6614 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3623,Z7162,Z3623,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7196,(R u1 Z13 1)⟩,⟨Z758,(R Z4836 u96 96),Z758,Z758⟩,⟨Z1773,(R Z5587 u96 96),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6724 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3915,Z7335,Z293⟩,⟨(R Z1070 u69 69),Z4956,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1952,Z5678,Z1952,Z1952⟩,⟨(R u127 Z2869 127),(R (R (R Z6814 u68 68) u83 83) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z454,(R Z4359 u120 120),(R (R Z7542 u82 82) u108 108),Z454⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5245 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2097 57),(R Z5850 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6923,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z603,(R Z4682 u120 120),(R Z7778 u108 108),Z603⟩,⟨(R Z1577 u63 63),(R Z5394 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2313,(R Z6298 u83 83),Z2313,Z2313⟩,⟨Z3500,(R Z7054 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7227 u88 88),Z35⟩,⟨Z795,Z4860,Z795,Z795⟩,⟨Z1818,(R Z5608 u96 96),Z1818,Z1818⟩,⟨(R u116 Z2695 116),(R (R Z6744 u68 68) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4022,Z7376,(R u71 Z319 71)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4995,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z1974,Z5723,Z1974,Z1974⟩,⟨(R u121 Z2952 121),(R Z6848 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R Z4443 u96 96),(R (R Z7587 u83 83) u88 88),Z484⟩,⟨(R u92 Z1373 92),Z5279,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5986 u68 68) u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3353,(R Z6952 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),Z4742,(R Z7845 u108 108),(R Z650 u69 69)⟩,⟨(R u1 Z1668 1),(R Z5436 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2390 126),(R (R Z6386 u82 82) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z7078 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,Z7266,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z4880 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),(R Z5626 u96 96),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6766 u68 68) u83 83),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4202 u96 96),(R (R Z7419 u83 83) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5039 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z6873 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4503 u120 120),Z7660,Z515⟩,⟨(R (R Z1469 u30 30) u61 61),Z5315,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨Z3394,(R Z6984 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z684,(R Z4781 u120 120),Z684,Z684⟩,⟨Z1713,(R Z5485 u120 120),Z1713,Z1713⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6510 u88 88),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3591,(R Z7127 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z262,Z3837,(R Z7303 u108 108),Z262⟩,⟨Z1028,Z4921,Z1028,Z1028⟩,⟨Z1914,(R Z5648 u96 96),Z1914,Z1914⟩,⟨(R u126 Z2807 126),(R Z6788 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R Z7475 u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5213,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R Z5811 u120 120),Z2061,Z2061⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z6897 u108 108),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨Z550,Z4594,(R Z7707 u88 88),Z550⟩,⟨(R u126 Z1533 126),Z5354,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2252,(R Z6178 u82 82),Z2252,Z2252⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨(R u57 Z2521 57),(R Z6638 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,(R Z7174 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z7203 u82 82),(R u1 Z18 1)⟩,⟨Z770,Z4842,Z770,Z770⟩,⟨Z1787,(R Z5591 u96 96),Z1787,Z1787⟩,⟨(R Z2611 u82 82),(R Z6730 u68 68),(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨(R Z297 u69 69),Z3983,(R Z7339 u108 108),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),Z4972,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨Z2888,(R Z6822 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z461,Z4383,(R Z7552 u82 82),Z461⟩,⟨(R u92 Z1326 92),(R Z5255 u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2119 121),(R Z5860 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z4710 u120 120),(R Z7793 u108 108),Z618⟩,⟨(R u127 Z1594 127),(R Z5412 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6322,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z7059,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7233,(R u1 Z39 1)⟩,⟨(R Z805 u96 96),Z4864,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1823,(R Z5612 u96 96),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6750 u68 68) u82 82),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4039 u120 120),Z7383,(R u71 Z327 71)⟩,⟨(R Z1127 u82 82),Z5010,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u7 Z1981 7),Z5748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R (R Z6852 u68 68) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z488,(R Z4454 u96 96),(R (R Z7608 u83 83) u108 108),Z488⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5289 u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2169,(R Z6006 u68 68),Z2169,Z2169⟩,⟨Z3372,(R Z6964 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z654,Z4747,Z654,Z654⟩,⟨Z1680,(R (R Z5440 u96 96) u120 120),Z1680,Z1680⟩,⟨(R u111 Z2428 111),(R Z6414 u83 83),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3550,(R (R Z7091 u82 82) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,Z7273,(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R Z4886 u120 120),Z882,Z882⟩,⟨Z1876,(R Z5630 u96 96),Z1876,Z1876⟩,⟨Z2755,(R Z6772 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z343 7),Z4214,(R Z7438 u88 88),(R u7 Z343 7)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5045,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6884,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z522,Z4531,Z7668,Z522⟩,⟨Z1475,(R Z5327 u96 96),Z1475,Z1475⟩,⟨(R u111 Z2232 111),Z6110,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3417,(R (R Z6988 u88 88) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z690,Z4787,Z690,Z690⟩,⟨Z1724,Z5492,Z1724,Z1724⟩,⟨(R u64 Z2473 64),Z6570,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3596,Z7146,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z268,Z3854,(R Z7314 u82 82),Z268⟩,⟨Z1047,Z4928,Z1047,Z1047⟩,⟨(R Z1922 u69 69),(R Z5660 u120 120),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2821 u120 120),(R (R (R Z6795 u68 68) u82 82) u88 88),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4274,(R (R (R Z7497 u82 82) u83 83) u108 108),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5219 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2074,(R Z5820 u120 120),Z2074,Z2074⟩,⟨(R u126 Z3207 126),(R Z6904 u83 83),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,Z4623,(R (R Z7714 u88 88) u108 108),Z557⟩,⟨(R u126 Z1545 126),Z5361,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2256,Z6210,Z2256,Z2256⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z719 7),(R Z4823 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6674 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7179,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7210 u82 82),(R u65 Z23 65)⟩,⟨Z779,Z4847,Z779,Z779⟩,⟨Z1791,(R (R Z5595 u96 96) u120 120),Z1791,Z1791⟩,⟨(R Z2634 u52 52),(R (R Z6734 u68 68) u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3995,(R Z7347 u88 88),(R u7 Z306 7)⟩,⟨Z1082,(R Z4983 u96 96),Z1082,Z1082⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z6828 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z472,(R Z4411 u120 120),(R (R Z7563 u82 82) u108 108),Z472⟩,⟨Z1355,Z5268,Z1355,Z1355⟩,⟨(R u121 Z2126 121),(R Z5954 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z6937,Z3325,Z3325⟩⟩,⟨⟨Z625,(R Z4723 u120 120),Z7802,Z625⟩,⟨(R Z1600 u96 96),Z5419,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u111 Z2336 111),(R (R Z6350 u82 82) u83 83),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3522,Z7063,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R Z7241 u88 88),(R u1 Z43 1)⟩,⟨(R Z809 u96 96),Z4869,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1831,(R Z5617 u96 96),Z1831,Z1831⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6756 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,Z7391,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6859 u68 68) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z492,(R Z4461 u96 96),(R (R Z7619 u83 83) u108 108),Z492⟩,⟨(R u92 Z1430 92),Z5298,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2185 u108 108),Z6030,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3378,(R Z6971 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4769,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5461 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R (R Z6434 u83 83) u108 108),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3568,(R Z7107 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z7283 u108 108),(R Z164 u20 20)⟩,⟨(R Z888 u20 20),(R Z4891 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,(R (R Z5635 u96 96) u120 120),Z1894,Z1894⟩,⟨Z2764,(R Z6778 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R Z7457 u108 108),(R u71 Z364 71)⟩,⟨Z1197,Z5193,Z1197,Z1197⟩,⟨Z2042,(R Z5793 u120 120),Z2042,Z2042⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6888 u83 83),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z540,Z4558,Z7677,Z540⟩,⟨Z1485,(R Z5344 u96 96),Z1485,Z1485⟩,⟨Z2244,Z6134,Z2244,Z2244⟩,⟨Z3427,Z7009,Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4796 u120 120),Z696,Z696⟩,⟨Z1735,(R Z5503 u120 120),Z1735,Z1735⟩,⟨(R u111 Z2489 111),Z6598,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3610,Z7153,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z272,Z3863,(R Z7324 u83 83),Z272⟩,⟨Z1053,Z4937,Z1053,Z1053⟩,⟨Z1928,Z5665,Z1928,Z1928⟩,⟨Z2837,(R (R Z6801 u68 68) u82 82),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),(R Z4318 u96 96),(R (R Z7513 u82 82) u88 88),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5235 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),(R Z5832 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6911,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R Z569 u28 28),Z4642,(R (R Z7723 u88 88) u108 108),(R Z569 u28 28)⟩,⟨Z1554,Z5376,Z1554,Z1554⟩,⟨Z2260,(R Z6242 u83 83),Z2260,Z2260⟩,⟨Z3470,Z7041,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R Z4828 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z5557,Z1762,Z1762⟩,⟨(R u121 Z2548 121),(R Z6714 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7184 u108 108),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z7193,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4833 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,Z5575,Z1768,Z1768⟩,⟨Z2570,(R Z6719 u68 68),Z2570,Z2570⟩⟩,⟨⟨Z290,Z3881,(R Z7331 u83 83),Z290⟩,⟨Z1062,Z4947,Z1062,Z1062⟩,⟨(R (R Z1949 u46 46) u54 54),Z5673,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),(R (R Z6811 u68 68) u83 83),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z446,Z4343,(R Z7533 u82 82),Z446⟩,⟨Z1296,(R Z5242 u96 96),Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6919 u83 83),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4663 u120 120),(R Z7772 u108 108),(R u92 Z584 92)⟩,⟨Z1565,Z5383,Z1565,Z1565⟩,⟨Z2267,Z6270,Z2267,Z2267⟩,⟨Z3489,Z7048,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R Z7222 u83 83),(R u65 Z32 65)⟩,⟨Z785,(R Z4856 u120 120),Z785,Z785⟩,⟨Z1815,(R Z5602 u96 96),Z1815,Z1815⟩,⟨Z2656,(R Z6741 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),Z4010,(R Z7366 u108 108),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4989 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1971,(R Z5714 u120 120),Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6834 u68 68) u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z479,(R Z4431 u96 96),(R (R Z7582 u83 83) u88 88),Z479⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2140,(R (R Z5974 u68 68) u82 82),Z2140,Z2140⟩,⟨Z3341,(R Z6942 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z646 u69 69),Z4739,(R Z7823 u108 108),(R Z646 u69 69)⟩,⟨Z1659,(R Z5433 u96 96),Z1659,Z1659⟩,⟨(R u126 Z2384 126),(R Z6374 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7075,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,Z7259,(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z4876,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R (R Z5622 u96 96) u120 120),Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6763 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4190,(R Z7416 u83 83),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6868 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z509,Z4486,(R Z7638 u88 88),Z509⟩,⟨Z1447,(R Z5307 u120 120),Z1447,Z1447⟩,⟨Z2198,(R Z6058 u88 88),Z2198,Z2198⟩,⟨Z3386,(R Z6978 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z680,Z4777,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5476,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6498 u88 88),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3575,(R Z7122 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7300,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R Z4898 u120 120),Z943,Z943⟩,⟨Z1903,(R (R Z5644 u96 96) u120 120),Z1903,Z1903⟩,⟨(R Z2771 u125 125),(R Z6785 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4238,Z7469,(R u1 Z392 1)⟩,⟨(R Z1208 u20 20),Z5206,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2055,Z5805,Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z6894,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,(R Z4579 u120 120),(R (R Z7701 u88 88) u108 108),Z546⟩,⟨(R Z1497 u125 125),(R (R Z5349 u96 96) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2249,(R Z6154 u108 108),Z2249,Z2249⟩,⟨Z3441,Z7021,Z3441,Z3441⟩⟩,⟨⟨Z703,Z4806,Z703,Z703⟩,⟨Z1749,(R Z5514 u96 96),Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z6626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3625,(R Z7163 u108 108),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7198 u108 108),(R u1 Z14 1)⟩,⟨Z759,Z4838,Z759,Z759⟩,⟨Z1777,(R Z5588 u96 96),Z1777,Z1777⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6725 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),Z3931,Z7336,(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),Z4957,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1953,Z5680,Z1953,Z1953⟩,⟨(R Z2874 u120 120),(R (R Z6817 u68 68) u83 83),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z456,(R Z4371 u96 96),(R Z7546 u82 82),Z456⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5248,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5855,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6924,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z606,(R Z4683 u120 120),Z7782,Z606⟩,⟨(R Z1579 u63 63),Z5395,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6306 u88 88),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3501,(R Z7055 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7230,(R u1 Z36 1)⟩,⟨Z797,Z4861,Z797,Z797⟩,⟨Z1819,(R Z5609 u96 96),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6747 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4023,Z7377,(R u71 Z320 71)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4999 u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u121 Z2953 121),(R Z6849 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R Z4447 u96 96),(R Z7599 u83 83),Z485⟩,⟨(R u92 Z1374 92),Z5281,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5994 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3355,(R Z6953 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u69 69),Z4744,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1672 1),(R Z5437 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),(R Z6398 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R Z7083 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,Z7267,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z859 u82 82) u83 83),Z4881,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5627 u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2748,(R Z6767 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R Z4203 u96 96),Z7427,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5776 u120 120),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3032 57),(R (R Z6874 u68 68) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z517,Z4506,Z7661,Z517⟩,⟨(R (R Z1470 u30 30) u61 61),Z5317,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2214 u47 47),Z6082,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3412,(R Z6985 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z686,Z4782,Z686,Z686⟩,⟨Z1714,Z5486,Z1714,Z1714⟩,⟨(R u111 Z2449 111),(R Z6514 u88 88),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3593,Z7139,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z263,Z3839,(R Z7308 u82 82),Z263⟩,⟨Z1032,Z4922,Z1032,Z1032⟩,⟨(R Z1919 u69 69),(R (R Z5650 u96 96) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2815 126),(R (R Z6789 u68 68) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R Z7479 u108 108),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5214,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨(R u126 Z3204 126),Z6900,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,Z4602,(R (R Z7708 u88 88) u108 108),Z551⟩,⟨(R u126 Z1535 126),Z5355,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2253,(R Z6190 u88 88),Z2253,Z2253⟩,⟨Z3447,(R Z7027 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R Z4813 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨(R u57 Z2524 57),Z6654,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3642,(R Z7175 u83 83),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7204 u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z771,Z4843,Z771,Z771⟩,⟨Z1788,(R Z5592 u96 96),Z1788,Z1788⟩,⟨Z2613,(R Z6731 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),Z3986,Z7342,(R Z298 u69 69)⟩,⟨Z1076,(R Z4979 u96 96),Z1076,Z1076⟩,⟨Z1957,(R Z5690 u120 120),Z1957,Z1957⟩,⟨(R u64 Z2898 64),(R Z6823 u68 68),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z462,Z4386,(R (R Z7553 u82 82) u108 108),Z462⟩,⟨(R Z1339 u82 82),Z5256,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u121 Z2121 121),Z5864,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6928 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z620,(R Z4711 u120 120),Z7797,Z620⟩,⟨(R u127 Z1595 127),Z5413,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6326,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3517,Z7060,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7234 u108 108),(R u1 Z40 1)⟩,⟨Z806,(R Z4865 u120 120),Z806,Z806⟩,⟨Z1825,(R Z5613 u96 96),Z1825,Z1825⟩,⟨(R u116 Z2706 116),(R Z6752 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R Z7384 u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5015,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u7 Z1984 7),(R Z5750 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6856 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z489,(R Z4455 u96 96),(R Z7613 u83 83),Z489⟩,⟨(R u92 Z1424 92),Z5290,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2171,(R Z6010 u68 68),Z2171,Z2171⟩,⟨Z3373,(R Z6965 u83 83),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4748 u120 120),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5441 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2429 111),(R Z6418 u83 83),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3563,(R Z7094 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R Z7274 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z4887,Z884,Z884⟩,⟨Z1879,(R Z5632 u96 96),Z1879,Z1879⟩,⟨Z2757,(R Z6773 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),Z4215,(R (R Z7440 u88 88) u108 108),(R u7 Z344 7)⟩,⟨Z1184,(R Z5048 u120 120),Z1184,Z1184⟩,⟨Z2031,(R Z5783 u120 120),Z2031,Z2031⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,(R Z4543 u120 120),(R Z7669 u108 108),Z525⟩,⟨Z1476,(R Z5340 u96 96),Z1476,Z1476⟩,⟨(R u111 Z2233 111),(R Z6114 u82 82),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3422,Z7002,Z3422,Z3422⟩⟩,⟨⟨Z692,Z4790,Z692,Z692⟩,⟨Z1726,(R Z5496 u120 120),Z1726,Z1726⟩,⟨(R u64 Z2474 64),Z6574,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3606,Z7147,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z269,Z3858,(R (R Z7316 u82 82) u108 108),Z269⟩,⟨Z1049,Z4930,Z1049,Z1049⟩,⟨(R Z1923 u69 69),Z5661,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2825,(R (R Z6798 u68 68) u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u120 120),(R Z7505 u82 82),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5220,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u120 120),Z5821,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),Z6905,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z559,Z4627,(R Z7718 u88 88),Z559⟩,⟨(R u126 Z1546 126),Z5371,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2257,(R Z6218 u108 108),Z2257,Z2257⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4824,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5544,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6686,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7181,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z7211 u82 82) u108 108),(R u65 Z25 65)⟩,⟨Z780,Z4849,Z780,Z780⟩,⟨Z1799,(R Z5596 u96 96),Z1799,Z1799⟩,⟨(R u116 Z2642 116),(R (R Z6735 u68 68) u83 83),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3998 u96 96),(R Z7348 u88 88),(R u7 Z308 7)⟩,⟨Z1088,(R Z4984 u96 96),Z1088,Z1088⟩,⟨Z1965,(R Z5699 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2941 57),(R (R Z6830 u68 68) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4414,(R Z7572 u83 83),Z473⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨(R u121 Z2128 121),(R Z5958 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6938,Z3326,Z3326⟩⟩,⟨⟨Z628,Z4734,(R Z7804 u108 108),Z628⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨(R Z2346 u125 125),(R Z6354 u82 82),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,(R Z7064 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R Z7242 u88 88),(R u1 Z44 1)⟩,⟨(R Z810 u96 96),Z4870,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1833,(R Z5618 u96 96),Z1833,Z1833⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6757 u68 68),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4086,(R Z7394 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5022,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5758 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6862 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,(R Z4462 u96 96),(R (R Z7623 u83 83) u108 108),Z499⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5300 u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2186 u108 108),Z6038,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4771 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6446 u83 83),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3569,Z7112,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3824,(R Z7289 u108 108),(R Z165 u20 20)⟩,⟨Z935,Z4892,Z935,Z935⟩,⟨Z1895,(R Z5636 u96 96),Z1895,Z1895⟩,⟨(R Z2766 u125 125),(R (R Z6779 u68 68) u82 82),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4226,Z7461,(R u71 Z369 71)⟩,⟨Z1198,(R Z5195 u96 96),Z1198,Z1198⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6889,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z541,Z4562,(R Z7678 u108 108),Z541⟩,⟨Z1487,(R Z5345 u96 96),Z1487,Z1487⟩,⟨Z2245,Z6138,Z2245,Z2245⟩,⟨Z3428,(R Z7012 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z699,Z4797,Z699,Z699⟩,⟨Z1740,Z5504,Z1740,Z1740⟩,⟨Z2495,Z6602,Z2495,Z2495⟩,⟨Z3611,(R Z7154 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z284,Z3864,(R Z7325 u83 83),Z284⟩,⟨Z1054,(R Z4939 u96 96),Z1054,Z1054⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨(R Z2849 u63 63),(R (R (R Z6802 u68 68) u82 82) u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z436,(R Z4319 u96 96),(R (R Z7515 u82 82) u88 88),Z436⟩,⟨(R u121 Z1279 121),(R Z5237 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),Z5833,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3255 127),Z6912,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z572 u28 28),Z4651,(R Z7726 u88 88),(R Z572 u28 28)⟩,⟨Z1555,Z5377,Z1555,Z1555⟩,⟨Z2261,(R Z6250 u88 88),Z2261,Z2261⟩,⟨Z3471,(R Z7042 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4829 u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1763,Z5559,Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z6715 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7187,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39720 ok39720)
