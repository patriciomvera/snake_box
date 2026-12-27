import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 86322065875085) (lf 1053925883742339096) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 900822184887844922) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780423) (lf 8560199054298754662412) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 684626317392527492) (lf 1026906486276390940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140078370853) (lf 819749693805658152) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8486529204579442917448) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 8560181045397803286550) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 954865384912748602) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 15704342568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 128657491050586) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 1071957877524906022) (lf 3227907) (lf 3227907))) (node (node (lf 6715326495144419672198) (lf 15301640203) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 125351036977204) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1044936277747367944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 8191291228506517274698) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 6375596055) (lf 94568469331996) (lf 6375596055) (lf 6375596055)) (node (lf 15369609411) (lf 119859250413626) (lf 15369609411) (lf 15369609411)) (node (lf 135805726941351) (lf 7674566191972782178324) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 125353654517800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 8053489704) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 1026932871938097228) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040927441) (lf 1044936278955327514) (lf 16040927441) (lf 16040927441))) (node (node (lf 1204243) (lf 109960223178824) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 8633913990591875072044) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 720657312494387220) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 8560199070791429079082) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929301) (lf 702645110525100056) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322663) (lf 981901273039798324) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241755165) (lf 6124985642184786214924) (lf 6241755165) (lf 6241755165)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 2214830105) (lf 981870486714056732) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276964814980) (lf 116554004594752) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 66527500738633) (lf 999900282278887444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980775231620) (lf 1035922481624170540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727112241189) (lf 128649974513704) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1035944469373567060) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 8560145022098342395936) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 13691347020) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 6124994647185017716744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 909831590682116158) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 954846689523826712) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 15435874356) (lf 34638576050203) (lf 34638576050203)) (node (lf 761937) (lf 828747003226963980) (lf 761937) (lf 761937)) (lf 3227975))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 1122439) (lf 1122439)) (node (lf 3422855203) (lf 116558702215196) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177349128326) (lf 15704342592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 7010483406417541988374) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302667) (lf 9060679732) (lf 1302667) (lf 1302667)) (node (lf 96218878664867) (lf 981901273039798312) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1053962166686400598) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 9060679766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318457409680) (lf 11543429164) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868889) (lf 7305649318299359805448) (lf 8120868889) (lf 8120868889)) (node (lf 3211559) (lf 1071984267011932264) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 109961363914776) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 8633995060882726027318) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442819) (lf 6494001588452941152268) (lf 15772442819) (lf 15772442819)) (lf 3391829)))) (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (node (lf 87971467575436) (lf 819740897712603164) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663171) (lf 900822188109135930) (lf 1663171) (lf 1663171)) (node (lf 128108608643271) (lf 828744804740546580) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 900803498022609030) (lf 3489988615) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88255274378863047984037892) (lf 94563771711528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 8634112164368642523208) (lf 15638012041) (lf 15638012041)) (node (lf 13503516619794991923246) (lf 6272613645666841002010) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 1026922976333217803) (lf 5436219409) (lf 5436219409)) (node (lf 59926672416805) (lf 954857684640104492) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 1053967665184194660) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3350935) (lf 8560199068592405823526) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 15436177510) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 954873077803057204) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 7674737322161552801800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375413) (lf 8560289163674697580624) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 12819112095) (lf 85769960456220) (lf 12819112095) (lf 12819112095)) (node (lf 13758963845) (lf 12483231802) (lf 13758963845) (lf 13758963845)) (node (lf 9076870068535266394278) (lf 6125057704176870785044) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95117487743109) (lf 1105960) (lf 95117487743109) (lf 95117487743109)) (node (lf 88859811120685952419553286) (lf 1026920777309929512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 13690912844) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040730801) (lf 828752502127362080) (lf 16040730801) (lf 16040730801))) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 94563771875372) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 101166210785318) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 891813893100847152) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 83566373699608) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 116556286296116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 7010429357724455305228) (lf 52232909938767) (lf 52232909938767)) (lf 3277119))) (node (node (node (lf 11074084997) (lf 83571943735320) (lf 11074084997) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 900805695434719260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 116556286296128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 7674737328758622568468) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253963) (lf 109960223064116) (lf 253963) (lf 253963)) (node (lf 26940786647049) (lf 1026930672914726952) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285802504204) (lf 8412697198885266473044) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2023651) (lf 8560199065293870940192) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1026937272333533268) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 8633995055385167888428) (lf 16040452267) (lf 16040452267)) (node (lf 8120885333) (lf 8559964864919107715080) (lf 8120885333) (lf 8120885333)) (node (lf 3293467) (lf 1071961177267748926) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 7527109335172172431384) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 7527109351664846848054) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 8559982881516640485388) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 1122313) (lf 837755296490422283) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 85769960734748) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 8633995070778330677320) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 6125057705276382412822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 837769590141796363) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 14227767336) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1053967664244621398) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1071957877390688292) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 1138774) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 1026915281094344748) (lf 3959873587) (lf 3959873587)) (node (lf 8120770585) (lf 828753600028393480) (lf 8120770585) (lf 8120770585)) (node (lf 3326247) (lf 8560226103384309628990) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 112160387203096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 954863184614424630) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604257418583777378) (lf 7305676342096147333132) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 2214846491) (lf 1026906483658653724) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 112162668904506) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 828747003763834900) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 109960223064104) (lf 352267) (lf 352267)) (node (lf 125355869642914) (lf 94566053412904) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 128656283091016) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943847) (lf 7674566195271317061658) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940557) (lf 9328836672) (lf 14026940557) (lf 14026940557)) (node (lf 11068532857727317475340) (lf 11543150636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432137) (lf 15436021862) (lf 14027432137) (lf 14027432137)) (node (lf 3178761) (lf 8560289140584953397286) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 15704612970) (lf 1677910037) (lf 1677910037)) (node (lf 135802505339063) (lf 13422362676) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869909) (lf 8191291192222633558024) (lf 6241869909) (lf 6241869909)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 819740899860201500) (lf 14966579355) (lf 14966579355)) (node (lf 15369674957) (lf 109959216431168) (lf 15369674957) (lf 15369674957)) (node (lf 9076870067985174806694) (lf 8560036929110215540756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 819749693805658123) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875364007) (lf 102258876825640) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 119860458373196) (lf 129207314768067) (lf 129207314768067)) (node (lf 1712305) (lf 8560036935707285307424) (lf 1712305) (lf 1712305))) (node (node (lf 10403111059) (lf 112155958018059) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 11543248940) (lf 3154468903) (lf 3154468903)) (node (lf 5704933397) (lf 6493884492663606050824) (lf 5704933397) (lf 5704933397)) (node (lf 3195157) (lf 1044936280431722544) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 83570937102360) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 128649974693940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062686) (lf 8191020978444014092300) (lf 14967062686) (lf 14967062686)) (lf 3375425))) (node (node (node (lf 1155205) (lf 954846693215076376) (lf 1155205) (lf 1155205)) (node (lf 725166411895472272) (lf 8412634117704157593628) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768159698950) (lf 704576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 8781587009179482718228) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647199) (lf 116557561364532) (lf 647199) (lf 647199)) (node (lf 10920940892388331913224) (lf 13422362664) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027432077) (lf 1026937271326900308) (lf 14027432077) (lf 14027432077)) (node (lf 1859763) (lf 8781695102167609573408) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 1035944471856726100) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 712729) (lf 6493974564656153624584) (lf 712729) (lf 712729)) (node (lf 3490077) (lf 1071965575314260038) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 83568655597592) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 12214337590) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 7453205258689818394636) (lf 7181492323) (lf 7181492323)) (lf 3375437))) (node (node (node (lf 40134926082057) (lf 918820095219302428) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 8634031099575349706824) (lf 7047094345) (lf 7047094345)) (node (lf 130857656139946) (lf 8560054944608236683286) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 100061329932299) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 1053962166686400552) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 15435874390) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 7305703377987562766374) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 1053962168901124186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 11543707692) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 828759097586614280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 8560199086184591867974) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 954846691940007960) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192414) (lf 1035927976699150390) (lf 105015844192414) (lf 105015844192414)) (node (lf 15638241507) (lf 855785093665898508) (lf 15638241507) (lf 15638241507)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 13758963907) (lf 954865383637680186) (lf 13758963907) (lf 13758963907)) (node (lf 131407143526599) (lf 8781343814799604269076) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 116553870016523) (lf 1400971) (lf 1400971)) (node (lf 125355869642884) (lf 112155286732840) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 7453250302382673575962) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 1105984) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 819749698234925100) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 720652914447876108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 999900283755282474) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 1138808) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 1026932871938015284) (lf 105015642841255) (lf 105015642841255)) (node (lf 761933) (lf 5534689831825006821388) (lf 761933) (lf 761933)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 100066027552796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276964864194) (lf 1026932871938015296) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 57731273498665) (lf 7674638249566820237332) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552966797) (lf 954857684640038923) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035927981531652230) (lf 12482723880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 1053954471044661324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 909828290536620064) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1026932871938015243) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 8412616112101741101100) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 6493920521460625080328) (lf 14295908500) (lf 14295908500)) (node (lf 3227927) (lf 8560199074089963962416) (lf 3227927) (lf 3227927))) (node (node (lf 828750302635278484) (lf 774702704563159064) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416630936) (lf 14630469684) (lf 12416630936) (lf 12416630936)) (node (lf 778333) (lf 8559964867118130970636) (lf 778333) (lf 778333)) (lf 3522881))) (node (node (node (lf 73735) (lf 1035911486507892760) (lf 73735) (lf 73735)) (node (lf 88521156264080) (lf 954848888681562140) (lf 88521156264080) (lf 88521156264080)) (node (lf 927851487757353094) (lf 125352379449408) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 7453178242589612261398) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 125353386082356) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1053954470104891432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1053958869091172436) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 8560036937906308562980) (lf 958565) (lf 958565))) (node (node (lf 117108257235077) (lf 14228185172) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 116559775957036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 696393) (lf 8560009900915381501960) (lf 696393) (lf 696393)) (node (lf 3244321) (lf 999913478834339920) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 900803494129762328) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 7822338321638029361206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 828752500785184780) (lf 15369789603) (lf 15369789603)) (lf 3178833))) (node (node (node (lf 79791760605869319544422404) (lf 981870486713761803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 13422477384) (lf 14027399367) (lf 14027399367)) (node (lf 7315742821) (lf 936849887629803542) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 900822189384204346) (lf 2214731789) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 15301640232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 8634103167064992415834) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 909828290939273254) (lf 893021) (lf 893021))) (node (node (lf 87421443301523) (lf 1035953267949748324) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387172460461703204) (lf 12214255668) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 855785093397463048) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440941) (lf 8781587036667273412678) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 1053925882802651160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356162593) (lf 125356540198966) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7305766414088694906892) (lf 1892455) (lf 1892455)) (lf 3424613))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 10201530392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 954865381221597242) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 8560226075896518934540) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 1053928083772227612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 837764092583575592) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 8634103157169387765832) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 8560199059796312801302) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 102260353220619) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 983080) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 14630715482) (lf 5436465229) (lf 5436465229)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 711652314142883974) (lf 15301959780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 8053588020) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 8560226109981379395658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 6375858207) (lf 918820090991247388) (lf 6375858207) (lf 6375858207)) (node (lf 15369674947) (lf 8634103149472806371386) (lf 15369674947) (lf 15369674947)) (node (lf 131407143297191) (lf 8191075026037589147668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 126452897726504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 426024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1035940071327055948) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040927409) (lf 8560181047596826542106) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 981894679258415176) (lf 1543675923) (lf 1543675923)) (node (lf 95119165653132) (lf 102266124582956) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 936830094608564244) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 8560226092389193351210) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 8043483061248158040088) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 1026937269984591924) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 4362346525) (lf 1053928081825726492) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276964864132) (lf 981901273039798336) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66527500738601) (lf 1044936278552674324) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253969) (lf 1053936880133685292) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 8053588008) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 1053958868151484500) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 7674737335355692335136) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 116557561380948) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 918828887755554860) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 6493929528659879837704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 936853188446388286) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 83568655499288) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 128650914381876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761889) (lf 7305604284502109274124) (lf 761889) (lf 761889)) (lf 3260743))) (node (node (node (lf 1237127) (lf 85765396856843) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 981870486714236956) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 983104) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 7674566193072293806102) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433739) (lf 1105972) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 1026937269984591912) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 119854821228630) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 855785095276511268) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 9329115222) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 981879284820557868) (lf 1466419) (lf 1466419)) (node (lf 991305) (lf 7674584199774221926408) (lf 991305) (lf 991305)) (node (lf 3227943) (lf 7674737351848366751806) (lf 3227943) (lf 3227943))) (node (node (lf 6862900449933387776138) (lf 7822338305145354944536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 112162400469046) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 828753600296828940) (lf 15772442787) (lf 15772442787)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 86321998758028) (lf 837755296490520604) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 7674521155976508391444) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1138699) (lf 3489988619) (lf 1138699) (lf 1138699)) (node (lf 125905692565667) (lf 981879282806915112) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 1035937873511891016) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648378493627121710) (lf 828750302701420570) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 9731940489) (lf 1053944574500093963) (lf 9731940489) (lf 9731940489)) (node (lf 11068262641749675245580) (lf 94563771777068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858317001) (lf 128658162139236) (lf 114912858317001) (lf 114912858317001)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 128651921129578) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 109956934729780) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 8191246156226359771144) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391797) (lf 8781695128555888640080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 14966595743) (lf 10469408796) (lf 14966595743) (lf 14966595743)) (node (lf 15369674953) (lf 109956934729792) (lf 15369674953) (lf 15369674953)) (node (lf 8781695141208057757862) (lf 6493992585651732906004) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112709673787525) (lf 327691) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952352403462) (lf 1053942375476805672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 8412697194487219961932) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908945) (lf 8560027928508030550048) (lf 1908945) (lf 1908945))) (node (node (lf 10403094675) (lf 13422362635) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 1026915279751872556) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 101166210834470) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 909828291610361904) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462601) (lf 837753097467265048) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 14227767348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913148743045081579550) (lf 7305577262904345001996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309887))) (node (node (node (lf 1122437) (lf 83572212269080) (lf 1122437) (lf 1122437)) (node (lf 88521357631641) (lf 109961632350236) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217785703672605851654) (lf 14227767360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 8560181044298291658772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385035) (lf 112155286732811) (lf 385035) (lf 385035)) (node (lf 57727649128485) (lf 1035937872303685672) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432139) (lf 981901275053113428) (lf 14027432139) (lf 14027432139)) (node (lf 2023635) (lf 8191291205416773091360) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 1026937269984591883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 918828890037256236) (lf 12819226791) (lf 12819226791)) (node (lf 5839167513) (lf 7453178234893030866952) (lf 5839167513) (lf 5839167513)) (node (lf 3326235) (lf 936857586492899398) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 8486340027006813945880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 900819985864589366) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 8781343810401557757964) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 900805696441352220) (lf 40133852209157) (lf 40133852209157)) (node (lf 11476967587) (lf 10469687324) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 112163608428616) (lf 7047028807) (lf 7047028807)) (node (lf 131407411765419) (lf 6493992586751244533782) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 918834384642424843) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 125351037157416) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 125352379449430) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 7674737337554715590692) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 1026940568519524363) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 125355869110316) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3375401) (lf 8560289153779092930622) (lf 3375401) (lf 3375401))) (node (node (lf 1286173) (lf 954846689658306584) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 116560447045686) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280612) (lf 7453250294686092181516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 2214846487) (lf 1053928081825529884) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 954865381355978810) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7453178241490100633620) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 109960491499560) (lf 614411) (lf 614411)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 13422755912) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040943823) (lf 8560009910810986151962) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 125353386082368) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786243596) (lf 7527091331768779194412) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724066449) (lf 15704457322) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 8781650069469870669862) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 983047) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 954875276826345524) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869901) (lf 8560226073697495678984) (lf 6241869901) (lf 6241869901)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 8043600157037493141532) (lf 12819095703) (lf 12819095703)) (node (lf 14295867525) (lf 13422362688) (lf 14295867525) (lf 14295867525)) (node (lf 1908841) (lf 7453250299084138692628) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 837764092583575563) (lf 95118293049477) (lf 95118293049477)) (node (lf 819750800901554310) (lf 102260353220648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8634103159368411021388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857454665904) (lf 828759099197227040) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12013723795) (lf 112159514869836) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 7527172396562072010796) (lf 4228243499) (lf 4228243499)) (node (lf 6241820693) (lf 8559919828922833928200) (lf 6241820693) (lf 6241820693)) (node (lf 3227925) (lf 8560145030894435418160) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349897) (lf 10200875032) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416630936) (lf 8053768244) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 8559955859918876213260) (lf 122610177917086) (lf 122610177917086)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 83571944112152) (lf 11074183301) (lf 11074183301)) (node (lf 88521290514584) (lf 8633995046589074866204) (lf 88521290514584) (lf 88521290514584)) (node (lf 113812943986883) (lf 119854821228608) (lf 113812943986883) (lf 113812943986883)) (node (lf 15638257865) (lf 8560289130689348747284) (lf 15638257865) (lf 15638257865))) (node (node (lf 647215) (lf 5771788299) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 954875276826345512) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 125358553464916) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 6494001601647080685604) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1053958870097805396) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 8412670155297269645356) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885321) (lf 828750301493461000) (lf 8120885321) (lf 8120885321)) (node (lf 3522845) (lf 936859785516154954) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 83570937298968) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454618) (lf 900819986804178998) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 7674566187574735667212) (lf 15504023779) (lf 15504023779)) (lf 3391821))) (node (node (node (lf 79790579942186610048679940) (lf 954848888546885643) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 8634103132980131954716) (lf 12013854883) (lf 12013854883)) (node (lf 5436416009) (lf 954873080219074632) (lf 5436416009) (lf 5436416009)) (node (lf 130857655943338) (lf 7674638250666331865110) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 981884780365135883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 1035953265466703912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 128650914381910) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 8560081975002093977638) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 119855828107354) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 954863182198259764) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 7305703361494888349704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309867) (lf 8781560015069509140550) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 981868287690981400) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 100063611895862) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789605) (lf 891813890684928012) (lf 15369789605) (lf 15369789605)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 4228112411) (lf 774704903586414620) (lf 4228112411) (lf 4228112411)) (node (lf 14295834819) (lf 116560715481146) (lf 14295834819) (lf 14295834819)) (node (lf 131407143526567) (lf 6272613642368306118676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 116557561364520) (lf 1663115) (lf 1663115)) (node (lf 1368103) (lf 116553870114856) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 954875279242330188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 7453277323980437848090) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 524299) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 738667312957390860) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 1044936280029069354) (lf 3326217) (lf 3326217))) (node (node (lf 2214797333) (lf 7379400274593406222360) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 112158239719476) (lf 105015642841239) (lf 105015642841239)) (node (lf 761885) (lf 5682263784414951669772) (lf 761885) (lf 761885)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 954875284611940484) (lf 1053954470104891456) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 66527500755017) (lf 8560081965106489327636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 94563771711499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 109955995140136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 128656551526476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007715) (lf 936849888300892192) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 1035940073810214988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 8486403088396713525292) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 828743704423596040) (lf 6376054855) (lf 6376054855)) (node (lf 3277079) (lf 8560226095687728234544) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 774702706844860440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515672) (lf 125352379449396) (lf 1515672) (lf 1515672)) (node (lf 778321) (lf 6051225687487578062860) (lf 778321) (lf 778321)) (lf 3547567))) (node (node (node (lf 188423) (lf 1053925884748972056) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 15301640256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 7674539171474529533974) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302673) (lf 125351036878859) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 112158239719464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 128657088397396) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 7453250307880231714852) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 14227767307) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681310224) (lf 1026915279752052780) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 991317) (lf 6125057697579801018376) (lf 991317) (lf 991317)) (node (lf 3277089) (lf 1044949475108126800) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 8043681219631762702360) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 8043699250522946633782) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 7010501415318493364236) (lf 15772475619) (lf 15772475619)) (lf 3211601))) (node (node (node (lf 79791760605869320014209030) (lf 981870490002604060) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8338730055520019054755) (lf 128653330300956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 8412697192288196706376) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 999900282413105174) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 918836583665713163) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 126451891093544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 1026940569861783642) (lf 16040714439) (lf 16040714439)) (node (lf 1711434936395595868) (lf 936849888703545382) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615582834835) (lf 1053967666459263076) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387172460461703188) (lf 981886979388424244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825607806998102042) (lf 891813890416492552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 8560289158177139441734) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875768844) (lf 83570937479192) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028272) (lf 126456051843126) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 7674701295563557027852) (lf 61029942616135) (lf 61029942616135)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 774704900767809564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 12482773050) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 8560289126291302236172) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900799099506311300) (lf 85770967646236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528894308389) (lf 94562295316520) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1026930674257133640) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 8560226081394077073430) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 102263910219834) (lf 3288604689) (lf 3288604689)) (node (lf 59926403964965) (lf 819749693805723692) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 1035953266674679908) (lf 5436448841) (lf 5436448841)) (node (lf 3260675) (lf 7674737338654227218470) (lf 3260675) (lf 3260675))) (node (node (lf 819738705199775878) (lf 15436144742) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 524340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 7674701293364533772296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260721) (lf 8560289160376162697290) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 954848888547082268) (lf 10805829787) (lf 10805829787)) (node (lf 14295867593) (lf 125356808634426) (lf 14295867593) (lf 14295867593)) (node (lf 135805189808295) (lf 8560009907512451268628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136398098442) (lf 126453166161960) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811084653856798556166) (lf 918834384642424872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1053954470104973388) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958097) (lf 6125057710773940551712) (lf 1958097) (lf 1958097))) (node (node (lf 1812111379) (lf 1035937874518523976) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 900814488306450476) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 999880489391865876) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 8560289142783976652842) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 8633778871607937433624) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 1035944469373550644) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087639) (lf 6493920523659648335884) (lf 6376087639) (lf 6376087639)) (lf 3162431))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 4362346521) (lf 85769960554524) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 1026937269984591936) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 7674701299961603538964) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385041) (lf 100059182432267) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 524328) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504266) (lf 116556286312532) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 679987) (lf 8560181050895361425440) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 981901273039798283) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 8412634126500250615852) (lf 11745452199) (lf 11745452199)) (node (lf 712789) (lf 828744803935240200) (lf 712789) (lf 712789)) (node (lf 3244315) (lf 999903583229689918) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 83570937200664) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 15704342580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 663585) (lf 7453178237092054122508) (lf 663585) (lf 663585)) (lf 3293511))) (node (node (node (lf 1368199) (lf 85771235524636) (lf 1368199) (lf 1368199)) (node (lf 3422871587) (lf 1026906483659030556) (lf 3422871587) (lf 3422871587)) (node (lf 5436416071) (lf 918844280918343752) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261412394) (lf 8191075027137100775446) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695883) (lf 425995) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 1053958868151468072) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 14630469718) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 891813892295540772) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848893111279748) (lf 1106006) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3691421747) (lf 119858310889516) (lf 3691421747) (lf 3691421747)) (node (lf 598041) (lf 8560027915313891016712) (lf 598041) (lf 598041)) (node (lf 3260711) (lf 8560181067388035842110) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 918817892639277080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 8412670160794827784246) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 7010510422517748121612) (lf 1876069) (lf 1876069)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 87971467526284) (lf 918820090991149084) (lf 87971467526284) (lf 87971467526284)) (node (lf 1859779) (lf 7822338323837052616762) (lf 1859779) (lf 1859779)) (node (lf 135805726957799) (lf 8559964871516177481748) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 9328558120) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747592) (lf 126457259802696) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648378493358686254) (lf 7010483408616565243930) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715085) (lf 12482723851) (lf 10805715085) (lf 10805715085)) (node (lf 11068532859376786292772) (lf 1026915279751774252) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448525) (lf 15301804132) (lf 14027448525) (lf 14027448525)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 128652189565034) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 1026930672914726964) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 8560181037701221892104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424565) (lf 8781695136252470034526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 10671579287) (lf 7527091322972686172188) (lf 10671579287) (lf 10671579287)) (node (lf 14295834757) (lf 1035937872303685696) (lf 14295834757) (lf 14295834757)) (node (lf 9076843046387410583718) (lf 6494001592850987663380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 1138728) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338427555) (lf 100063611633704) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416439491) (lf 8486484170782192386124) (lf 120410416439491) (lf 120410416439491)) (node (lf 1908913) (lf 6494001599448057430048) (lf 1908913) (lf 1908913))) (node (node (lf 12013707411) (lf 13422911560) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 1053936877918748716) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 5460866824533992112136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 936849889374634032) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 954846689523728408) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 119852807929908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062734) (lf 7453151215494289850380) (lf 14967062734) (lf 14967062734)) (lf 3326271))) (node (node (node (lf 10000375941) (lf 900803497418096664) (lf 10000375941) (lf 10000375941)) (node (lf 88521223381137) (lf 7822338307344378200092) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821732469624815622) (lf 128649974693952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757367775272) (lf 7674755343157132083220) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 385031) (lf 116557292929076) (lf 385031) (lf 385031)) (node (lf 57727112224777) (lf 1053952271081603112) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 119860995244116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 8560226086891635212320) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 1026937272601968724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 712777) (lf 6051252706886319079432) (lf 712777) (lf 712777)) (node (lf 3391773) (lf 999907981276201030) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897410068490) (lf 102264782405656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 918834384642506806) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 6272613637970259607564) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 900805696709787676) (lf 22541666230281) (lf 22541666230281)) (node (lf 12013838499) (lf 8412697168098940895260) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 954873077937373256) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 6494001593950499291158) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 954863182198259723) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 8053768232) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 15301640278) (lf 14027448519) (lf 14027448519)) (node (lf 16577773750) (lf 828755801064947750) (lf 16577773750) (lf 16577773750))) (node (node (lf 47832447000599) (lf 1026940571136852058) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1053936878858616876) (lf 12282388643) (lf 12282388643)) (node (lf 51133398212635) (lf 7674593206973476683784) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 7674755370644922777670) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 8412670144302153367576) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 981884780365398070) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604255219359170596) (lf 8560054939110678544396) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 4228128799) (lf 85769960357916) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8412670162993851039802) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 7674539170375017906196) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 112155286634507) (lf 1155211) (lf 1155211)) (node (lf 125355399856260) (lf 100059182432296) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 954875276960628812) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 7453223280784909303834) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 128651921014848) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 819749695953223724) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 666609718516678668) (lf 14027432081) (lf 14027432081)) (node (lf 3227913) (lf 855785095679164458) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 1106040) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669479) (lf 112155958018100) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 8560289124092278980616) (lf 6241869853) (lf 6241869853)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 15369609349) (lf 954875276826345536) (lf 15369609349) (lf 15369609349)) (node (lf 66527500755045) (lf 7674611227969055965204) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 900814488306286603) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035923583015338118) (lf 1053944574500093992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 1026932873280389196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007735) (lf 8560081971703559094304) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 7822320301741961707564) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879316) (lf 6051198663690790535176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162391) (lf 7674737344151785357360) (lf 3162391) (lf 3162391))) (node (node (lf 6789122479188201341064) (lf 7379472332187444281368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515702) (lf 704564) (lf 1515702) (lf 1515702)) (node (lf 14966964382) (lf 8781316788803793485836) (lf 14966964382) (lf 14966964382)) (lf 3440961))) (node (node (node (lf 1220741) (lf 981868290979348504) (lf 1220741) (lf 1220741)) (node (lf 88521290514576) (lf 918820093944234012) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007083520195) (lf 14630469696) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638241481) (lf 5903651740395191353366) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590002182) (lf 119852807651339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 981896874993221672) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 1035944470581657684) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 828753601907441700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 86321931657349) (lf 1053958870366240852) (lf 86321931657349) (lf 86321931657349)) (node (lf 91880723694654925561987088) (lf 8634031084182186917932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839069209) (lf 7305631303900850290696) (lf 5839069209) (lf 5839069209)) (node (lf 3178785) (lf 999910180299456586) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 7527172385566955733016) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 8043681236124437119030) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 8560009903114404757516) (lf 15772459235) (lf 15772459235)) (lf 3457357))) (node (node (node (lf 79791760533807327459983364) (lf 954848892238331932) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 1026906485001322524) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 116561655005256) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207784521898) (lf 8560081966206000955414) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 1053967664244621352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 15704342614) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279848181766) (lf 119856096542810) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 837769598262853778) (lf 100061329932340) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 7674638242969750470664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326251) (lf 8191291226307494019142) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875818004) (lf 1026904284635775000) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015575691422) (lf 12214517814) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241445) (lf 999900281742016524) (lf 15638241445) (lf 15638241445)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 15369576643) (lf 102262635151418) (lf 15369576643) (lf 15369576643)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 119852807553035) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 5771788328) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 116561923440716) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 909828290133966874) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 918844284206678088) (lf 14027202705) (lf 14027202705)) (node (lf 96768634470564) (lf 7527109346167288709164) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839167571) (lf 101164466003980) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 8560145027595900534826) (lf 3178765) (lf 3178765))) (node (node (lf 1677893641) (lf 7526974227183351070744) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 13690830900) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 5903624713299868942348) (lf 6241820749) (lf 6241820749)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749213) (lf 102265050841116) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026932878649868420) (lf 112158239719488) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 66527500754985) (lf 855785094202769428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7526974222789667537028) (lf 981879282806915083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663461) (lf 5771886632) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 13691191372) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 999900283084193824) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 112159515148364) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 8633977040986658373676) (lf 11879702699) (lf 11879702699)) (node (lf 6376054807) (lf 8559955857719852957704) (lf 6376054807) (lf 6376054807)) (node (lf 3293463) (lf 8560289146082511536176) (lf 3293463) (lf 3293463))) (node (node (lf 828750302635278472) (lf 83567179104280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 15301640244) (lf 1531963) (lf 1531963)) (node (lf 778273) (lf 6125012663782550487052) (lf 778273) (lf 778273)) (lf 3162439))) (node (node (node (lf 319495) (lf 1053925885017407512) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 15435874368) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930564976683) (lf 8559982887014198624278) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433745) (lf 125353654517812) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 13690830888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 14228062292) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 828759099465662500) (lf 958517) (lf 958517))) (node (node (lf 702645114753925252) (lf 119856096297046) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879702701) (lf 1053936877918928940) (lf 11879702701) (lf 11879702701)) (node (lf 696345) (lf 6493992579054663139336) (lf 696345) (lf 696345)) (node (lf 3309861) (lf 1044957171689521246) (lf 3309861) (lf 3309861))) (node (node (lf 120407194820755) (lf 8633977029991542095896) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244535) (lf 8412634131997808754742) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 7453223273088327909388) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 110511187370117) (lf 1026906486007955484) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351717) (lf 10469965852) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 981894677983346760) (lf 13490512009) (lf 13490512009)) (node (lf 7315742765) (lf 1044936278686892054) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 918836587893719098) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 125353386246244) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363716796102272647188) (lf 1053944574500094004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 936849886690279432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 8781650087062056714310) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 10201251864) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 128655075131446) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 8560145011103226118156) (lf 61029942616103) (lf 61029942616103)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 87971467575444) (lf 85765396955164) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630403) (lf 8486403096093294919738) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 8781695091172493295628) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 900803497552822404) (lf 94567328481320) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528894341157) (lf 954857684640038952) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 125357748158536) (lf 14027399305) (lf 14027399305)) (node (lf 1648378493627318318) (lf 8560289131788860375062) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5436088337) (lf 981886979388424203) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 918828887084269612) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 126459138850916) (lf 5436448785) (lf 5436448785)) (node (lf 3318163) (lf 8191246172719034187814) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 15435874315) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578646) (lf 918844280247222324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 8560145008904202862600) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309873) (lf 8781695125257353756746) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 10805829783) (lf 1026906483658752028) (lf 10805829783) (lf 10805829783)) (node (lf 15369609417) (lf 128655343566906) (lf 15369609417) (lf 15369609417)) (node (lf 9076870068535266394310) (lf 8781370836397368541204) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136196747268) (lf 128652189450280) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811120682653817520134) (lf 954863182198259752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 112158239801420) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958065) (lf 6493992592248802672672) (lf 1958065) (lf 1958065))) (node (node (lf 1812127763) (lf 109960223457352) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 954857684640202796) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 101166076616740) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 702645112806801432) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 1053958868151468084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 828743704692031500) (lf 6376054815) (lf 6376054815)) (lf 3244351))) (node (node (node (lf 10000343173) (lf 702645114081869848) (lf 10000343173) (lf 10000343173)) (node (lf 4362346513) (lf 10469507100) (lf 4362346513) (lf 4362346513)) (node (lf 56630687899719) (lf 1053958868151468096) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 8560145015501272629268) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 102258474123275) (lf 647185) (lf 647185)) (node (lf 57727112241161) (lf 981894675969933352) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153036) (lf 14227783764) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395718072385586) (lf 7674755349754201849888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190509573) (lf 981901276328181844) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226795) (lf 8486421102795223040044) (lf 12819226795) (lf 12819226795)) (node (lf 5839167561) (lf 7305586267904576503816) (lf 5839167561) (lf 5839167561)) (node (lf 3277083) (lf 1044939579503476798) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 819738700836945944) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 983092) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585318752055590944) (lf 7674539165976971395084) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3342663))) (node (node (node (lf 1630343) (lf 819740897712504843) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 1053928081825906716) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 8412634141893413404744) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288167125515646877738) (lf 8560009908611962896406) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302663) (lf 1138740) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 116556286296104) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1035953265466703958) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1044936279626416164) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 704523) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 8634103141776224976940) (lf 3959857203) (lf 3959857203)) (node (lf 991257) (lf 6494001586253917896712) (lf 991257) (lf 991257)) (node (lf 3309863) (lf 8560199081786545356862) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539944263818) (lf 918817894920978456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 8634031089679745056822) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 59930430972003) (lf 8560036924712169029644) (lf 59930430972003) (lf 59930430972003)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 954848888546983964) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486421110491804434490) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6272586620770541846548) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 100059182333963) (lf 221195) (lf 221195)) (node (lf 94569074278532) (lf 1053936877918584872) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1053952272021405768) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 7453205266386399789082) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 109960223064128) (lf 11879456909) (lf 11879456909)) (node (lf 11068532859376786292748) (lf 94566053478444) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448521) (lf 1053968764695822438) (lf 14027448521) (lf 14027448521)) (node (lf 3383707) (lf 8781587019075087368230) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 15704580202) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 109959216431156) (lf 105015777091735) (lf 105015777091735)) (node (lf 761947) (lf 8560199052099731406856) (lf 761947) (lf 761947)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 15369576581) (lf 1053952271081603136) (lf 15369576581) (lf 15369576581)) (node (lf 9076870068535266164902) (lf 828753600833699860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479126669) (lf 94561490010123) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298467) (lf 12214255656) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 981896877006602316) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638077617) (lf 828753601639006240) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161191059) (lf 954875276826345483) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 94566053576748) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 999900284157935664) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349909) (lf 83568655400984) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 125351037157428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177917086) (lf 7674512144379207122956) (lf 122610177917086) (lf 122610177917086)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 918817896196046872) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 918820091662532636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768226848774) (lf 8053768256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 8560226080294565445652) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 116553870114827) (lf 385055) (lf 385055)) (node (lf 57727649128457) (lf 109959216431144) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 8634103163766457532500) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 1035944471588290644) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 954857684774584364) (lf 16040583343) (lf 16040583343)) (node (lf 991319) (lf 6125039683181291503624) (lf 991319) (lf 991319)) (node (lf 3440925) (lf 1044943977549987910) (lf 3440925) (lf 3440925))) (node (node (lf 87421711769747) (lf 954846689523925016) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816351084699) (lf 954863182198341686) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806307) (lf 828750301761896460) (lf 6778806307) (lf 6778806307)) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 918820090991050763) (lf 40134926016521) (lf 40134926016521)) (node (lf 15235063971) (lf 981870488727535644) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 8486457146985404858440) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 828753600967917590) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 704552) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 1053968763756265558) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583272) (lf 828759099599880230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84022336846697872777953286) (lf 1035947770391609434) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 128654404042796) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 8560036922513145774088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 8191264204709729747014) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 8634031073187070640152) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192430) (lf 1026920777310191670) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604257418382426148) (lf 8560081960708442816524) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 10469310492) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8634031091878768312378) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 8559982885914686996500) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 112159514787880) (lf 1269899) (lf 1269899)) (node (lf 1026915284114751620) (lf 4295393320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 8412670172889455689804) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 9060679744) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 666609718919331852) (lf 14027399313) (lf 14027399313)) (node (lf 3260681) (lf 891813892698193962) (lf 3260681) (lf 3260681))) (node (node (lf 1677910025) (lf 983051) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 981896874993221684) (lf 135802102669463) (lf 135802102669463)) (node (lf 761941) (lf 8781695088973470040072) (lf 761941) (lf 761941)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 819740902141902876) (lf 14966841503) (lf 14966841503)) (node (lf 15369674885) (lf 981896874993221696) (lf 15369674885) (lf 15369674885)) (node (lf 57731273498697) (lf 8560054943508725055508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981061849222) (lf 102262634922024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 125358016593996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 855785095008075808) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 981896878281670732) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 6124985639985762959368) (lf 14295916693) (lf 14295916693)) (node (lf 3211543) (lf 8560181059691454447664) (lf 3211543) (lf 3211543))) (node (node (lf 720660063086346376) (lf 7822194189957278826520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416630936) (lf 119854821228596) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 7674521151578461880332) (lf 122610177917086) (lf 122610177917086)) (lf 3506497))) (node (node (node (lf 1351813) (lf 1026904287253135384) (lf 1351813) (lf 1351813)) (node (lf 88521290481808) (lf 112160655638556) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 1053967664244621376) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 7010456384819777716246) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187979) (lf 119856096297012) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 1026932871938015272) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 7305658340891777351716) (lf 991349) (lf 991349))) (node (node (lf 117108525703317) (lf 116557561659476) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 954857687056285740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120885273) (lf 7674566185375712411656) (lf 8120885273) (lf 8120885273)) (node (lf 3211553) (lf 1044946176573243466) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 7822320290746845429784) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 109963377180726) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 6272631652368769122316) (lf 15369789635) (lf 15369789635)) (lf 3490125))) (node (node (node (lf 79791760605864921497911300) (lf 85771235803164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 7047028745) (lf 109959216545864) (lf 7047028745) (lf 7047028745)) (node (lf 1071985919098699946) (lf 855785094336987158) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 125352379449384) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 983126) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 891813892429758502) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546408279781031942) (lf 14630469643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 1026920777309929524) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 8560081958509419560968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391789) (lf 8560226107782356140102) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875817996) (lf 1035911484024733720) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 860289795624386718) (lf 8634103147273783115830) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718603428) (lf 1044936278015803404) (lf 127558718603428) (lf 127558718603428)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 774704905868115996) (lf 4228112407) (lf 4228112407)) (node (lf 14295867587) (lf 12482953274) (lf 14295867587) (lf 14295867587)) (node (lf 135805726941383) (lf 7453205263087864905748) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 119856096297000) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540153895) (lf 125351036878888) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 981896874993303628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958121) (lf 999900282681540634) (lf 1958121) (lf 1958121))) (node (node (lf 7674638256168252833928) (lf 954873081225707592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 8043618180232095678508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 855760903269236748) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 8560181056392919564330) (lf 3195149) (lf 3195149))) (node (node (lf 2214797321) (lf 7822122132363240767512) (lf 2214797321) (lf 2214797321)) (node (lf 105015642742935) (lf 116554004594740) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 6051198665889813790732) (lf 6241820701) (lf 6241820701)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 35736342732825) (lf 918820090991345692) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276696379524) (lf 13690830912) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 57731273269289) (lf 936849887495585812) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046280383705464964) (lf 1026915279751708683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 22542605918217) (lf 125351036977192) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 1026937269984608340) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007667) (lf 1044936279357980704) (lf 1007667) (lf 1007667))) (node (node (lf 46731190509587) (lf 13690830859) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 6051207670890045292552) (lf 5839052823) (lf 5839052823)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231))) (node (node (lf 828750302635262088) (lf 900803493190074392) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576115739) (lf 126451891093556) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376005665) (lf 6272586616372495335436) (lf 6376005665) (lf 6376005665)) (lf 3211591))) (node (node (node (lf 581639) (lf 85771235426332) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 954848890963263516) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 128650914381888) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 828750302432985110) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 128651921014836) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 116554004594728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1026940568519524438) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7305703376888051138596) (lf 2023543) (lf 2023543))) (node (node (lf 954848893111279762) (lf 125351037157387) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686289) (lf 94566053756972) (lf 11879686289) (lf 11879686289)) (node (lf 8120868937) (lf 828752500516749320) (lf 8120868937) (lf 8120868937)) (node (lf 3162407) (lf 1071978769453793374) (lf 3162407) (lf 3162407))) (node (node (lf 120409073901723) (lf 900803496411463704) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 8486421108292781178934) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 8781388846397831544844) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 110511187435657) (lf 1026906483658555403) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140078338083) (lf 94561490010152) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035271) (lf 119860189937736) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 7674701301061115166742) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 954865381221548043) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 128650914381864) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1053962167626055770) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 1044936279760633894) (lf 3195139) (lf 3195139))) (node (node (lf 100615985488019) (lf 15301927012) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461588500) (lf 12482723892) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 8781695123058330501190) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 119856968712216) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 12214796342) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273252903) (lf 8560181039900245147660) (lf 57731273252903) (lf 57731273252903)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p36964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c14c50e386be03ca828c0d520a205c23e0c0d50e4a1ca441988250e221f0403a8009089143861cf83f68977026c25d50df80ca0cfc07950db8436023c86d50dd870640ca86dc12721b30e0c837472d81aa1cb486bc7f110321a32862c10109be4312869c4d700b2101486950d580b2434e234844aa1a3040427285ff2189433e06a872920e601da397c72f01a9433602c819302e1432e3278294a193197c24f50c787020aca3eed0730fb94316167846f0e07016438150c38e4a035214cc299054942de85b80d4904320ec41086c6a183016415f803d00e542fe8398782a17b134428c50bb832603fc161832b206542e61fc835aa067016482c87f10ece0a8c00880072065416602c87190e7a4162825d04b055142de39587a9902e1ea285ad0530e891dce3f88772a073026481c418580c60612859c26b06411f1e3d787c6a1631fc43a450af809e0c64856c26b051d1c9e39380d4a157043c1b0504584d24112854c1af0775429e02c80f7014201d4852d0730e41428e093816e85b30f0416c50a18b1e14842d28574a0430194810509f845e42761a083f2a137024416c50998256083284bc35308011e7641d879ca12b205c3b847238fbe1ebc391445980ce13b42038458a127043c18d8360a0c70254087831b20c5424641587b4a11f0cfc159508d8dde1bec414883b1071422e03181290309408619f90208fd320ec3f4482b905a20aa844c72d01a91f8641d87e0a10f1b741b3837a8f370fec387c70f0f3542161b38378a10708bc1fb50818c6a3e9a812c10d204941fe36b8367078a1e6c42288270ddd41f608981a7010141ee27880f2a0f313f42d9470982161c2283bc269051d41b636e836720d940de16d876f81aa40dc3b7476d90661db283ac2630c060aaa3b1c8250ec541ce4128714a0e3064c124506f80b603548288176a0db0de480283c4a0d721143cd50698236095a3c0c6dd06f24054377471f8f021c7a833c76f0f031e041ab5065906a1c7a814d02906ad3eb636386fb1f5a207a831c04f01754176048805d04c6417416d8761209f20d43b7504ba09e1d8a3afc05d20b91c2604a804501751c1e3e380d50e121cba37ec75f0ece1bf438387110f8a412a830c72901a91c0e06a87250e521bf438187110f82412e8258076a0bf20943e0505d84c60a9282dc4050a82114282cc073000a05ba7e3c0491f8d1e0641a8780a0af026c27580f2a0ab414406a504da09a0352829c8250e71414639c904f904a1ca2826c72b1fba05ba3c3c7070f0d412e004844aa04b025410190248e6b20cc39a504980b600f407f8193208f01cc813c0d5204e1c42822c34b00ca0e341595043902e1d1a820c479087940be817875ea07f08640b7503d90661d7a81dc06101011d0e41a8742a07309ac17d47bd90661ef281bc8350e4d079e04b81e6a06b036c1b0473b8e76205c3b2503382de01cc818c735205f20cc3884731906a1cc27e8c09b1fa140b63838766901b20ec40642998ece0354383872c85230a4400f829883d3025c0f4502b84c60a8a0f4c13103d140a606a877f204f20cc3925025809a02ea811c0650696408613482b2810f0184043501f80ce101c22e501d804200cc1474fbd80963ef241bc8370df5406e04b81e887e3154c5b043ef87e203b41f7479981de0fca386c70d0f314016802879aa03309cc13a86d4a02f070c0fa501590521e2e41d878a8e1720ac38587b507f5404e1a883fa8fb31bf43ec8508a023046c12a47f3846e0fcc07885b48b8f1bec2e387f31071403e3db83fc8f633f5401a470f8e1e1ec2806c24507f9402e3d88795908a1e523f9c83b0fe5402612183fca00f09340ab82068f1b1e341fe870b0f6940164228788a0070dec7ebc6fb1fae1e32800c16d070d208e41186c68fc720b43f147a18fda1fd43d047e7908a1f9a7ffc11906c13ff61e983d506e20bd27fdc74f1ff320b43c64ff7868e0bca7fac34505e93fce00e803108753fc6136826b07ad3fbe1e983d7013209ac1a382f49fdb018408a80809f7f103c7df4feb813613cc20784ba9b1336346c9846b1b113fa61ab8fe78ebe20cc3bf4fe581b6037c2d74fe389f208d42d747a590661e926c6c47108ca36327f0c06708b10006004800500021364232853f089205c47efc7c31fbb205c39d461388b6182630486130da93f6e07280eb00693f6637d87f91faf20b441e4fd584da09bc36a4fd380ce13cc22c4fd189ea12ea7e7c4fd01e53f36097852c9f9708ac2d74fc98062058a128c113044e069c1284259822601840d9808084a7096406d82529f8f018424580849f8b03b412a4fc380c204540424fc180c212240424fbf813613cc259424f8456093a7dcc09b08123ee22d8c4ed00ce11e4203845a8b5b16c407785ac9f7b018408b848701093eee11584ef0b65020e0308117090e020a7dcc4cb09d612ca7dbc4ed090211627dac6fb07f620e441d87b29f67164c37984950cf63ec62b98faf8df61f9c7d6c845106d3eae1a482f69f5309c41794fa78dae1bbc2f58fa590521fde41d87f69f471bcc2c986831f430c347cfc6fb0ef6207441f4f9d8de6164c24a85789f37188c7c94f99827207927cbc5250a4e00d27cac6f506d20f741e14f9384e20d1415d4f918b1e1bcc2d285210ae530ae2a7856318552f4e2a7856317a53e3e627854d1861) (ReplayFast.packedGroup 6 0xfd48b8c36b07ad45be1a0823721f145b611b8fcea2d7176c33a51698d2603ca8b3c1290311459602b843a8eaf41943ab5163a1aa10fa8b0c3a307361b528afc4f908c13f3e1a78fce8e67175433a47218e661c828aec40722b713e47f0515986ce0f0a8abc5f30da90fb61c083eca2ab13b47f0515386f21e2c3d983faa2a311ec7f0401782e23f7400b514f89da14628a6c4071fc1452e203843aa29300cc21e51478fea1cbc38887c700ee00242245145903a052a8a1c32b0bfa3fa67f482a4a28315040bb513f8212419a89ec1b1207544ee2038460a1a31d8c86851398f0e0d6a89bc5f908c144d627d845ea2671b1c3c45131809240ea897c34f225b13ec079512b869e0fca894cfd90bdd419e1949066a22b1cd481f510d824e0844390871d20a61d040b781c9070243fe1de83eca1fb044426880bea1b71bec3dc83fca1ab103420586d4a1a3087426d9060a19b01cc818903ea193137428450c5869e0fd2861c32905fe097c833d06705b542ee08981ad2173011c81d50a78236146238fc71f01410ebe0c9903e874f0e9c36683ae8e53019439445a9844616a283fc4e90d190a6602e8298a097017482550758dca41fa309c0670c253f2602a8fc8a0db024c862505d86564342383c4df0e0d1bf602f86fca093084c82442d981220b6282dc32d21713e3e04990c88b5713a42d54d8d866e436a6c4c05f20e92116270905a9087023485348418c66362241fcc2b1f1d20ee10991148e570184395483980ce43fa41ac06721f920ce10990cc905b084c85d482589b24352411c33120b9207637a906c903711cc6c6407780b201da039c05900e501e602c807880eb016403a407b80b201ea332c6f10cc9199e37886668cc71bc433146618de219822bdc6f30af515de37985768ae71bcc2b945ed8db217b22f7c6d90bdd072604781c88547017415140a7811a029a16dc09105b5072e04781ca839b023c0e6444d80be1132225c05f0895028604680a08937024c24d444980be1122228c05f08a1113e02f844e854f017415342ab80ba0aaa152c05d05490aa602e82a882ef016c0bb417180b605c20b9c05b02e505d602d817482df016c0b744998126126224ec0930939028e04680a2814b0234052437d8dba0df21bdc6dd06f50dfe36e837e8a6b1b6c29a43798dba0de216fc09105bd127e049849e8ddf1b5c37743c38dea0f0a2bcc6f30af115d63798574878f1bd41e343c58dea0f1216ec09105b917a636c85e88bd71b642f5408180c6020240cc1a92219205e41688228ff320b43fc4813907620e23e9c83b0fa51dde41d87768e9b20ec3a64701904a1c02404c82510111cce41287328feb20cc86147c99066204a3ddc8330f911ee63dd87b88f471eec3d147938f761e4a3bec7bb0ef91d4e3dd87528fdb1fd43f647e58fea1f923ebc7f50fad1d463fa8750902320744084803903a200a3eac81d0fa91fee40e87fa8d8f2114363480b908a202a400c84510011ebe3d7881a8fbf1ebc3ef47f18fe220623aec7f10eb91fbe40b87ee8eb7205c3ad46ff906a1bfa37dc8430df520f642086fa907320e437d481f907e1bea382c83d0df51b1e40f86c6802f1c1400b47018e02005a37fc6ff002d449e1e0821b06660f8a815c05d205540fe093805b207d44960858045207543b627690eca11f019484750858dba4212850c6f3214141f6030907c9feb02647fa4ff781323fda7dbc0671f6d12ce04d84b28183025406040bf812a02fa7cdc0651f350ace03282b2896b026c25a44b9813612e215dc06505750ade03282b6856b019415a42b980ca0ae217dc09905f50bce04c82f285eb026417a42f781320bda7d4c0991f510be604c82f888b7019c22d418180c606020c4c063031102260308088817b025405e40bb812a02ea0c1c0630305021603080849f33025c7cc41e5812e07920f1c09703c51176033845c88bf019c22f4fd3881e3f4a7e1c0491f853f1e08b8fc69f2701947c9508b80c6011483e41a5834a422a891c2fd051d44862f080348ef71e3c40e877a8e2b1c5441287832171447e16190b8830f018c0c34e1f80c6089c0d381809ba337440f781ed1b5937466e881f11c3d4476196810507f20d5288dc2bd06ad428e10d805d0706428a85bc3f906b116a62d481770e7a1eac1f345a98b5242dc1f3446180ce118288cd0530f4d425611585b48e8f42543a350b1a0b21eae3f887aa8ecf42c43b347cf8f5e1f3a88bc0491fd9020602380808e8320cc3a04041811a03ec183804101414456091818d02dd444e04b823121f144460958034a21f0a147d3510d80ca089c1c98180a217089c079510980661102883c269052944160bd813a8edf1dbc16f4fab81323eaa041c04b0105440e1a4869c8ae3018402480848adb15c42b68fac8e57194c04240d58e560352880c04904b143fe2418084a1fb047427680f2a1f714847d950f9823a431e27780f28e73069c0318183003a41f2040c1a301011ca602c80d500b21ca44128739218e05ba87bc2fd06ad43d61fc8248a1e7024483747d98f7a1c42392c0d50fb21c92383c05901261c1c86950f18e861efa877cfeb0c6143b6032847f0c2e117a864c4052191412e82580d4a0570cc481550eb823a439a874c7bf0f9720d43e550e781320cf407944b7813612da872c05901aa1c94419871100ee)) (q (ReplayFast.packedGroup 6 0x213642685510aca2482426c84d0a9a214a981c1951a893df67be8193033238227bece1d031e397a789c2ab0e7605da788c0e701b2095a783cf7d1e223c1c2fd8f129efb4c0c7bd85fd1ef94c0e2ff86031f194c0615e8d76a5ff076410352fd909a091448752fb9a9e0b146a852f9858e0b3c75652f7862a0d8297ace3b1a720b1c71652f385860afc76e52f180ce0194977c5d30c594bb638b87c308d211240048074a5d719ac336862687c708541f152e986560a6237ec6fd0549402e80583fca5cf1b3c369827aa5cb04dc0968206a5c70bec970c36b07a529962a78a64a5bf097496ec33905494b6e7ed845aa5b313ec22d52d78c2e498296aceb505863ac2969c69b0bb6189a870c34b21c14b4606f80dd0d394b3e26792cd881212ca965c11904a94b2680c82b2a58f15bc0e652c584460cec1f352c38432049c0bb52c1821a07fc05d52bf882e1b5295ec1a103054aee19882aaa5730154246843ca56f04d40c452b584020592959c21f02ed4ac60858084a55f0b6c3ba87af0d1125e64bc86888cd313dc334841709694ab640f88110cc14aae03282b5005603ca954c8290fee17a2953c68309894a960238086a54717342f452a1845248c294fc7d70ff948162fb805724094a762ea82e50ce14a6e341809f2533207c3ea84c8a52f02e41905295883a10bc01a52938d020a0c1a98312a5230144060516b813602648b5528f8dba383a946ceed1df2197c780528b853e3bfa944c7051ff20de28c8d19100ed4a1e78d8df706023cc2942c09b012e1622708ce1d1c2207bc6d3528382ae082a940c095003602640158295064549fe04a8099064149f63fd878ea4130d941bd49798fe24222452c979114218d445249798c7a190c4bc4e1ba4121bea707cfd72109373604c8e0f1b9a07bc0f88e1a9b9b383c04a80991b4607b46e648d1892a15ca432c09b012e49e2428c86511a2212c0a4885091a3050c0a088d090cb211c432814510e9400637490008ccf1254333527b812a025c10452798a46162a303c6070da93a2640f87fb0bd1383e04a8099012e36fc74481f31c1d49de4088662a36b137c8da5275803600ac14a51d5a3aa198a1c3c3870e1a1bba1e1c6f5078549b63c9926c8e1b1c34418527386ce400a4a3c55b128d49c62ad89549b8f07cc0f68dc6a4df1fdc40986bb0bd549b641886eea4d70d1413882b4a4d30cfc930526780a202fa1e1c67d05ae20dc83583c2a4cb09dc13c86d4a4c702441949088a4c309a415a525f89be101422890e9093d46162039184a4bb138c202860308a1496e301844ea4b3049c8285257812613843fa5255866e088c8305253832e05d2928c22f079a078a927c119249b08a4079524b8232492611580f2a48f0cf418a924584d60bca898c11322613e967d286eea48717342f75241a46203cc04b83d6a347468c224523f832e366291ec11b021a36ba8d8c4d908d246c4227523b8cbe430a91cc4c1014548de0298160a46b086409381c88fbb1f7428452338cbe1a2a918c099068e03ca917c6711fd548b67dc8daca4570d2c15952298246049c6cd5227826e406a912c6ff0e25414602d9050a16b08640e490b502e1488e02b85f50529488602b8034a43f177490ec6eb0da9486e0588320a4330ca412f82ff05b5485e27385fb0895485611681310311482e279920aa0ab084c82a8174a4270f347fb5211821e02fa3dacff90f69483e05c820ca41b172c2f541658256078a0afc165003a057a905c40f08b548263a981f88fa31fe440744438fa2131a21cc4390042110a903c051099e4816204843aa4070d943c98378a4031f9441e51ff8a4614e28fec59d098d47ee05c81d90415199641b880b0cc947e640f88110ccd47de36785f700ae102c21d51f583b247ce255858aa3e30bac1eb51ef8baa19ba8f6c4ab0b0947ae3a8883c8fa3202c3e851e983b2161a8f3c5d9006947961a383f2a3c717648f0c5d70069471e2cd91c6a3bf148c2c251dd8d961612871c35d21c547062c891c0a3b742441fe51d982ae14e28ebc14903f14756408881ea3a70f6c1fe51d185d619c28e7c83706ce41ac1e351cd85d60f428e5c367078d472613582f4a38f023c04691c5848607da8e1c5cd0ccd470628f8578a1070d1c1e69082a37f01743e2905f205a418400682a4a37b025408680f2a3770074147475784921d5c05051b980a202f28dbc053052946d6202846f2367112c8d8c7d900ed46be115811b218d46b602d8541108a3f7c0bb51ab807e016c07c91a910761cd438e51a983e602821f1c32d07f20f8a8d3c5db0cdd469619683f921121eac1f151a38fb201d28d0c0450179387e0988e1ea33f08b409881e2a33b15fc7cc519b8bf61a228ccc34106c1465e08a8fc180963f028cac21f070605ba890c1e303ce04e42c24f818bc644827b7c56b0b5d3db627785b48c33186426d84e51ed918667c084d91edd104e30c861f0da9104620984110da91dbe048833307821dba8c9d04f05bd464681782a4a1470e0c851873b054538063578e00a31f435421d518d89da116a8c5c8170fd615ca8c4cff10529461e12e90c1205e0a8a8c2c47b08b5460e031823301e5429685280a2a27b011c89e5181a2e60fca8bfc58f0e0945f60d59116a217018c885517b866a41828bcc0f10a3145de2b581cca2eb0f0410d81c8a2e7) (q (ReplayFast.packedGroup 6 0x23262c3852b11920b9c16988d8a7b71e4c1bd53d999b24f5e2a78cc291b3026c25386dd091e236401a8435131e4f569dd93d199a64f3e2ad8d0c931f455c66d48d98dba123c985898f277624a4213897e9193161c173852b05a62f149e684a7091e4eec4648435177923269e6809b091e00d446c842711914f0e06c80b12785205e1b28817101d4f3636b86db17514f162fb93bf8c661bba9dec22501e547e602b8324a0ab016c82a4883899e220a8abc55b0a8a33ca755c6f123f1388e36e8cdb182b4eec66948838996220a464d30b1191300e2ac855b191d25862ad854512c1220e2c184a70136123c44193cf1c46455c9e793cd03820b4c9e292f906a2491c3568ba718061b7475593bb14b63054121836708021c3c1e34eab94ba333c5728cd904860a143218eaa9c47220c9e7809b0b06129c7119157a2ae1b2481cd039239e491c93ec6ad0bed473e19285f50d6540e6353834920720c928abd26505f603a419e8035064a04dc8ab4e238382388c16993d09c47123c16989158db62f149dd8bbc921f0d2435948cd9c7e38742df8e409107128c25382d3013607841738883119a4efc9de488385ce0784253809b1106109c21a93cb006a036497c930b119221ac93e8e23121d220e25184a70136473c36d82e703c2129c169809b091e10a49e5803501b24be448a88d911060524711c2431c4616ec710488390fa4eec44153bf886a00d448fd30b123d2e9e5d18ba712931b649dd48cd8136123c2138429006a23344a989490dba4eea9dec09b239f10fc00c8057277e473a46fc24303e9236646c93bb11bd245648993bb1229300e36e8c45188e4ef460153d384e20d1417d53d18db6156c2a28ceb183a4ef467953cf803e007417d80ed03c54f3606e80db05f600bc0f153cb8256058a9e4c5590ab6151463b53c79efa27c44f5c54f13d54f16192826b05294f0e01a93c180ae4efe1af8324a77b19e469151cf85c6077c0794b7d97462e9c5be86d9239d4eee37891cf8cf24eea692c6c506f5348e37a91ce9a43052470d8d251a4616fc69053bb8b9a47e270dc6db0292386a9dccbbb0cf22f0a5bec6f50de22df29dbc55b0a8a2eca332c6f10cc94ed63788bc4a5f3089412a529b8b424a6a3b7c21b0edd41d637a9074a55318d495452ed82064bb296ad2f925a94a2e31e928aa76704241ad525580ba49528d8c103236146b611091aca337139c8cd50a3866e428a8a1c2c522851c1e08187069f9f02547e75333824a4cca963c21d258d4ec633c92a2a4b7139c92d524f8682493a85ac127216946a601f91a885b30ccc16c505b820a416a7c7c4df1f1d16ae11185aa9b130cd46c4484580be2112421c03910854e0e1399382a6df015c9b753af84624c229acc10f26b14af611392bca48719e492150e1846643829d6c23721894eae11590109077016c41d52b1808a4ac28cec23123393ea61a28fa8a7534e4c9d180bea74f102425a53a5896e12d4019841523d20be29d1c01f00424e8617a939f81e212d29cec6030df94e6e0ec8588a73307649cbc5870da60f5a9cac08f0122472a9c9c0dd01be0bd401984b4a72313f41a480f2a71f0a1c188538d83b24daa9c5c26905654e263fc85eaa41b18e4141868124194e1e19f82b8a70b00bc00e82948f831f04001800f23454e0e1c482b6a70309a415b51b3a3660a9a9bfc6d10c594df62ea85f6a6f7064c989537982021bf29bbc6d3075941de0249076a6eb061c8b381bea23b0bfc88e46fda3661bf22d9c2370b654aee13192baa6e7014c0b153719eae3d8432f8f1a9efb3df46a28f7d032a354a8f0c6eb0ba6189a420c097074604c48f086d484cf099c4204d9387ae0c547f7481b84ce206c6c9426788da099a7e7c06102163f3a8d0c10b23414dbe18a85f526db09ac149536b8a46161a9b4c23102c9405e2ca9016a6cf1b5486a93658bbe00d299ac60f25b13fd61388ff49daf3b5c1619334a61313d498453638bc212a433753618232095a9afc23307e94d76175831ca6b70cfc15a5359862e4d5e02880baa6ab19fc2f452a98dc2172c95486eea6a70d947d653518cfe3e9a96ec60325b94d3e0ff80bca63b097498e534d8d2218aa9a5c213020a41429a4c38121051d5e07c8756a68f14b436a53458f921a329a1c6cb0da60ec27afc0eb01b242f278ccf5f1eaa197c78c534184424cfe2a08170a67b132c7dc91ff08754cee110816ea67314bc0a65337a0ca028299ac2bf1dbd4cce01f81f102994cc6354862aa65f0e0c416532d83160e041db532b85ae3e52994c79306fd4056377901506f54c9e08082c306561fd48288711000a01ca992c46d08e63d2a991c26305311d7e198875ea30f0afc8c3532187020fd298fcd7b08ca35f298ec2bd25d14c6e0ec92e0a6331ae41bd426788e611dc7bb426584ce099436353178f86417c7ee9061001605c298ac5d30bed4c069808d6ea6270cdc86e462f8f160dfa315c62f0d9218aa794c46d1e9d3c5e78b83011e514c4639a816ea61f12ac337530d87060cdc82a530b8ac615344b053098b0216ca24cc4050931496610c9258a60f1e2c1bc5305850a4212390c721029946ce00a8007236549f648f814910d5454e23484671b294306860871105421fd2778c36522a539a629f8e689daf3b5c1648ef0a26744cc1bc4921a4fa0de2429d0bf06ad) (ReplayFast.packedGroup 6 0x2e9436e894f19362e3466a494f8dba123c64e8b8d129e2efc2b18c6e974b4f345c98b8d17491b069e782e70d82156c4c593dd18062efe04d92948d834f3c00c86c1177d29e670c8e2703de36d2360c2e705a6210424793dd2826505433d86c114f21b6c5c646c18db6052475586c127cd50562ad8cbca827174c32785f7051a10247ed84b498e7174c32785f6977f4f3c00c8f9905ce0b8c169848f173a19ec36d8b8d0cca504c5df86850c9e31caa09c67b0db62e343328685177e193c8f04bbf8ab62efa9eec52b03c2161a3c8c6350ddd1af63c887930fca1bec35e85349a4b349429a53cf85a6123c9e78cd31292336a9ecd3dd28264f645c6c67b1719504e2a28ce6a7bb151465053cf85a6123c9e7894922ad4f6668493c78a9233a27ccc40f09e612d2690c6d307a529b65dd8949178521060ec8587272e14ac20a82e7096a037c0778fdb0166082c104815504ad20fe00c8d2127b229b43d0942f0032009c41f93dd28161acc1af835d099e09541fa917306460dac017801d084e17cc1eb80851f324f2c42086d507224f1aa05c09b09ee0d3ca1053dd8caa4faa41fc7a1003229b4a1793d927d220fc1ed80270136123ca0c836b07d20f5ca1091730382502ca099415279613dc09893dd0d660d44267832304fa109c04281b707f61ecc3c587e906fe47040a481451345506686283f506ba1acc9eec655279120fe5368427107d4f663d08019004e026c1e883d506e20dcca059418a2e707948b94fad86ca14847d64a6d94da0064690c0ef27c1315662a8f9118a129b63d0801914da0f541eb837106d60fd4078835d0976236418e4a6d8f4200640e0940b03ca50549e5837307a20f6c53693dd27b21bc46258cdd1a4219e465f4d218dba1bec3dc900914c129b624787a1006212ec28693e90db600bc8ab86f11a4250cc1a8829506460274a148fb507f619e43d98a6d0fd24702a1ac6791f69348637886db052a0c8c04e8c5b0cf220f469087ed23822902a14c243238a50a41ff5433a70a0c72a18c3d7123f0f4411781e480331e8404d84a709464e5c0f081df003250c4213891f0136129c251939703c2077c4b09431a1c65094145831ca8531d343d940198f4250a400c8025052a133c191542f899a1ac4190542d8de2173433c942b9fb217aaa14c7a10136128c9cb81df284f438c2678320a84b438c01a9423816e0c82956c6f10b9a19e49565421a1c6486c079490da72a2432a09c0db28252bce323863b15e533862a78ce0a83f026c7cb85390812054c01a541d8dca2fd2a0dc09b2833102401a4c7b98f6153466f541781de0fd24eed4170ac6159c4ee5417991e15346795111813614e42049110a82b089412a941383ca037c01884baa8233434a07c54f19d950366898cf58a9e33d2a05c01d004250260f280ef0975501e36b86d917754ffe169848f084a10c49ff94030dba4eec9fa94058ac6321aa01cd132803158c64853ff891e2f144a48bbca7e74c2c4944927a616249a9f7c1e105ce10cc01a53e78de21b6c7594e23845e0fca441c1c12395206e018802102c11e86441881b27ce1e84169848f27e62eac9f78e22a7e7220c3d0881b0ab64f9c9f993efa7de02e435586ad239d4fce24782d322ae1b6c9f953fd805e406a9fdc5f506494f5605c920f041204f40e0837b0d8a15e2289c51301e5009e01393d4a7f30d4420051c38cf2470a9fbc54519d54fd636e93f3a7763432580c64316014fc612580f2a7db09340b049158172108448a93d581d612ea48ac09b084210d425d803501be03bc0ea820b0412053c12b47a19106206c3d08914a4e71bc42e886e110424f5281cc6f514f71b7493947a18dba0b4c247903914f64eec669903914f6123c16986dd277633f453b848f05a61b749dd87a1184929ee66d8d0105a629ec2478c270f43070c8e087a123954f9e27b834927cd245640d8883122a40e69f682fb006609e425d850d20714fbe5be82fb27db03c49f04b7d84f209ac2fb491585a6123c48a8b7ca7cf0bec01984baa7c708b409881e4a7ab20a4377531990261c144148ff926321bba900c1c111bd3cb63608eaa9d67480429a4c73856618aa636cf2d1d6616fc7974b8d8ba23aaa40dc88327c613dc250850d01be03ac9f38feb05a6123c40d801d27d2263c5c68427010a1ab413393c918da153c6394b8d8dba4f5240dc2e71fd60b4c04d848f006a10d4214804b10361b749ea8c0319b5206e16993cd178a1ab45c6826784ce206a5c6d3bb17194f9e17393e6a7d733742b18c74a7d32ed42a78bc6a7cf133c8e7832527cb015c14a47b58f6a10029f1c88327c3102425d4cbf8a9e32fa887c643221d424620090910ddd4f1e0da93c6a7bb2ea42a78b9e91b3008414a488391b2220a9e1d37503794f0601280e905f5236625184a701364f7460a80b9041608242c3812f11b2007c9e0815505f603b412b48d991b2058412593c2a7bb026c25384a3182a02e40eb81d327860bec46c833d23f140168e5900521094f0e012826b21c60c9260ac0b905c6076417391fb0412161c09792bd0d961b4c9e183d3254208a412b806511930fd40d783ac9107220c2c386cf11924f84169848f1756336c9ee86dd18294f8644188c90b0e1b3c8ab93dd0db60b4c24793bb279d4f7e3718bb4a7bb132c81cc4cf2071236617d80e90069)))) (q (q (ReplayFast.packedGroup 6 0x3eb6666859319392d462c78b5098eb3ed4409835110524efc35947a18b1e3eb2385c70b0ddd006600c8fb9003214d4a209445122a337436e86f10a6a00647f58ccd0b1e1e842048b59097619f427b8813144a20a466b86e10dde109c31d8c74a88b14d4a208019288a3334247858f0cf21bc436e9449907a1fb47c88cc6a54719e47d292a2a88f153c66054458a6a334a407c351101d510e2908cc4a88314d45d54ce38d02204a28ec51d19c52a161438285150950fe7ec92a2a87b1fc43e2543b856618c28abc793287114d629a9156a7ab287c9fb8a74907f19ec33c8cb68a6b006429a883f27a94fd633e883ca7ab102425d8feb09ee12e42868a2501de03c437886db0136123c2cb855b16e2340c688867d0ba220f475587ed05a64f5241fc5350b2e1e8400c89148f431e8441f4915881212e23d0c019122a1e8405c828b064514d629a8019091e4edca1d85970de21b6c2ad8d0d16e24fd433c828705a61c1441b8ff90fce480c8e08bff038245c2a1dc55b1a0550e635c8378a7ab47040e091811ff914d637886db0032123c9db85350b2e20fc3d0855b252e34346318d0306a219e43828813106e3fe43d987e7101e4f5229ac6f10db6156c6868d03177e164438287f90a6a490aa1bc1c107a94fde143942ca7db043405d4b8d929232dc5c68d06a7b319ec65e517383ca45cc1ea53bb8d0a1aca9d2c6dd2511474e1408ae286fb05242cf837d248542061428a92900320044134b0d8476474a526c68111930a1c40bc5cb0dc2420213cc6790cfa2c3200cc279003223249d288172746298240bc8c919b6123c00c88c9274a09e45d593dd0946026c53081d92732161c169851b0da60f4c1a382f5003e009452680f307d61bc436e8cd319ba331c5f585cd23861b8c40b53a584f24e94464842727d5479e2fb843523cd404e1ed9012a753166c40953a5803223245d58cdb16b2334c36e82870b3650b466e864315d14e8e9ee84a303b24e642c386d307a60d1c267843505ea0824526802525414e8637583ac919309e4464842727914e4e2c186d49193156c689855b119200642478d0d272628a450f82870cf21bc436d8597253d4e4e9cc82d30b2e252294fc81f0ff6490a900c10f0d652936057820927da082a464d15700324edc2cf86db091e156c9fb93bb05a61bc436d859f0cf21bec3a987050ff2052490088c88fc71c147fc87e31a49203e11d84008dcf1b9c36c863521191e46263929f0bdd1996370879084f309e49cc86650b2e29342cd866584f24e644078a61101e336c407827900321bc45d58c9d16b219ec04f86dd0df61d4c3328c4a8183013c06053298d0a18cc637c3510d65203e13c9399101e31ba95fc28724070d941bc5201850e490a70dc3032485203e4079156974f105495f4b07a6521bea407c2790032203c378855b197a19ec5b8809f1c3607049cb4a258c9e31cc31586b323c2408250cc27d18e523269cb9201165d1f4633c87d0901f006446486f10db62c4441e87d7091e203c5ce48c98cfa19ec583480f813e131a332d3970382471213cc019091e0b4c9d082790cca23242cd8a25095a203c52e44ada7424e8c9d48ff5013612b2407ca1914b60a1c8e1880f0ff2490a464c5970cc912b69d281d9041203c407784ad1fb6161c1058ffd04ee1b2c0b092bd1191199600c93a104f219945d38a2519b60b4c24789490de21b749d4809b14b61f4462293a503b2082437d80f104761ee41fe83db1ff9289600c93a104f24e8c51293a5095a11025d3c66500324e8413c8ba719b61b74169848f24052e9e247801905a64e8413c8665174d480e3788949192e2d4c3e8941896cf480c37d4b45968a1a0433f8b48968b2d9c3418cb28fa319f433d8b448ccb00649d082791fea0b4c7cc848f0fa2156c36d8d13177e4eec755866514ea17242e8868503b234143188cb58d96161a3e8c019274209e4169848f0ab632d461e8c5f17063164597867b0b9a470c14387d10bdd32d600c855b27424e8c0f5816304f20b4c2478a6d1a26090c24782d30db64eec0a481eb27524e4c7fa93d925f236745b4809f19694f6624786db27763e642c386cb0d9e10549ec84b509ee18c2a19cf9f06214e860178031274150a63419419813e505641e87d7098d09e69d18409096a3f6c13c826b108317dc32a843a80330064420939703b2502e2cb9418982b502c7d386330d65210642084a3094e006404d8c15282a50662cd8a60a82b165c00c5413809e02f2420c84100322e962cb859b149b166452646c18486436a00ccba519b600644208ba514c200645d286c11756312c36e86f1193a19ec9f3c6fb129f1e4c3dc824307fe10041b18351129e0de29e7c54f19291ff61ff86fa8a6b0a14581437d8ffa1ffc3c987e50a6a0df2713c285158938661a8831c99ab19ec33c8c38994f19ec33c8b98974b455c00c8841174a31ba638c0dd01e20d7425a8321004202f2637c55b14f9313e33d8a56974b1b0400c8ba50ab615146274ba58de21b6c121855b178e052465e867b0df61d4c3c983ff03f60d8c04e8ba506f9300e2a28ca687ff1d4c3dc824307ae0f440e083db238a0ffc04e8351064114d63628534977f19ec33c8cb4974b09f419149538dc631424a7c27d06391b0600c82e7279e1b0416993dd2826253c66c8953177e158c638494f891e) (ReplayFast.packedGroup 6 0x29b62a78bb494d70f5c1e9834705e920fe41f93e8943703c4a0b483f83ee20fc48a497f8b1e1664658483f92fe00640fb883f14d629b450d8953084a19e42e6910f2546190455d4a1b8b9a19e436b80270de2026c24792ad12921c1434282d310561fe43328a1b086610242678425283e17a492184bb0c8209f414380f101de21f41918b3a94371b5c41b87e7091e146c369852507a20f5c25d83db038214342bc8a1b18e929b62e686790b1e286c8878425254619045634a1b8dc633924bfc01912fe10c462d497f83ee20fc4bf8019091e286c536843327fe02e4218929706460d4413e82951fe210941b881c107a20f6c1fd87b30f161fa41bc86c50af231ea536c1f712fe006436b86f1091e10c467e8b6b0cfa20dc3f38f9119d9293e37086e319e1286e00c843114ed25fe00c858f086233f24bec5df0dd6253e157863090fb00bc1b8936707a21bac1fa483f803221f40fb859b0dae1bc433c883d0fda123c62a848f0dae19e437886fb0f72173475582d303d640241ed894f286e20fa4a7c6d30a4a149ca0483d890fb07dc43e89149233090c84849178812133c25d832301e203bc489d38522e5238e36883d090fb0064218940e8ffb1fe42f74279a3fe102402a843c83ef0064291858703824f749c681f70ffa21f4a278bc711c629f436e8c630de209e43a993d90df5238e36e86f1197a19ec41e875116e2318c53e8885813e471243ec019086207da435c59b14891ff60fb80190ffa10c400c938d18e11ff60fb8019086207dc3fe8019271a4f7462786d70de221ac3828ff91056102443e84b490d700649c68a2a8ffb006429193dd0b0e1b5c0fb81c10de21ff4442886b107a1d448ff813d03f2238661f809f166121ae36b86f1107a1d448ff8437081204f425a81f91fb60274145886a910b1b5c2918cd490fb47fc21b813d1fb60dfc1bd85d904fa1ae49e2486b85ce0c8a3fec67b003217062b1854f0856319213cd1c5013a4e9c21b840909d613dc7ed91cf0bb20a2c93e41f7803209e40fb938d14f907de2cd81f68b733f4c31541f780324e343fe85230b0e09e40fb86dd0b721704212886b14924f543228a1490d7318c2918587038220fe33c8e268b8316e433c8019271a1ff4291858704f207dc36e86f10b82287c3c8c287253d170600c8523271a161c2dc85cd0cf21ff413c81f7091e170461e8b2f013e0a1c3c845c18032148c9c685870ffa09e40fb85230b0e0704a2045b984f234320fbc1c1091e2c3c43e8a2917762e0c9dc94070de21c1441e8a6d04861fe43a88e1b03ed09e613c883f00324e34442886b084a17042e185b90ac6159c26591ff1d963d640d7899a910b166c13c486b8b3629442e686f90b32293c371943a907f00649c6891284f31ff400c8279107e21ac00c938d11c21b5c44248e18cf219f450e486b884a21ac62d86d716624fdc3208c3290d721ac33c867d16d520fe00c938d0ffa09e441f86d70fa2221637887050ff229dc2a79243050e286a41fc7fd04f2123c37887d1107e221436b87050ff22a1492148858dae30e4a0c8b2a907f1f4436b883f003109e600c938d14561ff413c8019170a21ae36b883f8de220f43a885230b0e07044bf47fd8032148c2c381df271a026c41f84a709461ff4435859b110a4fbca13487d8b3628a2435c7fd107e128c25380190a46161c0ef81c127ba4e34378809b091e4ffca17886b0dba21f462c891711c521f636e809b091e21f453a888511c521f636e86f1013621f433c93e690fb090c4be90e3284a0c841b8809d07a247141ed8751201d21aea0393b911c22e0c51486fb284a0dc41ff47fd907e0064291858727ba4e343fe86f90946129c0ef85230136166c43593ef21c65094a17887d063a0dc42e6891890d74c2c212886a923309f47ea83d10dbe3052489c59b14551ff641f84a30032148c2c381df27ba4e349ff87fd129e244c33c809b12322f44a108a4b86d60fa41e849138136244ca13494fa71a253c525487d813621f4a134a4b884a158c525494f8dae1bc44a786fb0cf21094a0247fd970a1ff451548e3a1c64ab418e868504fa1acc319942c8ffb1b5c25184a701361bc44718bbd284a19e41b887fc907f0064291858703824e345bc883f289e5134631544f8b36166452a544d8a4629f4a20cbbf1c4f1bc436e8cd5907a1d444bfd1f911bd20fe5bc8019271a25fc41f9441107e33545e8c6dd0de2316c5e8870506ca3fe47138378907f00649c68c71107d512e27584f70d6529462cc859b14a1511609e91fe907f1b7400c8523271a1bc4247883f0e0a3fe4a22894905a61b7437d894f14d7153c535544597f247e490454418b32166c51f497fa71a25fc36e8c3f148e316c2d08e27285a190c562497f8a46161c0e093dd271a25faa1dd10f141947e609e8538994f19ec650497f92fe31c62cc859b14ad2e362cc8cb692ff20fc1b586dd0de2123c40987b312fe252416983d107b60fec1a883212372037c9d3497f907e1bc436e88130f6620f43a886fb06d6026c247897f14ee253c8e2824305a602742008b8d06a21bac8fc936696f300649c68b78944716642cd8a2296f3329ca038f990de2123c5ce8bc7170a28ac5de85a1255a252437d868505a631c41ff86cd0da20dc41b5943b16f21b9c5e045358dba2d9a00cc5350032336a9dfc3531f69)) (q (ReplayFast.packedGroup 6 0x131458c4abb8db22aea58cc54f161513163fe8b370f42131495647fd966e33343fe87a10efa0d8ca2b86790de225ce36c92788ffb3eb43d0cbc70b9a19e4378877d06d61b643fe8b1916be1ba462a87a116c51ff65e394510b9a19e4378877d06e60dc436c82870ffa1c142c78b3712ea25cc41f8433083e00d259bcc550ef91d3e3a785ea8bbb17749b247918cf21bc43c847ed83b20f4a3bec7ed19ea1df23f6c6790efa159c2b1854f0fda33ec2c786f30db251545d986f3166e26e40ab8425200e14e45a181c10a36346a5d9c6790f231b643c84bb18d024a0a3f6c77d0a9e2c2c5d8877d19f65164262c5cd0cf2153c2c786f30db22ecc21293f50e0a2e543eb87ed0ff213142f754599f5a1df2570c59715c1515e2a7855b169d33eea2a8cfb0efa2f562a78ce48a6b1a0429a8ce10b9a158c5f68e27084a2f525f6c681050e0d941bc878f0ff617ba490c921248514d62a78ce117da1bc429a52838db20a1c382900d8ff23fe41bc86c30bdd1df6a2b8bc70b1e1bcca2894490efa07042c786f328921b6441b87e7214233da3bec6d907a60f5c6318b7107b60b4c37d87b90efa40349c78a03013a4a0aa2bd45119f6340aa2ad451198f156c2a78cc6a8a35144a29c4ad1a1951465b894511a2531563698c54a8a3512466e8597178e0a1c94f544d8eee1ecaa24c6810cf22db2a20c24521b51c763dd871ca87f190c553466385a61a14331543b8d0219e45aa4b678de22d9a899c365226502d605a820ca1030a1c8404ccd8b2e163c666543786e629aa840d08116213e8e14083531f452d462cb8b5098ab07648f4858b18aa4a9a944c6f1287d33262cb858f19912e862cb858f174149de40f85cd24ed2e9e126811e8a2713dc5d384ba8a17142c289512d80ce44b293cc28725112d160ec92788fa31f445a2542f88221182a16c6d928594a7e37886db253d509e1a692c8a84b015c14751b18a8246c29fac6f127e950860778518a83304d40c2541789ea12da9ffd3f727b3014410553c9871a0f42954d2a70b152f0e01780330a592de62cc859717252dbe06f85b4895b4f245b784ad16f12eb63788d12895b07645d684ad27fe1b4c2c58409176f13d425a4bad8caa4f64217841d0da60dc41b98fdb096a162a256c1d9095a16225bccb7917862edc5b78ba10a922eb25e1cb6f16f2505c5d493c917364f3428f8bc325523ecaa0bcb7916de3eb62ad8baa96f34f247d68b791a05500e1a682b299ff0d947654b7996de3cb436e8cff16962de27d6cfad0ab6500aa04c26b1c35500e5b78ccc9f5b4f242ad8fad16de2d0437986dd1e5a336c24a94489f5b2dbc64e4f2d8b2e3eb2262c495098a131c2dd83031e5a15ca5a0cb410d0619ec5aa4b41993219f45a053ffa7de29aa9fbc2070416043405f53ef803e00cc21d53d9a7b23fbc2fb521d8ba64872627c6f1189d4fae1b883d0a7cf0d943728384a7b31b442ec8a6aa7ab0d4c1fd4c5581c231529e4cb6f278b109c9dcd3c927d54e8e7fe83d0a71b163c66553679fc218aa5fdc6e50dc22fea803c157200e499c1054b6f96de10ac5d9d3670ac615345d95367971e2e2e2a78b8aa55b2edc2a78baca55316945d952a789ea16d28e7c3bb074e1bb28b9c9d9178d2e5e2cc858f172d443e1e983d501323ff2848c9bb0aa22d7a807c09701320f524ecc5670a9e158c4ec500381ae038412b927a9ffb0dc41b980349f23025c04a820a9d971b748014cff8de61bc467f4e278b32163c5ed4e1b867a0bd268dc8370fce3e725b7cb6f19f7148c432938d03b2162c27a8c550b6933ae21893a696df33ac2188b6f0cf619f45a64b6f96de1a0c65d4ceb996210c44bf8ceb1a0533be2d285210a9a3ecc6354ceb8dba1bcc2158431103e1f546898cbd16e2324c24a8505254d33562d285511f6627a25bcccbd1a2620dc24a87e716f132c62158caf8a9e158c63c4cab885650025a5ccab0cf619f45a54cab96da1a0c65c4c7b9fea0f5263ac62d0c52319627d8fe098ab03b411b8ffc989f1bcc6804c4d8502480a256d399274612b260ac09f1a352f462cd859914a521f67d388290d864c1a3a7c6b91241006600c8bd1122900660138bc5004e00645e88c150e9e344c291858703be4f749c6809b0a9e47fc02a8409096a03ac07880df1fb646e41738323064221f47ea835114ce31346748cef0dbe18d448c474f804e344c00c80270a464e342c381c117a230545a2854f23fe04f4533859b0e9e237c0fc8c3b013e2cb23a7c6dd0e9e1d4c7fc86fb0d7e0dea60ac42b2805237e2cd88de97a3009c00c842528052ed634092a8965f1a0429a4abb850e44a20fbc5990b1e32aa013c1f7004e245241fc58f0b3232ba013c83f004e2f1a48bc2671925009e48b8b2f017200640fb84330dba20fc01386f1176a19e4a0f82e7064609f455d929e976b2ed400c4b2f803220fc0fb8b2e976b10c46864535850e14d2597c6dd0de210c468686790b9a2aec3828b71050e1ff255dc58f1a0529be37585df0da9245e00c883f03ee29bc55d8917165d2de67c88cf6965f29bc36e86790de21c143fc924316570a1c1428a90958f013408780ba957707dc41f8a6f00322aec48bd3ff0862245a537c58f0b3629ba55dc0190dba20fc0fb86f1091e10c467d8b690b1e19f441b87e71f2233aa53ac5631721253e36786cb129d) (q (ReplayFast.packedGroup 6 0x3246075945898d70b849dc84230bea1ab418e82e71723014404a945a93bb1a0c56e45058a0a132230fc69f28a50b86170864f18e60144958809517220bf487e93b90862108c93380d901b6037c086810f28de5164359802f04da09a43488ceb13ba406c9fb90070a6e0eec5378fd50312187ca308267130a27645674b9187e20b846398051012a0a2ca2e82e10c9e31cc18d80ad01720a2c66a86970a320c642e9892904fa0144958843b080e099c6498b91192231ac60586d706ce0de4a3186f11d6d4bce3759299a2e61b5266ac64f0d66146407884ed0c564784159430f9fb603a434e42e1861e0b8417e90fd00a24ee4218926701b6037c08786b325a2514c66a92cea40f00ec03a4fa3991a18f456845f1955e2ae41ee8ac4861f17c417082fd1f46481c267926701be33ac967852305fa499c06f80db0c6602742da858703821a7c33882d3061d472e3418c058b32131a187d299061e20a47788cf70a9a324a187c7770f3a0c3c5c291cb18094a665518ad115722b7436e86f50d064a62426c84d1abe4bcc76a4fa3a7720b8417e843124ce036c06f85b523be51e4a3d873328d63e8aa3dc2d31f4732f46318bc71606340c36e8fa2a8f34ee404a805105c20bf4218926701b2036c06f84230b6a477ca2c802f2036401c4ec52998b324a62187c35328ee0c3c3418b9ca8ef0a041a9830aa8eb0a048425473875a51c609a86d4a8df037406d83f2a8db45cc1d4546b9a260b5c61454699ef6454c7c44d7b88ce11d46bd54678cea1a5417954538baa19d485685f699ab148c2da8cd4a2e70db48b9527980ca03a493c50fd80a243f2a25c23503790b8617083f187e22dc29f8c17b036d4c9e21893b8a4e71b5c9394d718d3e47ba426d3f11ae10b8617083190bea0c6c2f9884d240e24a4a258cea925324a4338517386de00d27afc4ef0a31213617083190e660c6c2fa828b00a202549dc8423109a149c7cb8fdb01d23d7c84cc69d0d652136028809523b22132448d30b11213f5e1a682b493af156c2b389d69d6f19ec7eb4cef80ba4c9a170c0b921320b84903840919d612e427a852319ab161c1008538909b2134a2c49dd8a46162c10091fe85c342649dc82e113b92d967a185c51d6d277605c8cd5040214dc2c589dd22e62d9436e8caf19de33da66ac53923fe146c4ee917316ca1b746578cd519ed22a62b28a0285c30b8418e88a902ae1ab42fb86cf0a71249631e8924a78300d4a2993c109fd514e01a80f30496073c10353c18b5a49f60eb858a91530b8418e8051017210ec2eb927c85c3426402880b911520b8407882fb00662df421d81570d56117427f91ff0b590b869dc8095256201440569099278247640ab8f9705c203cc1259453037d4a662829298a8c7165c2cc8c9ca13322a42ea91ef0ce20ba484c545f9cf63bf47978d7f1e8a4cbc75e53f185920af46b45099a40e01449f9941e92b3074c1258206915322a44ac8ba78d4e0c724acc34905f61a7c5be48a98baa1a7c2fb471d8d261a44494866b05d20b9404c8bb30baa196417e945f0caa17dc92383190e3a19542fb82b511524a544ac83bb27e226148989099041125664b080f300fe145c5d3471d856a518c215842f0caa07ac4ac929528ce3ef438e83bb036209641065467891a145c079896107764fc4a32cd811e620b0c77f4961839e053c125820492b325844ac5463883a118279ecf3d1ed60fe476754619d7e360473e8f471e624cbc77f545f92520ba404c85d527721a7c2fb805728bb108ca2dd3f328b33e5c01a81530a715156106820b0496406aa29c3bb076a05f40db5451849608e2a21cc1b210a2eaaa0bc0b909a5348e36e8d2293ff27fc2d289fc9ae33bbc9798d708f83017c3e0540180aa05829fac12d025e1b529f8c9b30ace2c0a972c0df01de095a38ecf570e3a10147a751cf810a09340434cfb849a4fc2647c22907e5261667d8eef058e35c238ecf571e9e3cc46fb8f5b09be03ec260849b0e3a0292494c5d50cea026c27b869f0bee102402b828b0d221a5415a8c8f09661a9c3528321125202b401a80f303ae14ac2c3916d046a08ac97282070daa053c8e748a9932a22a431e898492534c2c0338061091a24a247bc0631e8e3bfc73e838311ed4d9637686d4a55b16d42c3528384c61dba7a6c4471e9949e603180e707e60e9a806c52b0b0d3bc652786ee9a370f747784cfb858a0b3c6b44bb38baa0bac3388bb303b24e5c1ea834f046e46025d9cbb30baa0bac3388c8f8d4e4a5a63fc5210af131561eb83d103a243125d9c5d505d62e2633a867109ee4b325b2cce518fe15544ff4b5fa3d24e6c29484b4967f13e424643f187e22cfa59ac9c10ad22e224dbc9b70abe15844da49b7966a15a44db4b4f969e15242b089b8969f2d3c2ab89b693772d5c5af854b13752d8e143900d0ef20c3259bd417004d2c660ec858a9577037406d83f495130d041fa4a018dd618a24c5c6f119b51df628f9442898b153c2b389f4895b1df426284ad281d216e2cb8cd28ffb156c65f477da8a613163be837306e21b4c26287fd0a72055c0ad898b2802159c20d885b10ba3ff24c5c98d1316280401a85650836323a3fec4c528a21e862ad8cda8a6b148454444c58f421df41b58b370ffa131455d858f0a6a2d9255dc4c50f42173433c86f11576153c5b044c58f42) (ReplayFast.packedGroup 6 0x1bf2a7dc47908b153e620284df089553de01c8074a9eb13ac9d354ef803a53ba1e2c369078953ce11881e2a9e308d40c34dbf8122023c6df54db8be6536aa77c031087953b60c68da686b70ca41ad54eba0c60c5c13d54e984e20d1415954e7a716012406e903aa90304c4a4054e58226095aa71c4f3081e1182a70d1bf0896537e0078015053150f6a1e8688a21313a4347487d869a0ae23a7c87d0d6e1d3a43ec87d0ddd214e080885300ed0a5e02b9109052d537626b8508a9b7015c14b54d9855e0a3a20bc6cf0b0e162c20b8bb6969f13d425949bb969e26eaa6bc5db0c5153562588584a9a7015ca0d52778db249daa68c063221e04c401a54cf8c0617f47a7537986564de265ccd090cfe32e2a66c2ef05c612b2867c059219d532e30b9184924b00ec09281ed01fe072c4928074a7074e0c230942f00660e5415b54c9844214f4a3e50c7822e018411b90c6a98f103c7f5922f0bb61182a62c099068a03caa61c4df080a1122a60c47922b952fe10c8170a28308848a054bd8baa19c2a5dc10100ed34862ed91d0932b07646904965932a153c4b254b98b32204aa5bc66b096942860e190a0a96b0524904438586d20e127eccfd926a952ce0c7818d1ab1529e2a091a2a94b0da41ee8384a9430dac8e6545b80ce019403186eb0e3a1b441d85407a3a20bac47153fb8d4e0c929f9c34924ca4b8a9e0c6231fad4bb626c92eca7670cbc9d952fd831a4bf230cc5a30c313f3e11b8fcea35303e48d453538dba501a95ec12925794c5e36e9352a183017486045a980b616a283fc33b20fd4c3602e930ca09b016c82651a5842a4692985c05b262d4bf6109947ca347064c97684691fba20cc0098005234549660479258a53301243d847b58f6a421a671c6d919c549be36c926ea4f3164c3825017a02e3fee7fd9086a3b7476c37751cf8686492a854c04b010d400e028805504093c463388fa90c613aee04b809b0b1533ae1c886d499ab1b2c366813a9923042c05f49278da21b241d549258e861c4a47bc6210da9224611b83f28e3b1bac31640eba77210c407543f1a95e0c82170c6eb1f2e4a62075c3f101d631cc14593b9086e108c48e945a81d703ac9dc82e10e3a224401180e724f20eec854815723fe406a448c3f127722474170842327f6490421b94588e3b0fc49dc891d05c24fec92080eb076a0fbc15b871d124e4c2c448892511ed24767c8815720051c761f882e108464fec9208437006a054c10581d7123a0c8419294a71e221c747dc86b2923b0fc4211843705c24fec920803502a6082c09b81d7041a08947cb835f06ba1ac435393610dda11749e086d50baa12e2075c3f1296649048e7836b292e2ecc9dc8423086e03aca2c802301b23352075d3b9086e108c1f894b32482473c1b5949717660b841af835d0d621a9c64893f301ce03ac98592fd0776095c675891d1d72373c2608ebaa483176414585f699230daca4b949b07d6324492053f382ae082c106845d03b212e42d684ff27e633ea8e7c3f127e60ed49dc82e1084610dc8e7900329420c8417194a4a9432ecc1ae94a506460a2ca5054a585ce5294a4d51cf886e0b840ab820b041a48548e781baa9670b849fd83f0a9634f4c31494af8d221a6417d54ad844a406aa55c5ff159552a61b7901aa403480463153fb8d5a4feaa53d24705f6037407883490a321acaa52d08307ea08a410448418bb22102a50cffd006a07546c9549b806a07548875105829e4412803c323064a0d7417d4f118e3a47ba30fc2d706190fc6993861f07e232bca50461fa64e0b8430f81d92949187e104820b095a015430f84090876526c8038f10a94b12b49dc84372936187c07592cca9470bfc1fd4c278dea1bc461354a196062f1c65e8c290dba0a0434185990dea383a610c6f30dea3082a4fc6910ce15276341867d1875526e21b84230c3e026ca4d8ffd171207641eb549b81360bc4a2c5499845251bc12b5497812e02641eb53fda7fa0bcaa4ad2d10d65524e11b83d2a13303b40779421213152462cb8ae8a91f3db42c450a9841242a4105548d83620eea61ac5970b3230d2a45c6b109a55226323863b15f940360eb900ca8ff03c4a3f5487867a0d0c33854858baa31cc34892470ce1520e19e82f2a843036ca105481845a060aa29c5d50bee015ca29503581da40d2a3fc0df06c146ee01791ba9083007c01988408f5b1a2c3d787aca8fb048c0b84b898baa2e2230cc4e10c3151ee1a382faa8f3197c16d546b882a12ca494c5d512511e363c68378a79b1b749e6546186960ad2a2ec34f0d394bc627c845aa55b150492c520198520f745ff4fdb8baa47bc33a826b28cd3ade1e089aa99ab3f6c01a851901d24262665c3b5037531ae29581d7172231565db858a972316142c384b503ae3f6a28ec77d0a3a332a187c1d30b0d0b8604a805105c24ee42188423061e193c5c88c55095a43f49338691240131563278c73015a0a2c18c831b19aa1a6434b83d707a231540e892410dd64bc25c8c6cd25e23ff2187d3b9084610c41708051061e12b493380db01be2e44259861e9723076429192ac8c3f187c8f7430f85c22ecc05693b9084610c4028809518d62e44145831906360c3c3598c910a310c3e18783d707a231540ea83e91fb61a72187c373061e3ff25c8cc6b2772108c2fb85d91721))))) (q (q (q (ReplayFast.packedGroup 6 0x19766c8846f1ee9057645689990cba191c0ae866111f210ac427466181c603848b883f5201d05764cc86470cba0574330867b125a109c4a04661aab226420aec15d1332163c330865d0de61b5c4c48c7304fa383c4734661933218f432e85e50fca057431d8893084e225c24a867b0ba2163c01580e30bf20ad437986d701ca026c0168633106e202c330868508c23c0a42ec6e52265215604c86790d02230c74588c08fc71b5c7da465d933222b4321898282bb197442e815d0fc5213e480854912091f8e04b801b0052058c04a820882bb2664432884f10ca197409e88d702ba055c43d8855126e166c4cc86d72ab225c4378867b0fc609f458347e390ca2664639896f08561f8a42ec65d02ba266442881572ad2251a32ec65d01c2035c7c8825490af156c2a7894290ab2664218842512da1904491485181c2035c12a484f92da190c44f465d8cba26642a7895c8fc718ec491465d8fc6239c32e899910ca156c4cc889b0c7a254232ec9992ab2025404b820510ca1b5c639827d10aa197442888748cbb1bc404a8097040a213c6e6888114f219740a48dcf1c1e0ed48b8890090ab2664432927090a3152443b47e3812a025c102899910a221944cc87e310aa052442e485590aa26623f1c9990fc6215642a88dc8fc7215c4408dcd012a025c1028865109e266432e87e310bb2534321889a8fc71bc436b87e290b30524a994857933202644528e8b12f6190c453484b892a25220aec15d1332159c42548558c862232423c58f11ad0576abe80950052006c04b815d108e215442b820502c21094ac048578b3621ec4278593084a21c242ac095012e2194abf8205109f166c2cb8874908f0574abe8095012e211c2c789232afe08142cd886c908f0574abe89990052006c3238859012a025c102859b10bd1f9645395591141057642387e5003600a40f5815d2afa220443289992ac2159c4cc809910aa213c24a885d2ab2215a440c09b012a025c6e895851d1e07cc6e24847aafa266493d88470aae21da42cd27b02b92146440864310bd1f96abe8999012a00a400d809702c20814ac3801b00520584ac4957d012a025c102885113321b5c04c8dcd2b0a560c31a88591d162554378865d107a3b2c38287e506ce0d947fc8d25120245c4477485990b215844a8485790ae3a2c31a8858ab132664abe801b00520584aac8095012e081442886d712aa29e4ac3c8470ac221d24aac9550ac2217253cd5851b9a556407280e3012a025c378865f0cba29e43828ff906fe09f4639869cab0b026c04a80971ba2384aac1c8570ac22532ac0c5990b1e24da452c8a5133155fe432802900360582abec0e101ae095aabdc09b012a134aabcc02d005214b2abbc09501320c8aabac333209955ce16382cf1c5955c636686d10c4d132604f84c88d83166c3604ed3858e0b3c1668ed2aadf14842ba4f1783de1e326f9cf171be54dfe366937ea2e3026404b9170aadb03f42608508aad7026c04c8674aad3026c04b85892acf039407085b4a1e3211487892c6a7b71bc433d85a110251ffe9d892a30ffe1ae49ed54f3806214a42c594f30b09559618b834107ae08bc07955638df24c06321930094b7166c2cb8a5a9477163c2cd8a3a94e3166c5385561884a2762aafd55d05ce4e8aaaec03503c2443aaadc5d500620bac1b991d10e660f5c27b81e10965556604c809b0e65555e175935d0646043c05e5555869e19c2aa9c7f7260f4c1c36185ec9f9716047e555518cfe1d3aaa7c12302e50a9e12e82bf054d553653b8285142d49b6372926d2405552e1428a14aa931b0c1bc543da87a113a3ecc7d9298554ae340952aaa8f1c44039554581620c92aa1c4d12371550610f947caa7f172c744553d84d6534aa9dc0190b094a2633c9288a3b71b948ed414594be0514514410b8222042c246553985d60bc414955379dfe39f41c18f469c330b4c70c5535815a0c92a99c59f1d9554c637885cd262d105620a857d097554be9fa8034aa5b0ea41d6823328e6060a9b4c58b26d21612a95c2870e9d524e36a86312032524a775c2e707ad358e6b1846d1dd5452600f9148a9270d2c1cc82b2a6030a143a751cf89fa473a770c4ab27353b661189492870b0a7c1c24d659db24c046b24ed99db20b0c15f8ee09db33b641648ef2aa4b086410e8e869a8f016402d805f1a8d0096012801f274542fea7f82c9217d527e0a8813a9923011464848d18a4223429c9d39307ad3a2e2ed949e9b9f54947458dceaa5304ac0978586aa4f1a448d3552583e6373aa91cf3f0bfe3bd29cec33705514bf6134839f24553e1e273939c9ee714fc97e4f0b86920bea3cdcf9507ba1e6a784cf091dce3cc415e8efe9e133c2416582c11ddd3c2676e82c51da93c0e7818f091ee2180c7c34f039ee63c0c2fd8f0a9ee717fc2fe8f729b9f373c0f68dc09d1707c4745552183e607c4749551f95ee2a841438a9097770a041418bba960b2c145bb8281162d2c161428283160954761618de6a9ff00f4a7f551b859e01eaa8cc03d00e94c0e0cf9302aa2f0ae415a83952031545601c80a0aa27049c0b85511824e072aa87d26505e5448611783cd2241543627a92ccaa170654a84c53f1341541e2b581e4aa0b103421e5503a4ca3fda85fd0bf06a9540630586d49caf085472b54ff859201caa7ec2c70bfe) (ReplayFast.packedGroup 6 0x1abc6d954ed9f6e36baa6bc6a31b6551b6030811501e550566d8853b282951961de81eb03c550566d88a970f7a4ca40c580f50892003c0048da700ea0e4c1c790731b4249546d453b3842a0cb43fa534581220ccc8305329a6524d1499ac1a91b4d43ae19583311b4a43ac6d15329834e4ca46d793351b520e6c1d193b31b56139c6af834f1b694ece2088fb6a65306ac03184d909ae13746d58dad1b6a026c20794e31fa64ca4375862300fa51b29a2c4d51a5a06fc1c9839707160e3c6d08da9268a4cd41638daf1b66136426e8dab1b6a183ca17535fa47a136426d8dab1a6236c29a2cd2d03160e0406384d5037e0e5c1c5838f1b524cd46d784d908e636ac03d942f0e2217e49a253359b3a4cd408e81171b4a34b40df83f9072636841618abd9586153c55e533582fa018c0c583810c1a34b40df8393072e0e2c6d093351b56104423c9154a68b40f49ce5335818e034c26a846d09be139c6d68db5013603cc1a483431b46369413182c3054640bc03d532989aa026c26c84db09ba36ac6d88db5081e3f8403f916ca6470afc97dcda707263682910d0d524414bd66d392d587263662957c6a31b6949c62df8db0a4af112c2ff8db294f3119402f8da502120b2401e80770e2240f49388da1065609746f082a31b6a0e0427e84f71b6236b492b8221043a29e46cc527188ca369408482c9007a01dc38c87870e221ef493885f924f636d427e84f71b6236b429d94c2a4f736941648109065e49ac1ab82ff1b4549c68698dad09ee169c6da5235822648f46968465059200f4461519b831236628c8d191003e11f404251939c1e36ba8c8c0df08fa00cc7f0511b9fc2037c0424d5f89ca357c6d84739844e1ce2461c10300ed096602582591b4d205617f911a8e4b38446d082690212205482f87f109ce017c2d385f924d649846d1834b24c636a410f8d99056e19361c98da68b4f11a4273882521a6113c3268dad0b4e1c946d847758cbe48643ba87af118545f603c82c7059a36849c58d9ea2870cd4957513389ea105286ed4e9218f0e346d3424fa7a60ef41e68d9b24524b1c81f92351b62062ca7681eb049e3672838c47d10153fde02e872f05321f3c00a849e9eeb02449914ed39b46420c6cd4e659eda36c272fc2a9209640f400195469013045c40484630ae1202619c84e70c0638c46f788089c630b1415e82c31b66367c6968e111f8e36ba708cde11a5a369c8808e0f8b8a36726f7c60309ce417c3b1844b002a4b726f0c10906720b0c2348f869ba3132ca7a4dcf845636c26e6c6a11b65357e26f84d91b5a36bc04d90c68d0f17f4162875f0ed21ebc34386590cbe36b46af8fea8d0f17f419586869b2317f4162832b1ace0244047800d1b46366c8a182a5079a0d1c17e876905ee1ebc32c86889acf0cac02e8299211240a412d82630fe20bf46d1868924263fdc32c83c914d523be2fe8d5d11dd357e10780d1265214046b3923d1b3a084410b8d5e9acf13cc03385fd058a0cac9188da30ebe1da43d786890cb2132c7cc4d658446086c6afcdb10b02366a6aec003001a46426adc09309ae43926a9c13525e534c611584f90b6934be6cc923f21b9314625e8c511b52086c9d78d9a98a313d406180cf041e51741f986590cd60ef42848da323261f6a392d3af1b36086c10c8da91b320d2c1cf935e8c9b003c197810909b2017c39787250f5e19343454b31a4d6368a326c599080a345468b867b28290d66197810909b2017c2338b310c9a4ecc16782c5059634b46d38da11b3e44048228d9d1b5208541ac92170806003c202872f0e4a36b43d785bf097a466c6d88659176d0d66598864d27660b2c6cf82cf1a5a369c8808d9d058a36848228da9042a0424197835905fa136402f87c520be1fc4830919b012219647fa8da28c9b193416782c5059634b46d38da11b3e44048228d9d07f236a2326c32f0bf6119c26c864d089e435c3e2464d865e17ec26c864d10132054346464d8bf6119c404854f0c992cc62fd832f09b24d143bf4abf830e2a5e6d38a85835611b46964a79a42a366a507d1971b660b046cf917d1b4d23e630680892076120c00e8dab11f20602306c1ab1b4d181e306860693af11ec99a499f815a08324c8c56313ad26264cf855b134d2616340867f1699260e6e78e1092f72fe462d83dd184925c65988b1b07ba2c8a4b7ce630b7639924b6cd53032e397a4aed45716e1255607f907092a331245228149170525361e082de928f064c0ba494381fa130426b87230141250627d93c10c4600cc2304937842614fc0ba492d812255d2491c01f0179241627487f49203015c22048f9870236220b1c05502c523be19c82c721c9237627d84608e471c8c28448d789d24122461c3352465230634894d6915b41449858013089122964528ee71dfe0afc6c048a5914a0b1c1608d5e914b3b541668d6891434e1ca748e8a913f0f5c11783d09137226c44f8d31058a34ba44fc2c7059e378244dcdef2a3a34ca44bc98528c9224e96a92fb1ab122362cb859b141d21d697a88751a7a0b0c7184875aae60b1469b48719aca21d476988711aca21d47698d5c91032fac60d83dd189521ee60f8bf507ba314243bca97150a2afa43acd6505960b341608d6690e30b146ad486d8d060c4242fc67f1665213e08a880b809602123f2d2050871)) (q (ReplayFast.packedGroup 6 0x367c01e8059041e03fc03990470e321e1c88e8da521621a8c6d88db3046a08e46cc50b189ca25046d550559b3e0b3416494d68fdf1fbc3e15049a47e067c1138d9c928f251c6d24185872606124a6c541089d235e342838101b603b415994e9057209a46d18d9f01220cd44a688d72b8a34b24a6c38129d2368c19a809101da0acc1348d9f003e0ae410780db129a02148c884631b56139c29f88ad020e568a4a6cd2d047241246d984e70c2e36aa3c1c2391b6634b407f8da9041e03b402c878307024e2ca7482b91b3e368c30b8611059236ac6da8da509ce4d14839951908d2251e3578dae8f0708e46d98d2d01fe36a407787831b3e0b246d28da70d4636d44a38dab0c2e4e0a4a3c20f0676139c4a385411b6208c46cd9229011e41324a3d30b20aa02440078da308a217e49354783847236cc20ac269244508e669680ff1b5203b407380e1047236d43c18415059a367c6d38269271649a4ae4839507120e042fc861b1b561b5423795c11b6208c46cd83af0e7e3f743e38717244201d42958009104a112c6d784df245910563c182391b6a34b407f8da9041e03bc0768059128e0e048108d9f007a21f415994e900e617e4310862304b6368c3889073203236ac19993450eda46d42728dad1b6210541188659129a366a4a3cd2d01fe083c8588d9f007a43340398d9b0e2208c439a8db10a7a251a858c2391b6a34b407f8da92b9236ac23795c100f636c438882310e6a41661d78d9a8f0708e46da8d2d01fe36a410780ed1b4a0cb41fc82cf07ca0e0489c905887cb34b41678da907f20cb407f938b1b3e00f485f82fd05fe368c1388f9b1f260bd46d585f90cd646d46d642399a5a03fc6d4820f01da44bc11c8da5059e0f9482d83810f064e2c83994ff1b3d08e669680ff0472366c1188db1225e36a407680e701c242c41668d9f1b4e09a49c595c124d20e541c48dab0c3a1b5409c9220a16336c427490b1070240846cf95cda092572ea7480911b4542c66d48db109d203fc10790590fe241fc2fc9269115641246cf43e581fe0fe416790b107c95726076862324c1570607f820f08de150427287c123460cec1968daf1b6a1aa46d24239a25e083c696808f047236ac2fd84e708de1c0cae482cd04d2367a11cc23b02ce070411c808f225e03bc3428d2d2b9600cc13a826904e2367c23082cd0c4a412480c84e32b8236b2ae5d12f1a5a572426e84e31b5e36b420780ef08f23f82ae4c127011e083c0768728a25f03bc06d80ed01ce34b4062833506760cbc6d18da91b4a09c49508233045e36746cc8d9b032644bc6cf803d059a4334974c381056544be81083eb248d1a1e033815d01e648c41a583411b4636846d2809104c644bc080868725d1571e19c84d50d19235e11482371b3a235c6d855c5803e0214ae2847d1b55571600f808508c640ec1388da31b6a0cd4157802f005617e427395c5089e571cadd8d98ab8f1f0c7ee818b04b23674109930b02e2041408392291b4a36bc117850f21bd571601795bb2b6d570e6cc85411b620abc1a5823707e957063388414ab7f188c46e55bd866a36d41948da52b22562aaddc233031156e60ae95b31b5256d486ed0dd1b4556ce196833b2b6556d619483352b6736946da811d09e2437aa55c38100d2017c26c81032b661c4483987bd207a56d4a558d99236636841c6926b1b5256c46d151b388de0b1c2ff91b2a95701a4ad987110f7a56d4280846f0c6611141c98da1091a0b1ca5555b388d2040c0c5951b00f654646d282c71b3e36841349021072656cc6cc55b589b234b42fc8469089e56d4adbc53f1b3156d60d48e0eab67040c19f846702ba01940c584d907020e341ca8389056a36a42fc821f2b66367ca8c87110f7a1cd4412801302dd56ce10f922100ae0a3c0908315125a368aad8c21f268956be7de825923250616159802f030956b646182cd1b3e369c1c99020ab5701941ce86d521aa04d47cb852cab53120c6d955a7880a112aad2c04b2075568e7de8daeab43118c22f54d7a9ae3692897c15d0bfe17f46d5912f1b69435e2fc83451b460cfc6d2834d1b6a016c19390d724c5567e1a28da301220cfc6d2834d1b6a016c193810909ba1cb2acec3c10399566e10f805b07063c4c830906f0ec600441554f13801600347894fe782120c9c1a583471b42368c7088e311b3e1d7c7f38814ab330aac39d92c2ab2f36641cf8da8ab235644aba8d2cab23188c6d586111b6603d401e846f059a01dc38c95910f0e3694acac32905fe0d5aa38c39f031204cca3855918232367408e9572a05f40bc03b558b823a36bcac780f5022a34b408e8daf02323674ac58da101ba56546d595910569565608c8d9d022a34b408e8daf01ea037c06d91a30a82564e2da8db0ab2300cc06f8460ab1f135c26c958d9b5a538c6d5558b8122064c1098331057e461c82493130702136c26e8da91b624eb46da55898316064c8cdc1811b31426e19482ff21fe426a70fc541233529e6110821d042e36646cd8d9d1c3e29e469655878f7a431c7cd8f931b5617e4308844f08de36caac2c46301ea36bc91e811708fe36746968db3033e546aac1c4dd1b5d55fe11b85b4aafb369c8228d9eaaeb044c6ce81172ae717146d755618cb20beaa99c013002a05c439d82a4aa3b1f0c3e28fdd205a05c400882a4a9eb) (q (ReplayFast.packedGroup 6 0x4132505c1851b5e07ec0738da1011e032c6cd822d045e08c46cc8da91b6214f4acd4905880e4542226c1851b5e07ec0738da1041e09641138225045234b46cc8d9b245236a404783370706412482642a19b4a0a769578db283f7040c083844c82ff06146d7817f1a5a0964707417f83f6039c6d0833705420a746d48eb720b205fa0fdc5f903f636ac0738da101de41248c28db3058e2ac40018a0a906701d4004844a83f706146d781fb1b32089c6ce8783846a49c211ccda9046e49c20fdc1851b5e13640738da10a7e07ec6ce8259044a08a46968d9b1b52040c6c641fbaae6061685f81851b6612140fd84591b5507ee0fd8da9045e366c04782371b6208cc6cc8eb7030a36cc0738da1041e13942a08cef0f0507ee0c28db30f0607ec6cc82271b3a03fc1168d9b011e08d46d881851b66039c6d082c301ce368419b805d041e1a8482d8db5120a1dfa0fdd04901ce36840c28db303f60b0c3c141fb81ce36840c28db3041e4c4c0808782830b039c6d082c7047203fc6ce8227044a08a46cc8d9b1b520e0c824818521461cf47ee8007205a1c5c0fd85f9273908e641980e71b420b1c1078dcf1b5617fc23794e1066e36a475b823920b340c403d4dcfa092373a75bc229046636740c98d989b9f2acc6d6809310662ac60738da1058e2ac46d8847700f61c44839873524aa36a4119822f1b32366c29e9229297d2ace23c8fd2941741240738da100ba083c823808f1b3608b41178a0a91df0b1c19c88ee9507499417d483381ce368416380c7156236c42708dad1066118c265942090672a0c6da80c7156236c42728dab10661c44824807a9563039c6d0820f046a08dc1158d99156236a2541c0c701a6039c6d0820f09d236c411a8237141734bc6d44833a07a1d0439a80d301ce368450585f90ebe0a941548da304b600445418d99070636a411482371b3a36c429e88329507083c07780ed045a08d46cd8db109c236b4207866b05f612ec1de91769417031c0738da1041e2a0c6d48a0b1b6208d41158d9915634dec6ce4a83846e36c4505c4e129c636b246bc105020211366ce82591a5908e61078233045e08dc6cc9229267e36c20fdc07300f2040c2378daf0b6236aa0c2c227044a366481f8d9a82ff08a4119822f1b3a41646cc40e783f6039c696864d1565039e0fd80ed01ce062c0c28da681cf039c0fd82271b3a03fc02c82351b6208cc6d48239041e03b4039871920e61e1c0bf82b329d209a46d18d9f223a4d146d284e909b636d4182c6a91b5d05fe32681fa81cf07ec07680e701c200f46cf8269056a0acc375839d02fe48820fdc2391b320c146da95af1a5a113482488d703f51ede8638da88d47185c15a444d9b3208e410780ed1a5a41240fd80ff2162494c7ee871700f601cc23b846d007a36cc6d592d71b3d0c166cc823901b603b435182b3089a4f041c08dab0f6e34b40c98d9d044a08ac1148d9b245236c46d4830522811ede0c595a48d4756bc69687b71b3a1a8c6e747b79a5a366411d8193036e3ada351c2691b3e00f41388da3012209cc11c820f1b3a08941148d9b07b236a41e083330f6e1a8c3548db31b5e11d408184db219d1ede6d18d9f1b4a0c7c17f8a82860b1cdc39f904f0f8e0c1412d826904e2367c6d182d905fa0bfc7ff8da4860b0ad49e085f90c2236ac6d984e508de25320fdcd9d045236a41158db1044a366c11c80ed03f60ad4159844d0bf20e046da903f0e7a1fc483f41fb9b3a08a46d482251b3608e407780ed01ce038468a8d1704e609a41388d9f1b460f641e089ab19f6282c558859b03f61d4c3a886fb0f6e0c1454193f9063d42c6696823901da412429e853f1b6236ac118822b216225046cd8d9d1b6636d407f92d711ae433401e8d9e956708e407682b329d209cc8c88da31b5643746cc853f244608dc1188da91b360f641e08ab2a4470964897cd9d0b7a36c286ecda3046608b411a8da91b360f646d883c10a762aca306c60d207508e6ad78d2d209208e282ac73f0f8e113a3c1c6af1b4908e610780ed1a5a08e46d990dd24c249ac15c8d9f20aa368c1c082c9264636d404883351b4a36646d3838d0d5e1e0c6d78d9d2b1e040c11292292099437611c8db31a5a016410785f90c22185c6da8dab09ce43746cc8233045a089c6d48d9b1b3a0cec04780ff0e59437611c8db30c2236d430b8dab09ce34b489c90dd1b6208dc115912ea2730ed46d3512f8f06367286ecdab0a8236d42fc820f070205d439f87c7129a1144037800f0026413419d833521ba36a211ccd2d041e03b485882cd059e36c46cf8da71b4a4e2c9308393071a0e241c083951b3236a411c8d9d044a3ffc6cd9229062a40fc7458da30e6e1cf41e087430f564b1c0e692c51b5a15ac2898db4a16308d411b822b1b3208e46ce444d81da0ad43088db3278236ac15983810bf2083c23590b102fa366429f81750e7e3f743e38717089a113c00484d900f236bc85fcfbd1a5942c607682b50c2236cc06d90b1217e36c411a822b1b323674ad28238a17f4f046d5853b135d42c611982371b3236c429e89ae9d6f34b410782691b3e00f482a8eb71b5208a4119822f046e36746cc92291b6203fc29e8073206205c275bcd2d04d241541388da304e60f6c8588d9d044a366c1ec8eb6a16309c46d1833307b634b413490550122) (ReplayFast.packedGroup 6 0x32c10d90dd1b4201744bc872f0f9e101434e80e70cb23dbc24f511f8a1616ac0988d9b011e032c10d90dd1b4201740188133026a25e439787cf0f0a410c1ed8121005e36c488f8dad0ade4b1c1e08da3255e196424f84051065447e6cd91090b0e12ea884c05d0cb219ac9418da292f31dc46d884e5106723746d547858a1616ac0988d9b043643746d0805d011e04d409980cb01aa1e1426c84d71b5636b420994e28f0b00c409981350a161c5c0988d9b0436023c06590dd1b4201742d580d50052008c07384d501e620cc6d887851b5e48f487c81171b3a369488f8d2c9067136c2728daf1b56047420992d92b0a36922d5c0230052039c07a81fb01e613c46d7450b8262366c86e8da1004600a40738db50a1603d40fd80f31b5e13b427784eb1b5636c46d6856f0a7616aa3f7c659255e368a2d5d25d0fde16aa285cdb512f204c46cd808f0196086c86e8da100ba3fac84487f1205a00c44198db10a16180c2fe8dab1b6611ec22e450b87b643746d081330262032c01780e7221219649578da325760e04285818690673fac018915f1b56369c86e8da10c0601740988d9b011e032c10d906120e6417c98594f1031606ac54288331a594c2e86e8da10c0601740988d9b011e032c10d9089205a0f6c09a8133003a00bc1c0839725760aac82586d51b46097471892e31b3e36942ea9539248d3fae27384e32b1925e66da90dd1b42017409880e70bf23fac37581870a1625e426a84e92b2525e632c85f91b6a366c10d808f019625e23b8c0e70b69142e0988d9b04360f6c86e8da100ba04cc065802f255e368c13183c10ee20b6416f8da705fa197c0d58dad1a5a142c7ba82bf2376367a7f5c5f91b6a04c46cd821b07b643746d0805d026a04cc065801d005e1b542ed85d3255e368c1ec826307821dc416c82df05fa197c6d6850b1eea0a4c6cf82831849142e01880230052039c26a84dd09ce12d46d78dab0a1645523b8c08f019604843b8904f20861c9c0e684e709c615ac6d58feb1b594abe1e982faa1bb193486e46258c3a189436a5257893e0ef4ab043f781ce062c0c340cb864e00bc06583f70565494e6d7923d023a045c6ce8da51a5a064c237951a87ef4abc6da92571b560fdc06580d3024200a4073838106de4c2c2fc86110d3623dc6d981350a5636642db8db1228246b439f8dad0f8e19ac4a68da308ce494c6d7530b81960c9c96bc02f05694abe0658327005e0acc19d92af1b51495e06592570f6e032c018833b2b7e36d2957d0c70195495e065832721bb00bc15943f781960c9c01782b301960fdc6da833b0f6d3f7e7ef817687ef032c1938121005e495c27884fb09fa13dc6d78dab1b6236b41fb82bb0702119486e8d990a8245047efcfdf2985437601780cb064e0fdc15d8131026a0e941cf8da927e64372870c36f02620e7c1e943f7a4ae13ec6d584f71b5a101427e8db109e236bc06580d3024200c400e8023005217e43088db308ce112c3df874307ee0ef47fe92c711ee04e46cd43f7a4ae17e427b8dad09fa36c427d8dab01960c9c090802f01ce0bec6d183331b520fdc870838124e346b46cc525781960c9c0118029005e039c079925705f6368c1998da9056a5644abe525780520c9c01180cb006200740178ffd24ae0ad447bc61b11ed495e01883bd01960c9c09080e7026a14ac09c8d990976366c6d6869d0bf2188c6d590f1019b16dc6d840cb864e008c014802f01ce368419583311b4a368c06580cd21c60bd2066cda1066e36a406580cd2afe36c23a5c52b0b6d03366d083311b460ce46da866b1b5a196419b8da9019a0f346cd83bd065636940738029064e032ca368d2d0046493c6ce80d3024200c42b792c70e8a1d2c83987cf093e00242028dab18ca118c6e740cd9b42039c19b8da9066247946d140cb9b420cdc6d4832701ce0fcc19c8db509ee36b427d8dab080a13f46d8802321d636bc1988da30656369419b8da901a6033406581210062007401483bd1ffa0f346cd856f258e1d143a5905f0f9e127c32c8d931b3e0974380803d1a5a465c2329256a1d70ce46da80e709e243aa929d5b506623682914c221043a085c6cc8d9b1b3a04c407393350305488e019846109f246462dd8db08f5f17f419c82c7054a1da43d795c6a2ef197c6d15151867215043019598a23b137427384e31b5e36ac6d6809b106943761998da2a147087c839805b03f64d146d187110f7a002c00987f5066e3684ad78d2d24d617e431188251b552cc610f805b03f6064c85890bf0e2241cc3de873502de002c00990a31b6a25046d584d9104a4d142fc8b30a17f07ec86a807508c611a423a8dab1b66185c22e50b1843e016c0fd80030012001401e816f1b3e1cfc82992690f8e17e44128dab0c4636d4851c4dd0676418283fc2c3297541ee0c58256a0930d3c814c0e707e93ade1a1907a9b9f03fc0cf80749563111434286af0c55282e3b4903d0f8e1c44225800900f1206640c8da68f0749ac15a8da304b6113619a94788473024417f9028830b4c2c224417fa05a4aea073c17f1a5a039c23180db101505fe073818508e636ba073c1851b5e039c26d8db10456383a073c1851b5e11346ce8239030a36bc0fd817f089a367407387831b31039e0738da100ba06146d781fb1416083c19b90610ec60e0c1558011032a)))) (q (q (ReplayFast.packedGroup 6 0xb7a343c2590902464a30ec46301961874163847b1b65187630e80768c4b0b0c83f861d800e0a8a309c06d1b32184c11087711b61184e0368d99024205bc1ecc3d9247e34b2306c6230d6518261638d5d20950f6612c81951b390b7e0368d9900b6032c090803107b20d0c19f8341067a36d46d08da91b46087c04882df20c207ec6d78fe108fe36cc2fe92bb205a120439e8d2d247e46521f3c73b25750f660368d990196048401880230052039c079883528da03d408c8daf1a5a36740c9821302de41347ee808f00061c5c6cd8075026e04e423184750c2636ca16cc09100da36640658121005200bc073821f05b236941ec8da1067e0f9c86f946d023234b46ce81930b524134303d11d1b6a188c15a45a9867e142e01792e887cf0b646d283d91b420cfc0368d99043e024402d80cb005e135427c84f309f603548448db11b5a36d43d487f10cbe4b141c0868f0bf20aea1ecc06d1b32087c048805b01960e0c1ec84d509f213ec06a8db11b6a1ea496242d980da366410f809100b6032c01882d91b360f9c6d6850b1b420e0c2d482df0f4e41841f184d709c236746d78db12756075c7dd45a989aa13e427d92631b6216a46da450b85b2366c09c813700da366410f805b005e189428580f109aa13e427d82bb24c636c46da83810b531eac962450b85b2366c09b81390c4a26aa1f3c2d91b3604e409b803109e60f9c41c8da087cf13cc1ecc06d1b32087c065803107060b7c3d383e685bf1d8c89b92ba85b304840368d99043e0b640e680cb012215ac1ec82df1b420e0c2d48db1006211842fc92bb0eca34c43d483e31b390f6627c84f31b6215bc6d642df819601b46cc821f00b60b4c16f92630fe200c41ec8db5135617e430e922f1b5a197c34443f787020ada16fc03109aa0b7c1ecc62308c10b7e26a8db509c6531c6d642d980da366410f809100b6032c3a2904320e603540c38da105b20d346da84dd1b5e16c41a68db509ba36bc26a806d0062185c6d98fb71fc234b4231923f2a350b6626a8031004600a407380f308c2188c6da84dd2b0a3f820c3c7490f561dcc3a2876304c60e0c16c82a306a6449a036c03100da36d41ec8833003a142c06e806d1b6a0d0c6d2834d1b420fdc1a78da911ae032c6d386071a5a061c0c58a85035201ec38a8d9c830f142c0368db5069a368416f83491b46007406e83431b4a0fdc815838101ce061a303c1ab20750fde161860d1a590b7e285806d1b6a0d346d0805d0262366c1a78da90692368c1e082630686369446b8f8701e2023c065812100621d843b1904f0e86418416f81cd09be196434343d98a1601b46da834d1b420d246d182630686369446b834f1b5203c40988d9b026a04cc06585f90826181c6d58db3058a447c3b382a480db3e1c28581311b36023c09a813301960fdc6d2833d067e368c6d088f90ec201b42fc875f141e34b41638db307b218246d543d99b420174273872703f62ac46d7406d91f21d8428583f71b4a0cfc6d0805d0262366c1a08da9067a368c1e0826302660f647c3808f01963fac3938def1b56180c96e8a0f1b4e34b407f806d1b3a06a44e54def8a1603c44d5c03108c123e60988d9b0a160fdc6d283411b520cf46d183c1067e36841318f8701e2032c0908031209e1d0c16f81cd0cb2197c343c56b097636b21fbc50b01e204d409980310d0e36841fb8dab1073189423043f78d0e368446b88391a5a139c0178133026a23e46d381311b36142c1a58da9068a368c1e0813307b23e1c04780cb005e0e4c15b85f907ee1c0c54289aa91f30b3c6d98da707260adc30a95009073142c06e801d0c191a1e28580dd003a1a1c1618e31058a34b46d588391b651a1e46b8f870a1603c40988d9b011e032c01886871b6213a447c8d2d101236ac6f785f90bfa56a422d4def84b2367402e88d721121e1c7ba8da3068e416c6d4480991ae180c98e8d9f1c2220246d74abf80f6118c7f046878d0e13742738daf298236aa343c05d11ae3e1c28581311b36023c09a8133019600c48448787205a1a1c6d488f91a5a096482d8d9c91f33e1c02e81311b36023c06590610a1603c401880e711f236ac3018def20960e0455f48f988c23f842fc846321c91a1e46b80f101ba039c1a38d911b4636cc13188f925ba34b43438daa9f0f142c07880dd0262366c09a8133019600c401180290186034410e8211043636c46ce8da922da0964927834b1b6a34b46d28da105861a1c6d5846d1f0d1a1e07386871b6618242304ff788ca3e1c696450b8a1636a407383f512f30e3c6d347ef858e53d23c2c4d5024200bc27d84fd09ee36ac6d88dad0ade4b1c20292568a1743746d0805d0262366c04781330196048401783db0436142c2d58785208625e426a84fb09fa13dc3978dab1b6236b43e7856f258e10141e087ef093d25e63c290430a1616ac0988d9b04360f6c86e8da1011e04d409980cb005200bc07389790bf2104c3038dab1b66442488f8da3255e16d432c866b1b6236b4272856f1fed447e10d80cb024200c413183c11eea1d7c0e684df0ec215ac6d6904f0976196416f510981ce0b141638da528da34b24bcc7852086142c2d581311b36086c1ed90dd1b4204cc0908031005e25e488f92831b5a44249578fd11b4615acace52838062142c88f88dd1b5616ac0988d9b011e) (q (ReplayFast.packedGroup 6 0x36a206ac06d1b32088416c8dab0a82032c09088d701aa34b412c8d9d06b636d413283c1832a4142132c02f0122024c6d18dad04ca19ac785435b91ae01b46cc822105b236ac2a080cb05a3180c71880cc84cb01c46cd82d91b5601b46cc8121077a0f346d48383228244641f140d591ae01b46cc822105b236ac2a080711b36032c018802f058603343018db501aa02440498da31b5a0d240c3c4f70cd60bec0f084ba81ab01b46cc80cb0442369c16c8dab0a820484828932d20dd03368df94df08a101c606680711b6a03546d0806d1b32086404782d91b56032c09080230052039c1a185ab030e03cca368119023a34b46ce8daf03261364956904d1b620e0438a418780e236d40368d990432023c16c8dab00b6032c26a84f709fa13c43978dad1b6236bc3e384050a82119422440cd80da366406a8da1030e0e0c6d483811b4a033481441879b4a033406a8da105b236ac0368d99004600a407381871b52099426a84d91abe03cc91e8d2d105a3672132cda511ae01c46da806d1b32086404782d91b56032c09080e720de15046d881cd89fa16d20c3c0cd11ae01c46da80d51b4201b46cc8219011e0b646d5805b0196008c014802f01ce061c3938d8d0a1614f43a187cb0a82368c1de8db10f0a0bec07986590cd636b4202849f0ad63f920c3c2d91b5601b46cc80230052039c26a84d901e636bc08b923d1a5a4cbc6ce40cd91ae01c46da80d51b4201b46cc821905b236ac065812101ce03c41a783491b52368c1c183c1030e142c0e684e50ad60332038c0d51b4201b46cc8219011e0b646d580cb0c06139c03882d11b4a235c40482651a5a0e0c1ad8da885a301c407882d91b5603546d0806d1b32086409080e7067a0d046d18da904c60f041c191511b1236c43b087431ede0732038c2d91b5603546d0860300da366409080230052039c03882d101ea07ec1fb80f31b5e0e0c27784eb1b5236c46d690ff21e10b460368d9901aa368413283831b5201c4814426585b216dc6d5407185b236ac27380d51b42180c03681c11b320864047805b01960484011802901ce345468b838106de04ec28d83f721121cbc826906f209640b43e385410a8638c41558db11b4a005412e826521f2112c3b58daf00e2119c16843f785b236ac0368d990242008c01480e701ea07ec0798daf09de13ac6d891ad1b59035601780d507ee235c9ad8da487ef070406a8613005e1cec1a2834b067e368c6d48da507ee142a39dc0d525ad184e16c8dab00da008c014802f01ce135427384e51b6a36c41a682bb01e60dbc09d852b1fc9035601780d506960f9686382b281ab03546d983e503f6235c4a343e59b5203546d9860b0c220f9416c8dab1b6a16de273806d1b32086404780cb024214fc837453d80da366404782190242032c826818b00b61c9c3a191a5039236740f582528a1701b46cc808f04320484065904d0316016c393874322ea0f040f591a504a636721f2c2d91b5636d4273806d1b320864047805b01960484018802f01ce0e042d48da511ae0acca74872701e2368c3a183c1039a15ac33884bb1b5a4b1c06640d583820b646d5806d1b32008c01480e70c6614f41a685ab01aa135426c80f31b5e48f4929811d022e36743888da51a5a1cd41d7819307020f9206ac06d05b20704319853d069a16ac30d8d990432023c6d5805b01960484018801d004600a401780e701aa3f7428591411b6213f42db852b25e60aca29eccd52ae2189c367813a85bf13b46d742d98e7634b430985f905be0e040368d99019600c4011802905b236841c18da90a7a030c1108213043205a46d88d9d1b3613e4841924f1b46369413182c3054a40f43888abe8a7b01b46cc82df05b236841c18da90e7634b429e86130bf20e0406580e707ea0d6e1a083471b4a368c46b82c31ee90b6639d8d2d0a7a184c16f838100da366402d802f0c2e423ca7482b31b6636946d1834b11ae0b3c6d4821f05b2498c1ee878706b51cee30985f905be0e040368d99005e09646ce82130e8a36a41c18da10e760acc240959f1b5d1d1639d806d1b3209646ce82130a7a184c011802901ce115c24084832aea36bc6d980f303f60d3c1a0834b1b6a36946c88da08e7700c400e911a8a7b14f439d8da88a7b14f469680d10c2617e416f838100da3664018802f07063684159959f29d91cee29e8d2d09aa00c4011802901ce55d4079834f1b6a3edcac1453d80da1cec91f853c8e77135430982df070200a401780e70e7603743a28db3059e0b1c6d290df1b411d1630b860f1b4236d416184dd1b4a1fbc6d7473b81ce0acc6d082c7058636cc6d2860f223a36d229ec53d018e13540188abe8e2b0e0c9d68da88a7b135409080d100da3664388873502e2039c29e95928d1f01b46cc80230052039c34746138062184c230468fa2de04746d490df07063682343c3cd1b45184e0368d990196048426a84f909e613b46d88dad1b5e088404981fb0c260f64828461d832636721ecc3d91b31184e0368d9909f214f46d842df80da3664065812105be135427c84f309da36c46d68daf0442024c0fd853d20dd0b7e0188fe100da118c3098fdd0e2e1a1c696861d1b420b7c6d2923f11ae546c303d4cb1b650b7e01780e705be0cfc303461d8d0e34b43098fdd0e2e1cf481684630196189430e8da5018e) (ReplayFast.packedGroup 6 0x88cacb43c1878246421f1d2230d450f0627c913a86b7039c86f82d9a70e04646ce811d1b5e09966d3838107260e341ca83891b322cc46d4425985860cac46b801501ce41cc3b1807b0c4a062c91f83810301093e6cc821f1a5d05fe2369045270236a41c98d99247e14fc10f88ac82d7101c4eb40c781fe093c6ce406982ba235c6d281fb1b5e039c0348177106a36ac6cc853f02fe36640ae88d71b4a07ec6d780e700d205dc41a8dab08de031c06180c502d636c487c84ef00ca368488485ff2a665474225416b82fe36640ae88d71b4a07ec6d780e700d205dc41a8dab08de031c061825902d6253403285ff1b41096623787c30f8e3f7438d817526820e04002917c82ff03fc6ce81fb1b5e039c0bf41779a5a235c6d280c7002a039c1a1833f067a36d46d08da30bfa0b1c3af81771b5611bc505818b030648fa0bbcd2d01fe36740bb824fa66a061e00a80e7030505de07f8d9d03f636bc0738d9902ee05fe0c5906882ef235c6d2833f1b420d046d48383058e0d0c6da85fd067a368c3af903d0e221d947ee81fb1b5e030c0b7800500f2118c22c416b81ce03d40fd8daf02ba235c6d28eb71b6a20d40798dab09d6032c2028dac81ab0cfc1f240cd81aa03346d140d58e821cd42718685091e0264a74926b07020e341cf91a701aa366407a824e822b0c9490940d5869601943de809301ce17e430b860b0c2a36ac02f84050fea112ca388d99108a084c6d88d9d08ca46bc6d740cd86961f243b684e30cbe033490c8d9f01aa4982066c4e30cbe1f246d280cd01ab17e434440cd86961db493093870f06367c1cf82fd1b32562c1b040cb88de485a038c023225d01b608e8eb680370054015801b005a026c0ae8dad1b66137c6d5860f08fe4b6a011c0e709aa16d200ac2d91b5601c46cd801509ca137c6d893af1b5900560388d9b00da36640658121004600a407380d51b620f8c0bb80cd1b6a061c27e80f3002a36bc91e9113022e36746d28d2d03264d2a00ac015022a367200ac17f02ee03346da818701aa36c413283e302d6368416c8dab00da366402d80cb004600a412c91cf08ca34b46d29147002a1f143e3902d0e3618940b4807a802b0b646d5816b1b4211940148023019a36d406a8db1239e36940bf82591a5a4de42fc806d1b32032c02d83e302ee09940c3914709fa01c46cd8031298611246d680150b023144259417f819a36d40b58da101aa36c40118029022a367412c91cf1a5a0b0c6d2411582ee03346da818701aa36c413283e300da3664065812104260f02066c0d51b6205dc13283e300e2366c16c8dab00da36640658121003a008c01480e702fe36948898daf019a367410991a31a5a51b408a84f5207636b40c5809320a10336066817701aa36c401180711b3605fc6d291131b5e0f8c0b58da101960b646d586030052096492584651a5a13d4a3f925b057e36b43e28d9f0fe20c548bb8688819b05dc06a8db1004601c46cd817f1b4a444c6d782d91b5605ac6d0860304ca0f8c0368d99019603341098d9d04b23fda0bfc2d91b5605ac6d0860301aa36c40bb826507c601b46cc80cb004600a471880cd0426367412c91af1a5a37846d7417787c605ac6d082d91b5601b46cc80cb06b605dc1f38db50c06566c6d48341068e36946d18e311fce1d7c6d787690f8e4974916417781e20f8c0b58da101aa36c416c8dab00da366409080c303f6235c6d78da50d1e0d0c19e81771b6a368c39e860302fd0f9e1f1816b1b4201b46cc80cb02420d3c1a48da91b46087c1c190f286b70f8c0b58da101aa36c40388d9b00da366406581210b0236b4049835b07ce36d41a78da9043e43621f3c35b00e2366c06a8db10b0236b42b583e302d6368416c8dab00da366406586032b36497c6d4865f068e368a1adc0f107c603546d8806d1b32048406181fb11ae36bc6d2868f06860cf40bb8db51b461cdc3e5835a87c70b646d5806d2b6d05ae06a8db102d60d146d1834d1b6a0244065833f1b4a235c0368d9900b60d2c6d4821f0e5e1f3c1ad80f101ce16ba1adc0711b360b646d5856b0b023e3c6d6416b82d60d6c16c8dab00da3664090802f2b5e34b423492d70bf2113c3e18fdd05660e0495987b682d70d6c06a8db100e2366c16c8dab00da3664065802f07ce05acad78d2d032636741fb8dad07c61c1a1f3c3e72b5e34b21f3c06d1b3203546d882650196048401783e70e52087c6d4802f07c9127e27e909487ef13d47e543e781aa36c40388d9b01ce024c9848dac86b703546d8826500e2366c0368d99019604840118029005e039c6d791af09de36740798213022e34b40c985af0b0236b4049872884cb008c01480e701ea07ec07984ef1b5d035606a8da1005e09941ad88d71b4a0cfc1fb83e38bf20ad21adc2d91b5604840368d9904ca08842a080cb12ce41ba132c0d51b4216a46d288d7070201b46cc8221005e0adc86b82b281ab01b46cc80d507060f8c6d440d581aa369416c8dab04ca36d4301835b00da36641108541019604841fb8f1320dd0f8e06a8da505b236ac1328db50c060d6c073932086b70b646d5806d1b32048419e83411b4636a41c183e72281099606a8da5068609940c3c0711b3600c401780910126368c0c38dac84cb03546d283430b5601b46cc822105b236ac2a080cb024241bc1c083832092))) (q (ReplayFast.packedGroup 6 0x1640bf8db50c06139c16889870532412c3fa800702da551a0bfc0cd1b5e018c0638da12b5e34b41618dcd0bfe11bc4c3937920ba008e0118db0819b031c6d095af1a5a018c161832b09b2235c23486fd0bfe36cc6f0869f1b69031e03188d72b5e34b40668327069a0d146da8da3018e36bc26e82931b5611a411c8d9f0e4a05fc2fc868c82ff56bc696806311ae0334193834d1b6a0d146d180c71b5e0a4c6d584690472367c26e809102fe369a149c0cd01e2532c066834d00c6031c6374181806a107414a40c7819a018cad78d2d0302031c16784851b65031e193834d1b6a0d146d1834b1b520a4c23188d72b5e34b407382a705be1c443bf807b20b6062c06342df8f921a2a153c34d1b6a139c23c8daa847300f416480770e321e1caca4181819a0d146d1834d1b6a018c46b95af1a5a06046d982cf0472367c86182938cb2197c6e88dac847306046d98065002a09a4a69826900c656bc69682cf019a0d146d1834d1b6a038c03280151b5a197c02b8035080e10346d5867708de2b320c0c18121da36aa0c0c0cd068a368c048834b1b520d346da832700c6235cad78d2d00b2139c0c08dad1ba210242658fb90cb252f421e8d6500ae42246cf87732431060606683451b460d346da84e700c610543ba8d9e819b019403188d72b5e34b402c80e7047236bc82b8dad012606046d580cd09be101416782c91b9a367c6d38db524c241149c58393065e17e46d48d99043e418482f846d0895060611c8daf00ca039c27680f3005a05746d9861708fe4632066c2391b5e0194073848f019a36c427794c501e6368c0ae8dcd1b6a197c0ae8dcd0ce6229a066d5af1a5a11b426f8093047236bc032806311ae56bc69682931b6637346da832f019a1c0c86785f9007a49846cf40cdab5e34b400a80e707ca088c1108da91b3203340c08711031601ea149c0632b5e34b4073815d01e613c46da85fb065e48a4836423980ca018c1a895af1a5a039c1498db302ba0b3c23a80f3054e0f9c6d583591b6a08e427e84f7057636c46d6838107ca4bd42a08fdf298600143e3871b00f10a9e6d980630a020d44153860d1b550a9e2fc95af1a5a11d403188d701ce0d646da84fd09ee36c46d690d30f8e1c6c2df951b20f63672149c0632b5e34b41538dab09b20b7c2fc86111b6a0cbc18282930592367c392868c8527235cad78d2d00f200dc004803d104a367c3e285f504d21e1c87b8292860b56bc69687110f7a169a16fc2a71b56018c1a895af1a5a039c9308d9f007a0b2403c87190f0e49ec15a823925550a9e30b83e28513197c8a1406380c636920fdd3450ec64aea0c3d4e920420c8a074c2651b3901e623488c280c7018c3568db280d30afc12e803d11860a243ae871880c756bc696801501ce057403185f90a8601a46d0835b24d2182c6cf803d00f236ac2fd846f1b6a01dc27b84fd0e2236b46d887bd2986369c2a092d51c3d01e61e082de80d3018c0ae80e70bfa17fc6da8dab068644b2031d5af1a5a01e40328da1058e228cad78d2d00f201946d082c700d203a40314177854e00f4817406380c63664ad78d2d01ce142c42440e98dd6019c032863326fe018c1d6862b1b5656bc69694ab060901a603c806901d240a2034d5af1a5a01946d082c700ce36ac03180691b3218cc00a80e71b52516c19b821f0a7a4c4c26c818b2b1236bc063d0691b3901e60ae95af1a5a005403c82c7059a36846cf8da7204209a41ca8389244101e622c8db502ba56bc69680e700f2368406390e701e6368c0bb875f207a1c440c395af08ee34b203cc5a908b236d40ae86332b5e34b400a80e721be13543078dab2ae211bc0fd8daf09d613bcadc8dad1b62101406587c70e3612ec8108d9f007a16ac03c80690c27062c0c044bbab5e34b420280cb0f8e1c6c049846f02ba039c37583e509761c0c03c80ff03164d846ce41fb82ba00540fd85ab1b3e408413486eb2441183e27c8db1067e057407388350b7636ba2d4c15d2b5e34b407385a91b420d6c19f92691b3e182c2d58dab106a0f046d7460bab5e34b400a80ff00d220646ce45b7a0320ad22d5d5af1a5a11bc01e84d5002a039c8da80771b5a1c4427a87bd1b62113c4a692f51c3d16a622c8db502ba56bc69680e70672031c87380f31b4605dc3af903d0e2216a46d584e70a7916a6ad095af1a5a061e03d818b030e48fa063c33902ba56bc69680e701e21354063853d1b5620d427c84f31b5e36c46d684751ab61ebc10e822304c6366c6d48da3079a491c12e8d9e8a7b11bc37e40c7ab5e34b4063806888b30574ad78d2d01ce01b41a18daf01e607ec26a84fb09ee13f46d58dad1b62434c04987c520be40b429e8543236a00f46cf926908b236822a1d5af1a5a0b1c1668da124d2367a29ec0e702ba01b46d795af1a5a13dc6d684fb1b56434c3e3871b0f8a40b482f809309fa36c426a847503f60d0c22c8da10c4212ecad680751b32062c285d3610c3912eead78d2d002a001401e8d9f204209a49108381073a49c222cd5af1a5a039c92a91b3264236a20c2c0e70b7e564a007c4d904260654232853f030a003c4564185832a1194109853f030908e61a88db509fa36c402f81fb09aa09a41388d9f1b460ca411c83e514f10f9e6d288d709f613cc6da8dad056a09a41388d9f1b460b2c91d43e58442) (q (ReplayFast.packedGroup 6 0x8c6cc82131b3a48f407a95af1a5a11cc03d400780f2369400480231b32006c07a80df2b5e34b402c87f520c2411c67787110ec6001c03d82a508c6111c2fc845f1b5503360118d99003603d4ad78d2d0122023c0648da31b364d248194079801201ac0118d99003603d4ad78d2d0232367410990330702019c048808f1da5019e0118d99003604646ce8213023a36bc07a95af1a5a01643fa871100cd00260118d99003603d406f80dd01ae56bc69680590586442415f8da51b66367c08e81191b5e36740c98213019a1fd4830871120be01e40048005209a0a7c41289051b5501e600d80f52b5e34b4239807480d7008c6cc801b01ea037cad78d2d00b236a410f806b1b4a047408c8daf1b3a064c03c8da107064c4c16391871b6605b46cf407980463664ad78d2d003601ac6d281191b3a03a46d490211b3e573403bd5af1a5a40846cf803d00360b640118d99023236740c9811d1b5e087c07a8059059a423ca748db304e6368c30a934520e642fa035c0e92b5e34b403582c9058608e46cf82691b4101ae00d80f52b5e34b402c80231b3236a410f818320c21d8c82987f50eaa1c4406f80771b420e0c989904b0c4a0a4c2fc806b00f244ec6d5407781d256bc6968077007a367c153c2690036096606e82b280ef03a40118d991b52087cad78d2d00b2006c07a81830fea1c4406e801501ce411cac48d9d247a4e2c03b8d9e8307006c06c80150122024c6d18dad030654f46cf423980360374ad78d2d05860acc6d0418381d2008c6cc8da92b5e34b416481831b420e0c4474183ab9603a60118d991b52087c00d80f501b256bc69680150702060c6d082590122024c0058da31b5a09c4a698d9f01d236bc91e811d1b3a36940c9829c81d300540488da304e2024c6d6801b01b2534c6cf800b0702008c6cc821f01ea56bc69680e91b4a48fc14e4077ab5e34b4164801b01ea037c03b923504710a760b7903129fd09661c080231b32087c00d80f52b5e34b402c87f520c21d5482982590527008c6cc821f003603d4ad78d2d00b200540738daf247a04746ce8da5075e0fe48d28d9b28ca255212cc0231b32087cad78d2d00b2006c07a87f50e22037c06c80d7002a14040748da5023e369c1c4839503f6367c01e82c9246a433c11ccdab08ea181a0fdc269244103a600d95af1a5a046407441838702008c6cc8da9043e006c07a80df2b5e34b402c80c72626461c16382c31b3e36cc6d2811d1b5e05b606687f520c241343888763000a004403a82ab08d217e48c28daa819b02449b78da2818f008c1ec406788e6067c03d4023802a039c0c492fb00ce36940118dab002a039c0c481830316006c07a80df2b5e34b416180c702da36bc234807b0e2216d4a0a40c780ce369419595af1a5a0b0c0118dab002a039c0c481832652006c07a8a970df9019e00a80e70312019c4bc8da880cf008c6d5801501ce06240c1932903160e040338da1018e180c2ff829c818f006c07a95af1a5a0cdc8c38d9f0232367410a811d1b5e11a402c86091b664dbc0fd8da280cf0054073864d0311008e00a80e70312060c994818b0702006c07a80df2b5e34b40118daf247a04746ce81bf1b4a0e4c1c78397071636846d4942f05860cac10a85f91cbd018e2a7855b1881008e03180231b49018e00d81191c1d008ead78501002a039c0c1801b06a24cd408f401b804636ac00d806309f248a46d840638036039c11c8d990426367483d80231b5656bc6968063018e3684161801b0472366410f8da901ce019c9188da30656235c06687110e3240f43c3875f06ae20542fc82fd1b3e40742304239804636ac03180c71b420cacad78d2d05860054073818903060e040c580cd0e2240f415480d18bf244ea066c0231b5656bc6968063018e368416188d700f6118c8a6401b8472368c04c801b004636ac0338063018e368419595af1a5a0b0c46b805901ce101c0669061012636b427980f3069236d406885f91aba093e2318fd281a3008c6d580931b5a13cc0638da1230a261c2fe8db2819b008c6d580d11fc2034400d80231b5656bc6968063018e368416188d709f613cc6da8dad012611742fc80cd1ace36a211cc01b004636ac03180c71b420cacad78d2d0586235c02c80911eea498c83085f90fe2101c068920b25b236b49198db481a356bc6968063018e36842318258819b006c03180c71b420cacad78d2d0586235c02c801501ce0a64825800707020e0c82386131b31006e066801b1b5d03360688db100c6031c6d0832b11ae56bc69682c3019a093c6d480231b56019c26e84d71b6a36b404d916c8037008c6d5801b1b6a138c5598dac803703446d88063018e368419588d72b5e34b416180cd049e36a40118dab00ce006c8b640d180c6031c6d0832b11ae56bc69682c3019a093c6d480231b56019c07384db09d213846d78db51b5a0d3c82b40cd802a039c11c4023802a039c06680d1004608e60c19329031105a61c0801501ce062c0b4919a819b031c6d080cd1b5e05b4ad78d2d00c60b0c19588d708da1bf20bfc4ef212905b630185ff1b9a36d2011c0cd1b5e018c0638da1065656bc69682c311ae05b42fc817f1b6a373429e84e5004505fe03180c71b4236640668daf0656235c07384e705a21504732416d9b32018c0638da1065656bc69682c311ae) (ReplayFast.packedGroup 6 0x1ebe5bf8a3d0292306a0a2c7af148d050e3d88145028605045d447b193e2269c0a489c4878b0f741e247af87ba28e23d5ce252966399a3d4c59f029229ea3d3c36f25291e164f6867913dd1e0e2ad8c9c8f03289c1218b808c133fec304477f866e0ccc77642bb9f260aec1a694bc8eeb04ccadd47738da21b34369926529611ba63748bfe82b305440ac80348c1b046c306445984221162007c107001d06560ca89368ee3129ca79461f8cfa187a3b5c59311a11da611582568e5f00bc39747678b3e475a3b2c59b2389126626f84988d1f11d434743c180c20f023b1c26f29b51d8607b94f686830d0464742df8322532216cc0652989080e10182d883fb07f416f475f811a36fa0f4c22d03d11d7608895428e93018494c474586de51ca39ec67f253d1af636d86bc8e7704148d2472f803a31aa396c681271d1ca61b68a6e804f196401347258c822bca38fc10d23711c5623c914e8e0f04349a7470380a61ec237ec2192a251a8e18095148d1f00f416688c28d1b16047e8468b81f61c7a344c6cb26ed088e111872c8d0f143c34b8457144919360ad81530bb90ae61a582b88c4b101c820461d896e0c9230bc42b01d50f3e1e794231ff9047e03f80ad023d185689d848c8c27148c8ec4611855e09ea307c36920011836278801a8c1752944118f948a87150c7c983d08c1305242cf81f48c0f312c0a48a468627027c2d08f9f062517ae09983748bd31a0c9d445ab884e03aa2d4c091206d169e8dd93728abb0bc413d454386960aea29ec6e50a171b5c84645018dea0da441044e18dba207c37d87fb0f2655242f544db80ce1b3c8f944bb9926153c63c44b7852242cc14a449f9f0219d223fc4d9234511660cc892488970dbc1b69294882b184443e44118c6a1b843c0440d80aa206c21f43ed88223f821f3c02f00664fbc8f3843e87cb01448b143e38caa4df21ecc6550bed0f0608992a087670f7461943af80a6013c10543ad8e0a1aec2f4435b85d6556c5d9943086b3440ca2e83d086af19fc33d8d0a860b04ac0f242df825608940f242d9821a013405e42d18d022d8a167c675064613dc96742c78bc6019a155c2ab058e354415f8eac858f0b2415e8d4e85573a9c6a682c31d490aa60248086854f0bac19142a58cf249da151c6dd1f690a86a938e8b1f7e4baa149c6911a41099634a916884731aec7d341858ace05a20c1c4eb099a12da0b6c09b09ea49220b4c5510aba331208cc0e713e215144fd411586d652a2074c0e91c1206746a240e9832e064469d40e78ab627aa06cc9e30ab6279a06acfd70ce103468f795050cdd033e03281fa819b4c0c4b640c78d06027c2d0943280f70bc494a4079864a09f49214077a3d22c6476c92a680e70bac33a407187220fd2035c0350bc60bc4033c4ab0ce9008e2cb938c80370d3c926401580c25162006c26928490026028941a800f03fca534005894a469a001c003070244e2001c00d1b42008c6cc95af1a5a00246ce81930006006c07a8015000a369408f832f06520cb40038db51b4636a46d58dcd04e211bca8d80670e2244546cd4005801a368400180231b32006c0358da9000a368cade8d9f04d20352002c06b1b5200346d0800500463664ad78d2d001236740c9801b01ea005413880671b36433401b803d1b3e0c54147406b803604746d7800d1b4200140118d992b5e34b40048d9d0326000c06980cf01ea0cec8588db500e61c44851931080cf49444cf9212801b00246ce801b000603648758daf01be0612002c0030036037c06e80d7000a3684195833922120a82002c0091b3a000c069801b01ae56bc69680e7000a36a419695b31b4a36bc1328076800b000c06980048013000c00d81191b4a0cb46d483291b460cbc6da832b1b42034c0118d992b5e34b40038dab00121c44ac38541093e36c2004c01b023236940038dab00060cb46d4832b1b4248d4abe400780060cb46d483291b460cbc6da832b1b42431c7cd40038036000c9af8071000701ac0038da10006001686380231b32006c07a80dd2b5e34b415982b92046367c16482cd1b4a36cc08e81190c2e36bc6ce8dab2b86468a001c0071b4201ac001818b1b4e0e341d94003800a01ec38c87870046366410c8d9b00d6001c6d0800300ce36940048399074200346cf80791b4609c408a4079803603d4aca400d8036036406b801503f5002600d800500f61c443b680231b3208646cd806b000e368400180671b4a037407390831b4655f412f909a800b01ac0038da10006008c6cc801b01ea56bc6968059208e001401e904d1b3e0e0415340038046366400d80f501ba56bc69680e70122023c06480030016368c6cd8073079a1c4439a83ed02dd001ead78d2d01ce001c6cf825d003603d406e806b0012031c388903d05460e04006876d00f2369484d8da3054a008c6cc80cd2106430410c8d9a801b001c6cf825d0012031c388903d054601ac00d80f52b5e34b402c8169001a1fd2063c0071b3e56bc696803d0012008c00d80f5247e01ca003c0c7000d0036048808f001a368c6cd93490545001e03c8da5001201ac0118d9900360374ad78d2d01ce033400382190442084c6cd8db11b3a48f403d8711207a03446d58de11b6a4eb41c083f320561a1a068c01b0012037c06c80d7002a015c203803504b60344152407b8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e46dc8319192123e601f81f124710e96215841d04d206c47eb85f9001a04bc231847d001e016c05284d9074a025c04a88f91c1a3a0c73a8e711cba36e4ad38109007e0c040f893370f7d23e60248029069a4e2c1348fd70bf241f497e8a6f073a23dc296856b1e36245475a8f391e66041c19988f8922b04241948f5711f30254045809709b2017cad387bf20be1f2c8308499098237f410d8dc8874b10740d8834d271609a47eb861b001a04bc23e805b014a012403087a7252a354c20e8fd70c3617e41a684d900be118c7418e751ce201940b380932b4e04241948e5d20be418410790792a4906c600681739f7a1aca097c2690092031409794e9056603c414a80d38812034a097c40904d2012453c926b056a03c414a80d3884e52f425a40c58812012403082692836026c1a6938b22e627142138a7a801b09a4024806124d2408419f829514f2107421381b10092016c2e29021001e09a414a800d05fa49a453c861b0636118c03080c520fa38346dc8e8302ce00fc72e81f1128503162318e251baa3b240b3803f2a42250a052ce8114de3d3a02dc00f08fa3ef42318269014a034ca7490210566539c8119381069a062c02d8ec522023d3a02dc5f900b605cc26c80c50a7e113c82f83a51c6e38ec0978e46874b550476091011e8d05ce7278f691f1614fcaa084e720a9034e007847d1f7a118c024826900c20e040698e4f1eee064429f954f052a1cfc20e84270f8e530c7c1809b28361e9c4cf89c523c252f49cf82b481a70e0423e846304d2012403080d326b649ac15a94611fae038c06e80f12076062c14a841d084e52f494a84b5024205cc7bf8f371e3e3d9426e8109043e24b20b9c17309b2016c39f90530f8e14fca618f211e723d9c097c1092b61034e23185f901a604bc062c73f0f8e0312097ca790c360e04052800f009209a4030812f074a44c40c5829511f214fcaa748f982ce385a1d2ce25024606440b9c53f02e504be29f92c281a729e430d82b10bf20e04052800f08fa118c024826900c23b1472581132202064414a841d084e04bc0b38ea30362086481f873f0fbe1f1c7b884d701a506c604d84f709661e9c03240d3824606440308f710b763dec27e81b1045646f406980fd1bfd06c67e7956d1bfd059e20e8097252a04e4979412f8dd6059c04c87a7075645b42dd8f7a81a7031478f8f651ee2135c49640c589b20312052c5c50426003c23e8fbd04d2393c7bb818d024614fc05294e920420acc7918f3b064e0d34048810520a2139c7c540a59f7a118c23e8f770a7e003c7278f730e7e1f1ca618f830476059c02480610702029488b903b224a0374701926123561bac17e88f925d63fd2052c26928360dbc2048295037217cc2138395133e271436a94bd0a562452007cfbd1566003c05280d303623d6a069c12f06de09a4024903b01ba253493040a58b8a2a5a007c06104d2534c1d28ab307022a5c23e8fbd08c60124579818101c649842fc800f1eee3e0c26f8b06801f029489e83a5152e11f40078f4e814b038c93085f901c2025404c8097009240ec0c583a515660e0454b847d1f7a118c0698b071eee029417e9076960f03143e18fdd0329031629f844e814b031478f8dff1ee23a8c19984c103de3d9488680a495e70124134806101ae060255fc12f129b487414a43a5956601844a6808102520e741d280d703f5253654b8ab31f7a09a40308e7d129a46dc89e9261072a0e242e980d727ea07ea4a6c0dd01022532559cfbd04d22ac681082b3069a1aca54bd0bb152e06c475f4a9788fa42ec7628fbd1d9a1364024826900c2445ca73903b224a3ad41c080d701ba03d46ea9261011a0604090836f025204ac0978e671d2623dc29f82191da20cbc8374a7994f229ea542c53f1fbd29ee024910694f311f48f04a6f83560e4ca734a399da23b143018eb0941f14dc7e64a0b80e613dc8e849f1809e0a524f7c6f51851098e131833105b527b606f80db0b6927ae2f182e90ce1279e0cb905902e1278e4f182190426087c74649e393c6084410d8e6093c7395c72a49d785d60c824e5c6dd0b3e0524583406580ca00d415a82b30a5648724e2c4f71fae4b3429588f6935713dca5b499f813653a493586eb22e64bac9e984b921c207844bcc52b027525b604c9390828b051451e49558032477a4a6c5c51d09251e10b82211ccd24de2de85bb1d99096612c8084808f0184023952e924b42045518283050a2c42482c04b088123467b094cf1dfd19de1a395548783044c03081c10782234433b809b003624142c386cf0ce124160e083c100c2044c46882290b6923e67918e0306023cea46bd17319d519de468858b0d9e19dcab4801a91a3039425785890b1645b436786768783044c0308099078212bc2c4858b22da230e367866e914f27642a889de91471af41bd488f955a156c553487d812202346f44849893243a4a6148458caa1ec241cc2eb297920d646f859b23d515964ec89fb0aca31da419c6cd0da218a2416d35709a52096a248b690cfa3422411c4ab234d20861f68630903703ec82848198de61bd45bd48158352094a404c6d925111fc636b93188fdf044c2b847cf8dc218f437747c98ca24c523e2c55b14c116a619481050b511ede27b84b28f5f3f240db46098f5e0dfa0e1c1c3029218223d8d2412529) (ReplayFast.packedGroup 6 0x506a5b1c96525292cc64b292a0960f25949184afb92ca493a579c96521c52b2e4b291bc957f25948d74ab392ca45b2558c96522dd2a5e4b2911281e72594079403592ca00d2542c9651f2d29ee47b91d094f33f4c318485f8d02217a537c67f0cf231a2500c6810cf22cf24f1c5db1e21271605c83229343190c31a8aca933f25942ea84ab0cea0bc44cf8435001d267e4b284ab0baa19d4178896f086a1084aae4995886601aa4b7c96523e607848f684ab079a127c339916d0a2a253605584d291c70bac47180729287265458c492d8da62c6248ac965001e535401a406b92ca10f48f981e100d523e612d922491ef25947c04565914e1592466d4ad041922b63798fb0853b040414e483b879a079a3d3c96501720c8c1d5835d06be483c10580850a1a505c25284f509461e9c00c90068f4f00bc17394ac8eb30abc50047579c5a34e415f8e2a8e970afc736470d912607cc44d46218ad612ca30dc093011e396230cc3dd29463e521f8c6f324f10eae05c83248187030c03a43a58cfe172c7ec439d9dca180c7744385a61e1b3c8f6434d8da6003c170c2f107ad0aa602a93d884b30bac8f883d50da20dac11b90c523a1092612482591a0a191464542598c7e18e46424249959e2bdc31b8afa83f71b4436686d30c5a509cab841b18cde19d41a4950e832b1af41bd86bf0d8a3aca0c8d3f50a6e1c0a0c0c5d904d217da062c3dd070a1c343e740078c32363c7c18f711d92001c7414085812e4ef2030cecd1c0646ac72740499d0e3b3c70291ab1ca5011e76785c51f110036024800d010a037c8a68061009209a40068259010a035c06e9261018a186c7e1829503021bac14792b1008e463c1b583f0808f01840248269001a096404280d701ba4984062861b1f860a5415486eb02ea0a3c3f792b1084245cc01a804725e604e40dc904507a60fc20c0c42305c105d61ce805b2b550316024800d010a0374930826904b20314024800d010a03749308269219505ce04680931b89059e2be84f528d504be75e8df503de3a7a08cc6d90db63342073c6e328390296048808d012637aa032c1850231016e36a800f8a5614a401a400d809209a40308489001a057402d94e72076037493086eb00ca07ec0b98489001a0574024805b20760374930812f001e0294a7386eb00c209a4032847d03f6037c06d91311f7a039c062874b11ed039e2e2896e814b016c024903b01ba498413481670912012402d903b01ba4984006806104d20574a7380650dd605d40fd91310daa149c09c852b014a012481d8fe51f7a449410288cd0286064407340a58912003402d94e7009240ec06e806104d2057403292610dd611f40fd86270daa04e488b94e7009240ec06e9261208a4494134869125c602920bad4e7009240ec06e92610dd60574134806103f605ce9fa81678ba60a52052c32120ed01961b7818080b712247de826900b64d6c7eb86b280b7016c244800d02ba09a40248061014a29ec20e8427252a45cc1478167063246840a781730e0e01920b9c14f05621bac0b983ab2202081a0b9d045037208a48c041678912029453d8061001a057403f805b0dd6012423e80c5083a45cc0b3910107561a1c00d4167809209a40308489014a11f40628a7b0c36059c030804904d20294244800d02ba29ec20e9173252a016c0b98abf037105ce1348061091200340ae8a7b014a012423e80c5083a45cc147904507a652bc3538320818b09a48f08294814b09a4159834d204212240b9405b891200340ae8fbd04d201240308ab1052a05ec94a400f80b600340ae847d1f7a0124898911729ce40ec892838101ea0814052812f001e03144f18175107606346e390530eb209244d081b10a7e0fe479a41759d223b0c6e981f103225422062c46308fa003402d80a500923ef48989117224a0574097800f02460814a7386eb070201841cc81fb02761b3c2938627018a05d47488ec31d8e08645424175831a371c4c4400f84d2396c7398db71cc608440cd800f07f239fc8228e78825f0124a7386eb04d201841ce81fb026a2532052d131224a08147de8e151c42000c0f780a51c1629bc71f40a5aa16392202dc00d08fa3ef4231805b014a382c724853f025e17e40ba913129ce38841c081950e7e1f1ca61844f1c9a139c0628e5082eb118c7de800d014a016c705847d1c9214fc097804904d201840c5817529d2408415990231c6a38e4193834d1c8a0244728821f09ce22b40828e21220238fa0bac2950be6059a097c26900924e0415a94611fae0e0406e8e451ca240ec10f85fb09ce062c82a8174814b00340ae804904d2018414a85f3083a4a5409c80a529ce40ec06e92f324c102961348061001a05740248295252a04dc09c84270be641dc02d847d1f7a118c0c580a522021c1c097838102ce49ac15a8fd701e2034c73c8f4b0a7e553c39f87c729863d4a0d8ce7f0a7e3d8a097d4e920420c82052c26903721b541ca8ab080cb09a414a81b90be61e9c94a839502721b5202dc00d02ba09a40248061014900367de805b001a019474240a582620602032cfbd14de3d6a007c1ed007e448c3ab400d809209a414a81b1069a4e2c1348fd70c3617e4310800d025e118c23e800f00b6029426c804900c2107421383a501321e9c03281672b5638347418e751cba569c08487bf20ca)) (q (ReplayFast.packedGroup 6 0x192e5a0898b0df5124e0a485490006228c04f867d1949051e0ba814706272dcc2a48b74828f1b5c0a38a2f0a9228c20a3c14716822f9c5ec86f106260d4c5e741478292000c1bf809f0d7a19f45f0413f995e118c0ba864b100e1e0436b8791178a281c4448a99276a2a6c04f94290006124c09f81470dfd1e4636b92030f263fe4446879114262816378867d0e0922365a08ae50de21bea3c8c14900061af404f867d15b11e065048a95154e393c55245358a6a1e043c886430b3628723c8c59b14091e0665787810c8629442128a5a8f031e043c8859b14211e466578791111a2fb450385a11531223656c85a114251e46212888c8f0305d42cd8a088a6b14d43e887810f22190c65784250ab62d4a3c8cdcd15191e06657867d0d0210942ad8cce8a6b1e0429a864316d514d63c886e5140a2a3453f8a8f2a620d9437888591d9604f454391ff0a6a2a2a3c8c175162e190c540478182ea0ed414886d70f024a443c88a350c862ef462682810f26349c37d4a3582ea0ed43c092910f2228d454f8af50de22dda51ac175076a1e04948879105222a7459782871a4d1e4614881751552190c5828bdd0f2228d2554ca09152a2aa455282870f23027c6ec4781995e1b5c58088130e0a1ecc7fc84250f222aac3218c4d17021e0484b4aab95462cbc1b28ecb14220524571479195561e445fb4b77965e362254ec54f1539272e1b2814911451e4637881750f22190c5828b77139628d23c8ca950f222aa2580c6f11602342a5fbc175287e2f92555c17517ee190c5554b3b8486425a1e1c3c3180d170e708831c8787322459d8c2d05ae0d9436b8f9507ba1e741e187b30b860ff2641c10d064131a66e991fe966731a4599867b167931a633e868318d128065008b390cfa320a6bec31b1c1d35ee6bd8d7d08de3d2a5edc5a10b2a2f6a727c09f0292000a726c00f03ba162a725c5dd0c5131d62e9815d0c66108c63a82af121d392637a86f11641045608a83b0867f49ac19f4e478162134a296d1bb203a0a3c2968fd49c8b33141064e3f8ba64bbc2038c74921f108c48741d782f6053c0eb4e3d801e161219fc33f056936d62ad8db493bb2774549490f8ba610dc6df40d5a4d6035217ac2f5067a243a71dc15d16c52b7e2ad854f15bd0cfe19f831c9c73043ca4a4cc1856a3f5c94e4adf998218f456f4e3788560192609c54f182538d60a793f09c631bac34c82b10c5105d657781751c5b10ac6634e2b88fa00349774e258cf6272a710c55b1681387e05d90632929385e5db80189c2b50848084e11a8260c82707c75d0d6538160dd87ef037105d60ba8e049c170cfca8b4e098a2a14340794e05a9123e8a0bacaef01d631cc70289d900ae174c375815d0c6605d42118c75055e36fa0bac0570ba61bac0ae863327de10ec8fb840725de003490e8fc902ea0e240dd4e05a64e2bba701c0df01de09526f7c13d161937ae6c891fe961b2c3498d4de993da20b26f0c41b1915341e33f94b89903003c2c64ac993422b2257ed36b09ea374a564caf90c7a341a4d0c6350c862bf2392c72513421c946408ac89ba7148c9b44dcd8cf22a3a166cd79059a3b8a6e4c5230da9371e2cc8b9c9b8b10b45424dbf950a34526dcc50f0a2e03ca08fccc501e62bcc08f41ab875206ac1d84db78ab632fe6da8643197d36d62a78ade95df153c5774db3a24a02c495c4db187d20fac0794ac5958a190c62d4aef99da190c5774c519b4a31426d7c5530ad226ba6d6cdab0a72107c0ac4dab88662a126d4c5ad0b6a369e118858a94df369c5378c828c9b1b3c3268538847f050411f8e1c816b055405a40ab89a61614055800e93e30c744f8832087cb0f942694da794de19ec6334da580aa14e24dfc5610abe26fa5cfcda51382155c5cf4da58a9215844e14da38d2e115c31549fd8a9e159c4fe4da189da0fb26cfc23701e52c3658692fe99c71bd46714d9d885a32126cdc6830625366636786289b23106c0ac4d8f855e1c720ebc1d712f136360a98034992f16642cb8c969b13153c5754d0b8de2342a605c79527cd300605c820897af53a42dc4bcb829240521d9cbd717962f5c1d98c0089e71a6c96984f3234d2f5e60583dd17ad29e653c91a685f3499417c4d67a7c60ec26b2c6d91d11320631e8c8097db17345f64d5f950a14e26aece771af23d147a18e3d1e7e00ec8d84d5b81ba3f126a9c1f1108535468ff85390a4e2336466820a9a9f1b747d745c78b4a171a6a6d203241209f409e880e8c1f0f74122900b0c1d203e907880f07552e1e2cc8b869a8b06fc0dd824b031134ee05c945490431b3c369882092cb1b8c285417592ca05d21a6c965069906464b2819092db25944b6408592ca021202dc96500b5003e4b2800e8e072594381415992ca0562422c9651089235e4b288d68f6325943d8464d92ca1932306c9650c190f3e4b283ce893f259424f407b92ca01ea225c965089505b64b2816c87cf25941f345dd92ca1772132c96504c934e64b29056801325940044d2f92ca4882696c96529a501b64b2806c8037259400d4d2192ca559268bc9652abd34564b292f29a0b2594aae4cfb92ca478a677c965274533ae4b291ce99ab2594a4d4cc592ca33ea645c96528b132164b2917298ef25947fe4c6f92ca443a635c96523cd31464b2911098832594a0f4b7b92ca) (q (ReplayFast.packedGroup 6 0x36437889bb0cfa14f4262853324122e7a262c70b004a03644dd8567173e1b9437788290f1631344d640d98ace0edc06c86e5004a094c37788290f1613144c889890c32156c37880250486166c75f853d0caa1e1230cc9bd296a273a06cc0250c32159c38580d90ab6270206cc6e50dde20c43dc88290f161bc46a680d9151f19ec392470b804a131637286ef10521fdc4ec93b10856131230cc5670a9e2742165d203004a18643858c4d05951866547861915692a566678ae515170a149014a878b561f8a385c6e524061c2c15e93e694ff3f4400c4a7196f6505a166d2bf0599289e37292a29423289c9ed8b988e4b166429e448b891629fa014c02914211ba636e93da84931c9412440c58dc20312351c6e30dd10f9e07b86a284731ad411c402b80560f9a23fc0ff08fd283e2108c6a93ff21946f547598bbe1d6241dc22f107526962058a0e8eeb046c3b4472f80621cba0b9c08f02e5046636b811887370e6c3ba49a38de24752167c2cf0ce10eb636c83ac87ff166c1ff497b8b4250a2491c23328e10056025801491df0254690485d8dae2172442c46f29f901ee04c807a854b1bc415242398dee08e21f3c01f07cd1e0608293b282ef0afc0bb473da01e3412347d00f29a1189e37a928e8b3b167439e44dd8b362212209d00f1a2d0ce68078cee859b186461142cb87ba2c820b2cdd3096a03bc0b28afc85833d1c4bd868112e10ab62cd8a5c8533163c538428f8b2e2f92144c5970b322b4a0c3c31b242104be0978a5d0b3a294a097c59f0b423262052c1bf025206f2012ccc7195e10ac56480a5055a331c657842b0bf205d41da80250d3204bc14783ef059504be0128cc7014a32bc215818702ea1a9c2168295025e3fc412ec22f218904be25b829506324faa012c187198e04bc05282ad02ea0ed4657842b004a0a3c1f78298830f331c09780a5055a05d41da8caf085617e412e828f07de0ce40ba80a50c660ab46578cc7025e09741f783b508560a3c7718f430bf23d240c3862b1dea0b0496f903d0e2211f43478d78830f05d40528633055a32bc663812f04ba0fbc1da842b051e3d0c7a484dd0d6610b41af835d0bf20bf4a7482b3030e271478a802f0066096c2ef8289228603bc22b865f0312189c7a086cb09722edc8ec858720764ad41668d5c84bb057401286a727f60c7405982e71bc10096319815d0d660d74419825d1b4618ac57984550049097654a94e905660fd49f5412f814a0ab40ba83b5198e32bc21585f9025e0a3c1f7825d05320ce634c82cb8d4e3d0c17e8f2715162a1c0848ef504b60cac54d42999e8618cc231815d0d661e047a4835d06be424c810845709ba03cc6f88ef5041e03f4477847d1af1097612e869902ea0294156812f07de331c657842b051e0ed47718f430bf21a9c17e8f2715162a1c08482cb1dea096c4d2425d82ea04bc1f78cc7195e10ac14783b51dc610b42128175014a18cc156812f07de0ed46638caf08560a3c7a18f4909ba1acc1af85f902ba248c14480bd15e63bd46f8820f06720b0412e808d01fa0a62097c4130d4e331c6578425055a18cc0528175198e104c1ae883306be0ed4657842b02ba248c1448af30c56227c76c8f99062e0b9c4aa842d13462a1450881db133a2bec8c1812f20760332209c0a5198e32bc2158413084a4e140ba815d085a268c25b803305ce504c55d8cee882705d405282ad0c661acc34c8a8b198e32bc2158325063a0b9c2128175076a057431991a1085a02f44d18a851576043401883730826267468b8db329a23f947be89ff28bd20ce36986cd259220ca156ccaf014a331c0ba863308561ac43528a81151653a415689f095370b147f449a586563fa24d1c41b006926766c88538825f27fc0978f55133a268c24a89a482f3073c0bc94509533014c1024a95a9d20acc139889e951b015c25b4a8ba9d20acc134831c804b057444f81d1062e009457d8208851318cc359815d014a2bcc1ae85f905fa05d4a7482b304e600cc12d889f096a0a3c1f78f431e823d2478a84dd05112a1e78589f0950353ec3154a7f890200343154a6780ca01fc44b4a5b891a115422049238a1e03c434b8da30d660acc4918186946b077c6404a3183be28c42c486d31db128c60ef858a945f00642694a1d95e60c5444f4a11806200746778c6f05c6076c0794a0d80321622012c15d0c66009441983d2804b53a4012908e941318d44fa48078b2e3112052ccaf014a10ac4034a07884e32ba052c0a5159128162ad898a9147156c66b488d83c229aa444c1e1286d201e0528ade8d7b013c70f40a5995e02942158aee814b1af4657842728c602923f1c5990b2e2f623c8c59718951af60528597197d192e3158f990d79124e2ad8bea814b192c05284ad184e38840ba80631b6a515c1a984930fc51e0635990210c551af62c286cb1b31192e65784271b6d051e2cd81468b4f165c2cd8a2e8a6b16642cd8a0c8927156c440422389d2088a147c17512f6190c562828f07ba2aba147cab90c8630920a3c599145904fea1d8b530cfa333a052c5f9195e14d421584270d0e31cc9d3842f252209f42d3828f215a096c0528ba502ea04fc58d8b11169a1b5c0a38b4116ce2d520a3ca21296a05242a486bd0cf62d7209fc5e5027e051c7d686d706ca31343c98ff90c9615242498a0514cd) (ReplayFast.packedGroup 6 0x43549a34ad384ca19c2552c9851549224671188910b0d2aa6554956a958b00d4258849e95831b8c3708ce6953f219454f4ab98d6e290a555c5cb0c092aa63678eba954f0f147ca82d30382136a4e9c24513a52a9665b868316d5217e2b1885e953f23dc6e449d393a609045224a9d87a2227c1fa4a53910221ec2a492009383482c89a866e934f294c4d341998332270469e4a9b83ba161a54ad44b27852a3e7b68de89517076429484b10b15197632e847522a6362a543c2ef1465217e42f8c670d062ce2539cd871ed211a47b24a658dea347c51eca3d1822027c5914a5d9e3a3ccc1808dfc94a7090c4e94a438db250aa520d4670cdd28fe2d28cfc90af215c4ab854512c528ce2548674942713d43394a11a552161a0b4c169140527e637a8c2493c7340c2d28cf68b2b3dfc2ca8d968f573b342348ec4833306643d543839b0e352469e8d331ab20e0c8d541998332064c70649d9a296099a386c70d10e9275669a82bd1a6d2706a598d48937b1a44a938bd71d1526d634889e2870735241c18d6e933753a420a94bc9153266c6b44565915215922aacdaf0aa922a64ec88a8832f065c73749b1936217f42ff8f5093633bdc2fd8f00935b3a2ca5e865693373bdc2348efa911f19c4339809b11ed0c0e76a8de306063bb2400c8011ada11946b5480188da11cc78247719e8a39ec1c18efc8bd3266c4da85e913a9186618a94088bbb00ec01c80028aab26c42aa8aec8b4f3e34792865f1f0916562348f8a8a0b3dfc7b8865f1e3d0f0e6bd83c2898b4c9498f43c39b023d6c2348f4e86af3d4478085ff1ec10c4e40086ee861316642c78cac859b26b461b8595147d0b2e29186190812162a156c36b0ee23212147d21f0bba3452097c6e11145036606c812f17f9051e5ed8a2d0b2628ca06cc147025e03641478431150e169a147c1470df2036409782ad051e0c4c980888e855b10945e94147828e0364218812f004a153c262867917dd036606c8147825e124a06cc12f01b210ac5e940d9825e036415687e3028e055c8ff8e26855b04bc15680250989039e07386ee855b19e433d8bdc825f04bc1e18357178a1b9401286ef10521e2c41887b9104e1e543ce82cb165a3134560412f87860d5c09784ad059a2f44218855b05590b361e18357025e2f1437280250dde20a43e9878b240612b41668505137a31341848919142526f62ad8b55086210ac392c563166514161e18357025e2f1437280250dde20a43c584ad0a0a313439289bd07860d5c0978bc50dca009437788290f1614146268a12937b52d457247258dca0f0c01286ef10521e2c5e28357025e14f42828c4d0de62bc41e18bc506ca00943729445202914162ad8cab16a90b365968a430ab6166c62384311876527404f842b0a0a30ba097c3c306ae2f1409782cd0a9e33a2166c0252a56156c5aa84250ac62cf2097c3c306ae2f144de87d1059a12b409742cd8fa2009493686e50dde20c43dc88290f3a1e2c16680251692392439249bd8786315c1e18357165a0094a958bc486af1b941e18025137a1bbc41887b910521d345e2926d04fa0d9480a835713f210c44e08149201224641ed83dd06a2305c192809d016e1d940e0842118dd27061e189c106ae27e42188a10937b0f0c1ab8bc5138227e421883650dca00944de8a4293f30f0c5e2836513820d5c37280250dde4054414878b144e27e40a48a9493f329cc37280250dde20a43c589f91789289e2128cae875b1bbc41487f710560eb24fcca8b142526f65e58c4686af26f401283c3178a49b413e86e50dde20a43c5835713f2289ca5a8919108231cc1a883b515ca0adc784884d0caa4ac41924a27878627044fc8a118ab629724fcc3c319560d5e1e18357139f153c6524357878627041ab812f8dca009437788290f162f143fb882b139e04bc3e294b5075a333a4e7c6e5004a1bbc41487f71056273c5298cb30b360eb24e7cbd10dca009437788290f162f14904813d23fe1b9401286ef105220ac36b83f10fee0eb467c49c187861b9401289bd0dde20a4418878b0f7227046a68bc49383156c1e189c10c2e336a4e0c3c327ae0f0c65d83c301b2055c37280250dde20ac36b835707e247fc68049bd878631824d6c5a10b26290208fcdb9023d1ba6abb8af32a6a03ca363c84501d51706432958087870f0c37485339f5a158c2158b8a87871ba429880250dd20f0c37286ef10521e2c36b85330f8a4f6ca5a93ce8a6717043788a8e87871ba41e1853188624f121e1c6e50a66009437788290f164824936827d06ca1ba441386f101b214c4256802524da09f463986e50dde20a43ce83c328ae4cac2e4c55b18250f0e2568365004a4764215851b24e6158c1e145318c2e210463986e50dae4ee432a83d90b920ed46da833f0d8e4a2c298944690e7471c43949918b323032374c0250dd2289c3fe4989804a4a8a385c157292e1c2c0ac46e9804a03641da89910dd210944c449918dca055c8ec91ff0b5a149c6a292a31f7a50142448f5b0b763d724c4c6e525465012374c6e50dde20a451386d714ca2844374854f19411e1624a84c68a6730ac299842b00c51c2e1b882e7060b0f5c44f83048c33148c62a936a8a6700945138c5a81b303642b3854f13f103662b380d90a9e271a262c6f101ce142a06cc6e5004a1bbc414878b0e16)))) (q (q (ReplayFast.packedGroup 6 0x4afca2b41cda3ea1b3c0e64b05816a295c5114287850e2d44a958ba09547403448a4a5783aa053c1034a2d9b6a4c047d6433f8bca2fec7d2833e94474d8c33882f1006926ee4dd952b173d0736255930f1dc228c40e649ff9eda134a466ca59119a0c6433a867109ee51aa46cc03311b127768a494ef001126d60ec91e920060d3237bc6f719a90a0e340828292df379c3018dfe91df153c678485d894a19ca40cc2eb26ba0a9c5198095016e31dc19c8a1b11dd0f3e1758a33280e47341ea86a7079d10466638a270821205e15389cb016e31da3c7c2eb15391bde17883388d6b55a42f345ef9c12391a143c6d9102649bc40c82871609179e255807311c61b3c4b744118a6a17bc3c784110c6a2f8c06c89dd0ab6159c2a786b51d1609ac0ae864104fa1bdc2f3885d0976327428d899d13c9104629a827d24da14d413e952b01b228b45e68b1308222f7c1498a5688231044332836306ce20c45e482eb07fd1e3e5ce85ef936a17bc29a867f0d6b09f43a7863301b23a2c1358caf13fa331c4ff8b488bdf14d413e867f102e166436b86b524061e3c3c987fb0df61aec2f749b5936a190c55149b58cfe14d413e8a2313692b06560850a966b0dc42ae45358a9e14d40348cec95bb0dac4e54ac98a461ca44ff4ab98b360eb229ac535155f153c65449cba39a404c9ae46b78292349229ac5350b321ada4d9c5db1a291ade33f8175075914d635b85350c862f8c55c8b9c8d6f1adc2d0867f0a6a4c0451546b78cfe14d432183ac8a6b2b7406c8b3502ba190450b8069154614d43198aaf13962ba45648ad11d162d2435b85670a462a4c4d982e913392cd629a8b2f8cfe0eb235bc2fd165e4a4459a46b58a9e2fc21d6c6d7075a1adc35a8e889397168433f89ca94af2e745f18c3f14ae3044372836507ba476c83a81ed20292e4e076834715a52cd61438c14937f26fc59a47f18fe21ad435f9014933f55644cf455d8bc615725aec01d16b915562ef8554950f17845434a338bc228ca5c5c42b18e92e06379918a96ef3e4472240ab81ae02aa111c33b044528d60708a3496db12247154b5d81c2393248ad28512290f3e04b83ce802b106c00a48ef821e23ba5a0ce0b07612ae6142926c94b301cc50584b294a73b642da49b584722ae4285487b9fa626d2420ca9315f254ac55143e39456027c5ce433f8ab62d020e7c4af003101a66398068825f2dec71e406994a610ac43d812f14a601a41ec88412aee211436786d114b201941f1900707b21b2436886cf2aee211432a817b220a073c0ff833f1c6a0ec4243912b213e1aca52cc1d5220a0192097ca530856294c217887b16ba2dcc1f188410da21b2452c8f2d025d296639795691679294e075887a940b1bcc3788ce093bb153c651499b83c20b2a43dccb110f524661a9891890f7293c5ae86d70dde20a49dc83e30ab6153c52c8c9527b6330a303c607170904be0978e21140a142a410cb6707611e6607887988c233b5c5908d6083d32e4c2a48b94822b07a408a416598d247fc20481648bd300740ad88cc8aab0db430842f98dd63fd417b8fab05f203c44104531846a4daa1bac42f083a3352034c06901b10c7e1788c8a80d317545b98068859f12240df80a502c5031627e91ee80d314c403440bd85d60b3a034c0d9018a131c1f782fd26fa179405e83b513364ee423d84850912294c03440bd81b2031426383ef05fa4df42ea85e5085621ec1da899b017a47fc6348fd318e61bb46e493f506ea0ba44f5831f0d4201a218fd2b1232e0c7a05ec0d90846031421b937d0d3e1ab48f783250966037c05e44c7aaae014415342778b42131a062cc7301b24df406281b1886206c2062c0c501b24df40d8c6552771031606c85d526fa19544e0899b076a556421180c523fe17a40d881592152213435784c5097506c606c937d04ee03145bb80d8818b155406c843708461754aac8b5d03622db406245e98ac62b42062cbfb1842142c06285348aab036421b84230baa4df432a89c113360ed4aac8b5d0dae1bdc4ee91ff17f61bbc4148b81006a056409490a904a603342f484c50d5e15525c0c0d926fa2e0413bc2770d3e52f25c0c0d913ba2dde2ea8b7693bb03649be899b076a195435689dd109a202c06f92cd1ae106260df81bb044e06225bbc6ed1b9106c636986cd18ee06c425980f101be03bca878ad296db2db4542936496eb359c1e940699af23bd47a18ee3098a01a25b9c3d901d52db69be899b0ab92d9e93593c89443295c3418a2096bb18cc9be802496ab22947f68f089683335c6698b4115d12d263488e8b2a4e53a47df862a90f721ec2a983b2968348345ac4b3f85d20b3a59eccfb00b515564268554967342ec2464b3393724242596d20b25b219ca590ced71ad60af46b94a798bb629e258fc30d289a4f5257ed4e311ba19ca51dcc3d18be125462943878ca61aca1b4cc190a8a3072184cafd1a11061e0278186859b2efc65c41478dca0da41c340c58612051c51d80c505990a0e1418a42963733cc2a28cd89373159c2a789b8935f159c2a789ae95ab163c2cc8ad4962f36d4576854515cd2c1637986f5163d2c0652f854514d12bf6687863915fd2bd670486b295e32cfc30a46778d921b2c33b889095df1b648944ae596da20245b44adf8ce219cc2f084b2809b555c02682a695b3) (ReplayFast.packedGroup 6 0x21e02b8051200d00f61d686790cfe273a00ac15702a6056c10680d90bca14dc14783bb007a1ca414a8b7b010e14dc10680d902ae179413c83bb0e5200540ad813d0ca61aac21e8407098a29bc1d68b8726021ffc566408781b217e477380870ee6039a043cf611eae138c78d937104be2f14a959142807b055c2f2820d01b214dc1dd815b02a60a3c09e86990e521a9c5418295002a1a7c7738f1b1e62360417f832904be0404164803d10a6419c2b487ff135100560ab815b2076021c06b8014851f45c414742af895a0bda13cc27910ca08344d780d884f309e448e864c84f317942fc8279083e0abc04c9275138a0eda157c4331a2a006a13cc20d0bca1b4c13c84332af6006c54282af0a26109417c45138a2643ba17cc4332af62a14a0b84ad05f20a442aa42798da617942fc85111b4210cc13c8a850a6e49d43d383b790aa0eb4423952b2602221a13cc01b12fa0abc350871c841b176c745956b04f21bac10682f106d61b546e48a85076e10a45a443b79d16083417885db2ad609e4375836b0daa2a141758dc90bca10cc143885f07590a1e5cb956315a9083613c95270bca10241db86eb0bb655ac1068d9d1b922d22106c3b70dd6176cab595271d1614c439486d513660dbc0ad89dd1a5a270c1728287064a083415484af06be02124e1c6eb066d14c637585db2ad61a442918531066d0ede2ed956b0d22549c745930f0952270c2988fa914f2194c1db4a79886626ca298c5db13d614c24e1d5270952176c348930f2ad626f43ac8531850e36fa1dbc6cb14f109e62ed86912a4e3a2c2f283b70ca653a400d82791f7e18c43658da5229231021dbc5db2ad61a44a938e8b17de2fc4620827105e2230431583ef0d963efc8ec85670a9e14c41db9537138d0b46319802502ea3a2ca93869100360b4c5f88c4113d609c44608a810d961acc8ec85670a9e0d4459982d113852fc60ad8da523fe1b2c1504bef914209c421285b89693194c15086eb169128fe51f8cec964309aca124839a3e21b44039478f90720bac21a8a33067231dc1a7878e910b176c338831505210cae080832b1109277e1e592268e971d2c4ef8bef057a2c8429f8d4097df358429f8d3e93bf3b5c16482c31cd11d2e4ef853f1cd61d2c6a14b1f86a62c7a5f6c47508ce360a5f3c0dd22f12f962328d7493bf2c8476f423f986229244ef823f171d2f866c9909c8d171b2c3454bdd9dee139477e4bdb81324dc44c64bd9a3ca42741904bd78dd619443e48b6d1c6a1ec25e9c2e70aa92f3e5658324979b49aca3083d09797108c0ac4bc9a48200d41468a0e80c301847424bbf886e2a125d4cc830b85171e37985c6973f1bac3278c731c7e015ca6c4b999c12134a32ec65d28d12e062188068967f1b8c5d74b138baa4c3a582c6f319c9035613480d495c329dc5de814919a52a3658186391a212a1e36c8d0694c7166c50a4a578b2e336250fc59715cd26fe5ab8149143d26f63758e8b1f5223024ddc48f115926de2c78ae0935f148c39488a093430a14a1648cd8b2e3372345c6cf0da654b2298d4810a621a2a452c5211701228620f887b8866322a43bc597189121061b781d68def4edc5d440299b6200a2345c523142117a62cc8cbc8b67166c2c7854f14c512de2cb8b588927165c58943878b2e2eaa19fc1cd09590a3e1b5828e866f21eca93431f85ce4faa160c1a3074d0ae60ab861323b210b420d86cf0a4e2a144668b3e850f02cc2f440e7a8f64f4c1d440b581da03bc34e4037a85a2f1200dc0d90822006c05c803713ae0d74353878f0da2474201bc411003602e417e81eb0bca0fbc07385110a2a12ec32086ab0d620eac94b857129d20ed405a88971bee3d1c77f8f31006e0cdc34540e78822036400d85e501ce1ab41af9417095212941da82870976202c7f083c2850f0ed400d841101b2179407386a713d61ab4a0b84a501362bcc450835f017210a4538829512c240ec45289ae81cf02e454683aa816b02e425b83aa803703642f2801b0a2202d431989bd049102d620880d90036144428a82870cc2039c35886a5016a0ee40448d811e620ee42f282911dce0b2442040b5839a14347dc80b4850f006c28884bb0c820a1a073c01b0a22179406c86a10cae176ca93930f1f7102d63378673299a331452b80b511ed006e06c801b0c66057420880e713423a2c34889bd299a4d8c3598429206a0fd437b40e781b218cc20889a10bb63a2c34886b3261e40d419e90ab1ffe4ff4104401b850e104406c85e501ce0ae400d86571d161a44a669363137610cc160401b8572039c1da841101b20a1c33081cd00360c7c219841f0ded0ae6073841101b20a1c330842908321bdc55d919905721a441c342b98822198406c86f70bca0a441da8abb057240ec8cc833e81cf17941da841101b20a1c33081cd136e039c32b801b1e8e124c37b84332771124e1488ee700664d8c54382b70d261a9c6628f311e123afc1fc887680373d6c50d8abb0b6646647ae86b30b7e006c75f40e781ce20a43c58425092526de2ed8e8b0d22549c58294cd094a3312143c287195d0cfe4268840850f10941da833f01ce20a406c85db0d22194c9878286863f26dca9589be8583198463b831f15390a1e2f283ef05820a1a0c4c3b503112e560ea83d696a312a401a4b138b1e310a249cfad0926)) (q (ReplayFast.packedGroup 6 0x142a160c8d9096509062ea8bb305d602f403384c683df1f843c5859f0d6d05060a08241202d078e0ba9286834b0d4c0d241ab8dd6243c1b5918e834b0a0430f877b28e90626234830e828b149c36784331445042e6b1847308ca358203fc0490caa01fc0348c92814b0a34209407f8bea01260b18409009212e4259937d01e2037c27b8b8925ee1aca024c40902c6012435984f70cd212d42fb869101aa058c02486b30cd201fc21580eb081226ac27b84b50d222cb4085936b031217dc02b8339014a27b42e140a5885609f494880a514ca31c40a281a514fa2f1c5b88cbd0dba1a0c36041a594ca2fec0d281ab1bca37ec6fc84670bfe32320d5c1ef147a189c40e83671e2e28820d2cdfd14ba3da428584c31699051662e8a4718c62384619863b1bf902961d98563240101fe0c4810b0812058c02486b3135619a42fb8057067213dc25a86950d22026c247843b00ca029403f81a5028a25c20d2c16300921acc33485f709ee10244d584b50d221a540858057087619640c4809b00ca029403f80c12376015c5bd83b504b63c9c78a8ef51e863d1c6f882c5060244fa052c09b125233141048c910c2901fe5d485c3108a0ed403f80a48313026c0b180490d6619a42fb80570812321408589ab067209f427b84b50d2205a40c4843b0c2a06ac03f86cb15a6161c11a83a7198e52344bc8959026e0b620c4d4e326d610ac4f6880b030d042e08581699c6e1592085c40902c6012435989ab02160c8427b84b50d2219a42fb858302d2538c9d7805706721a540d280eb16ee47640c48614834b17dc13e91bb03c6036c0d2842b195e0a1e2b88916834b331c16c4189a91a54a416094008217058c02486b3081213dc25a86910cd217dc2c194e3275e26ac02b833905a2036c95a810b02c61acc3348539240905a60b180490d66102427b84b50cd217dc2c1816904f105160a28881279a156c0d289ef12f505a635986910dd90126204809b03124ebc2c182870092174c02b8d15204205a434894851d1616e49ee807a82d312d427b864a80930a1c0c493af0812026c024900d03b2491c09b947f096a17543538670826f0a34145803480930124143926904fa0624204809b174a0cac146828b08260d7c18a80352796467c35392f9026e52f4613816907621b7c1b08383804a142c37788290f1607a61b48bc50cf607a21b4d0850b910d865d28b1b0dee0da4313867b057505a61da80d9037205a2195c28703120cac81a91bb03c50cae0248189275e058c04d81df0032073c2ea948728da1854902432982464cea187c5dd00e901261438189275e10240b1809b00ae01249ee803508560064135884f165a061a11fc24314f906663d58d58830f099c25d4049850e491c20486a7297a12d4024828b28fd01262048287248e062435394bd096a135407780df1f32015c93481870b064ebc0b1809b006a2e4412a81212a5204c42158fc3047e009406c8199070251fc17e838300c201242ee8103128e0c3c03a87110e6a05bc2df8e66861f040c2ca8a7308d20cec43e904d1d0108fe7e1926928fe0bf4581823f076a0e04649865d1a2218fc51c85bf00c108fe0da83c3047d0a1e0c4858306a2102404d85f718e601a49be85d9096a037c18784370c2e33ec39e91b9289e04c4803828716960ca436e8bc686532eb440987b318c60fec200824302890c3e2fb840926fa12d407785d90312160c9d7830f1fe603ac00c81e2861f4df406f842f17221cf48dc900728fd0a1e36486d11682249a0c4c2870bee0a1c0c442f98f8a2c02143c5d5082d0626353818883df0f8c58841a58f0632f20c4c40900ae31bc923809b031252f407880df09ea0b2c2c392050a561ec41b04189896a1754338805718de491a0b1cdd126fa13ac96681ef01360be40c481a502c60a1c69642d9974a0da437b8b710c4e1a0c15dcc0319350a1e36585870a2e17549be805703ba36e41328ad3253a42b20b1c1891ba213ac96682f926fa07bc28b82d1034a1b2c04d85d50856121c017826904d652f456986a9061e058c14382bb044a06dc03242bb9ba207bc17c84eb259a062465a81a4850f0e5c11682271306225c50b41a5a6fa015c04d85d50896145c21586d500b609a4135934315a605f40324189813613ac6e8937d259a102402b82bb05b20be428b842b090e11e40f7818922ce04a40d280ed006a1ec40b1826d04d21fb41b088970be20a1a0c4d37d00ae17540c48c7705fd062636a81350312506217fc26d0bd50b6617c8dd1057607bc27592cd0a2e10ac243937d05b2332c03242d980ae10242ea809b27ea00d43818163246e09ac2c1945115a50b4602b926728260a2c55142bb85f2145c6e8937d09d64b340f786cb057611e416842bb84d20aec6968e8b15360b6217ccdd105f21a94a5e42f99ba2175427592cd0fca148c0f7936b16fa314217bc8930e1a21d444d803f0e4246a2168d34d0dd90a1e7a28d791e7e3c9c77a8f4709ca0caa13cc6d51faa04dc69641ef9eda13ac966858101b608ac11a87152842121c21586b10d4a03b49be805704fa10242ea867105a62df463792450632082410683b523c20ad458b88931136331c1b486f7200a07bc53e420d837a01920adc05f0126137c83040e796a6474c5d1403d885a378200ac2d1041a0364375801523fe083413c82870079) (q (ReplayFast.packedGroup 6 0xf04482843b0caa0122100c0851c5e07c409287110e261d0483281cb010a38bc0f88041043a086c77e8ef509ea2cc457d820089131d746f14449810a11246b484598812012c243933c8893021471785c51df616f477e94c11f723bdc2b5846d08b10e8e2b58fb88737041487a43559f7a35a2125d0711ad1080677683e71ddd07f623e915c83433c041978eee82c74ebc74b41618ec203dc8524127912e2c5a068cfad0ded02160b080d108c602140408055090e11e42428d691dee0684737853f024e3be412594c31bc61f0c3ae8fdd04020d52093cd691dee39bc29f81271dfe374420484eb0882058c273822904190686042816103423abc2de84e882c3021477d80550b8a3abc0b08e6f1df6171475782131dfa0344231808107463bdc29f8449091235a40fe92ed0ad63f7437e8e970b023be4424824b097a0e6a224c3a301a23bec2e28b391d5d0e8e77d85c51d5e084c6988efc834301540b0c12902c105c63de87350892004c0b8416183420582109c5bb1df5049e04084d10996378c1c38ef881a34ee4042c1271dee101c0428efb01a216ec8ad8efc840713ec35941fd81024bb41098fdd1d5e1bf40fe8e96824f021477d846501a20e8c63c40d181a2118c0428efb084a106c244847b1ad23bdc0938de30406065a093c127074714fc73792bd032d049e04087610e221cd41c38ef90b8a16ec7578efd257a10f41aa8e6e81a303440428efb024e12340d681978b8a3aba093c0d102ae3bfc23180851df6020402084250a6e106c8dc847d1bc635a407e87610e361f7c09394e311ba3be478084c12191049e0ae899d08ae1ca40b59095152903460428efb008217142dd8eaf0ed23bf2042c19700821c5477b80d108c6121c242842b08363bfc1d18fb91ba213ac28984e701da049c77e936b010a15a62de8eae824f083c6b48081087a3a5c11582351d5e39bc0de80ff024e27d44fd864313cd139e32c815d1dee01040798265064e3c044d884e72879144e29f853b1cde13a62748efc874703442438d69032e010438a8ef70a6e3be41d18efd0b5a369c7b6447f8d623bba1d1c0810a7616f41c38eaf0737080c6f140d1832e010438a805528422f9c28c8d3909e203443558eff0c5626c40128d10870f11b412543558dfa3a5a16bc46d0a7e092e3ec8760834749647374197883e065c25e84d1084a132c77c824b0346455477b82d708d6066a16bce6f1dee14fc63c424b9bc602046b491551dee11b420284df0ec21c443de87bb0892126429d856b042d065e0cb8eaf0106134421284cb1ad2378c77c803904963bdc2d895270d561ac477f889708ee0094567424b88da101426f8dcf0e221ef44538448847b27dc50489fa842f16b477e419b8d563bfa0cbc5110102132c77c87750a6e161477e81fd1d2e15bc4ed854d13e502060408eaf0336065c6b4419f8d523bba0ced4fb1ded066e0c580412b49065e0cb819d257a38ba0c6c0fd0e46028a040c18b0082067c6b480811cde063485c8e2e810302040cd8e2e811301040444081833e35a40208080842714fc23f404193da01040c8cefb02d716ec77e411d88ee11b477f816b1ded010602086a51e0103d61e68eec80830474777832f022e35a402c81111bc600e4046811b1d5e03d4a7d8ef709ce11b46e787110e261c643c087f520ca1e1c77a82170422084c77e8e971cde064476a8041060e08f442683548323045c08d8191037e52020c8c131022e046c06d80d726ea0e6c1d18d2f21aa09bc7ea81910afe2f0a0d2c1812805008e1c385130f22092c01182d70f360d4ca484023834a008c5e241a58a260e1c1c0802301b2092c0d288768a27502c12582fd004612b41c3838101b2144a011d463070e0e0412582fd281615a419f85951992006c0114595a81616aca314569a8c6502c2ca8ccd070e518c12584ab2a4e16fc3c88597154e1e7c3fc920d29210e1e1c385688b2f165c66b45bf8b2e306a1c3c38702ea23321c3d463281616ac12588cd10b654ac1c3459f8caa03aa0d2ca57034a287a272c36b03b24c6c1eb83db05a62c7a125c24b28c512de10582d311050a260ec82eb09c9092e46684b70b3e0a2437c85bf281616ac94080b90b9209f41d5948b0946092c57945c98df21d3c7d645bf97424c044db4289851223322dcd0870f1241ac1b389c507560b4c1a883c70f6a070411d8c008a27165c60c4493801e49f401a4289a81600941448493186a16ac05c84ab100e134c320851109750a260128175281616e43f185bf192e01a45d98b7904fa144c9018d1b05120f743c482c5181516fe2dc8643051116e60ba940b0b56006c42d459fa81616562d5885a8ad3165c5f5453185160a3459e45138b2e2642125d40b0172074c600820b212a092c806940089d308d47b644e584b24e62271c5ab171113164e29297270a1a9c02b8a7a89870b9c17884ac89731b7437a86fb0f46189c13e82a31c3245620cac6db032912d6171832088eb07845624469884e4e9a233ca3702922fa221ec581169d105e2778d9e84e70d2c1c6908f04e62a741f743fb8d9e1b4409d43e3812245ea0ccc19907c611bc2338d5687c73b0c23a8d54876f15ac2d643b3898237da1b0c9bf161d0cae19d84e90f5a4b12187cb2116e50b66a8f82d917762cac58742d995ee2eec5b44145828a14e2168c6fb22ae) (ReplayFast.packedGroup 6 0x48c20280430dfe004c757822b008209540428e2f00861cc483280131d5e02040f581ff0296378c13f80a681870f34a3d406d817e3be477b8e6f00020284a618463080a137c00b80851c5e048c02f809301020104aa793410dfa55041c08efd1d2e3bd42b88ed5008601b424d87cd0e02097c8418eec80db010404b8ab3017e01b2050c0851c5e048c05f8ef9080a137c04080410f7e1f0c3e58fdd0936553c9a086fd2a820e0477e8e971dea025c559806da1064a3200bce6f1dee02fc77c80851c5e02046b4803b00da028400b94c2814335a477b8163115101b66b480011cde3bdc0098eaf0a823bf4115806d1eda22a2036c0851c5e00ec05f8ef91dee137c040806d1df6040c3ee807480db004c0bf8eae802f1f0c3e38fdd0e36030ca3e40019cde000477d84bd1dee010400b8de3014235a4243853f1ebe3bf41108c7900da11ac07d8eff232e3bba036c53f010a38bc09180bf1df2137c049808128fa414439f87c7298611ac03640a1817e3be404082d6802f39bc0008efb017e3be477b84df00263abc0428e2f01021d740ff8e9704321ac47778fbd1ad200ec080846d0a7e01d40b88710800312f40428e2f024602fc77c8ef7080a017c0098eaf0126020402084c11bc6014438f92670e0e07ac74b821901420424777831706363bb476a853f0002097c00b40a18432021471781231dee004c75780bf1df2028439b90530e86056c0e583270ade3bf41158acb09fa3c0419783351dde0c5c77640a1843202147178ef7010214fca3e406d9dfe1abc35081a0808b025c020832701e613c4780833b066a03d477a40138b7a02fc77c8efd0026137c26b8ef729823bea009cefd002601140c88efa808b01b47808013023a0d52009c06d1e02004c77a8215017e3be404980851c5e01146b4803b01fe373c0658717065a1dfc3ad8eef0142378c2e2831721fa3bea022c06d1e02004c77a8efd0476021402080f7031201143bf896d046a06e4041816683133bf402f81fd1ded03de083810501ed011677e806d1e0213f40098ef5042a02fc77c8093010a38bc02090890fea1e1c3aa80a11bc60254022818903d607b405d8e9705fa08c40798343216e3bba0c4c215017e3be404987f50eaa02041cd85c501ef3bbc3548efa814308540428e2f010207cc07b839b033d01b60098ef5042a02fc77c8093010a38bc19d80a11bc600fc07c80f700da0d54065c059019501b677e846300da35a4236818880db02846f180f7010a38bc0f980f900263bd419d82151dfa02fc77c809329823bdc02f846b0e4e3bfc8328fc700da46a2050cefd0082028423181911df613bc85e40a180263bd419d8215017e3be404980851c5e02846b48059007603fc065d0271b9d028677e80410b8a3bec27784d1090e1462009c16706aa059c009846d0339004e07f80851c5e00ec77e82370082059c2778b071dda373c38990650336378c0f980a107ce0c0c77780130195066e38987310e221db483980ff010a38bc01d8059046e01042778b071dda0f6c05f8ef90102025487e875d1566105c55882fd03d63c0494683271dde11341f182dd2432004410891448323118c2328189a2ba3bda0b1c46f033503de0428e2f03e603f205fc0bf1dfa03dc0428459042503de05f8efd091e35a40c48163020211fc77d40bf81ee378c26784f5017e03dc6f18085008246e484a8206830731dc1eb40bf81ee378c05f8efd09ea160496741678b8a3bea05fc0bf0425058e6b48103031102fe07b8de30eba010407b8de3017e3bf40ff8568817f13342c08231087a060c01880210bc2406c05f907923a103de07b8eaf0b7a3bf40b180f71d5e021471781f3089203f207bc09b010a38bc04081911ad2059c77b846d0ec203dc74b81f104020e8c07e40f7891e064407b83f71df9059e247819101ee3bf46b4816707ee3a5a0b3c40f010a38bc0f8824f02cd065e02090708323021422c80851c5e3bec07e81f11d2e0fdc0b54089834e022207bcd6901ee062677c82130b4602147178d690076020402084eb0996146423180750e221ef439a82df1cde374438a84851dee2f7477f853b09ce113c107823313621f0477a866b0efd05863ec807480db3b54183806c81971abc77f406d9dde1ac407e401381fa0d5407e80851c5e00fc04081610ec2210c25e86830e221c4c17e87a50f7a1cd43a0873103123bbc0098e97266614bc3b182970d5202147178125008206449238619067a0ef43378d39041e0722009ceef00ae05740428e2f010201b43548f010322189477b80cb0806004c99c890083233c0431994bd1ba23be40c88ef708f2101c27693670b61064620280ca80db3bbc17e805704fa0214717808105a64db4923861904d6484c19e85f3077a3bd454b8efd0322052c18687791ff2480c19492c51cde01b47804191810a38bc090812316f639bc337806d845a01b20c4c2fd00ae0c048568eec81fb3bec0428e2f007e010407e840703123be426084d7031a118c23984711ad23bfc025872b0b764bc477e41899df605ac77d819701fa093c20380410496059e04d80851c5e00fc040876102c212f47df843d0ad6080474b40fd9df603f40428e2f007e02740408ef708ca13640c684bd09823be404d84090b8a3abc0c8843d02ce54345db8e970a7215ac10d8d690402062210dc4090096))))) (q (q (q (ReplayFast.packedGroup 6 0xe849c984d3105a42aca4a417f88524ee20b3d569095602c41c28a3105e21a94055826480eb01d456141618232008c0ad816328ae058458b41638472342a0b0c13f0046058209fc13f0cfa1a049e341618a164efc4a9415b904a2b945d68041277e01d20a5d3c5003a0cfcab4829102961b3c36993b90a2210a4007855d04f60064269935910e22c5a0a5d1ed2a75020606c8aad15fe2a4455086f10cfa0202092c92515f22dac1408bbc820f03641da82d902d63aa2058c4ab1552136c163867308ea077c34a82651c122532020cc5f18b221ac404401d803a55a4092814b008202e405b815b233a36a2020d569003a04940b3831b016e056c0f086ad141e0d440a584f909fa143426a80f102c602e48ce8a310162095435a856b097a0584156828f07a20f6c0b88187109e118c212817f0082228c68840419e06010451c81070a121f6c3e5849d093214120bfc17506122eb4688817f00464d4c0c4418795e2061a0c4caf9286a2b0a0bfc6391a1905c61d085b682d708fc631416187ea05842094167829613f400e850d01e2058cab48125016e28c4359831d0bea059c1fa88d90825059eab4801d024a02dc0ad80b9029646740b1850d09fa1acc18e80b103c228c412a82ad051e0f442fa829511b2195c13788d7084a0b3c0324163803a55a409280b702b60784173803502c3106420f93b882b7162c3698eeb001d0076251814b0b0212ac04d801d0d4e0d7457986ad046e3b6497083d510660ed4a7480d929c600ee000803b1a21007600e84a70296160404d815b1fe234b20adc325063a02dc1738034803b052c25384a3005e0074abf873c82974a142f3801927ba4a149cd8a310b1216148ef86cb0d9e1b4c2948125016e02c4209803525f244840a586a715e61ac4356831b29d613fc139802b124611f4106414ba73616242c28529250a049405b8413224202c497c93dd006a477c36986cb1462179c18e93cb0516052c1f2815b02c21acc34b8cc704fa008c5d68d1102c6263c06882f906fa34320b1ccd119b2172c33c8aee82c31a7c23d84fe82b736c41da92b7037201920a5d285024a4e6c3ae41259462134ca4584b51c11047649683d681f729cc5f68f6308de361207cc0f901f63ad2080c42700d103f62ea807305160a34aad84b1006903de0e083db25c103d614f8000819701242958890817f29a42238a48814f02e425b89c481471b841898604814323dc5c9408981660c82042c6851345020e0128964806f138401b4081942a0d94531885919fe47e4573407595fe1bc425686c1142901b668a92c880bf057404d83b501b23d5c4ba898d092a24f2023c937008d011606c83b5002734449008012802f00ec00b40419e1a3e2c3018f76807f3c3c2ff8f788077533c1ab4013aa463d1a000c0410102021471780bf1df2004c7578001002e35a401d803f08c611e4203847b1df63bfc081815d00ea1c4c3988045097a13046f192670e3e07ac02887071d2e04940a6852f088201b49208efd0926017a036c001007e11e4109405f80263abc02284bd000200fc23c8efb017e3be42608de30e3e014404080171ad2118c0428e2f0076040c03a87130e6207ac3838e97024a053423d8eff02ba135c020822b09f203cc7f183270a8a068a022c081002e35a401f8463010a38bc01d800108f23bec08180750e361f7c05f94dd1df100fe000840729f63f8477d84f902d5005e0cb800180263abc000803f002e069c04140179dee35a423680851c5e00fc00b80bf1df23bdc04094c30f8e1c6c903810108fd00fe01f80131d5e00042318089115100fe01f80131d5e07ac07e8de31df6000402f81030089017e05f8ef9002e3bdca6187c70e3600fc0098eaf03d603f46f18001010a38bc0409207008b422c6b4403f802e000477b80131d5e02fc77c80851c5e020401f8efb04a235a4454803b0206058201fc01700263abc00080bf1df23bdc04082511ad20e1c244401780263abc0008227008209540f58ef70a763bf400b804500a2378a00bcef700263abc0008227017e005c95b92150b1614ec10b401780263abc00082270082005c77b853b1dfa095c6b4846d010a38bc01d81eb017e3be4202805f012602040bd803f008a378c04a81ff1d2e04947b68efb0206102c03a88f9006901160098eaf0002089c022403f9dee14ec77e81eb00263abc0008227007e378c022cf6d01f900fe0098eaf1dee14ec77e80bf03fe162c2d6401780263abc39c80019dee39bc29f8017000202147178e6f024602fc77c8ef7080a137c02f80131d5e024c05094c300da1cdc3e590650932126c2b5865901963bf42b78e97008a07ac0ff8de3007e028c07d80a70dfe3bbc17e825b05aa386c776404580263abc1128221010a38bc09180bf1df2137c049808103ce11942358efb1dfe465c3ae80451dde206c6f140cb9cde0004036873720ca1d0c06580f503d6047407b8e96823b07ac0098eaf010a38bc04b81ff19d6378c777803f01f6028a07bc0131d5e08ac020896d1dda02147178123010242d48ba83bd22563bd2065cef7017e3be420284df1cde0004050845100da1cdc3e5849b0ba21264a618463002e0214717812300be024c0208d291a563c04300865b0ae23b5402186ff04c2032c2b68e9681eb004c757822b00820952065c05f017e3be404980851c5e) (ReplayFast.packedGroup 6 0x28aa139c27311de00546634273949a331c34082fd0dae09ec4738b9d0cca20a44158ce316fe12b413983f1177109ee34088c91b8d09d62f2829084e7148c54581d900ee0aa463b427183d610440ba8681157109be8e3886284db29541218c3c84c318cc404410b8216200415e82bf17ca184212fd0b30649041601985e305d2094207fc0ff020a35da12cc09b16a1094633887b70ce9050663e89e1171e30240a08a488287050c70e424f93a6269a125c31f095909262e58639050508fe7c8804b1abd08e63518cf6844f09b4135891f1fe1088601180368423195c34889ac832b020c3d082210ffa089c06886f1277208440ca4227a77219ec2138782832b00940ca827d0201088604187a10cf228b2041c0d919ea020c09e8211004a1bc411086790a161fc49ef42219962503a041c5630a9e31e4215854f0ac631e421291ff140a0844012808304fa0882041c425010647fc5028211004a14d42569171085a378411c8bd3075a2b02041d1ff140a084401280830ac6153c63c84250a6a09f421582218442065411f942d194d08865e2942d175d020e8ff8a050422089c12480830fa210942b18a008107009404183ad04422ebc575828116b5092611389fd23b2149c8ff8a050422009436b8d3b1aa2027411c881f01060eb43ea8ce919be1e146504239842200942a78239047f33a433f8ca484732024653422793fa47648ff8a05042200945c0842b086209f453a81950e4a3e442938525026e2e02110c195167e142a108c2210ac6153c2d98c790046148c8ff8865084a106c215821117a214d44cd8a510e061b7c4c442218046159c2cc858f0ac6153c63c8425193e184c4f2421d8eae275416482c31c5104760ec811c8437108446c421783aa28cc47b833904ba19c210ac6b9042705d43774211884a0592107c7f7050a4c1a106c27d0dd1081e2918b4523d207641038409176e09649ff4207a3f60cfa0add55902b5043e0878e16834b10540d2420196da1f220fec36f2209073e27a81ce83e755ac569419b8b42066a0f6c12d26e5079e2ef8d8e83970864a8841c9805e2d720d3c22f13bd001634d80048347170401141a18db20e920cfc46313b106763758b8a825f4a14097419b8d0613220cbc36b01fa0d6a0cac6d705a106469c281e483134aec7d041878baa55640398d2d0f1e556a0bfcdb12941059e01190da81973a2c172869113d6549c2ed82930c9e48145b180cb1691058e33d866682c30d7425a415b81fa090209fc421179104664b78e06821f007453f4107a9d2408c18e40bf8ba64c54040852c81772c3c5ab8361032902c629191f6815736c406c408180ae17da028c36b16e9010634187048057285405f8610803b55a40158433083e00742918431084a265463b833f12aa02ec76c8a8e80770bb4525402b8046007419f8041088a020401581190076007c0108057009610a402880ab0162374400c82f50d1a29ac1ea836b03f60f6c06c824902b502c6055801d067e55a451884d3291614543528e0904aa02c4525810681630464222834510e218ac124813f02fd02aeab484ab016228c426982ef1c1100ee00e833f2ad200ec25580b102ce28c41778e091bd100ee0158081007600cc21f85110156177c05d801d067e043a055c02b007600cc21f851101020104222801d067e02ac6c780bb021f134c71c882c8157111405d851106e2007419f84d3105a043c06e80df0d662a741ac82710c5a27b48ee403b803a00ecab48b7b025e28c400e833f151d00ee0178888805702040208445003a55a44cf8427084210d463b803b00562234507403baad210d42108c77003a267c7f785f303c200d48568181067202ac28685150d4a36c431580d9076a00ea0a5c9b111a102ae05d801d067e20b400e833f15761c7435e89ed145d02060a586ab0102134c028801d067e20b434f863300821114011816302ce02ac2c280330d961b3c19c82710c624ee42138119027e0584688413f8046293c3778829027e204c1d68d0a82ff34445768447159d058e00e86ab067e020441680df146216d20b0cbad02322094a9f8d0c82970074355833f010220b406f8a310b6a0074355833f010220b455d836b07b6134c08687090d3e01042228167015616242c2912112fa052c0cb92e6829718cc011827d0bea04640ad8163149e1bbc4148813027f04fca2b40818d3e0104222801d0956129c04080bb82fe0062040c01f086a10a432b80190d1a44cc53586cd0da218c4a498c7a8083008c00e833f017618cc356869f0d56052c00f8021086a015c21480510cae134c41180190d1a44cc535836b01b202041da82d915ca01041a98edc8297061c0b380192ad2061c9ee812f06e2059c05d814b0d561a7c3568633003a0cfc2c4858509a620b436586cf27da037c0c8818907b60f3455d897d032e09ec13e85f502c1065e5b3839f0419062601983391fea09ac0c4419188f60fb20c4c611162d061e05d801d02fe28c4355833f16de20b20bfd5690311052e355801d067e1c247e084d3095627b400c40bb803a0cfc0a587091f7a134c25580bb0031052e00e814b01770cfcab489ed02fe02ec0c381898956128c253868d2afe31dc1e94187946227fa0a5c01d067e55a49ee816702963fd49cb81df02fe04bc019837104d209d40c0843f067214441a583f50aaa)) (q (ReplayFast.packedGroup 6 0x4ac094837f02e640943848ac7099e3a3c30d8d4b1d36064c14e417381160b3c178803502560564047808d02e63704335866d0772372c6df93f5130e0e5411e40a386ca1b0c4cb808b05360afc267875f025600d45c080a3053d0afe167808b011e024c0488e990cea04ac47b429f857e265a14dc29b099e0a7a15fc01b11e90a7e04980911db60ddc719429b811a02446eb83770005028e4cb8175059e022c0178b350bc61554511829b130e1a140514263932e03f44178803059e022c21882630d9e149c5428a2305e22cd4342829b053e05d42aa89870dc22aac4c0429f932e006c4c0426381fa1e2c8fc837a800f022c16782f1006a133c13190fd084a265c96083cd03aa04c49ab870926b20a7c06f81751366116c00386c91041001e167891b012619bc4f6869f000e3cf2131c91b011e024c74e92c1079a07549ac8262853f246c4cb801b052f471c43f4283883e10cc63b40bd923603f441887b90f160b3c04582eb017a28cc40b82cf0116179c48d827b05d609f41bf8379027a0d8c8f891cd113e0f6c1fe823b241e064205ec2cf0f1603f44cb827b011602f4144853504fa015c1bc86c306c61ae48f891cd03c229ec12e817513024d4449f40bd923620c43dc82cf050609f44e586d101790a0e167878b01fa265c13d882b0fd20de490186c505060a5c2a78930852f265c36b95510cfe05d41f888f28507023c049893905a225aa13dc24104fa0de41b18431039b056c1ad40fd8f3a1d34167891b011603f40e6827b125e0b2447f85e70506252c2d588728507265c13d80fd125e006c0ba81cd10621ee44a288cf0fd21e2c4cb808f01260a5c13e83790e9e1b1437c857884f703f40e688310f721fa43a682cf132e023c049808d0122470413d82dd05da0afc4b58283053e1d9c175801b10f205d405c92970d5a37b215fc27d11ca0b3c04585e70f3a1e2c3fb899706f20afc00d86c302ea17b2176c093011e1fa48e0879d0e9a0b3c046893511964e543b388fb051221ba16ec093011e1fa48e0879d059e265c16e853505bf24d414488fb272a232a16ec093011e1fa48e0828f12d60a5e167899712360a7c56e801a851f1e7416789970116024c04684ab0bce0afc4728297003602e41d5941702ea380213dc093011e1fa48e081cd0f3a0a3c2f282cf119624d49ca827a851f024c04787e923821d3404685ab051e23543b38878851f16ac167808b0bce0a5c47241cd85aa0a3c13e82d9039a0ab6049808f0fd2470413e879d0eee246c046809106160d4c4458895113a4e5400e82ac85b31ddc48d808d012222e4185835311310b563bb891b011a260416a88b92526226216ac9810eee246c0468091039a1cb4949888a839b22dc4578093011e1fa48e088bd0f3a1d34167808d272a1d9c45981cd10c10a3e3a68997011e0234034828f0eee246c0468091057a233ca3b8898857b1e7447293950126023c3f491c1132e01a416785d50e9a246c5b982bd003a471c43c42bd852e231a07ec8310f72265c25e82d505b203f415e806913010af6049808f0fd247043ce878b0eee1d3448d808d04fa0b5c45e88af24064e543b3837f116222cc6f7886081fb024c04787e905b2470425e879d03ae09f407e41d7859e265c034853512d60a2415f40fd897a1e743c5874d059e075c07e9203272a0af447a8bb311d103f63f4879d059e246c045809111b623141418f9501fa231a0ebc8e5132e0b64049808f0fd2470425e879d0f161d34167808d272a15843b3837906c6075c4b582bf051221fa0ebc2cf01160a2c0cb89cd053e21a40eb8b6301d50b6625e879d0f161ddc16789970116252c034827d05ae22e44679203272a23b40cb88fe85af0234048886c84ff0b3c1759407051209fa16ac7d3058e256a168c5930af10b3e0ca899685934e5446742c78126023433f91fc852f1e743a6808f011a4e5414b42c391ea480c46d42bf91b64e54484429f8fd21e74047809305060afc9ca829e857f1fa43ce88ff272a0a0a15ec08f011a219c3b388ec855b22cc3f4878b0eee023c049808d012209f418883790df219f434186c5121623ec2bc8fdb0956241a14fd1c1120d0a0e047809305050a5e3b38868851f22bc45c87670b562182141c8cf2382235213fca1b15bd09ee47d815b127109ce39786c684c73d0475c83f91e5508f66de860329c6370a0e5c3c51189018e0318cae828f0bac471883904ba19ca031c54f028e018c0a3801b122209c459480d908220ae42b389d0828f006c06c841104e209cc48e81470a9e2c5415c8567138d051e0a3801b155d051e2a7814704e22d820a3c5990cfe10441398147123a006c06c85e505720a2400a8b050ace08f429e41478a9e307c2a78bf50dea051c33f80d90cb209c436b86e50b322a1c37d86e70a161e5c3d186430c15051e208827300360364138827b04fe051c47e8b1d0572155c4e441478cca209c3ca88290c6a172c37080d90cb210440f5801b04e22f8c3ce86d707ba3e541e294a50a02051c13185210e8e072a13dc27300360364208827104f609fe4998b430572159c4f2427b84e6006c06c841104e200545a38c0f17be24ec15c860f13d109ce13986431b6909ce0118b2f00361e0a138c273003605d4a958271198e00545da8bc084e309cc00d817504e209ea139c27104e610440ba827baa56) (q (ReplayFast.packedGroup 6 0x32c08980cf0cc20fa41f586532a4e1a446dc81cf0d6655fc7ff89b4819f00740674113803a032c06783e907d60764157918081cf007406580e910621ee4414878b052214d4073811302862c3409e812506fd039e148853526360f6c07488310f7209c464380e718724f5456b40e78abe1a0c0738c4509ca2b8a0a1cb090a922c2a089cb271652151c59240cb8196044c9dc410182022864089853301d220a43c58129a10a1822089c0cb173e044caac819482272e04145890e820303ac065c195020210ac2139559019504060ca86510ba6020408090ad1d15040e1dd805c81e71bcc07a403386d645c4209803300b503a60ca82130dc21b8c36f8caf198e27f44b48cf11592194c34882a10eb236b2067c2910a69001e0038222817f001c98640bb800e413204ac0070e7501d6003872680db3df40da8a0280bb1bac02e81750f922db40ae865100da174c20e842f190a48740f380e91c7501b637587c916da107402e815d085e321490e81750ca2174c0748b630eb21a4422b805d02ba194437585d302ea1f245b6841d085e321490e80e916c61d6406783a9069e4e8411980f307b6000421593cd15b204dc13e842708c617942fc8381274e2d2c32480230b6a2eb4a378805273601d481e80bb058a062202ec5d307b202fc32885d300ba1c747a7806d1c5a109c23185f9001a360408184f108564e9c7ab94f90f8e1c6c089809512c6255c6fb854b0ec1044e328805d1e9e118c2fc806d020613c405f8427274e3d5ca7c87c31fba10bc20e85d30e3a00346c081e70dd62d8c0948d148207174c328805d0e3a003424640bf80ba1944089937c80bb001c03686510ba61bac2fc838108aa188c000874500ba050caac937d085611e40408201026e34548568f5b1b0202fca298f1b020615f42c1833125763d748688ea082871944716806d084e3e647ab84791eb61bac2e986230e8a050c3d88095076624f20a1c6510bf211f46c0846300da188c000838108f23d6c08181771dce10ac2e98e31030a2c5c8e488971e36424c95d8df7207a1c443b0406d9c5a19442e986eb0c5247843ac82b1028611542e986510c52109caac91ef010201b40078fbe828711542138f9908fa174c3288629085e2f6c0368b6301d304d49fa80e90376280a094c381024204d409c93f51cfa3a847218219031e05ba089c6510ba61c740068d810562079c21384630dd655642798081083a112c0368b6300b604d409c93f50966094473e8ea11c86514c857818f05fa354c6fb40cd819a03fe4fe8a028147028c68840fd977e2f2c29c40f9943655fa053c0a70e1e203a07acbd51a05032632289a0817b202c08b8f5b0226171475f40a397e603d45764093a79a10ac9a9409185d611d48f8408f8b561312046c3bb00d5022e09e80a680e707642568a8b0b3e1754040830f030501ae0af8253049e050a00ac9e31e0e3442005c0ff01f23752003c997000e20a400a88ab000e20a44cb800b0dca1bbc3218647130238b4495400b932e153c4784007800e265c00580158252084a005c2cf002a09f4005806b054e4d740498997011614d405982cf05120414175827f06862a7436880731882256a045c819059d01ae3ce891b011e022c03581cb118d022e003879d132e084c37188d3272a240a00ac007132e005405182cf00161e2c05e80c90116231413d80fc81171e2c05180bd01920244167800b132e480c045841111b617540ad842314b1022e167800b0fd2022c0468289020a051c02b840919150326467920311d902460648091017a002c3c582cf132e022c3c784110585032604880bd059e002c3c58bb301f902f6003878b132e084ca1c88e48123001c4cb8015802a1e743c5891b011e02441e293951189005600a82128147156c4cb40938126023c3f491c100160af4051828f12ed028e049808f0fd2470400587d30f3a0b3c4cb853503ae0b1c16f400b8eee002c06480a305ae0b5416c82ad0179032613e800b0fa6256c05e82d5058e260205ec9970202157c49540a3800e1e2c4cb88af24060de410a88b08123231c90188e8802b1e743c5808f01221ae41e38379118d002e3a68015000e265c064827102a62e0413e878b0eee02f400589870dc2480c10984310145002e3a68015017a265c064827102a631cc218800a82a70a5c48d41298dc6259a00ac617000e265c00a854f12bd00564cb8665002a261a07ec99700c60b0a064c91b238e218205ec8af1236265c138826f0c2e236a046c2cf05d6023c04989c50512232c46988d50b2631fa003c8e5000e01ae3ce890c800f001c05e899701fa1f4c3bb8093011a0244005806900d61cb445b867f180901ae3e98093011a22fc8e589388017265c3bb827d00d6002c21580c9116a154c45d40c98eee1d3448d82d70c2e471c43740a391d60b5c458406b932e1e2c1bc86c324061ddc3fb808d01221cb42f681751161002e45f82d71271001e05e80fd000e10c4148400781fa10cc07e841f01161e2c07e8997050602f43ce93950fd21d343fb82cf0cb2023c049808d04c61b0c362836501460bc4542800b08620a7c212817500d6001c00183770bda37746dd896b0cd60f342bd8ddf0656376a003c08b059e028c1788431150a023c0498007099e384c1bb8e948017022c16780a305e200d41b2800b0192023c049813d02a6) (ReplayFast.packedGroup 6 0x559c0b984f5006627b43f9801505fa17dc040805b04fa424c00786df0dda134c50893690702467c1d383bb005a10ac049802300d634447818061007e000c15d403f807e17f42fd8f048007008c61384bf0982204c00187b312a205ac200406180c228e408c84c104d901ae6138382805b15c40db4015aace05a401985ad13da00a436885f70102002c00a802d101606f417f80ab190900b6422812d026606e200ac01508960ed200ac80b00521b440408173076a0e2c64284230f5d002e0168029001601ac00a80a3011a294c27e83bb02960654688408d801616b401680292482559c368836b06e617dc06c80f91a5a04dc4a18423011901ae005956700d500b60059567006600b4035c0a50da20dcc422806a814b00a49208ed914a63db427c84fd144a2f32019c22b13da16b4ab3817304a900b600585ad005a559c42283730a56078476c8a10805b00a400585ad003a00b4072803281474dfc31584fd14a500ce00585ad003a27b47af80290162005401681cf09fa2c64359858b109e078401986d10d9214c403489168067078401485f7010204dc2118fc90f5e06fc90a8397071e00ca016c5ad01624e9c6d44015805213e42da8a5301c21b341b988451c7e407a005c029002a17dc005806b005a38fc36686eb0146101c7f08c6522aa03c435983151539028e1da800101b2525c3158697143a028c5818897058a1fbc7de8c6c814702f407e402d802a002c051802d014a02ae21193b8814b403c01480810bee31bc63b813702724d92016c0a301b200a4005901f002a02042fb80192482286c55d945d101600b405283f51512058485e86b2814b286c055402d9576286c01680310846086cadd85190d6603ac0468afb0f5d028e0058029002a17dc00c836b01460294211840b21aa45841c880eb1f92381485480ca814b0fac1b59171005202042fb9241026e029406683d703aa04e4098812b11ae040c0ca80be82070d7c9688d7d0641033601485f722e204dc1f483eb06d602049208319018603ac5cc8ff3177e458446b813b0e164a94065c2530199028e1b591710052002c00a80810bee006492092e107a203ac17183150632017c05181370256076c5cc8d5f1fe5028e018821b21320792035c029248201ac15b836b179901ae0148081248201ac91594e907a20ce420381fa80d700a42fb800d010249048b8836b0dd6032c90e890f035634bc9fa8139026a16ac1e99045037601aa005c029002a02042fb9241083a002c051900f18de0ce44228c77027249ac90e94e881475184811904500b9002e014801501024904005805fa7ba04ba005c0a3005200540058687083a10ac21385f704fa0204627810308fa044c1da805f18ee287409341038c561c7435380d9076a278c0008f5d1e5e0b1458b40fd912e2c0a051c015001600a42fb841d0102198463b884503aa0f5c18c82e324820dd4051896102d1028e34383f5023e040a005c029002a107404085f72482002c330884506ea31dc0ea83d705c60c64104820b217608a40a78db925ca1852005c029002a107421380810032490400580a314362aec23091b902c20fd4055c0e1146a31dc05540a3802a00a40408019248245c442280a3014b078464040a3805200542fb827d0856109c0c44051a92a170a005c029083a02042fb9241201e31bc19c80a50d1e211463b82e3062a04e40ed86d51b721bb435983a725a2002a00ac6c90bae005407e85d30d9e1b441e882e3014616dc08583d3292e21140f08051025604c421589e3076a2f1c3b884671c81028e07e86d1002a0f4417185d30bae1b2436785b70146042e06c8051003a029403440a38052490405184372771028e688845d0d1e104c1d889e3076a028c7a68c9281fb1b4400a83d3292e054a00ac0150da2525c014924102161a9c088856501fa4ee2088c6cf1436037c0149241084e21142f9831d064a030c8dc81fd1c6d042e36780190b0a313c00a8a1b01de0f6c36894970ba600a4085901f09da109c42286b306a2044413e8be103aa10ac089c185028504466278069085620fc9e68c6301f63ed2085c0df09fe1ac4287850d01d617cc8dc8324802b1b44a4b85d30d921b3c00c802924820d64a17858501562bcc35980151b6204442f98324802b036400a40ab86b2525c06d83eb015600562a1801481f732f433d8d12805317d401440bf8ae209540364095803a043c00c84a11db216ba015c35f2a8900a60d886550c9e1aac356831d01d60c9493592b100d2407c688802b0052042c089402995a230c463c884d04861d2c40a82aa80170e0414582fd24fe1a7c0c183bd06d604fc2978423177e04dc90e83bb024205ec0a880291fae23740c5842b086204ec26a8e0309e215c42e194131076351c17b8ad11606066407d8175012a002c2a98e75017e3bca09fd27f03061a7c1dd813f032e09f40c4c143189e06160ca82f901a2263c7128c02827f49fc352836b027e05ec01484271c0613dc2b884d306320c140db4183a4fe0a2c1dd80fd02ef09f40bb80e910521e2c2ad944282ef03d466e8c2914fa2f1c0b581c282e716ac139416f8baa556c17587330f6248120afc6f322fd054e0ea86c68287050c41480e919b9050e1b581cd1316336c0118c9d0cf6204c36e8baa81470ed405141138a9a2bb2067c0cb02261fb4067411381ce)))) (q (q (ReplayFast.packedGroup 6 0x1b540078005009210941f68dab05d208440f3404980361ff2007c1950bb631cc3278e8b010242b43279527081231cc745826b0d220b9418a86b309d6132c7dc800f009101de00d8b8c80cf006c57c8563097610ac6da4063804a12b200dc06302ea03a441487f700364d5435d8a868037006c5574065a2e20a4c175817f005e28cc596803b894a1a4c28684fe803732bc00d817501d220a45369553041e00ec2128ae9105217940f78096807729b400d80e910521fdc0ba803b00ca1e9c13e930680cb00ec536801b01d220a43ce878b00ce0194406813d029e0554317827d138a0b4c1d580b90a22522c9fd8a71091e27ac26191c300ed0196212806480ef0a1455a407384ca217201dc27100762c8c03b82710f162c449828a92807700ec13889b88077156c039803b04ea02965138534807700ec052407384e22d6201dc06301d220ac0ab820701ea12b436b803b130a057a01dd1d90a4e055c1038f911b5a0514219803b05e21a4c02292cf093d00960398024814f08a457d8bce814b09c4a2b40a3aa9628a204bd54d1455022e19080c3040901de41480e900c5019e842908704fa022a02fcbc706ce30a2017d17129420bac0bf8ab3142500b68ff8104801b019c2ea802d0cde0124006841d26fa1754016867104d619bc2578347001f55642ea8081001e224402f8c7714a500b69be85d501aa00bc1a7800d0856019c04095590d261a9cabf8097005a08bc711825d04ca056c1e58077079a03045338a9303c62c0a04bc587069a0fbc895868b02fa1a22017c00d00ce1754040937d2ab21a4c024873304d6003c5b1858b0b0a07742da402da6fa556436586d30a56160c2989452801b019c017924128a6012403380b1001a161c0178b7d297a49040c085d5138212ec117834f0d4a03ac35383f52522000401681751a2217fc31f8df315250036017937d2482514c03380b11faa16047f8800c805f019c058802f0baa02045bd8915014636a2017c0670162175404b858526fa161c13c86ed00ce00bc05880970b0a1754040805f26fa161c13c80a5026219dc1d340a5a6fa175406a4097a6fa025c8dd40a3895e031204bc0670162028c0178cc1012e175402486770e8a0fba051d55923de162c0ee89ed04c9019e2ea808126fa556421084ab1626019c1a4826b001e00d48f991ed039207844b685ef1481025eaac85e702b5024e02889d6811f0144153408d9766002a012c5d50049016602c85b8810f1a044b94083891a1854229844080df178c01782f106e200cc033891e80d70e04030c411281d01761428b1680b7148c03b4059827a029a028c0ad016652841b58db123e2282c0ea88f6808f0bac047404582ae2dda01fc1d90595004e01492410026061c120403386e20b82016c0bd0785009618784e2802b0fbc0248fda801b19dc0244007800e002c00986d701060052003c00d0856001a006c00b001900560118c2701d201a4414827d0f1607a4409400d978e309c61480fb14fa1ea466e4007801a001c0058029002a202c08b884f01ba036c06f802d0d3a2bd200ac0ab000e159400693b9002600a49208431086e056400a80351c2a4fc200ac029203e002c920802d010e00a413380130006002c9208035190a10ec5df80151c06011c0128c92805b00a492080dd06be0bec028401582ca00540238025028205449f8401584a6356c88592f9293d0036001802901ae03940ae8851001a4c9c28c8046801b10ac42b40078026000c00580292482174c63986eb0102001c1dd800d0c5238fc34b842b08d200540bb802d0da6112c04b858c802b10ac01485d31c62215c6628bd6801b00a4920800b0006004c00383bb0dd6174c7188389071a0034343842b002a00cc942817280671b5456c957902f2047a00ac00b002631cc01485d301021bac920802d02ed00360038393071a0e24639800d0776062c2e98e3105f602043758101070200b44f18c93002a1b544d28f6b1e4a3a1c6ca8e5316060ccc10f812300de02ec26a914d27c23dec26f8f84805b016c6e48856800f174c04086eb1c62040463985f900ba38fc006802d1eba278c0038f4707320fcc070805a800f360402c8f5d19262c0c03780071ec22504794402d80ba00560ce93b88027002c014924101b20ed400993d3034a423c91586b32402374478a8f491e82197c689401380260a3400583b501b2000c014924107de48047a28f4713c60574007801508c6109c03f8584802b00a41da8f471926005440584771af100561da8f4700020d7c0168f268027002c1da80d90052490463985f7056e175c0008d1107de48040098f4711ba0052016c2c5160500562fe8f48800706542d6800301c205cc0058029248203b417d8237046a03bc00a802d00660ad401f93431ba236a201fc6ed076a50bc0094033805249042e9808100b61d74a7d86eb06420acc998402d8b5a000c070800b0052490411b822b002a00b42e9808100b61bac90083b516c900b600180ef01c200b422f915f00622112016c029000602d40778d112482002c07682fb056a16b411b82350462036c00a814b076a0ec49a186c90b1617dc069828680070054005802924821fcc2d695670b6a3db407884f909fa28940b982b500061b3c3648a11233e0ec4022400380523db42da84fd0d660d44920800b01e213e451282b50b5a) (q (ReplayFast.packedGroup 6 0xf2493f808d007e00b44f6940d03d600645af80f50872118c0618f551eb235fc6fa8497092a00e40c64027a4fe331450d8093002e49fc126808d198a286c1b5802d281a00fc011802700f24e6c07a80c31eaa12540344079a82249fc559805d84c21aca013c16d004d000693f8017045253946628a1b06d60004016c047012a505a000c22924fe53946628a1b011a50440d68017005a10e403e80790146194c06a869f0c3a07fc8c0918924d600041ce805d01a1028e359890508161a5c46c817101033c2403d40798906080a016c03f005a08fa02dc08d00f1005e114811b04aa005c046805b00f30d1c0b0831d011207fc8c4405b8452046c12a8017011a49fc3068db91c1234e421c803f05d619ca00bc01704520fcc1a586ab0083225c03d40178452046c12a927f0c1a0fcc8f2879906964a5c18e90a71f8e122c240801701a9009627086270c720102003c0c900490016a06800726a6504433c803f00b21bc4638881f0ff61bec3a9805b281a47fc09e82cb2486070446f800480b7030c03080f50146503202cc00726a6503437894110cf200fc00e8299103e20443fd86fb250216b400c8059016e007414c84250976107c3ae9243101231dc13e86330c8a016c9ac808107fe2af202dc5cd0cf21acc331831c80b3522c03c403f800e4a0401f80b900b200742d680192916097c4504059807e001ca06941100d6019c9f4836700b209f4490403fa81a001ca08867900b600fc03580bd27d2019c06784b8807f01a40039353007e0184a0680f5018643ea02dd3e9281a001ca08867900b61bc402f80cf274a037e142807a80b7001c9a9940d00c20dac02d80f50186028e2908fb300d1001e2188617000d001600280a280bf001402f406d800a01b206ec00504710366002826c81af00140b540d5800a3442069c0051519033e00285e8819b001416640cb800a28ea062c0050a39030e00289e28183001443540bf800a27ba05ec005240102ee002877c816b00145d640b1800a2662055c005132502960028b9a812f001461e4081800a285203fc005170501ee0028b0280ef00145b8406b800a318a034c0051979019e0028c2880c3001467b4055800a2ffa025c00519b901260028a448083001455b403d800a29f2012c00515b5006e0028aa0801f001452f400da01a03d2004c52301e900162ad8005175632c400640058ab6003400485ab00d209f4007800500ce006c84287931062158c3e784bb0856335a00dc61718350056172869515bd003e0ca800d00122eccaac8024801b006ca074009995e002400681952ab210ac007802902de14d413e8a6d000a019c094879310621f3c451400f940e003600d87fd00c203a4414878b001a29b400d8c2519da421413e8535084a154c25d400d80c203a4418801b032a0024175836b14ee0ffc62d400980122c440048005001a3bc441887b900ce28ac59d8b84801b002400280670c7a2f02004c00d00120122006c00905220292004ca07196214d4006806700120a0400780e910521e2c1b4400f832a32bc32a8014801b019c00482810dae00340748829106220ac3c587b906f21afc007803d0046010429a901d032a019c61f93d507b6012c25d807f0caa514a025c46322c900f600480670502003407488290f160dfc09e91ff001e14d480e81950baa2c84128400f8012003421384bb0862019c14080e910521e2c1bc86b906fe05d400781491232312a007c55f14c100361da8195000a281c65785350caa46ec03d800d17110026658895c800b00f40028caf032a019c02580090a6a0ed47458b490ca653a4216861316a90026004800f0521012e0078048807b003c00d8caf084a4f42004c1950d22003c00d8005032a45ac65789eb001201ac01e87fc8013006c5fc4005801e03a4414878b000a00240ca8e8b00960dbc1b6952704b20d8c00d8055062a01dc1bd8bbc80ef006c09e87a708662b8202ac009000a0dbc0ca836d2a4e096402580b706c603a4414878b001e153c00d832504fa0de45d7404b801206543488823000a0dbc1b6952704b23a2c1b586d30dd6003c14895031f52520c17980ed022a019c00d82a90866012c02a8ae104390026002836b01d220a4007801b0dae01dc00489f9154a204a004c195000a0024040836b1d160b9464782d30d220d8c36980e910521e7437581750702196404b84f305423d847a390950b0e3d740e083c70655025e3298cae81030654a938691000a1bac2ed838901010026002836301d220a43c5800f01561bac04b80088157006c13e8379177900260ca9527000a0dbc1b680090649025e0ca8e8b0d2245ac00788850d5a0c5c29a84f3054208240e98af28103230431886531fa501de0078076800b0014040800f032a1bac2ed86d52a4e123c28d80e910521fa400d80ab1b9203d40fb809681571bac2ed86d50a3603a401180ab0162194c07383368163033c4de4005832a176c37586d50a3603a441487e9001e006c0028425016100160ca80050bb61bac36a83ed016a176cab58691129e36aa05ac1950bb61bac36a851b01d220a43f4800f003602c601186912a4e208c247809701e902060ca800f0036020405887fc815720a43f4801b015603d2058c5db0dd61b5428d80e910521fa400d8dc901ea07dc055d527091e025e51f8572810306548b585db0dd6) (ReplayFast.packedGroup 6 0x76407a401d8a5203d200bc58f0b8d005641a80f70d81001e2cd803c8007049457740018002000c002806a8007000c0008007002a3a2c06a801722e20fac1b583d7039a0704a0885cb003a275c153835f15e649a413e802f03e609942f0867315fa123c25780f512fe030c2bb8f070fd618cc9c4401d800600040038015002e0dac1eb83e907d645c402884c723420c6c027801d03c2024454f888f04d201c434f8040803b00040018007002a005c8b88051098e0dac0e683e907d6244a00bc0030002001c00a8a1b157603e400b801d05124b340a3401da826131a00bc0011436000c003801502c20a9c54e86d1079619d49b580130581005674580d5003a109400b80f309760054032827d028e026c00994110b9618dc02382991485001e0008003000e109400a801700ca051c04d8013008e01bc9f2401786be486a003c01706d6073400340178026001e01b94108003001c00080170482504401b8001002e0904a0883db004a00c406f93e8804b000c00b8e8b01aa0004120831d06a24f34003802307b600b4a08802300f618e40d04017a81a1bc40058007019a000c000831d064602741ae835f06a255dc00b8025153a03e436983cb00321632012cdb10056073c08e4017a81a002ca0885cd0de2001c066800300020c74191809d06ba0d4400b8a9d0056030c001800b000e0334a0686f12822173400b8001063a0d7454e85ad166e0c8cabb802501661a9c3568f190b4e0e341c88e4b01a5005e062802306d6015406e931727d10006003800307b6000400b80292ab205ba00bc27d0062504400b80378cfe01a2018c6bf01e64fa4035878d0512035a00bce8b01aa50442e5827d00462bba007d3a527d100061ed800704fa503400580b5019a003c00081d91fe20ebc14a40018002069c00b402d9f6a025a000c3db000e09f4a06800b016a0334007800300020f5c01680b3153100961b98b94801f50449e68023004a1674007402d80160dc414a401781ea002c00380cd016a008c00183d70382030c05d85751a9e4fa2003c01d00060004003808d18024a5c94081a70d6200b2003c017000e002c940801d270a236411380570069001e00b940d0016504433c93cd003a03d4379802300060f6c18e8351000d00ae9e6802307b60dac1eb86fb1f6a07043a980490c0e07e200bd3b90006109c9408017005620641f5807302fd005e9dc84272502000c5198001002e1b4c36686d106d60dcc0f6867114162aec3a4834f2306009e1da806c802f109c00e889f03220f5a00ac02b00ca2062001c01500060c5c17583c9012a522a00ac003062e0f34000820905d6002c066800306a250341ed86f126a631c4003cfb500d5000e175940d0de20f3416980310016504406685cd000e03d40018c71054a25246b28685091e18cc3598a31291d000e0188003004d001e1758031001603349a99411000612eca0682e705a600041ed856b12fe00dca08940d05a60054192809d002e001c05240378ad625fc378884b004900c600184bb05d60f3400083db18025034378800b00b2504433c93530ab2003e62586c1001d009e175800b007e10e2012c0d921b6025a00bc5cd0cf21254221816280070baca0683cd05a60004005941126a619e42e680030a22300400e829913461a1402e400385d6503400594110b9a19e49a983cd068e02641698003002e31c4a0686f107b6268c75586850d66145c20b8a0d01ea032c24a80d921b5005e00182eb281a002ca0885cd0cf24d4c173834701320b4c0008015007e008c00b83eb1b7202143594017820e0ed4040401586320a54029808a80070054175803f004618cc00580032821005631982eb001650446388003a81a19e4378807b006e0a149f44001845200045448015045200041af800304760f6c965808d002e50449a9807f281a02d401f867902cd0056114800106be000c1a883db2596005400bc36b22e20bac13289eb23e2023c33981d51a5900560469411281a02d401f867900460a8c035400386820006114800100f200040018229002a016c31994112256479405f9297063a27c413e89eb019a00fc1104015a4fe000400194110452183435591e5017e0fbc94b831d04fa27c43ac89eb01aa033401f93e900460092000c0010776000400b8321079a00540d7820a802f005c1f48001002a49fc0019411045202b402880b30172095ca06803f0366008c013803104c200e2018c023282212ec130819e804f36e421c4017876a000200ad27f0452356c12a8e030236009a001c2290006023412a810d13ae002a001c029000208a402d811b04ae09540d781a90b5649fc30680eb07e60fbc3cc8bd9108a0d2c94e839103fe00c439783fb000618a423080c31e0e0352000c229002e000402d80290452000400a80799ab60fca00ac07d002a08a4000927f29320fcca37803f00f2028415c94ee80fb000411483f323ca4a5c6ad40158002005403cc22907e647940448d5a802b008ca088229002e00041f7805b0c6652641f991e528de1e640718d5b063a09f4a16940d0142210400a405ba2561aca000c017045249fc0008d5b04aa380c013c10d014e0c844eb827d05a6009a01cca5b0105009ea06800b2822173433c93530de2009c52189a30c664eea013c0c1000a008a000c05b002e08a4000802704ae4b9408689d70642))) (q (ReplayFast.packedGroup 5 0x1d200dc0030032019c03583df07c202fca0886d9002601a433f8599106e1f9c007806101560044122824701fe055c8ec8041001a4fa4002849100e9006600180bf00d6504436c8067002601a433f8599106e1f9c37d87a3001e018405880ab0022006407f815723b201040068dc527d2017c01c876b2ade124412d82a321b6456400f81c50b51006603594110db2510200ac6d9103e1fec94d80c71b362bbc92181090b9e1dba009c00f084a004601b8060801f01842a2804a80170704247802e800b1cc482785992072189c02180ff06ce14bc37a81eb23b210ac0a6851b282200440e38f9d010e0b6c6914001800201ac0028013001e002ca088001281a19e405a8007002a4fa2009c06b001e00f400594110002503433c80b50db2004a00ac01b00390006000900f0016003c17594a111c6501c8e683d50d261b4c36683730032008400a8225045a00ac0238a330e92009a00ad4070d26403c1328af3002a275a010c2eb174d00660059411052603542e58001294247341b9800f11c6403c36c80191032013200cc6cd06c61b4c24780070e060064014401585d60f441b983d511c6036c0549507005231da009c01b0029002e00980012942002a00eccff00a9006e024804a801b146c00485a50b1e22b2001c00f001a1bcc00d801d005a504434080030de61b0c00fc68112e64fa200dc00d0072007c025851f0046003c256802d28221a0436c801b1376549a00dc0d5003e012c011800d0de6504401682490042006a00fc425001a003c25683b7004a407c01d8425001e19842568031003e178c01982f103a2085c52581f3015e01142b24031883e198443d4025801e19842568e8b2a4e0bc4254887a803b008c00784ad0b1e068c01282a9004a00740198d8d27ed00b60078076804300342c886f300422ec4a084021801e1984031400d804a198400784ad001a00b4010802f09fa230a006c00f095a007401982a918ee00d4529800c803b0074014802e803300e403080dd1149003e01f800f004a0234a08859900020f541e982d305d61b4ca06802f091e2522007c08d28221bcc2c78031281a0bac00c80690cfe00048e6940707aa0d8c349869503a208340074031806200fe00c8068806319640469411007e1b64025851f00723eca010c0250061006600083cf0496198402780b902c2014404a8019021e0dcc9d7802114e22afc60040518cc202e40b085ab1732134c07781d10a22082c6008cc50819013e00083cf00b101269f481490079011e46c86208083002429c40398b4a018201bc54d097500c62c480f4805f162c07a402d895e03d2015c1df01e900a625880f4804b) (q (ReplayFast.packedGroup 3 0x19c001803d00c2001ca0886d9002601a433f80bf106e1f9c850883d0ea2035c00481f5027a0102004c06b002601a4a08867f000600f400386d9000a01dc00080bf107a1d443eb8067001e018441b87e72142002400580d721b607c41df8ecb27d1002e3b2800b04ed001600180d7007a004c034800f05fa027c00286f32522346468e8041035e094a002c2fd024a000c06b803d000e504400980690cfe02ac03586d9107a436c3a887d709ba066c2818014800701842a8801b00060064033806b07be0f8405f94110db2004c034867f0b3220dc3f3800f00c202ac00880ff02ae4764020800d27d2001400b84910a0e) (ReplayFast.packedGroup 0 0x8800f0856003c00280770002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36964 : (runProg 6 (evenMask 217) (s36964,get4 s36964 0) p36964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s36964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z683,(R Z4899 u124 124),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5509 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z7025,Z2630,Z2630⟩⟩,⟨⟨(R Z188 u84 84),Z4100,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z875,(R Z5058 u84 84),Z875,Z875⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨(R u62 Z2790 62),Z7276,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4384,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨Z2030,(R (R Z5834 u63 63) u127 127),Z2030,Z2030⟩,⟨Z3321,(R Z7596 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z540,(R (R Z4691 u63 63) u127 127),Z540,Z540⟩,⟨Z1341,(R (R Z5346 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2336,(R Z6846 u28 28),Z2336,Z2336⟩,⟨Z3546,Z7834,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z723 7),(R (R Z4936 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1744 98),(R (R Z5565 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2657,Z7077,Z2657,Z2657⟩⟩,⟨⟨Z268,(R Z4168 u84 84),Z268,Z268⟩,⟨Z935,(R (R (R Z5086 u84 84) u90 90) u124 124),Z935,Z935⟩,⟨Z1898,(R Z5719 u107 107),Z1898,Z1898⟩,⟨(R u120 Z2910 120),(R Z7360 u28 28),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z387,(R Z4478 u107 107),Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5231,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6111,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩,⟨⟨Z573,(R Z4742 u107 107),Z573,Z573⟩,⟨Z1385,(R Z5374 u90 90),Z1385,Z1385⟩,⟨(R u62 Z2368 62),Z6888,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z771 48),(R Z4983 u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1763 98),(R (R Z5608 u96 96) u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2680,(R Z7134 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z298,Z4236,Z298,Z298⟩,⟨Z974,(R (R Z5123 u84 84) u96 96),Z974,Z974⟩,⟨Z1928,(R Z5756 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7459,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R (R Z4552 u63 63) u127 127),Z452,Z452⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,⟨Z3441,(R Z7735 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4789 u90 90),Z599,Z599⟩,⟨Z1461,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6922 u28 28),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z819 1),(R (R Z5020 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z5649 u63 63) u96 96) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,Z7193,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4306 u90 90) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1050,(R Z5149 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z5792 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7520,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4614 u107 107) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2258 44),Z6799,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3500,(R Z7768 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z644,(R (R Z4848 u63 63) u127 127),Z644,Z644⟩,⟨Z1556,Z5460,Z1556,Z1556⟩,⟨(R u121 Z2550 121),Z6960,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4906 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5530 u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2642,(R Z7043 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4125 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z887,(R (R Z5064 u84 84) u107 107),Z887,Z887⟩,⟨(R u98 Z1860 98),Z5698,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2848 u56 56),Z7295,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4399,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1089,(R Z5198 u90 90),Z1089,Z1089⟩,⟨(R Z2053 u56 56),(R Z5858 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3328,Z7621,Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4708 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5353 u90 90),Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),Z6864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3563,Z7846,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z739 71),(R (R Z4950 u90 90) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1751 98),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2661,Z7082,Z2661,Z2661⟩⟩,⟨⟨Z285,(R (R (R Z4186 u63 63) u84 84) u127 127),Z285,Z285⟩,⟨Z942,(R Z5096 u84 84),Z942,Z942⟩,⟨Z1903,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1903,Z1903⟩,⟨(R u120 Z2914 120),(R Z7401 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4510 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R Z5238 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6409 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7690 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z578,(R (R Z4752 u84 84) u90 90),Z578,Z578⟩,⟨Z1389,(R (R Z5380 u90 90) u124 124),Z1389,Z1389⟩,⟨Z2412,Z6892,Z2412,Z2412⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3978 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z779,(R Z5000 u124 124),Z779,Z779⟩,⟨Z1787,(R (R Z5615 u96 96) u124 124),Z1787,Z1787⟩,⟨(R Z2687 u56 56),Z7153,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4266 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z982,(R Z5132 u84 84),Z982,Z982⟩,⟨(R Z1950 u34 34),Z5762,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u121 Z2955 121),Z7477,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨(R u71 Z1171 71),Z5264,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2245 44),Z6762,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3447,(R Z7740 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z620,Z4815,Z620,Z620⟩,⟨Z1484,Z5420,Z1484,Z1484⟩,⟨Z2507,Z6930,Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,⟨(R u65 Z840 65),(R (R Z5027 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z5659,Z1825,Z1825⟩,⟨Z2757,Z7202,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4315,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5803 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z7530 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,(R (R (R Z4620 u63 63) u107 107) u127 127),Z499,Z499⟩,⟨(R u57 Z1248 57),(R Z5301 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2262 44),(R Z6808 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3506,Z7789,Z3506,Z3506⟩⟩,⟨⟨Z651,(R (R Z4858 u63 63) u127 127),Z651,Z651⟩,⟨Z1590,(R Z5471 u124 124),Z1590,Z1590⟩,⟨(R Z2581 u34 34),Z6975,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R Z4915 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z7058 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5071 u84 84) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5704 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u120 Z2852 120),Z7302,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4436 u96 96) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2068 120),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3351,Z7630,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4720 u63 63) u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1374,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1374,Z1374⟩,⟨(R u62 Z2354 62),Z6875,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),(R Z4957 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1755 98),(R (R Z5596 u96 96) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2665,Z7105,Z2665,Z2665⟩⟩,⟨⟨Z289,Z4195,Z289,Z289⟩,⟨Z961,(R (R Z5102 u84 84) u96 96),Z961,Z961⟩,⟨Z1914,(R (R Z5731 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7421,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4519 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2140 44),Z6720,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3413,(R Z7695 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z586,(R (R Z4766 u84 84) u124 124),Z586,Z586⟩,⟨Z1393,(R (R Z5386 u90 90) u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6898,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4012,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z806 u112 112),Z5006,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1791,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1791,Z1791⟩,⟨Z2695,Z7166,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z315 7),(R Z4276 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z996 u28 28),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u98 Z1963 98),(R Z5777 u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2962 121),Z7488,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,Z4572,Z470,Z470⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6782,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3456,(R Z7753 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z628,(R (R Z4829 u96 96) u107 107),Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6940,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨(R u65 Z849 65),(R (R Z5035 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1835 44),Z5668,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7236,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4335 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,(R Z5168 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7581,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,Z4636,Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z6829 u28 28),Z2313,Z2313⟩,⟨Z3522,Z7821,Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z4866 u124 124),Z657,Z657⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5476 u107 107),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u98 Z2589 98),(R Z6992 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1739 98),(R Z5549 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2651,Z7067,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u120 Z2858 120),Z7337,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5220 u124 124),Z1108,Z1108⟩,⟨(R Z2078 u112 112),Z6043,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3357,(R Z7649 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z557,(R (R (R Z4732 u63 63) u124 124) u127 127),Z557,Z557⟩,⟨Z1378,(R Z5367 u90 90),Z1378,Z1378⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6884,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,(R (R Z4965 u63 63) u127 127),Z754,Z754⟩,⟨(R u98 Z1759 98),(R Z5602 u96 96),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2670,Z7123,Z2670,Z2670⟩⟩,⟨⟨Z293,Z4215,Z293,Z293⟩,⟨(R Z968 u84 84),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,(R Z5748 u124 124),Z1922,Z1922⟩,⟨(R u57 Z2941 57),(R Z7447 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4531,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),Z5252,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6737,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3425,Z7721,Z3425,Z3425⟩⟩,⟨⟨(R Z595 u108 108),(R Z4775 u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z6915,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5012 u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1813 u107 107),(R (R Z5641 u96 96) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,Z7182,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4290 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5144 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5784 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7499,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4586 u63 63) u127 127),Z481,Z481⟩,⟨(R Z1206 u56 56),(R (R Z5276 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6791,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3471,(R Z7760 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z635,(R Z4840 u107 107),Z635,Z635⟩,⟨(R Z1499 u125 125),Z5454,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),(R Z6949 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩,⟨⟨⟨Z165,Z4091,Z165,Z165⟩,⟨(R u65 Z856 65),(R (R Z5050 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1845 98),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2777 62),(R Z7252 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4376,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1074,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z5824,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7591 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z520,Z4676,Z520,Z520⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,(R Z6839 u28 28),Z2320,Z2320⟩,⟨Z3530,Z7826,Z3530,Z3530⟩⟩,⟨⟨(R Z677 u30 30),(R Z4872 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1614,(R (R Z5498 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2613,Z7002,Z2613,Z2613⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,(R (R (R Z4903 u63 63) u124 124) u127 127),Z689,Z689⟩,⟨Z1659,(R Z5511 u96 96),Z1659,Z1659⟩,⟨Z2632,Z7029,Z2632,Z2632⟩⟩,⟨⟨Z189,Z4106,Z189,Z189⟩,⟨Z877,(R Z5059 u84 84),Z877,Z877⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R u62 Z2792 62),Z7281,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4387 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z1082,Z1082⟩,⟨(R u48 Z2032 48),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4692 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1358,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,⟨Z3547,Z7835,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),(R Z4941 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1746 98),Z5573,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2658,Z7079,Z2658,Z2658⟩⟩,⟨⟨Z269,(R Z4170 u84 84),Z269,Z269⟩,⟨Z938,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z938,Z938⟩,⟨Z1899,(R Z5720 u107 107),Z1899,Z1899⟩,⟨(R u120 Z2911 120),Z7381,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5234 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6151,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z7680,Z3380,Z3380⟩⟩,⟨⟨Z574,Z4743,Z574,Z574⟩,⟨Z1386,(R Z5376 u90 90),Z1386,Z1386⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z774 48),(R Z4987 u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1764 98),(R Z5609 u96 96),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2681,(R Z7135 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z304 7),Z4240,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,(R (R (R Z5125 u84 84) u96 96) u124 124),Z976,Z976⟩,⟨Z1940,(R Z5757 u107 107),Z1940,Z1940⟩,⟨(R u57 Z2946 57),Z7469,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R Z4556 u107 107),Z453,Z453⟩,⟨(R u71 Z1165 71),(R Z5259 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,Z6753,Z2209,Z2209⟩,⟨Z3443,(R Z7736 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R Z4790 u90 90) u107 107),Z609,Z609⟩,⟨(R Z1469 u30 30),(R (R Z5413 u90 90) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6925,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R Z5021 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),Z1818,Z1818⟩,⟨Z2741,Z7197,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,(R Z5151 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z7522 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4616 u107 107) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1235,(R Z5290 u124 124),Z1235,Z1235⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6801,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩,⟨⟨Z646,Z4849,Z646,Z646⟩,⟨Z1574,(R (R Z5463 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u121 Z2551 121),(R Z6961 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4907 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5531 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2643,Z7048,Z2643,Z2643⟩⟩,⟨⟨Z194,(R (R Z4127 u84 84) u90 90),Z194,Z194⟩,⟨Z897,(R Z5065 u84 84),Z897,Z897⟩,⟨Z1863,(R Z5700 u124 124),Z1863,Z1863⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7297 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4407,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1097 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2057,(R (R Z5859 u63 63) u127 127),Z2057,Z2057⟩,⟨Z3333,Z7622,Z3333,Z3333⟩⟩,⟨⟨Z546,(R Z4714 u124 124),Z546,Z546⟩,⟨Z1370,(R (R Z5354 u90 90) u107 107),Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),Z6866,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3564,Z7848,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z740 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1752 98),(R (R Z5589 u96 96) u107 107),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,Z7084,Z2662,Z2662⟩⟩,⟨⟨Z286,(R (R (R Z4187 u63 63) u84 84) u127 127),Z286,Z286⟩,⟨Z943,(R Z5098 u84 84),Z943,Z943⟩,⟨Z1905,Z5726,Z1905,Z1905⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7409,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4511 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z5241 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z6411 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7691 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z580,(R Z4754 u84 84),Z580,Z580⟩,⟨Z1390,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1390,Z1390⟩,⟨(R Z2427 u63 63),Z6894,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z3988 u90 90),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z785,(R (R Z5001 u63 63) u127 127),Z785,Z785⟩,⟨Z1788,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1788,Z1788⟩,⟨(R Z2689 u56 56),Z7156,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4271 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z983,(R Z5133 u84 84),Z983,Z983⟩,⟨(R u98 Z1951 98),(R Z5766 u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2956 121),Z7480,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z461,Z4567,Z461,Z461⟩,⟨(R u71 Z1172 71),(R Z5266 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2246 44),Z6773,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3449,(R Z7749 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z621,Z4821,Z621,Z621⟩,⟨Z1485,(R Z5431 u96 96),Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6931,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,⟨(R u65 Z843 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1826 44),(R (R Z5662 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2761,Z7204,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z4327,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,(R (R Z5159 u84 84) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R (R Z5805 u107 107) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z7547,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,Z4627,Z500,Z500⟩,⟨(R u121 Z1274 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3508,Z7794,Z3508,Z3508⟩⟩,⟨⟨Z652,(R Z4859 u107 107),Z652,Z652⟩,⟨Z1591,(R (R Z5472 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2582,Z6976,Z2582,Z2582⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R Z4917 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5542 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1877,Z1877⟩,⟨(R u120 Z2854 120),Z7305,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4446 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1102 u30 30),Z5211,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2069,(R (R (R Z5871 u63 63) u124 124) u127 127),Z2069,Z2069⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R (R Z4729 u63 63) u124 124) u127 127),Z551,Z551⟩,⟨Z1375,(R Z5363 u90 90),Z1375,Z1375⟩,⟨(R u62 Z2356 62),Z6876,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4958,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1756 98),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2666,Z7112,Z2666,Z2666⟩⟩,⟨⟨Z290,Z4199,Z290,Z290⟩,⟨(R Z964 u84 84),(R (R Z5106 u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z5739,Z1919,Z1919⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7434 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4520 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),Z5247,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2149 44),Z6729,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3415,Z7703,Z3415,Z3415⟩⟩,⟨⟨Z589,(R (R (R Z4767 u63 63) u84 84) u127 127),Z589,Z589⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6899,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4014 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z5008,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1792,(R (R Z5630 u96 96) u124 124),Z1792,Z1792⟩,⟨(R u120 Z2698 120),Z7170,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4279 u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R Z5138 u84 84),Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5778 u63 63) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7490,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4574,Z473,Z473⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨(R u44 Z2250 44),(R Z6783 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3458,(R Z7754 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z629,(R (R Z4836 u96 96) u124 124),Z629,Z629⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5445 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6941,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩⟩,⟨⟨⟨Z162,Z4083,Z162,Z162⟩,⟨(R u65 Z851 65),Z5043,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1836 44),(R Z5670 u124 124),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7243,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4339,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1070,(R Z5178 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5812 u107 107) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7586,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z517,(R Z4642 u124 124),Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5317 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,Z6832,Z2316,Z2316⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨Z663,(R Z4868 u107 107),Z663,Z663⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5479 u107 107) u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u98 Z2596 98),(R Z6994 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R Z4928 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1740 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2652,Z7070,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,(R (R Z5078 u84 84) u90 90),Z917,Z917⟩,⟨Z1894,(R Z5715 u124 124),Z1894,Z1894⟩,⟨Z2863,Z7347,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R (R Z5221 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2083,Z6047,Z2083,Z2083⟩,⟨Z3359,(R Z7650 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z559 44),Z4739,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1379,(R (R Z5371 u90 90) u124 124),Z1379,Z1379⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6885,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,Z4971,Z758,Z758⟩,⟨(R u98 Z1760 98),(R Z5604 u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2674,Z7126,Z2674,Z2674⟩⟩,⟨⟨Z294,(R Z4219 u107 107),Z294,Z294⟩,⟨Z969,(R (R Z5115 u84 84) u96 96),Z969,Z969⟩,⟨Z1923,(R (R Z5749 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u57 Z2942 57),(R Z7448 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,Z4536,Z436,Z436⟩,⟨(R u7 Z1149 7),Z5253,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2194 44),(R Z6738 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩,⟨⟨(R Z596 u108 108),(R Z4782 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5406 u90 90) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6918,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨Z1814,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1814,Z1814⟩,⟨Z2722,Z7183,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z320 71),(R Z4291 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R (R Z5146 u84 84) u124 124),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7506,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4587 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1207 u56 56),(R Z5279 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6793,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3472,(R Z7761 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z637,Z4841,Z637,Z637⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6950,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩⟩,⟨⟨⟨Z166,Z4092,Z166,Z166⟩,⟨Z859,(R (R Z5053 u63 63) u127 127),Z859,Z859⟩,⟨(R u98 Z1847 98),Z5681,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u62 Z2780 62),(R Z7254 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4379,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1075,(R (R Z5185 u84 84) u124 124),Z1075,Z1075⟩,⟨(R u71 Z2022 71),(R Z5826 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7592 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z522,Z4680,Z522,Z522⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2321,(R Z6841 u28 28),Z2321,Z2321⟩,⟨Z3531,Z7830,Z3531,Z3531⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4874 u107 107) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z7004,Z2619,Z2619⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z700 u110 110),(R Z4904 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z7034,Z2635,Z2635⟩⟩,⟨⟨(R Z190 u84 84),(R Z4114 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z879,(R (R Z5060 u84 84) u96 96),Z879,Z879⟩,⟨(R u98 Z1856 98),(R Z5696 u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2825,Z7285,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4388 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1083,(R Z5193 u90 90),Z1083,Z1083⟩,⟨(R u48 Z2041 48),(R Z5855 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3323,Z7613,Z3323,Z3323⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4706 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6851,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3548,Z7840,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),(R Z4942 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1749 98),(R (R Z5576 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2659,Z7080,Z2659,Z2659⟩⟩,⟨⟨Z271,(R Z4172 u84 84),Z271,Z271⟩,⟨Z940,(R Z5091 u84 84),Z940,Z940⟩,⟨Z1900,(R Z5721 u107 107),Z1900,Z1900⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7398,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5235 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6159,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7685,Z3382,Z3382⟩⟩,⟨⟨Z575,Z4747,Z575,Z575⟩,⟨Z1387,(R Z5377 u90 90),Z1387,Z1387⟩,⟨(R u48 Z2402 48),Z6890,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 Z777 48),(R (R Z4989 u96 96) u124 124),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1765,(R Z5611 u96 96),Z1765,Z1765⟩,⟨Z2682,Z7140,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z305 7),(R Z4255 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z977,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z977,Z977⟩,⟨(R Z1945 u34 34),(R (R Z5759 u107 107) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2947 57),Z7472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4559,Z456,Z456⟩,⟨(R u71 Z1167 71),Z5262,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6754 u28 28),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3445,(R Z7738 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z615,(R (R Z4797 u90 90) u124 124),Z615,Z615⟩,⟨(R Z1470 u30 30),(R (R (R Z5414 u63 63) u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6926,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),(R Z5023 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1823 44),(R Z5654 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2743,Z7199,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5153 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7524 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u57 Z1239 57),(R (R Z5291 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 (R u44 Z2260 44) 48),Z6804,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3503,Z7780,Z3503,Z3503⟩⟩,⟨⟨Z647,(R Z4850 u107 107),Z647,Z647⟩,⟨(R Z1578 u63 63),Z5467,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2560,Z6962,Z2560,Z2560⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4910 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5532,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2644,Z7051,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨(R Z1869 u108 108),(R (R Z5701 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7298,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4419 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1098 u30 30),(R Z5202 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2059 120),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3339,Z7625,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4716 u124 124),Z547,Z547⟩,⟨Z1372,(R Z5357 u90 90),Z1372,Z1372⟩,⟨(R Z2347 u125 125),Z6867,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3566,Z7852,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),Z4955,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1753 98),(R Z5593 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2663,Z7096,Z2663,Z2663⟩⟩,⟨⟨Z287,(R (R (R Z4188 u63 63) u84 84) u127 127),Z287,Z287⟩,⟨Z956,(R (R Z5100 u84 84) u124 124),Z956,Z956⟩,⟨Z1908,Z5727,Z1908,Z1908⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7412,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4512 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z5243 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z6713,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,(R Z7692 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z4758 u84 84),Z583,Z583⟩,⟨Z1391,(R (R Z5382 u90 90) u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6895,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z795,Z5002,Z795,Z795⟩,⟨Z1789,(R (R Z5621 u96 96) u107 107),Z1789,Z1789⟩,⟨(R Z2691 u56 56),Z7158,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4274 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z986,(R Z5134 u84 84),Z986,Z986⟩,⟨Z1954,(R (R Z5767 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7481,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4568,Z462,Z462⟩,⟨(R u71 Z1174 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z6779,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3452,(R Z7751 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z625,(R (R Z4825 u63 63) u127 127),Z625,Z625⟩,⟨Z1487,(R Z5432 u96 96),Z1487,Z1487⟩,⟨(R u57 Z2512 57),Z6934,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨Z158,Z4076,Z158,Z158⟩,⟨(R u65 Z845 65),Z5030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1827 44),(R Z5663 u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2764,Z7216,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z4331,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7568 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z503,Z4628,Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5308 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2304,Z6813,Z2304,Z2304⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩,⟨⟨Z653,Z4862,Z653,Z653⟩,⟨(R Z1600 u96 96),(R Z5473 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2584 u34 34),Z6980,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),(R (R Z4919 u84 84) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5545,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z7063,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5708 u107 107),Z1879,Z1879⟩,⟨(R u120 Z2855 120),Z7314,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4454 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z5213 u107 107),Z1103,Z1103⟩,⟨(R u120 Z2072 120),Z6029,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3353,(R Z7643 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1376,(R (R Z5364 u90 90) u107 107),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z6881,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1757 98),(R Z5598 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2668,Z7113,Z2668,Z2668⟩⟩,⟨⟨Z291,Z4207,Z291,Z291⟩,⟨(R Z966 u84 84),(R Z5111 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R Z5741 u124 124),Z1920,Z1920⟩,⟨(R u57 Z2938 57),Z7442,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4523,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z5248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u34 34),Z6734,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3422,Z7713,Z3422,Z3422⟩⟩,⟨⟨Z593,Z4772,Z593,Z593⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6900,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4020,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5010 u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1794,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1794,Z1794⟩,⟨(R u120 Z2704 120),Z7173,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4283 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,(R Z5140 u84 84),Z1030,Z1030⟩,⟨Z1977,(R Z5781 u124 124),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7491 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z477,Z4576,Z477,Z477⟩,⟨Z1203,Z5273,Z1203,Z1203⟩,⟨(R u44 Z2251 44),Z6786,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3469,(R Z7756 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z631,Z4838,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),Z5446,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6944,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩⟩,⟨⟨⟨Z163,Z4084,Z163,Z163⟩,⟨(R u65 Z853 65),(R Z5045 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R (R Z5671 u63 63) u127 127),Z1837,Z1837⟩,⟨(R (R Z2770 u118 118) u125 125),Z7246,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4347,Z334,Z334⟩,⟨Z1072,(R Z5179 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z518,(R Z4644 u124 124),Z518,Z518⟩,⟨(R Z1282 u90 90),(R (R Z5318 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6834,Z2318,Z2318⟩,⟨Z3525,Z7824,Z3525,Z3525⟩⟩,⟨⟨(R Z675 u30 30),(R Z4870 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u98 Z2602 98),(R Z6998 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1741 98),(R (R Z5557 u107 107) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z247,(R Z4159 u84 84),Z247,Z247⟩,⟨Z924,(R (R (R Z5079 u84 84) u90 90) u107 107),Z924,Z924⟩,⟨Z1895,(R (R Z5716 u63 63) u127 127),Z1895,Z1895⟩,⟨(R Z2877 u127 127),(R Z7356 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4470,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5224,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6063 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7658,Z3372,Z3372⟩⟩,⟨⟨(R u44 Z561 44),Z4740,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1381,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1381,Z1381⟩,⟨(R u62 Z2365 62),Z6886,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z761,(R (R Z4978 u63 63) u127 127),Z761,Z761⟩,⟨(R u98 Z1761 98),(R (R Z5606 u96 96) u124 124),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2675,(R Z7128 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z295,Z4223,Z295,Z295⟩,⟨Z971,(R (R (R Z5118 u84 84) u96 96) u107 107),Z971,Z971⟩,⟨Z1924,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z7450 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,(R Z4548 u124 124),Z440,Z440⟩,⟨(R u71 Z1158 71),Z5254,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2196 44),Z6746,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3428,Z7730,Z3428,Z3428⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4786 u90 90) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6919,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R (R (R Z5646 u63 63) u96 96) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2729,Z7186,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z321 71),(R Z4292 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4592 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u120 Z1212 120),(R Z5281 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6795,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3495,(R Z7766 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z638,Z4845,Z638,Z638⟩,⟨Z1554,Z5458,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6953,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨Z182,Z4098,Z182,Z182⟩,⟨Z864,(R (R (R Z5056 u63 63) u124 124) u127 127),Z864,Z864⟩,⟨(R u98 Z1848 98),(R Z5685 u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2781 62),(R Z7255 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4380,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R Z5827 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z525,(R Z4686 u124 124),Z525,Z525⟩,⟨(R Z1312 u28 28),(R Z5336 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,(R Z6843 u28 28),Z2332,Z2332⟩,⟨Z3534,Z7831,Z3534,Z3534⟩⟩,⟨⟨Z679,(R (R (R Z4875 u63 63) u107 107) u127 127),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5505 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7007,Z2620,Z2620⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4905 u84 84) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5527,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2640,Z7036,Z2640,Z2640⟩⟩,⟨⟨(R Z191 u84 84),(R Z4124 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z882,(R Z5063 u84 84),Z882,Z882⟩,⟨(R u98 Z1857 98),(R (R Z5697 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7290,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4391,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R Z5197 u90 90),Z1088,Z1088⟩,⟨(R u48 Z2045 48),(R (R Z5856 u63 63) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3326,Z7615,Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4707 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5352 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6854,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3550,Z7842,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),(R Z4946 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1750 98),(R (R Z5583 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2660,Z7081,Z2660,Z2660⟩⟩,⟨⟨Z272,(R Z4176 u84 84),Z272,Z272⟩,⟨Z941,(R Z5092 u84 84),Z941,Z941⟩,⟨Z1902,(R (R Z5723 u107 107) u124 124),Z1902,Z1902⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7400,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5237 u96 96),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6363 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4749 u124 124),Z577,Z577⟩,⟨Z1388,(R Z5378 u90 90),Z1388,Z1388⟩,⟨(R u48 Z2408 48),(R Z6891 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 Z778 48),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1773,(R Z5613 u96 96),Z1773,Z1773⟩,⟨Z2686,Z7143,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),(R Z4259 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z980,(R Z5130 u84 84),Z980,Z980⟩,⟨(R Z1949 u34 34),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2948 57),Z7474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z458,Z4560,Z458,Z458⟩,⟨(R u71 Z1169 71),Z5263,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2244 44),Z6757,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3446,(R Z7739 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z4804 u107 107),Z618,Z618⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6927,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4063,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),(R Z5025 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨Z2744,Z7200,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,(R (R Z5155 u84 84) u124 124),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5802 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7529 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R (R Z4619 u63 63) u107 107) u127 127),Z493,Z493⟩,⟨(R u57 Z1242 57),Z5299,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6807,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3505,Z7785,Z3505,Z3505⟩⟩,⟨⟨Z649,(R Z4857 u124 124),Z649,Z649⟩,⟨(R Z1579 u63 63),Z5469,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2561,Z6969,Z2561,Z2561⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z705,(R Z4911 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7056,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5069 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5703 u124 124),Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z7301,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4422 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1100 u30 30),(R (R Z5206 u90 90) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2062 120),(R Z5864 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3341,Z7626,Z3341,Z3341⟩⟩,⟨⟨Z548,(R (R Z4718 u63 63) u127 127),Z548,Z548⟩,⟨Z1373,(R (R Z5361 u90 90) u124 124),Z1373,Z1373⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6872,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1754 98),(R Z5594 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2664,(R Z7097 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z288,(R Z4191 u90 90),Z288,Z288⟩,⟨Z958,(R (R (R Z5101 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1911,(R Z5730 u124 124),Z1911,Z1911⟩,⟨(R u120 Z2923 120),(R Z7413 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4515,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R (R Z5245 u96 96) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨Z3390,(R Z7694 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z584,(R (R Z4759 u84 84) u107 107),Z584,Z584⟩,⟨Z1392,(R (R Z5384 u90 90) u107 107),Z1392,Z1392⟩,⟨(R (R Z2449 u107 107) u112 112),Z6896,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z805 u96 96),(R Z5003 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1790,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1790,Z1790⟩,⟨(R u120 Z2693 120),Z7165,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4275 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z989,(R (R Z5136 u84 84) u124 124),Z989,Z989⟩,⟨(R u98 Z1957 98),Z5775,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2961 121),Z7486,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z467,Z4570,Z467,Z467⟩,⟨(R u71 Z1175 71),(R Z5268 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6780,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3454,(R Z7752 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z626,(R Z4828 u96 96),Z626,Z626⟩,⟨Z1490,(R Z5433 u96 96),Z1490,Z1490⟩,⟨(R u57 Z2516 57),(R Z6936 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,⟨(R u65 Z847 65),(R Z5034 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z5807 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7578 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z514,Z4632,Z514,Z514⟩,⟨(R u121 Z1277 121),(R (R Z5309 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6816,Z2310,Z2310⟩,⟨Z3519,Z7820,Z3519,Z3519⟩⟩,⟨⟨Z654,Z4864,Z654,Z654⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5475 u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2585 u34 34),Z6990,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5547,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z7066,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z915 u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨(R u120 Z2857 120),(R Z7322 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4462 u96 96) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R u120 Z2075 120),Z6031,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3355,(R Z7645 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1377,(R Z5365 u90 90),Z1377,Z1377⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6883,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u71 Z751 71),(R Z4964 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1758 98),(R Z5600 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2669,Z7116,Z2669,Z2669⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R Z967 u84 84),(R (R Z5113 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,(R (R Z5742 u63 63) u127 127),Z1921,Z1921⟩,⟨(R u57 Z2939 57),(R Z7444 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4524,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2171 98),Z6735,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3424,Z7716,Z3424,Z3424⟩⟩,⟨⟨(R Z594 u108 108),Z4774,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5395 u90 90) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6912,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4028,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5011 u63 63) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1797,(R Z5639 u96 96),Z1797,Z1797⟩,⟨(R (R Z2716 u84 84) u124 124),Z7179,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R Z5142 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7494,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z479,(R Z4584 u124 124),Z479,Z479⟩,⟨(R Z1205 u56 56),(R Z5275 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2252 44),Z6788,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3470,(R Z7757 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z632,Z4839,Z632,Z632⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5453 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6947,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩,⟨⟨⟨Z164,(R Z4088 u107 107),Z164,Z164⟩,⟨(R u65 Z854 65),(R (R Z5046 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1838 44),(R (R Z5678 u107 107) u124 124),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2771 u125 125),(R Z7248 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4366 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1073,(R (R Z5181 u84 84) u124 124),Z1073,Z1073⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R Z7590 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z519,(R (R Z4647 u63 63) u127 127),Z519,Z519⟩,⟨Z1296,(R Z5321 u90 90),Z1296,Z1296⟩,⟨Z2319,Z6837,Z2319,Z2319⟩,⟨Z3528,Z7825,Z3528,Z3528⟩⟩,⟨⟨(R Z676 u30 30),(R Z4871 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1605 u127 127),Z5495,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6999 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R Z4935 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1743 98),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2656,Z7076,Z2656,Z2656⟩⟩,⟨⟨Z267,(R Z4160 u84 84),Z267,Z267⟩,⟨Z926,(R (R Z5082 u84 84) u90 90),Z926,Z926⟩,⟨Z1897,(R Z5717 u107 107),Z1897,Z1897⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7359 u28 28),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z386,Z4474,Z386,Z386⟩,⟨(R Z1125 u118 118),Z5227,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z6067,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7671,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z564 44),Z4741,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1384,(R (R Z5373 u90 90) u107 107),Z1384,Z1384⟩,⟨(R u62 Z2367 62),Z6887,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z770,(R Z4980 u96 96),Z770,Z770⟩,⟨(R u98 Z1762 98),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2676,(R Z7132 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z296,Z4231,Z296,Z296⟩,⟨Z973,(R (R Z5121 u84 84) u96 96),Z973,Z973⟩,⟨Z1927,(R Z5755 u107 107),Z1927,Z1927⟩,⟨(R u57 Z2944 57),(R Z7451 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z447,(R (R Z4551 u63 63) u127 127),Z447,Z447⟩,⟨(R u71 Z1161 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),Z6750,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z598 u108 108),(R Z4787 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1459,(R (R Z5410 u90 90) u124 124),Z1459,Z1459⟩,⟨(R u48 Z2463 48),Z6920,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R Z5019 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R (R Z5648 u96 96) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z7192 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4298 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R (R Z5148 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5790 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7515,Z3018,Z3018⟩⟩,⟨⟨(R Z489 u90 90),(R Z4599 u107 107),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u120 Z1224 120),(R (R Z5283 u107 107) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2256 44),(R Z6796 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3498,(R Z7767 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z641,(R Z4847 u124 124),Z641,Z641⟩,⟨Z1555,Z5459,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6958,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,⟨Z869,(R (R Z5057 u84 84) u90 90),Z869,Z869⟩,⟨Z1850,(R (R Z5686 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u62 Z2789 62),Z7260,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4383,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5188 u84 84) u124 124),Z1077,Z1077⟩,⟨Z2024,(R Z5833 u124 124),Z2024,Z2024⟩,⟨Z3319,(R Z7595 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z531,(R (R Z4690 u63 63) u127 127),Z531,Z531⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,⟨Z3545,Z7832,Z3545,Z3545⟩⟩,⟨⟨Z680,(R (R Z4882 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2623,Z7020,Z2623,Z2623⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36964 ok36964)
