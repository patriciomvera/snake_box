import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820090991296540) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 1144034160575987764) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 15704342624) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249059008) (lf 1071957877524906022) (lf 17249059008) (lf 17249059008))) (node (node (lf 112161729912964) (lf 139648446742556) (lf 112161729912964) (lf 112161729912964)) (node (lf 11437512784544503578646) (lf 8634112154473037873206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 59930430972003) (lf 1130491477332590612) (lf 59930430972003) (lf 59930430972003)) (lf 3162411)) (node (node (lf 1220745) (lf 125352379449384) (lf 1220745) (lf 1220745)) (node (lf 13624713411) (lf 105561169920064) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459)) (lf 3277151)) (node (node (lf 3422855203) (lf 9371999926323713490988) (lf 3422855203) (lf 3422855203)) (node (lf 59928551710789) (lf 8412697194487219961932) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349)) (lf 425991))) (node (node (node (lf 1597603) (lf 8633941003393546321948) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 17046683700) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510321755) (lf 1144042956669255786) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 1044943972181082182) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 5637570600) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115755) (lf 1144019866924613690) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474179749) (lf 1130500273559961622) (lf 128108474179749) (lf 128108474179749)) (lf 3506485)) (node (node (lf 10470252690) (lf 94566053478444) (lf 10470252690) (lf 10470252690)) (node (lf 55531042021381) (lf 119859653066816) (lf 55531042021381) (lf 55531042021381)) (node (lf 13429720636300764741676) (lf 1130531061228175402) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3285391)) (node (node (lf 29140078370853) (lf 105557411708980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097415308) (lf 13691191372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943)) (lf 15435874315))) (node (node (node (lf 13221568645) (lf 112160655638556) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 8633941017687197483062) (lf 1958079) (lf 1958079)) (node (lf 69825498701915) (lf 1130491476527284232) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 29139004465171) (lf 475176) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823216705591) (lf 8053751866) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1130512368456482842) (lf 131407277777063) (lf 131407277777063)) (lf 3440961)) (node (node (lf 86322065875085) (lf 1144008871808286764) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436669122) (lf 112155823800392) (lf 15436669122) (lf 15436669122)) (node (lf 140203773485287) (lf 134703463465030) (lf 140203773485287) (lf 140203773485287)) (lf 3187075)) (node (node (lf 10846928731713944436742) (lf 105559559241780) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12396644407632502292496) (lf 125352379449428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958573) (lf 828753600833699860) (lf 958573) (lf 958573)) (lf 774704901304713244))) (node (node (node (lf 106507) (lf 1035913683048071196) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 12214501430) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457250336) (lf 1130531058946473992) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440925)) (node (node (lf 1499287) (lf 128649974677544) (lf 1499287) (lf 1499287)) (node (lf 106115557105825) (lf 15301640250) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738633) (lf 1130534359092019232) (lf 66527500738633) (lf 66527500738633)) (lf 3490125)) (node (node (lf 4228112407) (lf 11543412780) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 15435874376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 138001863278660) (lf 2023669) (lf 2023669)) (lf 85765396856839)) (node (node (lf 57727649128457) (lf 112156629106740) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726246480931749908) (lf 125358956118106) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 8560054952304818077732) (lf 1810621) (lf 1810621)) (lf 1053928081825628188)))) (node (node (node (node (lf 155659) (lf 1026906483658801180) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 8053850164) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357895706) (lf 17046683744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 1044939579503476798) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 918828887084204072) (lf 253963) (lf 253963)) (node (lf 105015777091751) (lf 1053942376416755766) (lf 105015777091751) (lf 105015777091751)) (node (lf 59930430971973) (lf 1130500273425743892) (lf 59930430971973) (lf 59930430971973)) (lf 3309867)) (node (node (lf 1515681) (lf 15704342568) (lf 1515681) (lf 1515681)) (node (lf 14161600707) (lf 112163071557696) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962059) (lf 1130525563401519142) (lf 131407411962059) (lf 131407411962059)) (lf 3440993)) (node (node (lf 3422904355) (lf 864791188308672564) (lf 3422904355) (lf 3422904355)) (node (lf 100344237589254090412032012) (lf 1053954470105055308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007269) (lf 828743704423596040) (lf 2007269) (lf 2007269)) (lf 1053942375476805643))) (node (node (node (lf 1409359877) (lf 918820090991411228) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 981884780365168694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510321749) (lf 137999447662624) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 5570207763) (lf 8053489704) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 112155823800378) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074083391570215076) (lf 137998776270870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 1286173) (lf 8043600165833586163756) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 105561170116672) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 1130511270421233712) (lf 15906676941) (lf 15906676941)) (lf 3359091)) (node (node (lf 55528894341157) (lf 119852807700532) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1026940568519524436) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161204) (lf 7305793433487435923464) (lf 206716307161204) (lf 206716307161204)) (lf 85765396955164))) (node (node (node (lf 11074183301) (lf 85768350105628) (lf 11074183301) (lf 11074183301)) (node (lf 35737416572945) (lf 12214403126) (lf 35737416572945) (lf 35737416572945)) (node (lf 69825364451407) (lf 1130494775062216712) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 46732801122309) (lf 1053947873035026472) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732696719070832541726) (lf 1035947767908483130) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 127008828350631) (lf 1130534358689366042) (lf 127008828350631) (lf 127008828350631)) (lf 3195205)) (node (node (lf 8117288054694580748428) (lf 105564659515436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874311) (lf 13690830920) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663206) (lf 134705074077790) (lf 139654017663206) (lf 139654017663206)) (lf 3416479)) (node (node (lf 127005875298467) (lf 12885426228) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933395) (lf 15704342612) (lf 5704933395) (lf 5704933395)) (node (lf 2056429) (lf 828747003898052630) (lf 2056429) (lf 2056429)) (lf 8412490002516081475612))) (node (node (node (lf 1155085) (lf 1144000075715575836) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8634058111277509328950) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (lf 3211553)) (node (node (lf 12416376981) (lf 1035947767908483112) (lf 12416376981) (lf 12416376981)) (node (lf 9445602264933595545776) (lf 15435874362) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638249700) (lf 1130500274499485732) (lf 15638249700) (lf 15638249700)) (lf 3277139)) (node (node (lf 35736342749213) (lf 119858310889516) (lf 35736342749213) (lf 35736342749213)) (node (lf 129206375243971) (lf 128650914381896) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219)) (lf 864776894657298439)) (node (node (lf 58827831877675) (lf 13690830900) (lf 58827831877675) (lf 58827831877675)) (node (lf 1826967) (lf 1053962167626055770) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 101166076264484) (lf 69826438225983) (lf 69826438225983)) (lf 819740897981153308)))) (node (node (node (node (lf 548883) (lf 85769960505372) (lf 548883) (lf 548883)) (node (lf 11068262641749675245580) (lf 125352379449396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610245066955) (lf 128658162139236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 1044943977549987910) (lf 3293443) (lf 3293443))) (node (node (lf 2214731789) (lf 1035922479140667432) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1144014369366933558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304280644) (lf 1103509461987557396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178801)) (node (node (lf 50031738724379) (lf 819749693805723692) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1026926274868314176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224435015574619766954) (lf 1130500274902138922) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391845)) (node (node (lf 12013838499) (lf 981884780365135924) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 8634103159368411021388) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447)) (lf 475147))) (node (node (node (lf 2483134469) (lf 1053928081825792028) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 1053942375476838454) (lf 1450151) (lf 1450151)) (node (lf 6241820701) (lf 138001460928574) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 10403094675) (lf 1026920777309929512) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 1053954470104891450) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 1130491477735243802) (lf 61029808365607) (lf 61029808365607)) (lf 3440955)) (node (node (lf 51129237069845) (lf 100067101294636) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026932878448541828) (lf 126456722931776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 134701986218032) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 94569074278532) (lf 128649974464564) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 125351037239380) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 8560181037701221892104) (lf 1007723) (lf 1007723)) (lf 85767544438812))) (node (node (node (lf 188423) (lf 85769960718364) (lf 188423) (lf 188423)) (node (lf 1369129474381381648) (lf 918834385984782390) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12913288357932668928030) (lf 138001058430984) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293463)) (node (node (lf 10537312403) (lf 112155823800360) (lf 10537312403) (lf 10537312403)) (node (lf 139650863194294) (lf 1144034160575987770) (lf 139650863194294) (lf 139650863194294)) (node (lf 9076870068535266394278) (lf 1130500274231050272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 8117414157133615890572) (lf 8412634126500250615852) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120437257) (lf 688200) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899)) (lf 3539325)) (node (node (lf 22542605918217) (lf 119852807815220) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 17046683732) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 1044936278686892054) (lf 2105581) (lf 2105581)) (lf 85765799706652))) (node (node (node (lf 81000833945388945089052676) (lf 8634112140179386712092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703188) (lf 1053942375477149750) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (lf 3227941)) (node (node (lf 1319063) (lf 125351037239336) (lf 1319063) (lf 1319063)) (node (lf 9445602263833815416992) (lf 128650914381882) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 1103509463061299236) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 53330676293649) (lf 8634103141776224976940) (lf 53330676293649) (lf 53330676293649)) (node (lf 128656552321218) (lf 981896874993287244) (lf 128656552321218) (lf 128656552321218)) (node (lf 2023603) (lf 1130534361642156102) (lf 2023603) (lf 2023603)) (lf 94560953106439)) (node (node (lf 10994736881380184383498) (lf 6443139124) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14966907031) (lf 1035953265466703968) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544365527102) (lf 8560081975002093977638) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 8043600157037493141532)))) (node (node (node (node (lf 1335429) (lf 8043645193033766928412) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 15704342580) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224371956933029675162) (lf 15436021862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 891820483728162884) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 1144008871808172072) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1026926274868150330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076773038304034852) (lf 1130491477466808342) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 981879282806980652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 105561170018368) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 1053942375476805684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990904631520952460) (lf 126457528238156) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783975) (lf 8560036922513145774088) (lf 17114783975) (lf 17114783975)) (lf 688135))) (node (node (node (lf 4630814725) (lf 918820091528314908) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 7527136373262611120182) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 12013756563) (lf 119852807700520) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 6443139130) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214755541699262988326) (lf 1130500273828397082) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309887)) (node (node (lf 10478164980977407000588) (lf 981879282807029804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 9371999937318829768768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 1130531061630828592) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)) (node (node (lf 125355869642884) (lf 105557948629044) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750395977) (lf 8053850196) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056427) (lf 828753600296828940) (lf 2056427) (lf 2056427)) (lf 1053928081825529884))) (node (node (node (lf 9740061023700435124228) (lf 119857237147676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691421747) (lf 100062001266742) (lf 3691421747) (lf 3691421747)) (node (lf 53332690051105) (lf 1130514566271811592) (lf 53332690051105) (lf 53332690051105)) (lf 3277083)) (node (node (lf 1252017190627065862) (lf 1144026463994478632) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 175926223028256) (lf 786490) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 137999447359520) (lf 66527500755045) (lf 66527500755045)) (lf 3195211)) (node (node (lf 6375612447) (lf 981879282807242796) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 128649974775880) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 138001460625470) (lf 811091) (lf 811091)) (lf 3441023)) (node (node (lf 57727112241161) (lf 8053653556) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 14630518874) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007261) (lf 1044936279357980704) (lf 2007261) (lf 2007261)) (lf 85767544537116))) (node (node (node (lf 112711552835717) (lf 128653330300956) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680295) (lf 8486529194683838267446) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007331) (lf 1130525561656688652) (lf 15504007331) (lf 15504007331)) (lf 3227943)) (node (node (lf 10805747849) (lf 8053850152) (lf 10805747849) (lf 10805747849)) (node (lf 5570601027) (lf 139646433427514) (lf 5570601027) (lf 5570601027)) (node (lf 59930565173291) (lf 1130500274633703462) (lf 59930565173291) (lf 59930565173291)) (lf 3440987)) (node (node (lf 12953329821) (lf 126455380754476) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 13690896460) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 138003608223824) (lf 1859795) (lf 1859795)) (lf 327691)) (node (node (lf 15771984035) (lf 8053751860) (lf 15771984035) (lf 15771984035)) (node (lf 51133398278219) (lf 1144039658134208608) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881521099734106302) (lf 909828290939273254) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 100066027552796))))) (node (node (node (node (node (lf 286725) (lf 85767544586268) (lf 286725) (lf 286725)) (node (lf 59926672416811) (lf 125351037239348) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033349713947) (lf 128650914381920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 8560081977201117233194) (lf 3187075) (lf 3187075))) (node (node (lf 112161730035853) (lf 1144000075715772444) (lf 112161730035853) (lf 112161730035853)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139264581) (lf 1130493676355878932) (lf 57731139264581) (lf 57731139264581)) (lf 3195179)) (node (node (lf 1515669) (lf 1144039658134208552) (lf 1515669) (lf 1515669)) (node (lf 14161584323) (lf 918839882737614912) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 1130512369261789222) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3318163)) (node (node (lf 6644080675) (lf 11543707692) (lf 6644080675) (lf 6644080675)) (node (lf 42336231399437) (lf 119860458373196) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 1103512766159634536) (lf 958565) (lf 958565)) (lf 425995))) (node (node (node (lf 106663500726404) (lf 105563585773596) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 139646433427508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241869909) (lf 17046683768) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 999910174259544138) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 119852807651368) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 128649974579258) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003074085041039229124) (lf 1130507970141470742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 14631010459) (lf 1144008871808237612) (lf 14631010459) (lf 14631010459)) (node (lf 97926681079912863791333380) (lf 9371927879724791709760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726117) (lf 1130534359763107882) (lf 15906726117) (lf 15906726117)) (lf 3309935)) (node (node (lf 55528357437477) (lf 4832313396) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 139651667968076) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 891813890416492552) (lf 2023607) (lf 2023607)) (lf 1144040757645852683))) (node (node (node (lf 10000375941) (lf 918820093944234012) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 53332690034719) (lf 1103472077786349576) (lf 53332690034719) (lf 53332690034719)) (lf 3195157)) (node (node (lf 46732801122323) (lf 139646432919592) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705567) (lf 139646433132602) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288199) (lf 1130514567479771162) (lf 135805324288199) (lf 135805324288199)) (lf 3506497)) (node (node (lf 103914386186389) (lf 864785692092792876) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453701) (lf 981896874993221704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943847) (lf 138002266783818) (lf 16040943847) (lf 16040943847)) (lf 3219847)) (node (node (lf 10847144904496058220550) (lf 1026926274868150324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 1144039658134208596) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 8781397857995132813332) (lf 893021) (lf 893021)) (lf 7527046286976412385308))) (node (node (node (lf 221195) (lf 1053928081825988636) (lf 221195) (lf 221195)) (node (lf 3691405331) (lf 1144014369366638646) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401323032608) (lf 1130534357481406472) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3490077)) (node (node (lf 12282159251) (lf 688168) (lf 12282159251) (lf 12282159251)) (node (lf 106115288670369) (lf 125352379449402) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 1130494776941264932) (lf 66527500738601) (lf 66527500738601)) (lf 3178833)) (node (node (lf 6375596055) (lf 1144008871808499756) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 126451891093576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 1130525565414785092) (lf 2056437) (lf 2056437)) (lf 85765396856843)) (node (node (lf 10920940892388331929636) (lf 1026932871938015284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12544308438262509764628) (lf 8634112174264247173210) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445858999802391134396) (lf 828759099465662500) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 10469408796)))) (node (node (node (node (lf 286731) (lf 1035913683047759900) (lf 286731) (lf 286731)) (node (lf 59926672416805) (lf 139646433230900) (lf 59926672416805) (lf 59926672416805)) (node (lf 104576584816600607743361050) (lf 139646433427552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 107764488208452) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 94563637493800) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 9371999931821271629878) (lf 105015777091735) (lf 105015777091735)) (node (lf 59930430971941) (lf 1130507970007253012) (lf 59930430971941) (lf 59930430971941)) (lf 3326251)) (node (node (lf 1515657) (lf 1144042956669141032) (lf 1515657) (lf 1515657)) (node (lf 15235342531) (lf 918839885153534016) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234498250) (lf 1103509463195516966) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3490145)) (node (node (lf 6644129827) (lf 100060390408244) (lf 6644129827) (lf 6644129827)) (node (lf 100344827939107644646129676) (lf 13690994764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543)) (lf 125351036928007))) (node (node (node (lf 2483101701) (lf 85768350007324) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 100062001053750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321741) (lf 137999716098084) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 1812127763) (lf 139646432870440) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 981896874993221690) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003074085041038983332) (lf 1130525562327777302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522871)) (node (node (lf 18143888236565) (lf 819749696624312364) (lf 18143888236565) (lf 18143888236565)) (node (lf 125358017388738) (lf 1144019866924875840) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906676909) (lf 1103490772168654896) (lf 15906676909) (lf 15906676909)) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 6442926132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 14630469716) (lf 5302214727) (lf 5302214727)) (node (lf 206716307144808) (lf 882780299124572168) (lf 206716307144808) (lf 206716307144808)) (lf 85765799608348))) (node (node (node (lf 13221666949) (lf 1026906483659014172) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132547092496) (lf 100063611781174) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 69825364451359) (lf 1130496974085505032) (lf 69825364451359) (lf 69825364451359)) (lf 3211543)) (node (node (lf 10182836931262867980292) (lf 12885426216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117047) (lf 1053962166686400570) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726941383) (lf 1130493677161185312) (lf 135805726941383) (lf 135805726941383)) (lf 3162439)) (node (node (lf 8117414157133615939732) (lf 11543314476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453641) (lf 119852807913544) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007735) (lf 138003608961118) (lf 1007735) (lf 1007735)) (lf 3441021)) (node (node (lf 15503646887) (lf 105561169854516) (lf 15503646887) (lf 15503646887)) (node (lf 6107586627) (lf 128650914381908) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 8560009908611962896406) (lf 2056413) (lf 2056413)) (lf 8633850931400998748188))) (node (node (node (lf 24740152582149) (lf 8486529180390187106332) (lf 24740152582149) (lf 24740152582149)) (node (lf 100067571941522) (lf 119858981978166) (lf 100067571941522) (lf 100067571941522)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (lf 3244321)) (node (node (lf 1237141) (lf 1053962166686400552) (lf 1237141) (lf 1237141)) (node (lf 9445602264933595545760) (lf 126451891093562) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638249700) (lf 138001058660388) (lf 15638249700) (lf 15638249700)) (lf 3375445)) (node (node (lf 53330676293663) (lf 1026915279752134700) (lf 53330676293663) (lf 53330676293663)) (node (lf 129207314784459) (lf 1144042956669141064) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056439) (lf 138001997496390) (lf 2056439) (lf 2056439)) (lf 1026906483658555399)) (node (node (lf 58827831861283) (lf 112158239719476) (lf 58827831861283) (lf 58827831861283)) (node (lf 2023623) (lf 9371999951612480929882) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529118) (lf 1044936279626416164) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 7084369465202851627036)))) (node (node (node (node (lf 548899) (lf 1144000075715264540) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 1144039658134208564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610245001371) (lf 15301804132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 127555697705040) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 1053936877918584872) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 105558753935418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 1130531059751780372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211569)) (node (node (lf 50031738740763) (lf 94562832252972) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1035933474257272896) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 138001058709546) (lf 1941613) (lf 1941613)) (lf 3424613)) (node (node (lf 15235063971) (lf 100062001020980) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849485) (lf 125358016593996) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 8560027915313891016712) (lf 8523800679) (lf 8523800679)) (lf 1026926274868150279))) (node (node (node (lf 4630618117) (lf 10469572636) (lf 4630618117) (lf 4630618117)) (node (lf 1564849) (lf 12214288438) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 138002266234954) (lf 6241755165) (lf 6241755165)) (lf 3260685)) (node (node (lf 12013707411) (lf 1035927976698888232) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 13690830906) (lf 12684992669) (lf 12684992669)) (node (lf 65428391780391) (lf 1130493676758532122) (lf 65428391780391) (lf 65428391780391)) (lf 3506491)) (node (node (lf 18143888187405) (lf 9371765739143089799212) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358017388676) (lf 1035933475465379904) (lf 125358017388676) (lf 125358017388676)) (node (lf 69826438324327) (lf 138000521101360) (lf 69826438324327) (lf 69826438324327)) (lf 3375481)) (node (node (lf 125355869642914) (lf 475188) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 126450683084884) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 1044909887320621064) (lf 1007707) (lf 1007707)) (lf 981870486713860124))) (node (node (node (lf 319495) (lf 1144000075715477532) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 112162400469046) (lf 12953460909) (lf 12953460909)) (node (lf 12913288357382577569822) (lf 1130507969201946632) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326231)) (node (node (lf 10537312389) (lf 112156629106728) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 125351037239354) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 134702523744288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293511)) (node (node (lf 2214846491) (lf 8633995055385167888428) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 1026940568519524424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 1130511271360757822) (lf 1007715) (lf 1007715)) (lf 3359103)) (node (node (lf 57727112241189) (lf 6443040820) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728659) (lf 139646433427540) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565)) (lf 864776894657495068))) (node (node (node (lf 81000834017446539126980612) (lf 126454307012636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716796102272647188) (lf 12214599734) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789603) (lf 1130500272888872972) (lf 15369789603) (lf 15369789603)) (lf 3260709)) (node (node (lf 12416376969) (lf 126450683084840) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 1144042956669141050) (lf 1597507) (lf 1597507)) (node (lf 61030211084363) (lf 1130534359360454692) (lf 61030211084363) (lf 61030211084363)) (lf 3539285)) (node (node (lf 10625612834976808796176) (lf 125355869110316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128657491853515) (lf 112156629172300) (lf 128657491853515) (lf 128657491853515)) (node (lf 2056419) (lf 138002265931850) (lf 2056419) (lf 2056419)) (lf 94560953106443)) (node (node (lf 10994736881380117200906) (lf 125351037141044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568218308758) (lf 1053967664244621408) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304358887647) (lf 855785095410728998) (lf 141304358887647) (lf 141304358887647)) (lf 819740900531290140)))) (node (node (node (node (lf 1597573) (lf 864776896805077020) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 128650914381876) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224362949183415074970) (lf 139653412798566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 100059182432296) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1053947873035026490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425541) (lf 1130493676490096662) (lf 128108474425541) (lf 128108474425541)) (lf 3391797)) (node (node (lf 85232590957989897477251082) (lf 94564442865708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 1144019866924777536) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 138000118448170) (lf 7315693645) (lf 7315693645)) (lf 3391851)) (node (node (lf 1351717) (lf 12214255668) (lf 1351717) (lf 1351717)) (node (lf 1062962225558880396) (lf 9371981929517390020684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089207) (lf 828759097586614280) (lf 2089207) (lf 2089207)) (lf 125351037239303))) (node (node (node (lf 9463472261) (lf 918820092333621276) (lf 9463472261) (lf 9463472261)) (node (lf 1958059) (lf 864791189650931766) (lf 1958059) (lf 1958059)) (node (lf 121510666272924) (lf 1130484879457419272) (lf 121510666272924) (lf 121510666272924)) (lf 3260687)) (node (node (lf 14161240211) (lf 6442926120) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 125351037141050) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608643271) (lf 138001058578458) (lf 128108608643271) (lf 128108608643271)) (lf 3350935)) (node (node (lf 10478164982626875768844) (lf 94564442914860) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736546106405347334) (lf 12885884992) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1648378493627318350) (lf 1130534360165761072) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3473785)) (node (node (lf 1368103) (lf 918839882200645684) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 139646433230932) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056411) (lf 8560054939110678544396) (lf 2056411) (lf 2056411)) (lf 10469310492))) (node (node (node (lf 9740205138888510980100) (lf 981870488727535644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 1026920777310175286) (lf 3959857203) (lf 3959857203)) (node (lf 53332689952801) (lf 137997836746760) (lf 53332689952801) (lf 53332689952801)) (lf 3293467)) (node (node (lf 1252030385236402182) (lf 119852807913512) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 175926222913568) (lf 8053850170) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273498665) (lf 1130525562998865952) (lf 57731273498665) (lf 57731273498665)) (lf 3342667)) (node (node (lf 2080595991) (lf 94564443127852) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 786504) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 1130525565012131902) (lf 811059) (lf 811059)) (lf 3506559)) (node (node (lf 26940786647049) (lf 139646433034292) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 119854821277786) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 6494001601647080685604) (lf 2007229) (lf 2007229)) (lf 981870486713958428))) (node (node (node (lf 112711552966797) (lf 1053928082765594652) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 8634103147273783115830) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442819) (lf 1130534357749841932) (lf 15772442819) (lf 15772442819)) (lf 3260711)) (node (node (lf 12416458901) (lf 139646433230888) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 105559559307328) (lf 5033746499) (lf 5033746499)) (node (lf 59930564976683) (lf 134702523793446) (lf 59930564976683) (lf 59930564976683)) (lf 3490139)) (node (node (lf 1335331) (lf 9371981911925203976236) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 112158239785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 134705744511056) (lf 1859763) (lf 1859763)) (lf 6442876935)) (node (node (lf 128654404575394) (lf 139646433132596) (lf 128654404575394) (lf 128654404575394)) (node (lf 51133398278171) (lf 15435874400) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881521099733975230) (lf 101166210482214) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 819740902141902876))))) (node (node (node (node (node (lf 548869) (lf 981870486714007580) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 126450683084852) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961290) (lf 1144042956669141088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 1044936280431722544) (lf 3195139) (lf 3195139))) (node (node (lf 918828892453707908) (lf 94561490010152) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11437512784544503480342) (lf 9371981917422762115126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 59930162520133) (lf 1130494775867523092) (lf 59930162520133) (lf 59930162520133)) (lf 3244331)) (node (node (lf 12416458889) (lf 15435874344) (lf 12416458889) (lf 12416458889)) (node (lf 15235326147) (lf 918839883542921280) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609002) (lf 1130514568285077542) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342687)) (node (node (lf 2886000675) (lf 139649520484396) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 1130534363923857512) (lf 958549) (lf 958549)) (lf 100059450884103))) (node (node (node (lf 1089541) (lf 864776898415689756) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 918834384642457654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6241869901) (lf 137998642356244) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 1044957166320730192) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 6442876968) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 589882) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041039229092) (lf 1130512368188047382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359031)) (node (node (lf 119857237680274) (lf 819749695013699628) (lf 119857237680274) (lf 119857237680274)) (node (lf 97926681115941660810297348) (lf 1026926274868412480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726093) (lf 138001058758704) (lf 15906726093) (lf 15906726093)) (lf 3342703)) (node (node (lf 29139809902597) (lf 112155286782004) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436465223) (lf 1144026463994839116) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583272) (lf 101164197216264) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 983051))) (node (node (node (lf 11074117765) (lf 9371864809538799108124) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 864791192066850870) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701903) (lf 1130493675550572552) (lf 69825498701903) (lf 69825498701903)) (lf 3227925)) (node (node (lf 29139004465157) (lf 105558753935400) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823216672799) (lf 119853210615866) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608413863) (lf 137999044706330) (lf 128108608413863) (lf 128108608413863)) (lf 3522881)) (node (node (lf 88521223348365) (lf 864785692898099244) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 112156629106760) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718443) (lf 16443179088) (lf 17114718443) (lf 17114718443)) (lf 3375485)) (node (node (lf 10847144912192706764806) (lf 1035933474257109044) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107603027) (lf 15435874388) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 891813891221798932) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 774704903452196892))) (node (node (node (lf 352267) (lf 10469769244) (lf 352267) (lf 352267)) (node (lf 3959840787) (lf 981884780768084022) (lf 3959840787) (lf 3959840787)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (lf 3522845)) (node (node (lf 10805764245) (lf 139646433132584) (lf 10805764245) (lf 10805764245)) (node (lf 141300197630113) (lf 1144039658134208570) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139051561) (lf 1130496975964553252) (lf 57731139051561) (lf 57731139051561)) (lf 3244369)) (node (node (lf 6375858207) (lf 981879283209945132) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1144040757645852744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1103509465208782916) (lf 2007267) (lf 2007267)) (lf 85765799510023)) (node (node (lf 10920940892388331913224) (lf 1035940071326974004) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728711) (lf 126458467762266) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087)) (lf 85769960456220)))) (node (node (node (node (lf 548875) (lf 1053928081825677340) (lf 548875) (lf 548875)) (node (lf 59926672416781) (lf 1053967664244621364) (lf 59926672416781) (lf 59926672416781)) (node (lf 122610379350219) (lf 126459138850916) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 1044942878038360132) (lf 3260675) (lf 3260675))) (node (node (lf 9961593097067841011718) (lf 94564442800168) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105015642841255) (lf 12214796342) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139018789) (lf 137998642053140) (lf 57731139018789) (lf 57731139018789)) (lf 3391789)) (node (node (lf 828750302433935496) (lf 983080) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14161633475) (lf 981890277923520576) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498218) (lf 1130531060959739942) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3514795)) (node (node (lf 11208532131) (lf 918834384642424884) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114897932) (lf 112158239883340) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 6125057697579801018376) (lf 8523817079) (lf 8523817079)) (lf 128649974464523))) (node (node (node (lf 4630585349) (lf 1026906483658915868) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1026920777309962294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321693) (lf 138000118751274) (lf 6510321693) (lf 6510321693)) (lf 3178765)) (node (node (lf 5570224147) (lf 100060390408232) (lf 5570224147) (lf 5570224147)) (node (lf 11585104749883086422042) (lf 112156629106746) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 1103509462121775126) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163408068740) (lf 125357211287616) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906480301) (lf 1130512369932877872) (lf 15906480301) (lf 15906480301)) (lf 3424627)) (node (node (lf 125905692565667) (lf 125351036928052) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 119854821228628) (lf 6375989323) (lf 6375989323)) (node (lf 2056315) (lf 8560172030501967134728) (lf 2056315) (lf 2056315)) (lf 864776894657396764))) (node (node (node (lf 13221798021) (lf 1053928081825890332) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227708629008) (lf 918834385179476022) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12913153249393756454942) (lf 1103478674856214536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227927)) (node (node (lf 10182981046450943836164) (lf 589864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17114341567) (lf 14630469690) (lf 17114341567) (lf 17114341567)) (node (lf 135805189808295) (lf 1130494776672829472) (lf 135805189808295) (lf 135805189808295)) (lf 3211591)) (node (node (lf 8117414157133615939724) (lf 918828887621337132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 6443139144) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 134705745166440) (lf 974947) (lf 974947)) (lf 3473789)) (node (node (lf 126456052375714) (lf 1144019866924613684) (lf 126456052375714) (lf 126456052375714)) (node (lf 12470404363979179180050) (lf 1144042956669141076) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056381) (lf 828753600967917590) (lf 2056381) (lf 2056381)) (lf 94568469331996))) (node (node (node (lf 42334217805837) (lf 125354795368476) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 9371927874227233570870) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (lf 3277089)) (node (node (lf 10805764233) (lf 14630469672) (lf 10805764233) (lf 10805764233)) (node (lf 9445602264933595480224) (lf 1144040757645852730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908966) (lf 1130507971080994852) (lf 1908966) (lf 1908966)) (lf 3391829)) (node (node (lf 35736342732817) (lf 11543511084) (lf 35736342732817) (lf 35736342732817)) (node (lf 129207314768067) (lf 983112) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 1130525565549002822) (lf 2023651) (lf 2023651)) (lf 85769960259595)) (node (node (lf 10994520700901422022666) (lf 1144026463994478644) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1630359) (lf 14630715482) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529086) (lf 828755801064947750) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 7527091322972686172188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136358968959959068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 15435874356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410684874907) (lf 139653278580836) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 1044957171689521246) (lf 3350935) (lf 3350935))) (node (node (lf 5435957261) (lf 11543085096) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 981890277923356730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678058756990325784612) (lf 1130534358286712852) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260721)) (node (node (lf 50031738707987) (lf 918828887084269612) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734143692867) (lf 1053947873035190336) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315742821) (lf 1130507971483648042) (lf 7315742821) (lf 7315742821)) (lf 3457381)) (node (node (lf 12013887651) (lf 1026920777309929524) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871693) (lf 1026932873280389196) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 6494001586253917896712) (lf 8523800631) (lf 8523800631)) (lf 1053947873035026443))) (node (node (node (lf 2483200005) (lf 85769960620060) (lf 2483200005) (lf 2483200005)) (node (lf 1958065) (lf 100063611666486) (lf 1958065) (lf 1958065)) (node (lf 14832853197) (lf 138003608412254) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 14161191059) (lf 12214255656) (lf 14161191059) (lf 14161191059)) (node (lf 105565801250972) (lf 112158239719482) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (lf 3522875)) (node (node (lf 10478164982626875818004) (lf 918828887084318764) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 128655746220096) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 1130525564072607792) (lf 61030076833871) (lf 61030076833871)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 8053538868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 128649974775892) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 8560289124092278980616) (lf 1007675) (lf 1007675)) (lf 85768349745180))) (node (node (node (lf 581639) (lf 981870487116922908) (lf 581639) (lf 581639)) (node (lf 12886352044) (lf 9371864823832450269238) (lf 12886352044) (lf 12886352044)) (node (lf 17114587355) (lf 1130511267736879112) (lf 17114587355) (lf 17114587355)) (lf 3195163)) (node (node (lf 85771907383428) (lf 1026932871938015272) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356162593) (lf 126450683084858) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 1130507970812559392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 14630469704) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007699) (lf 1130512370872401982) (lf 1007699) (lf 1007699)) (lf 3383707)) (node (node (lf 26940786663433) (lf 125351037042740) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 1026940568519573594) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 999900282681540634) (lf 2105533) (lf 2105533)) (lf 85766739230748))) (node (node (node (lf 95118293049477) (lf 1035913684256079900) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387172460461588500) (lf 100063611977782) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15772475619) (lf 1130507969470382092) (lf 15772475619) (lf 15772475619)) (lf 3162407)) (node (node (lf 1237129) (lf 128649974775848) (lf 1237129) (lf 1237129)) (node (lf 4765294659) (lf 983098) (lf 4765294659) (lf 4765294659)) (node (lf 61030211084331) (lf 1130496976098770982) (lf 61030211084331) (lf 61030211084331)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 1026915281094344748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053962173263995074) (lf 1026932871938080844) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403)) (lf 5637472263)) (node (node (lf 15772000427) (lf 126450682986548) (lf 15772000427) (lf 15772000427)) (node (lf 1794139) (lf 15301640288) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 882806693175001126) (lf 140204310388959) (lf 140204310388959)) (lf 8412535038512355262492)))) (node (node (node (node (lf 1335443) (lf 8412580074508629049372) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1144042956669141044) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956382669815962) (lf 15704457322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 1044942872669454404) (lf 3547567) (lf 3547567))) (node (node (lf 3288604689) (lf 3892740136) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 12885426234) (lf 12953526455) (lf 12953526455)) (node (lf 128108474425509) (lf 1130494776001740822) (lf 128108474425509) (lf 128108474425509)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 1053936877918650412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 981890278326222912) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 1130525563669954602) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 29139809902627) (lf 100063611633716) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062970472097464460) (lf 128656551526476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114783927) (lf 8560081958509419560968) (lf 17114783927) (lf 17114783927)) (lf 15301640199))) (node (node (node (lf 10000343173) (lf 8412634117704157593628) (lf 10000343173) (lf 10000343173)) (node (lf 1564839) (lf 8043645207327418089526) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 125351036928040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 128649974677562) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726957799) (lf 1130507970409906202) (lf 135805726957799) (lf 135805726957799)) (lf 3375425)) (node (node (lf 88521223397525) (lf 1053936877918699564) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106338197510) (lf 139650862661696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1648386740300103758) (lf 138001461477438) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3506553)) (node (node (lf 30239321546787) (lf 105558753935412) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553310987325458780586000) (lf 1035953265466703956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007725) (lf 8560081960708442816524) (lf 1007725) (lf 1007725)) (lf 85769960357916))) (node (node (node (lf 79791760605864921497911300) (lf 9371927859933582409756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557187619) (lf 1035927976699134006) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401457348688) (lf 1130525561388253192) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375389)) (node (node (lf 10256632915856606773254) (lf 6443139112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 139646433230906) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 1103509462792863776) (lf 66527500755017) (lf 66527500755017)) (lf 3391821)) (node (node (lf 4228112411) (lf 1026915279752036396) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 139646433230920) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 1130531062570352702) (lf 679987) (lf 679987)) (lf 3539327)) (node (node (lf 57727649128485) (lf 112155823800372) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308438262509879364) (lf 1144034160576036954) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1941725) (lf 828753601907441700) (lf 1941725) (lf 1941725)) (lf 85768349843484))) (node (node (node (lf 94568470126724) (lf 9371999917527620468764) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15772442787) (lf 1130485979774369812) (lf 15772442787) (lf 15772442787)) (lf 3309863)) (node (node (lf 1319061) (lf 1035953265466703912) (lf 1319061) (lf 1319061)) (node (lf 5570617411) (lf 1053947873035092032) (lf 5570617411) (lf 5570617411)) (node (lf 61030076801099) (lf 138001058676774) (lf 61030076801099) (lf 61030076801099)) (lf 3539291)) (node (node (lf 2617548835) (lf 128654404042796) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162635) (lf 1144026463994544204) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 138004682096720) (lf 1728691) (lf 1728691)) (lf 6442876939)) (node (node (lf 1417261) (lf 119853210615860) (lf 1417261) (lf 1417261)) (node (lf 51133398212635) (lf 126451891093600) (lf 51133398212635) (lf 51133398212635)) (node (lf 9408965512754617893054) (lf 999900283486847014) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 286727) (lf 85768349892636) (lf 286727) (lf 286727)) (node (lf 59926403964965) (lf 786484) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961242) (lf 983136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847))) (node (node (lf 253969) (lf 819749693805658152) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162520101) (lf 1130496974890811412) (lf 59930162520101) (lf 59930162520101)) (lf 3260715)) (node (node (lf 1319049) (lf 1144040757645852712) (lf 1319049) (lf 1319049)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 137999850012710) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408225)) (node (node (lf 3422871587) (lf 100059450884148) (lf 3422871587) (lf 3422871587)) (node (lf 59928820162573) (lf 1026932871938179148) (lf 59928820162573) (lf 59928820162573)) (node (lf 958517) (lf 6272559592575707807752) (lf 958517) (lf 958517)) (lf 1053942375476805639))) (node (node (node (lf 872488965) (lf 9371810766343270563868) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 100061195747382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241869853) (lf 137999045009434) (lf 6241869853) (lf 6241869853)) (lf 3260681)) (node (node (lf 1812111379) (lf 426024) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 8053653562) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003056068993060733092) (lf 1130514567211335702) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408183)) (node (node (lf 14631002258) (lf 819749695819005996) (lf 14631002258) (lf 14631002258)) (node (lf 125907840311491) (lf 12885688384) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726061) (lf 1130507971886301232) (lf 15906726061) (lf 15906726061)) (lf 3482023)) (node (node (lf 55528894308389) (lf 5637619764) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 119853210615892) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583272) (lf 1044936277747367944) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 774704900767809564))) (node (node (node (lf 13221601413) (lf 981870486714220572) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605713) (lf 1035927976699035702) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701855) (lf 1103473177297993736) (lf 69825498701855) (lf 69825498701855)) (lf 3277077)) (node (node (lf 46732801187861) (lf 105559559241768) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935570974) (lf 1026940568519524410) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407143526599) (lf 1130525562596212762) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 8633941012189639344172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 40136939708425) (lf 1026932871938015304) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 16845832272) (lf 17114718439) (lf 17114718439)) (lf 3391869)) (node (node (lf 10847144912192639614982) (lf 1053947873035026484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933443) (lf 126451891093588) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 1044936278552674324) (lf 2105595) (lf 2105595)) (lf 8043555121041219354652))) (node (node (node (lf 614411) (lf 85769960816668) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (lf 3178785)) (node (node (lf 10134659209) (lf 119853210615848) (lf 10134659209) (lf 10134659209)) (node (lf 7121298999747529801888) (lf 1053968763756265530) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500509225) (lf 1103478676735262756) (lf 66527500509225) (lf 66527500509225)) (lf 3342673)) (node (node (lf 1318945) (lf 8634058105779951190060) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 15704342600) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1130534361507938372) (lf 2007251) (lf 2007251)) (lf 85765799510027)) (node (node (lf 1400875) (lf 1053954470104891444) (lf 1400875) (lf 1400875)) (node (lf 1827015) (lf 128657491050586) (lf 1827015) (lf 1827015)) (node (lf 69826975227967) (lf 855785095276511268) (lf 69826975227967) (lf 69826975227967)) (lf 1144000075715215388)))) (node (node (node (node (lf 286739) (lf 10469457948) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 15301640244) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439179) (lf 9371981942711529554020) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 108863999836230) (lf 3285391) (lf 3285391))) (node (node (lf 1140957193) (lf 1026915279751708712) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930162274341) (lf 1130525562193559572) (lf 59930162274341) (lf 59930162274341)) (lf 3457325)) (node (node (lf 1269787) (lf 17046683688) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 105559559405632) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234301610) (lf 1130534359494672422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297)) (node (node (lf 11476967587) (lf 100061195714612) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 1144026463994642508) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 6493992579054663139336) (lf 8121147495) (lf 8121147495)) (lf 475143))) (node (node (node (lf 1409392645) (lf 1035913683047874588) (lf 1409392645) (lf 1409392645)) (node (lf 1450155) (lf 1035927976698921014) (lf 1450155) (lf 1450155)) (node (lf 6241820749) (lf 16845832309) (lf 6241820749) (lf 6241820749)) (lf 3195149)) (node (node (lf 5570256915) (lf 100061195714600) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 1026932871938015290) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 1130534358420930582) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 15944730714125) (lf 8633895976193365557292) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 9371972915721065496640) (lf 125357547602052) (lf 125357547602052)) (node (lf 1067481769849749676) (lf 1130514568956166192) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506547)) (node (node (lf 125905692565637) (lf 126450682773556) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 1144034160575987796) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 891787498379329544) (lf 1040507) (lf 1040507)) (lf 918820090991149084))) (node (node (node (lf 73735) (lf 10469670940) (lf 73735) (lf 73735)) (node (lf 1369129474381414416) (lf 8043699250522946633782) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 105785658228184424664121374) (lf 1130500272620437512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277079)) (node (node (lf 10182981059645553156114) (lf 8053653544) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 17114325175) (lf 119854821228602) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266394310) (lf 1130496975696117792) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 8117414155484147122316) (lf 918828888426643500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874309) (lf 125351037141064) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 127555697860712) (lf 974931) (lf 974931)) (lf 3506557)) (node (node (lf 26940786663461) (lf 112155286896692) (lf 26940786663461) (lf 26940786663461)) (node (lf 1794259) (lf 983124) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 999900282413105174) (lf 2105589) (lf 2105589)) (lf 819740897712701468))) (node (node (node (lf 80999653353768227677749252) (lf 9371972895929856196636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461703204) (lf 1026920777310273590) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772459235) (lf 1130494775330652172) (lf 15772459235) (lf 15772459235)) (lf 3326241)) (node (node (lf 12416458903) (lf 1144034160575987752) (lf 12416458903) (lf 12416458903)) (node (lf 9445602264933327044768) (lf 15704342586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908964) (lf 1130525563267301412) (lf 1908964) (lf 1908964)) (lf 3424597)) (node (node (lf 53330676293661) (lf 1144008871808598060) (lf 53330676293661) (lf 53330676293661)) (node (lf 119860459299010) (lf 17046683720) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023635) (lf 1103509465343000646) (lf 2023635) (lf 2023635)) (lf 1144000075715018763)) (node (node (lf 10994736873683535806474) (lf 119852807913524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14161600663) (lf 139652607492186) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902398014) (lf 828759099599880230) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 819740899725983772)))) (node (node (node (node (lf 1204357) (lf 864776895999770652) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 126451891093556) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956933029675210) (lf 128658296356966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 1071984267011932264) (lf 3416479) (lf 3416479))) (node (node (lf 2214731785) (lf 94566053412904) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 105559559241786) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076771388835266596) (lf 1130488178931875862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 94563637559340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 12885590080) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315742797) (lf 1130512369530224682) (lf 7315742797) (lf 7315742797)) (lf 3506533)) (node (node (lf 15235113123) (lf 1035927976698888244) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097464516) (lf 9371972922318135263308) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647)) (lf 13690830855))) (node (node (node (lf 4630683653) (lf 1144000075715379228) (lf 4630683653) (lf 4630683653)) (node (lf 1400999) (lf 1144014369366425654) (lf 1400999) (lf 1400999)) (node (lf 14832853149) (lf 134705744666728) (lf 14832853149) (lf 14832853149)) (lf 3211535)) (node (node (lf 10403111059) (lf 5637619752) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 119852807913530) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1130496975293464602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277119)) (node (node (lf 10478164982626875817996) (lf 94563637608492) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027628456416746422278) (lf 1053947873974894656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324303) (lf 1103509463866605616) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)) (node (node (lf 125355399856260) (lf 139646432919604) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 786516) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089211) (lf 8560027917512914272268) (lf 2089211) (lf 2089211)) (lf 1026906483658653724))) (node (node (node (lf 1122313) (lf 8634058096983858167836) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 981884780365381686) (lf 1466419) (lf 1466419)) (node (lf 17047478490) (lf 1130512367248523272) (lf 17047478490) (lf 17047478490)) (lf 3244315)) (node (node (lf 10256632915856606773254) (lf 13690830888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 128649974775866) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 1130514567882424352) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 4228128799) (lf 9371864818334892130348) (lf 4228128799) (lf 4228128799)) (node (lf 12101532530700077023300) (lf 125351037239368) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1007667) (lf 1130514569895690302) (lf 1007667) (lf 1007667)) (lf 3408255)) (node (node (lf 57727649128487) (lf 589876) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569875) (lf 1035947767908532314) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277)) (lf 918820090991247388))) (node (node (node (lf 112710479093893) (lf 9371981903129110954012) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 1144014369366736950) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 137998105182220) (lf 15504007363) (lf 15504007363)) (lf 3211559)) (node (node (lf 1515671) (lf 786472) (lf 1515671) (lf 1515671)) (node (lf 5033730115) (lf 17046683706) (lf 5033730115) (lf 5033730115)) (node (lf 59930565173323) (lf 1103478676869480486) (lf 59930565173323) (lf 59930565173323)) (lf 3391835)) (node (node (lf 10625756967207516225552) (lf 9371972904725949218860) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128657491845314) (lf 1053954470104957004) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371)) (lf 327687)) (node (node (lf 129204227498147) (lf 688180) (lf 129204227498147) (lf 129204227498147)) (node (lf 52233044189211) (lf 125352379449440) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099734106334) (lf 891813892429758502) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 8486322014807327686684)))) (node (node (node (node (lf 1597587) (lf 8486367050803601473564) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 983092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810525) (lf 139653681234026) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 8560289157077627813956) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 112155286732840) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 105561169854522) (lf 12886417590) (lf 12886417590)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469)) (lf 3473717)) (node (node (lf 120407060603027) (lf 11543150636) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 8634058116775067467840) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 1103509463463952426) (lf 7315497005) (lf 7315497005)) (lf 3244397)) (node (node (lf 55528894275619) (lf 1144014369366392884) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854107422429315212) (lf 9371999943915899535436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 855785093397463048) (lf 2023655) (lf 2023655)) (lf 15301640203))) (node (node (node (lf 11074084997) (lf 8486421093999130017820) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 8412580088802280210486) (lf 1958055) (lf 1958055)) (node (lf 53332690034767) (lf 1130488177992351752) (lf 53332690034767) (lf 53332690034767)) (lf 3326223)) (node (node (lf 1220629) (lf 128649974464552) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 688186) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777095) (lf 1130511268944838682) (lf 131407277777095) (lf 131407277777095)) (lf 3408193)) (node (node (lf 88521223397517) (lf 11543199788) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503777987) (lf 1144019866925072448) (lf 15503777987) (lf 15503777987)) (node (lf 1648386740300070990) (lf 134703329247300) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3539321)) (node (node (lf 56628540153895) (lf 981890277923356724) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396576851988690042896) (lf 15301640276) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007709) (lf 1044936278015803404) (lf 1007709) (lf 1007709)) (lf 1144000075715117084))) (node (node (node (lf 1122436) (lf 1026906483659112476) (lf 1122436) (lf 1122436)) (node (lf 3557187603) (lf 1053942375477051446) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401457348640) (lf 1103509461182251016) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391773)) (node (node (lf 12282159251) (lf 125351037141032) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389089) (lf 1053967664244621370) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500754985) (lf 1130531060557086752) (lf 66527500754985) (lf 66527500754985)) (lf 3457357)) (node (node (lf 6375596059) (lf 1053936877918912556) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 15301640264) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 1130534361105285182) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85764591550471)) (node (node (lf 57727112224777) (lf 981896874993221684) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308438262509879316) (lf 8634103167064992415834) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941693) (lf 8560036937906308562980) (lf 1941693) (lf 1941693)) (lf 1026906483658752028))) (node (node (node (lf 112160656171140) (lf 10469965852) (lf 112160656171140) (lf 112160656171140)) (node (lf 11437512784544503578662) (lf 9371972910223507357750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 1130488178797658132) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 12416360585) (lf 15301640232) (lf 12416360585) (lf 12416360585)) (node (lf 13356277955) (lf 12885491776) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 1130507971215212582) (lf 61030076801067) (lf 61030076801067)) (lf 3211615)) (node (node (lf 2885984291) (lf 1053936878858616876) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 981896875395989580) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 1130531064717836382) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125351036878855)) (node (node (lf 26941055131685) (lf 14630469684) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909905947) (lf 1144040757645852768) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067201) (lf 1044936279760633894) (lf 17249067201) (lf 17249067201)) (lf 864776894657544220))))))
set_option maxRecDepth 524288 in
private def p30425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c2f74f2b8b02187c7474f299ad60fc46bc4f27808a01f278bcf171e313c960328053030a3c0c0f78f238cee3c863a186829dcb3b9433c4f1f80a63c0a78ec11315d139566828c591e06026472a4f1b8c6a1d043164f19807601f278bc5cd0b9603b4073c0e702953c562e685cb007600f40a74ebb875e0ecc6b446158daa023430a863e8c2719d433e86030c2618843698eba9e27182c788c63901193c3e04686350c72180c30586210d9e3aee75d805c9e1b023419c86391e171cc43674f098d2e0932783c05300aa340a782ccdb1d7a352a781c18503853bfe69684b51dfd3c060f48ae89dff0bec19e4efd80ca3bee11c8d109df33b846684ef782a6055465c81b919413bd62dd85b9075e0ecc779cd2f1cae34b2778ce571ad93bbe6608e5719853bb602c800101ad3ad601f805e8ee316e42db889311321dc429b8eb49d973b2c775c3a918b51a4e3a186929dcf3b9c0464ee98e621932598c5b90b6e2cf459a853316613b9e3268ee58e6218e276fc08d0c72182c32680dc9d973aac761c08d0c7a093c34bc6130d2d3b060ad815f19553aee00283389d5b018c0328cb69d57028404c8c5a828b32dc0ad8c9e808705140214ea98e82192274ec1a7123d3a5e39086589a4b34940ed8c50992b16e448448918b7216dc44988990a662242355c03b00bd1a561198694851f0a3c1198d3a8c1f19ec307864f01ad0a3e1478eab0b9a1724121869584720892147c23d192a0a3c0948ed319923b7c755821b1a46354434a8ce105be3af4657815b1d811a5676f8eab043a34ec34a8c630436348c6878053192a01940fe85b71d761aac16882d31d5a35f234ac28f02523b4c34a8cc8992b0a3c0948ed319923b7c755821d1a7608f468781d518c61a566a8810501fe33840958c94851f3b7c755821d1a763aa46318ec3051e075474b8d0e851f3b7c34a8ce11dc2332476182771d52318c0278eab0436348c76586030c9219d475c8d0f051e32bc74e815b01ad3b2e7618edf1d56087469d8ea918c60264027869519c215dc2b5862100b23b2c0148c9501f63b8e11e82969dc304fc7694ec38d2a33842db8ec305a13b2e02780e500b200a464a4ea98d2a33840828d508d2b3aa476f8eab047a343c10e8d3b0b6e1aac16882d30d291aae76f8eab043a34ec0ea821b1a46061413b8ecb0d553b7e7558edd84663b6e2e685c9047208a2365c7410d953b661d2805502be023431c860b0d9e0cda76bc7430c6d3aae7558d509dab199c0ba4eb182e6023475886669da716ec0914ed18b9a171c2db82d104660bc2767c08d0c723b36305864d01b13b1e02285cd0b9606c4766807c9d573aac11c8d230b9a172c2db823d0466343c69d81ff040233cc63d804500fa04a476382d105a60b7c670869518c606c4766c0ff003a3a640a5469583aa027475d81730cda183c34a82509d8f08e46918eab046634ec0ff8cf3040231ec022807d047a343c0c2827705163b1c6574ecb80a6070433a86030c42026475d8ecb00020162763c0450362007474c8cc902b602ac7638ecb01fe318a765c05303aa035c0e08ec98c9e1c8433d4ec7999202ac0ad80530b9a172c64a814b020a318c01481d501323b1606b80590c921d0431046438e86190a761c2df1aa13b067608e9d814602ac74e4ec180a216dc1688277047a03746878651030a0704309867c9d7f0414631471b8e921c6a75bc67d011a184c31e41b98b763ada0d9c1b3003206e275ec5b705160b7c1684ebb8b76054c0aa8cc91d6e32ba75cc18503811aae3558cae9d6f02dc0934eb584963ace04686911d631d0431a4ead8b7616e4050824b0d22180c31a808d07460e947564043808601f2757c5bb0b720ec41d68ead9ae2395c6bb4eab847a08cc6878d3b112a0754754cc6302163542753c5c90ae6158c01f804109513a962db89849d4716342f68ea19c62169274fc01b004206c274ece9919913a6e2f6861f8ea6187c3a2c7450b893a662dd81269c6716347194e9785123542355c28b1aa1187630e86aa8c2f0aa435686af0c3e185c34c87330d4e09bc2d381d304fd39d673a86ac8c37186c39e4e9581c20a5a749c58f09ba1692748c11102693a3e2c68e7a9cd739ac3564e8d8e6a3a2e3a4869a8c331cdc30c86c105ad3a260c980229d0f187c35e4e858b2a17ba741c2d905023a0635e86a58eaa1a9273fc45d0dda1d243834e7d82de0b6273dc5af0bdd39e634e82d90c321b0273bc7531ceb1d5434c4e7384e239362e28e4d0d3939c62c085a89cdf09640df827e8e5b1cb42af46ef8e721bba375c6eb0deb1d5437a4e6d8dea39ae3aa87329cd3186435482809ccf1984732c7390d39398e292843506d60e5a730c45d1cbf1cdc39c87089cbb165415f827e9cb7005c00f832c9cb30c1c1b74e57860e0dda72ac24d0cea1d043484e538b6e17fc15785e29ca31b44261c7210c9d12ee1a084bb098615fa727c5c50e26393639c874a832706440c9857e9c9716e41bb4e4987460f02723c5b70b722bca722cc5908023172721c2ff068139062e282d70e8e1d2435f4e3f88720acc2f14e3d880a171437a8e3b8eaa1d1271cc5810b4e124c71bc7350e231d243884e358842101a719c5a70bda38c63998e2f8eaa1d4a716c58109ce16aa715c5810b2216a2714c5191211389e2da826105720a9a2d2c5810b49) (ReplayFast.packedGroup 6 0xfc4cc85b9007e32542d6825b05521ab43aa86990e662a242c385b70b722a2c2b185730b9216342d3826f09ae138c0cd84a514f506f62c685a6807f3cdc2d685b70b7209842f7819b007e0b446188f4d138d00fe2f7803f1a7a3b4465d82331d323b8400e80171db606c201fc5ef1ee63cdc64a8f8905be0b7411c823d04820a2c0de803f03723a6400e8017036207f43408c6999a2075475a8c408d030a2c029828f02161dcc7a281d5189630f40aa86808ee73bf477b8d111dea313c0f780971d8d00fe14785cd0b9632c465c8cb7013a075461f8773007e1a0407f81fd0402052c03e8c689f1317bc65e8f891a4e0b8c37bc5bb024e048c2e685cb003a005c05886f703613e262e685bb0b8e090c1768be982f2048a37bc21d02a10a2e1458cf88c2f1d2437b45ef9ee6165413085ad0c2e0aa435a86c70eba2fa42f74a0d8b72286a30bc595192a16b42c08617141a169c39a87490d5e3af2506c5630ae617242dc84d709c6129450646178b02098430b4f7384c232542d685b70b7230842c085910c2e287279bc5b70b720b4c1688f37183e16b413082a90d621ce435486ad0eaa1a646188c950b723dcc72e81cf04de28625f4c5b70b7230842dd8be90882300a7c3c1ef01ae3e1677486849f071ce439b4f818c7a02327bfccbd0372328a376c7490dd93dbe2c3825b04e1290616985b914823dbc7234f798b723de27bec5b915dd3dee2db85b9127a260415e89469ef3290454d4f77996a32f42bb856b0b72325c14d827b146229062db85b914820ae41608b38948316dc2dc8a8b057a29027bacf7105513dce75e8f7185ae3a1e74386ac9edf0afc5184f6d9e063dae25685489ed3096c1374f678b7207ec7b2c01d1d313d8e0bd81fa9eb7079c1718ee10c1631cc1028ce89e7b136471c4eeb8b763baa79dc5bb004e00a463a8c8b1dd702c40a081249d7b098416082a89d4b1d543a98e8e8113022444a4e45996e14046614089847a022467e81cf03aa33ac75a8c5098cb391461f444b8226112c663496783b6338a303c0b11d310226044824304820a2a17bc2f70c0e31940958c688c0f04cc0968c7e85ef3204658812f18d505162c381448113090404481050c0e02243b985bb03720bdc14781bb047215cc2b585b90cf6140475285331122395c26a89789123335c0aa8ca685ef022430385bb0b72259c449893d039e044c17b8773820a03cc63642f78b7224f415b85ad1d32007400b81b1185624740a2c25b1e990226303808900a608e42dd85b9028a259c449893d03aa075c7a981131896318461f81851d3207bc00e8017003e028c0588685036a392c61d8731094231643048c5505ee00dc00a41458c0e0a3c0dd8053047216ec2b9856b0b72051433d8501112231b474c801d002e06c47a9877298db3cec64b81531931224614782390c0e051433d8501037615cc2b581b918da057c0a98cdb18820fc40ea889098db06ec2dd85730ad616e461f8cc303aa395c448c4d5112119ee667815302aa32dc0dc8c9e828b181c0448087051e08e475e867b028a312c0ea8f3c8cf706ec02985bb0ae615ac2dc85010cf607543b9c891095a1dc626a8e571ca919ee2dd85b9187a31640ad8377187e007c74c4607851e014c11c80f71d4a1dc43b981d50c0e041407d8c3d189630ec0328185014a035c32787211d5619ea303c77303aa073c147823918da042c6258eeb0c0d3d0606b80ab014a31fa33dc0530c7619ec0468539038d31b67a2809d1d6a332a3b9cea5051e06ec02985bb0ae615ac2dc889111261dcc26a85371cae3acc7ad8f41013a04147b147719d4a0a3c0dd85bb0ae615ac2db85b904ee0b4416982df18da224444987730ee213547a0809d1cae3d8e2808cd698db16dc13b82d105be0b4c11c81cf03aa06f4636868118963ad46724f4983de3b1e0468ed70d051a0603280531d86093c29b869103de1d043404c6d81263d1404e8c6b1d8e332a305cf4918da31c2303c053051e019404686390c1619e431b86070d0606142db81ef0a023cd425a81c704ee3b0c16982d09ec316ec2dc8d191cae345a301c053011a18e430586790c6a180c34885b71d7209dc16882d304a13d7e06b8c9e9ebb02640498c389eb702647a0850118b13d4e0e781d518893d26104820119c9189639886249e6b16ec2dc8c591cae315a758c05303aa3cd2145c28f047a16dc7aa8f531eb63d240dc828b1d7a32d41688ccd05a6054c07980e918923214027812b1d613d2611e8f5b1ea60a3c2dd85b9193a3d240aa815b199a32d474c8ee10472007c76d8c6f19ea0ddc1008d050a0225f27adc065047233d27a9c09d1ea633327a4c23d193a01441478f55011a18e4305864d1e923d6602880d89eaf14046824f558b7616e41d783b31a0a395c6814edf80a23b7a7a9c0991ea304146244f49814602ac7a44f4f814202327a6c26f1cea0aa27a5c7550d593d2674c8cb49e8f16ec2dc8e571ad53d1604e809918813d0e2c3826f1d1a169a7a0c239013a02646678f3f820a312a79ec2391d3202c46438ed302523b84638802f00de1a4e349862e9e7705540ad8cb09e731a0c349c693049931b60ff8c6c9e6f16e45434f3580520162799c69b04dd3cc668284b51ad13cbe3a1862e9d673acc1264f2d8b7616e465a8cc3096a395c6604e3b8abe171471d87288c3f)) (q (ReplayFast.packedGroup 6 0x9dc64a804f0b9a15dc2b585c90d5a332c2c6809702aa1a5414d81bb046e08ac1128eeb0486320c01480a50b52035c39d86490e4e1d0433f862103c6139c02d46958b9a172434a456384660892150c69d0892093c01f8c9500ae1abc2b18be9184a0a7450d8f6719ca30ac0dc85770ad616e414d8ced1ef608c467481e1048a06f454d89c70e6a0a843a48f3297d3093c0dc84490d5e3d9c64a803f0b7615dc2b581231dc233ac0bc8a1b053633b47bd860b046233a250dc233051233a40ea8ce28ac7093c35685bb02461a7464a85ad0b7205e459b8af10ac6286a357c24f0d5e3d940d84b1f848a0b6a357c5bb002e049a34ec5b70b722874127869d1dc216dc2dc8af3089206e401f86af130217342bb856b0b5a17240a282b712ff0a6c11b823104511abe74c8017003a3b840dc85770ad607f47b381b10c1633a41198231053511261278c950b6e16e40cd84490d3a3b8457e8a1d03422602224c97f0b0232540ef81db049e00fc02b85b9037a1cdc39c86c10d5e1124612829d1362271c506c2bd05ad1abe64a81df12fe16040de87370e721b040ed819b049e06e401f80570b72059c3578ee115fa3d9c50681a105b6271c7ad82e31a212836127819b1dc22bf402b8c95007e06e435785ad0b72247449e8563053a251a4bfcc950336093c2dc86ad1dc228340d0897f15fb17342e48795845a1e36117822a8d5f15dc2b5829504663492356c5b914361a7401f824f00ae309414e8c950b5a16e459b8af10ac70af46144449992a06840ef81db033600fc1278057184a0a742c3869d037217342bb856b0b9216e40de84490e6e096c1368739153624f436082d7056e0a6c11b8afd04563bac6434449992a077c2c3803f049e015c612869d037a1cdc39c87090d821ccc3aa87530e761c9c36b87350e921abc34d858d034e06840ce81db03360a7402781b904ee158c2dd85770ae615ac2d685c90b7209c435680970f2a0b5c15b8157057a3dec14d8acb0f1a2b7c254831315462bf4224808d0c721cc43268237193e02947af4449889217ac1d483b306ad2bf62e485cd18fd1e562dd85ad0b721e5458f8a9b055a0aa40f781570d062bf43a186370cd202340b981770892109c1db845c8d5b093c0dc803f04ee16b42dc8c9905b602943ca8a9b055a2fa47c3469d807e093c02b8c25053a32542db85b915e62ce450e8c210b0e096c356869d04de076c0ef82db0d8a16ac363873e8d3b1ab464a803f049e015c61285b70b720a7459c8a1d1842161c351869d0d8e1ce439f86c105b607842d546ad8b5a325401f824f00ae30942db85b915e60a7459c8a1d184230a40dc85770ad6309c14d81bb04b6161c16a86ad04de1a7c393867f03c6139c5b546ad8b5a325401f824f00ae30942db85b915e60a7459c8a1d184230a40dc85770ad6309c14d825b0b9a17240cd81df03423dec61887550d5a0ab463fc1e718db08c41124c318b0e1ccc2d54c2984b6051415481db1ee1309e2d682b7051205140ed81d1046633e2612c1b90c0e04325f4c16302c23a3c1548a898eae26663a486ae8fc31c84343424f849e31fc0818cba849f32ec084824f197217342e580bf029632ec01f829d0fc20bdc3408cb3133208c401f8cbb053a325465a8f7703a203cc61f4999849e03ea3f0c5ad0b6e16e43f0882110fa203412d82bd1ee9093e2e685cb017e052c658803f19760a7464a85ad0b72093c3f08821101a0b540a28cbd039e0a2465a424f817e0bdc658809d007e32ec13b8c9501ee042c64b8c6d187e01447a081db03aa19246598cb50e820114144818d0d2232f40d882d503fa093a340c21d1e4d03ee1198cb881d33e0c36040e5868e32fa01fc5cd01f6059c2e580e50d02052c2dc85b71efa00fc07482c110fa31fc50e80c7179903a62e680fb02ce03943408c7f184e00fc5208f790b8e0adc17580f701d2325a340c5c70b9a00fc5208f79056e03ec0b382ed01ca3df464a868104622fa46428c250b6e16e454589990dee2a2412d827119061a8c0e986c70e7e06f25f4cc95007e3df407d8be90b721a044cc858701d12fa6340816717d2171c2e68a411ef20adc0b386f705d92fa62dc81b90b8e17345208f79056e0bb464d89990342094c49745a78b4e1e262e287350e921d1a3c3c1731d9a19aa340c2c10b6e16e460f461b8e4e19fa07dc03f14823de415b85cd0b8e03ec30d82ed196206e464c827b0462333230dc03f14823de42dd8be9024b042465d40fb807e29047bc85bb0b6e16e45458a6901f605e40918a710882115c66340fb81ca32c46148c81037203a464c40f9802e00ec0a8812481d3029401f8f7d0b6e16e454582c30f121e1c64a85ad01ae193c4cc8a890e42096c2c685a90d0e1cd43a4869b0d5e09bc156819d034207ba072c03f0b7603940588125027a17345208f790b8e0adc08182ea81cb00fc5208f79056e17342e380e505d203ec17640e5807e0adc5208f7901d230fc0728c97017e309c7be8c950b6e16e430d8a8b13322a2412d82710d461b1c39f81bd03b203e230dc03f04f603e61188cb481d317342e380f901fe0baa072c5cd0b8e03a407282ea8bdf186c37842dd9cbe117a01fcc95007e16e44d8858705ba2bc42738aa285bb16ec2dc8acb1c8e0b7457842df901a031c55e42dd837a1ccc3aa87531d1e110456b403f8b72) (ReplayFast.packedGroup 6 0x189429e837315da2bf465d809b047a356265dc3730c4a14f45768afd1436057c031804f011a18d431c87410e621b8c367823d1c8a356402785bb0b720d2c1df8379066e0bcc1ba4afd82be018c15282311ace338c50d804f011a18e439886cf0c6a1d0437185b90b76395c2db8d711afa3adc57b4aed86e614f43128aed15fa026404d8d59046634ca57ec6250a7a0dcc5768d5f0b7616e41bb830105e6395c50d815f00c6013c04686390e621b3c57e82331d9a340425a828a95fb18946af804f1c8a33fc57e8d5295db16ec2dc837706020bcc2b58e570ae6135450d815f00c6013c2db82a51976023404d8f471afa17a457684b51a0d32ee2db8ed90c721cc43678a1b009e32ec6b8428b851633f2766cd551a0630cc6964eb7809e0d2c2dd85b908820cdc1de82f306f20dd21b9c3731d6e08dc11e8d149d6f18941b98d5f0a7a286c0af80630b7616e476e8239045e0ddc7228cff1a4e0c0425a809903aa3b5c6a94d5f851e357a1b9c53d0b7616e41bb82f306e608dc75b43738a7a16ec2dc837700423b7411781fb06e6359e04c809b1a650dce31285b90b7614f472b837706020dcc50d815f00c6013c04686350e8218846b385e90b9616dc2e483a100f63b342db88809acf013c6878d711a76359c0ea802d068e017276ec53d0b7616e41bb82f31d6f357475b8d1a9d9b044457b463d804e01ca29fc08d0c7a1c0c391853e8a7b189420083f707fe286c0af80631ae6026c29e8d191d9a355c11e82331a0a34bc619c1d50c0514f650d806302be35cc04d804f011a18f438187231aee30cc2d685b7047208dc1178d571a0a34bc2f481d50a7a2bdc29f8eb3054612cc25885191c753b662f48af69d9b10046bb82a519c717a42db8af68c4b16ec2dc8ce31d9a395c1bb8d6d0602358c01683471af2018c027809b074a08d411f82411a6a34246ad81d502ba1892766cce31aea018c02785b70b7235e404d83a3046a08fc120823b1a6a34246ad8d1d03aa06140ae8ec69ac30e8c02782fb06960ce2680c04f07623c4c6804d298132023c6394d01809e1b3c33c8339068e3404694818503aa070a671c23f046a10040af80630b7616dc2dc8ce31d9a395c1bb82f306023dac6b046258c4a0232768c6e3077d35860af80631da2341c6998d6b1ac2075404c83b11daf0d1c6654ed182be018c027809b074e3adc6818d2d030a07546154ecd809e16dc2dc8d731a5e341404d83a7030a0754763cf6b1855338e11d840119c53b16008833699c73d8420085bb0b72338c1bb82f31d6e3aee11d8d1a9d6f018c04d834b1db1338e11d8d188c4b18e4312805c8c7f32bc6af80ab054a04720f8c63f0119062621382a50b5a16dc2dc85010802100c6718af303e207cc1b18c350bce0622757ccab0802329a723c7310c9a3432722c5bb0b7235546ad8e570802355a6aecf610802347269cc5e908a534961bc83729a1b013c06c4cf3851233b67228cc899d714041b2485d8b7616dc2f4840110b933a619a8ce58ad615d41f9418b8c4a1b920c4c18b0312147c71d4ce3854a0044009811d06be07ca66fc1e1069a332e0278f0e99770cdc1a38d6681cb0bcc18080e5066d326e72b8d74992b3aec6b883ab1aed321631a808c99073ab465b8185185532062dd85b9075a0ec47774c7f9a7212fc6964c699de235d257ec4b515f930c62808aca98573adc0e14c299a26085c6754c27821234f2395c7490e56157a4bfc5bb0b6e25fc15c82bf15a128f62dd85b7147a2c8c1608a94984b0bfc196402b809e07440158058858f0a94163478782521e1a610cd23042e33ca5f4c027005231bc7758c8495fb0d1c19c4aa3809e2a8c381867d0382003c0018ec49547013c31486511dd9286e1da8eae838b3b940e2497f8b7616dc53682bd1451036e02780da8ee70eb404647539a4e09ec65047379dd2195a37bca4115351b5600a808d1dae1812344c7030d111abe3578cc8842f063c10b46af854a348a32dc15d00c6196a356c6bb0da9196e16381170d721c0c32d469d9e36023234dc04504361a560c781b08cff34441528d268b5303a416d42178b72085c0fd44498c4a18c2150c06503d90a2602b8c95007e093c224869d05421a5435786ad184a0a743a982890b521bdc33f81d919f116a664a803f08921a7412782a10d5e1ab402b8c25053a1d4c144858d0b0206ec3b984e70b521cd439b87490e721a6c360897f05ae16e415e8aa28ee706f40f1861b0e750a262c081e103aa34340de8cdf05121cd46ae874905aa1a6c4bf4753849e00fc224869d05421abc35685810b72135c0de87350e921a6c50c8f6915dd19fe1278695007e325402b869d05421abc61286ad0b0207f40dc804f0b9a172c2dd85770ad616b40918e990dee02c40a8821b0cfe0a6c15b8e3304820a2c0ea8c691a2206143b9467f85421a5464a803f049e112434e86af0b9a16ec09185cb1d3202c40a8821b0146015c612829d0d5a16040de87350e921a6c4bf873b0e4e19fc0fe81b904ee013c0dd828903c602643a98c99199e33540328161057a035c7c281f08ea706f439987550ea616042d682d51efe34547198e8f02aa035c03283b51dcd25fe2dc8a9b1ed2271a357c1b90b9a15dc2b585c91dc23b744bf41bd8b0206f234ac2a1049e1a547708afc8d2b1124615824f0372326c150869d007e))) (q (q (ReplayFast.packedGroup 6 0x30ac0fe8f629a43018c027808d0c6a1d04348867f000a003c2dd85b71a421b645f78acd057a09440ea86031a1134861b0800f000a0efc68783ed036a32ba675c5bb0b72357c6aa8d151cae3bb2357c6af1dc91b662dd85b71dad0efe2b9856b077e35c233fc01306c200146938d2d1a760f9c69a815d00c6013c046863b0e421c047254361848208fc002836102ba056c7628d5506e70fc46514361800a004c03185b70b720dcc67f823b06c234521b9c6d30b6e001433f85b90a9208ec1b98ef1097e0d54690467f8026018c2db85b91a4e057411d823f1a2233e41b0c18519bd001600785730ad60cd40028361047a0a3c1dfc4d51db90d862dd85b706c2115c7624361800a0d8411b800f0696018c02785bb0b72023431a86370e821d0c37186d90cfe357c68a8ceb077e34946ab467f800a0d8411b800f0cfe1b4e1528ee48cff16ec2db8d2317de17a422b8d1c86c3001419a800f00c6013c2b9856b09aa0cec76f808c867718e439886cf067500161208013047e00140ae86d2800b0d2c031804f1dde023431a86390e821cc431086cf06c23b941528cff03aa001402e436180c6013c009808d0c721cc436786370e8619540f3800f0cfe0d82777ceef069608ec778c0630b6e16e467a81d51ed6000a777c01304763442776cd571dd714045f34ee5801e16ec5664edf82ba357c76ec5bb0b6e16e45f78be70a662f9276cc2a51171004e11880129d9b16ec2db84571af135b62dd85b7054a17a45684ce38a02338a618c5bb0b7235b468e8d811cae0a946188d7499d70bec6754ec582ba057c6ad40138466004a75bc45b17b1326e22d8176838b071404640138026326c6ac463f9abe33fc2dd85730ad60cd431f4c9b801e3adc0f985bb0b7208d450d8d8107660ebc64d8ed89d6f07cc75b463f89aa18fa75bc15d00c6013c0098235011a18ec39087011afa35e40ae8e4b801e34e2614c12d10b91b366be863f896a2f92009c1f30025113e36687430db10cee027834b06750d86762811c8027003c031804f0b7616e4725802b0026356c6aa815f1cae355c11a8d5f011a18dc31c87430e621b643268ecd00220fb406c8ca2805716ec2dc83a7074631a2009ce4b001e16ec2db82351db2004c6848d0f0bd22b44152822f19e9004e2dc85bb1cae018c0ae804f011a18dc3a186d9001e16dc75b801300560a94568844f02ba018c00786370e8619541f6863e805718ec39087010c6e1d0c36c815d001e018c1b0802a8027018c0ae804f011a18ec39087010c6e1d0c32a800f05e600440098341023a12b41528c2b036a00ac0e88d39185203dc6554eb78c6e1d0c32a86350e8218840ae800f00c6013c75b82a5023a000402d444f99d6113a75bc5bb001e16dc0158ed71d6d3b662dd85b71ada35c476bc5e917dd000e027808d0c6a1d04310805d000630aa766cceb1d8308bc68a444f8bd235d21b0ceb70bd2113c1dc8361045e3d8275bc22f1a39392e031804f074a0d2c11a8eb71ab6057c7254eb7846a0d2c1d28063009e0574725c08d0c721cc4367833b866a0cdc19d82f305f6358c7988d769aff013c6bf4d538ae615ac2db85b91a06354c6964d7f80b6001600283369acf12d457446d386960e9402782410476345467f8d27030a0754369833705e60bec6b18d568da716dc2dc86d30e0619f47b581c29ac716ec7254d5389aa075448289090a66243a680c22f1a3533be1a883bc95370b5454d4ce387ce35a266fcc210a91332e7948ca89843013c2568c2b03aa076463f41b582ba018c0da4afd87ce35c2312c3e71a2d180e1f38d028a7b075412644b185f6013c04686390e621b3c258400f83e6003a259c3a31af900ae31a87410c42348c11b8d0f00563082225c27b15450dce11d8d1683e716ec2db8456836b02ac13d8ede801f16ec2dc862506e6003c72b8d6d0a7a112c0da8d5b03e63b040a98f0483e736040f983b300c6013c0c28233096a12cc61541b58896018c0ae82a50369112e04d8d78836b360422585b90b76395c6b683b3009e023431c87310d9e180c57e8d35036a32ee2db85b915ee14cc57741b5809e023431c87310d9e18dc3a1868319960ce466f81db00260bd46bf8cef03da358c0c684a1009a07f40da4afd8b7216ec72b844b1b0235b41d9804f011a18e439886cf0462180a576c379077d180e6c08d6d0766013c68484b5067514f631283731b0216e42dd800f1cae35b41d980631a3a08dc68484b50c0608e46ad815d0a79180e1b98d1d013208bc69a453d846e342422585b90b76395c6b6822f199612ce0ea8d34889716e42dd8e571ada0d2c6bc400f8c4a0dcc6c08d75001e026469a82331ab608bc68e8501054a3df213ccd091b0215cc2b585b91ada13540c4c4b515cd003e31283731b0235d41d7800f1ab608e468e8501031207ce11e8d0883130dcc11c8d1d00c6043c2db85b9046634d40ea890b0c06112c45f400f8c4a0dcc6c083af00c6013c0ae808d0c6e1d0c32a86830db209e411b8d1d0a020a940c481f3001e045a13cc62506e636041d7806302ba013c04686370e861a0c68482791a3a1404152818503e509e61b98d090c4a36041d7806302ba013c1fe8403045e34d40ea8278896312d419e4279811a18e43988679186a16b42dc8eb303fa07ec0bd818f1856070467784b3096209e41058e3a86e7) (ReplayFast.packedGroup 6 0x329c68c80650496023450d83e71ae90bce06c81c1046e23ac2dd81270146003c31281b9009e019c179808d192a0eb41d783e71b010bce0028289046e1812125ce470c7107060bd80d9001e00140e081b905e6058412583e719490bce00780d902f6070431281b905e61e8c1b042f381b2003c0bd81c105e60ce41d784b286733d9c0fe80670b76049c0518ed3025218940dc804f011a18d431c87410e6218b4310864d06720efc5f4806f18de016410d8966877f019c027808d0c6a1d0434881fd0a790ce60278ca10d5e33e2179c33915fa0bca0e0c005199223ac65c8cc3198232d403383af0382058412583f1192d07060ea8099000a013c2dc808d0c721cc433c83ed192e09ec36681c082f703640078005051205ec11b88eb0372189436c88eb0b76049c05181b9066a32540028289009e0efc033808d0c0b18e4398864d1a1a12c63698cae877f013c68c8ca700ca3b3a161cd2f1a22140469d417b8b7616dc22b80d9001e19fc19a856b0ae6135464a80050b6e33246618cb5096a05ec57482c3183505ee03380051972026425840d9847e1dc400783bf0c0a06e431285bb024e02c411d80a3009e18a467a8c9d1a0a019406c86490c9e1d0439086210c7605ec04646298b6e16e42a485bb001e0efc30281b90c4a049c058823b0146013c256875303aa25fc7818065030a19f461087030c521944474817b801e0e8c0bd4753801e1d4c6508c7f03b22a8a225c44b194925fe2258c9e8c0b00146618cc1196a0f9c002823b196e06140338cb9013216dc2dc824b198e320466f43bf847e0efc0dc8771001e189411d86051a5e1e8e6828ca703aa112a3b8c0050b7616dc22b824a8c4b025c04c8ef91a51181617d83ab00ce16ec09380a30372013c04686350c6e18e43a087430e621884302864d0cf2180c31280d9193918962dd81270162028c0dc804f030a00540148c8918fa075413d8eb88c0716ec09380b11a22321c7588cf4877f0014661823f001e001465c85bb0b6e115c0028cb503aa08ec65b81850756019c04c804f0b6e16e41258ec682f70ec46838c8d1d6234ca007c005051216ec2dc8235001e32f46af8127003e05ec280833b86ee355a0bdcec1001f08c400285bb0b72003c0bd8e57042f0ddc660801f024d05ee0078235000a0a242bb856b042e06e414d822f02f62bf467181b91a32327c0b0833882f708bc0dc80050b6e092c179833902f6341465385e904f62a3a19cc5bb024e028c0dc80050512013c03383af0a0233d464f827b01ae193c390863b011a025c0478ccf1dc231c2179c005049616ec09380a30372013c6918d810ee2019450d864f0e4218ec301808c842f00142db8cc1199232d4475821707ce32cc66381d10bd2243a007c5bb0b6e115c2b582350ae60cd426a8005009e16ec2db85b90496003c1ac8377003e0bcc1808e99197e33246638f2d068e0ecc2f483390f461b3c398863907620232007c56b066a15d400783bf0675180e04b808f0c490cee0028cc4801f08d419a8c95000a092c02785770ad6026c00781b9053608bc301806506760232007c09b066a32540028cc9196a330c25a800e91d7001467946038ad615cc19a84d51a3a185430148e98d5e329a3b8c04f195e1abc68746d982c232bc65386d38a02327a357c27b01ad19fe0dc8ce88c4b33847708c7a8c2b348c25a8cf48c0716dc6918cf5193e17a413d8a84877f06e41f943b1800a025c047809b19b231dc7708cc486e71b2c310424b82c2059465581b9198d003e02780670c2a3582002c0050132026c6998233001d047667f8d5f0b7615cc2b585b909aa355425a8be2802703bc14d400f801e001404c809b002634cc6ac8d7d1a0235b47664013800a026c04c82351a65001608e8241023a092c0098005001e16ec2bb856b0b72356411f82a51a0e0dcc6b58e571ae60eb46658f2904f60a6c5144373802600141d88ecc851725fc51e424b877e04720e2c2d5147905ee2dd85b918d104760098a1b000a3b32015cef51a75004e009800f005604740bd828f047a0714145804f00ae16ec2b9856b0b6e16e445c88ef11d614cc0f485010ee223a20e2c11d000a08e468d417b848204760028d590da6047411b80051a35047600286250056018c0278373011a18d431b87410e86188432a867f02f6356400780050b7616e41528acb1e8e04747ab8d0e823b00143128063001e0a9408e8001009e075402c417b800a356433f80050c4a018c0278373011a18ec3908701001e05ec68786030d5d05ee002862500c6013c1b9802b001e075468d8d7d02f612b476e417b811a18d43a086910b720714615827702f625fc0fd81fd049519fe0028373001e19fa366c17b03f607f475946af9a72342233fc56b0ae60cd426a85bb0d9a341a312c15d1ab10dce1df802b000a003c2dd8d0706e635621dfc0051d7500ae00280131a65001600283a503e600aa1b9c1d51db10d862dd85b91de50016009800f0b760d841b9823d000a23b4145c1d505150016002801306c20dcc11e828f1aa63bec2dc85bb1cae34bc0078eea86e70d84002800f0b760dcc11b8ceb077e1b645668c31054a18921dfc36106e608dc007800519d6043c357437386c2001400783bf0cfe05740ad83731d8919fe1b0867f000a003c031804f0b7234846af8cff19d63b740ea84ad1d66)) (q (ReplayFast.packedGroup 6 0xc2dc8c631896310428082a51535085e10b8c58849708ec0f6c0050006010c62c81ed042f04146a141ed9a320a9469785cd0b7616dc2e382ed19ae0b5422b85bb152a16dc5508d7508822a5a0e1c003020e313a08dc0031e7d03ce1f8829a81cf18ec04640e58802070414580f30535010e00280e50086039c0828cfc81cf010c67a82a5000a33e42e685bb0b6e171c1768ccd05aa2a5420084571a11010e00280e50b7616dc0738457008503ee1d18f4e8087014c0ae80fb02360a940c281c31af20e8c0318d350142023431b87430caa1a0c0f681fd1e32010c0948c8f014e045a08dc1c31a3903ee2e685cb0b761724114839d01f60a9410b811b1a6635e410084011271085e63c81c3880204140e0c5cd0aee15ac2e3829305d20a2a08dc5bb06fe24d45558201080234d207dc5bb0aee15ac2db8c711a3a346c200837f15562e1416081050526293a073c00501ca17342dd85b70b8e0bb4073845700a6057403180fb054a06140e086370e86195434181ed03fa3c6478b81290236045c0558eae838307046998cd91af202743b941c187460234050809f19a103ee2dd8d11199e347468d82d50802116c58e40e78b8e173400282ed0b9615dc2b585c9073a053407d83e90536039a07dc5cd0b9208a42dd81c1054a03ec200880515562b1454a893900da05bc63541c19a2231c46678d1d1a360dfc16a845b160903960ae80630006312462d8c4b189e014c05083a3054a061404686370c761d0c39086550d061adc0f681fd040207fc61c8c45008a03940218c3b00fa029c094811681cb0a940ae80031882039416a82c704f60fa461e4189820a34f20bdc5010ded04766148c3881cf17342e585c9073a053408e82a501ba05ec13d8d07199a039c637417b993232a40738c66823b346c6678cf518e2327c1bf812d04f61fb207dcc7919b635e4073c12d06fe2002072c0030b76319462e8c5b1882116c56240dd8b7616e45188a2906b62892035c0ff02950016117800480af1a7403940058ae615ac2dc8005046a028c0ae815b1d8a355c67f8d151abe328c1f8850109aa355408e84b502262b9a002cead0006001411a80a300ae03940358c531aae357c2808d3d020a0f9c0018c53066a16ec2dc8e4500be00f401d8f1505ee215a035c5770ad60a6c2db85b9054a01ac6828ca71aee014c0c280ab04f628dc51885330c1e071a035c2a50aee15ac14d85bb0b7201ac06e8acb0962140413d8d0e81bb01ac1f384011d5e09ec684406b854a16ec2dc8785145228c41ae84b10a020d7c0558d0f030a06d406e864f0c9a1c84398860d0d0e195c00a81ed022e009403581fd025201f463d40e5800a07cc672405d8fd20afc3ff4057846a028c2bb856b000a0a6c68a8d1919ea327c691827b00ae0cd41f385bb0b6e34746ae85e914d9015e6918c2d0b7615cc2b585ad0b6e16e468b84d50c2a28bc5338a851502003e151840307fa179c27e84f31c750016002823501460fb400780ed0ad615cc26a800f0b9a172c2dc80571aae33fc6aa8d5f0c7e12d42808ae70222039c43840578ad615cc26a82a500ae34146b48d671aed015e1f482a50b6e16e402b850115e617a413c40578ad615cc26a8d711b02100402b805c814733b4127408b8a022bba02ec5bb054a35b45648d0f095e361202bc4eb1d4e017a007c0030b7615cc2b585b91892314c62c8c63054a14045658c6507e213540c48c56800b000c07a8c4a8007000c11e85bb0b7201740058003000a003c11c8cb6801f003c0028cb9196a07542dc85bb00ba395c660835900ae022c0438003009e03941478f2d1e06184c1a58cc480bb000c11c85bb0146049c00b801d0372003c00180050512039414782c300ba3b8476d80890362182a06cc7210c8d017602b8005051219ec280889080af000c1d8823d00ae16ec2dc800b00ae003c2dc85bb1cae000c002804f196a330465c81d500ba0a3c1d984b50472320a02bc003047a015a04cc17905e1015e0018057013208cc31240998132000c00280fa80af000c11c80d9001e000c0028289009e015c2db80e5051e0b0c1d983af1eaa14d429b8f6103aa230c0f48e5481cb090400140d9800608e406c806500ce346206cc0050512003c00180a304720904161828f009e023431a87410c42180c2808c331a09028e0018239048223aa007c233000700142dd85b9000632f4093801f067600140018289001e33fc11b8d150a0208fc6af400f80ce00140018f7f197a16ec09380b119163b4c094800f0c4a3cec6938eb10c461d0c31780a302aa33546ac8ee118ea0dfc03840a3801e000c69380051efe32f42dd81270162322c3128eb10c421d0432480a31a19000e00780d9000608dc11f87710b7216ec72b8005042e16e42dd800b000a013c65c8ead199202641d9808d0c721cc436780e51ac5000e3b8800f0b7216ec06c8e5706b2001400183611982340c04c81b903aa112a001c00f01b216e42dd80030017049c00f8376800701741ac8005009e332465c8cb51e5a0ecc04c81d51ac60c0465f83470006184c00581c280bb16e42dd8e57000a013c2db823b1ac6007c1808e99197e32e46608cb5196e00b41a3809903aa017431087410cea3db206cc005051203640e0823711d606e436c80d9038208dc47585bb024e028c0078625037205ec02782f31ad2) (ReplayFast.packedGroup 6 0x197a1b0c73106c1171639886708b5b1cc4322455f8e82321229ec6c70d89148636386b48a231b1c351450f8d8e1992286c70d0e15142e38686fa8a031c3437844fd8e1a1b82275c70d0cc512ce393871c89631c9c38c44af8e4e1b7a255c7270dad12a6393871487e31d541f844a78d761c92252c6bb0e09128e35d86e688af1c0c39143bf8e420efa225c7210cd910763a186c888371d442e244198e9e171220bc7470b89100e3a685c488031d2c2e243fd8e5e157a1f8c7290abd0f3638f8520877f1ba41e640158c2200521d8c60d00290d86304801486bf014c75c410582a604121adc5871ed10cee2c484a4867316e428643358b6e17f217bc5b70bf10bce2db85f685df16dc2fd42e78b761062171c5b90a210b1e2dd841a858716ec20b42a38b12128a147c58909550a2e2c484a68513162425442798b72143a128c5b90a15093e2dd841c801f0d64007424d80063cd2125c00318c5085e0018c5a83e7000c62c41ed8006315a0e2c00318a9070e0018c4e8383000c62541b9800631220dac003188906260018c4082f7000c61e4161800630ea0a4c0031871051e0018c3e824b000c629411d8006318208dc5290bc5041603180a70256045a07dc47b004503e630085e281e71a7c077c7270d1d03b60a485e1028d0396296822481bb073c12640d78a5a0e5a051c7e10cb1023638186b88117174c2f082e880d70bbc2ea82e680871aec36d400f846600160218d43000a010c69e4005800a003c045810700d5022e021808d01160012021c00f000a000c021810518b2314c035c0671da604f40948ee10372000c6278c3d1eba30e461d805102c200bc035806f0c5e1d0c31b80fb18b501ae00181fd04023d9c62540438006010c0078005021606e40018c4f1e8a30f4620816105aa181c61d80a5000606e461e80510f0e3b4a021c10b18a500fe05280d6801f08c4002800f037215dc2b5829b0006010c2dd8127002e3b84087803f037201ac02f808d80063142035c2e3020a0a2c00185cb0b92312462c8c3d04f60d6c1ce806a801f00140dc85770ad60a6c007808b80be00f42e685cb0b7603e2035c0dd1471004e0d38e38801f043c01f800318b208d46318501045e312a002c00f000a08dc11f80a2801f004c69e8013023a003a021c18918a5004e046800f000a15dc2b5808b002604140768295047e01ac6a84013801e022c00980428117001411b823f000631640458c62811b003c00282370236344a035c17b1a85003e0078d57000a08dc68a823f1abe14040018c530b9a172c2dd85b915de2f9c0888d3d00d621e2007c5c70b9a004c1768005046e003c6978cd71a320b54072400f800a004c2e385cd05da023411b80ef001e0a94079805e801f16ec2d685b70b7234446918c2d199e0b5459e8b351642003c54e40f38b9616ec2e485b9007a00ec78a804105ee0e7c402880d06b62002077c23f0009023611b8003189e08fc13c402b811a18ec39087010899004e1188005800a004c09240058026330c0028cbd197217342e382ed19620b5401581b5199232f42bb85730ad62cc407780f309a906d665e8cb5049e15dc2b581b507560d7466080f3038906d6033809d02ae014c16a8ec3036a08ec65b41b5849e07a454e402b800a004c65e8cb5197232c404e8cc300ce055c0298cc71902023431a87410cce0b546638cb1013a326c66240138026309c015418f9dba12d478e411d80060414629402b802607cc6ab8d5b0802356c66a85bb1d6e3562009c0030056004c10b40438b9a171c08282e88027092c002802b002610f40b3815d00c615dc2b585ad036a04740e18043052607041fe80ef148233f46178d4709e60d6c02980a101f6171431a87470e821d24371870708be3922077c5b7153a2cf41608a42808700ac0018f5100c60574002824b005604741d780430386063c08285b7000615dc2b580ef053630f413d8a33057a2a3a06ec5b701ba0af452a417b8b720a940bd411d823a35420dac5c702ba018c2e682d305d204741d781ed036a063e08280030b7231247558053011a3b2c31a81fd0e8207ec348818f1ea609420f6c5c70b9a0ba408e81050117000c2dc8c4b054a022a009c02b0026000c10b401383da00ac0028003002631740828d4a802715dc2b584010382004c14541ed8056001400185cd0b8e0ba40f6810518b107b62e380050b9a0ba4015824b000607b47a8811d036a014c14481050006319462e85e90b7616dc477869b1ea50a261d781b502ba018c082800318ca31747ae808d0c761c843808d38836b000c0828c4e823b000c75f402b8b8e173400282ed049600ac6828d2f19ae014c16a809d023a07cc6ba411d99ae35dc0ae80630b7616dc50d85e9011a2c8c550863502221d04333817281cb0a9454e402b800a092c01581f30b8e173400282ed0496039435580030b7616dc6318c4118ca317416a85e9164503962e385cd05da172c0a6811d01ca17342e5814d023a338466d840110ba070407f82f681cb16ec2d685b70b720b540da80e5186a31e409688190ffe209c0078820836b16ec6c08c7b080204b440c411d8006318c620811d18b900ae2e385cd05da000c6278cf919a200ac69d80e51a6a06d401d800300be313a0dac05302ba018c6398091011a18e439886cf036a32841f88efe81cb15dc2b580e484f3)))) (q (q (q (ReplayFast.packedGroup 6 0x187a64ac52b1ca5323e29585e28caf096432b4c8d985609ba645c2d7191314f43ae4c87839e36723a7c2b30e9d32167458270990710dc2f14c8195ce3dba63fc1d503a2378a63ec46d09a531ee31386d1069635fa63cc15b02ba3a0a63bc43702a131d61c88c7386020dba638c59d05ed31be02881631f0131ae1e8830f0afd31a60ad80ab02561922345c1ef0d16129c29d4c27984e14ea633c6e10b551426284830f06e112ce20184b30a05319639a87110921318e2cc82f298c3168c2bf4c578a36315a62ec4690921316e07085a318b12cc62a7855116612b2e2ce82cb159531661e782c306660fca62bc31b09c2124262ac31d0e51314e2378c518cca313e11d825098970dac1cf473786760a8c0268736989311bc0fa8338895f100c257838c988b1084220840498830acc296807b045130fe15f82d89843161c6104c3d8b2e11ac71d48e98852161413082c111d130ee0d184988fc31f8422f43fd87fa30e628083dc986b10e41ce4c338a6217b2618c7351d163dba617c271185b144439f8e70985712a434f4c2984b209c2613c4571f0118462c082c10c213086726835a97d31cd4745835a97c711a424946f78852160420c84010a021bda5c2c3c507bd2cf6215840096630f7c57ec27115cf14443794acb8bfe0bba564c40309521242551c46d0afd2a861408a410b492a6e2da841691d316d44744a558b222952540ce690eb1299e520828091df14444774a55850239c4520c61d0e7d28f612d8e72947311042034a31879e0b1a517c02700b611243064a1b82f20baa301c6030eb11c16382840092ff1cbc1ee49678b02169439a8711082e154c24948ef8e7e1692475c047010123a628c81e90e8a3d2c153444f8b9e171c0cbc195032e15fa1b2c0651f010cf61d582fb067a113c1b248918b2617b2438c4dd09b22d7a42ecea50e65215e71b85a4892f11a424b44c78b2216921b9c5810f1238aa142c373066d09f613e855105090c2e1f3830b05e6131c1a047ed804e0dfc03847e18a1a10623d1c09b07461dca3c3c52506711e1605c81268ee701447674771809a008a042c2890a5214ac042475582fe07fc0f746938d2601ca3a9ce650d811d461608e2b1c6239ea3a7c43900f605423a6ca1f0e97229c2718a0e8e93119c24947478a1a1d6a3a1c6ef0eb11d0618983dc86670c1c1a0432b8656006c1994739808e0e4439bc30106591cc612c851104dd1cbe28084188e5b1104210845e8d9f145436747298dda1c44248855907b91c8e21a858d08de0dac161872304a11c9e07087258b460fca391c531087a17aa390c259057e0a0238fc6b11cca3dba38ec5a301c20a5238cc43d05cd1c5623782508e2710d41b582c28e1b11cc011470b88821022382c6ef07bd1c0e2c68e708e031cd473846fb8e0e1c2437686f79f060f7c2a78e708dd31ba413846f188e611c401146c9885a1b22374c5511ce11b9e1ee831307411b8e1e782e68d73108c35c46e181d20b6236fc0c702711b7615b82d88db7106c2a58e708db31d1412d8f4b05591b5e22a82ee8da7096c15646cf80ce019435d46cd8f1239c2364c06300c21b1e0b781368d8b3e0c73846bb88d2141a35cc3c508151ade2cd83348cd3005c0d84173886a0b1a037c1730cd201ba35ac04700fd00fe017805101221aa401f86af9d5218b2354c13300dd1a8e23a82508707024c1c1803300ad0dce1b9805a807700ec03f469d879e0b0a05bc0b702411a6e296839e8d2301bc33481748d1f010402f46658a46199207dc47d01f5132e26384cb0afd0c2618583090afd0b96181832c85c30b9417085e28d1b0f142024385804e0d441c2805b0d0b112403846838a4a0b8a33fcea91da919f623782a28cf717fc17b462f82fe07bc31781aa8cf311d4171467585ea0cda338c17500e219a679786688cdb10bc20d466588de0b8a331c5ad0c61016601380588cbf096c1534659870a01c232bc26f1d161afc16b46559eb2130c1d842218442087c2f1464f8abe3b52326c55f1da118de04e86368c933d6439b81188c8f090417946458b360bca31fc5270449089e0ad80ab1eb1088e11385df044518f62618f588c7714942f1463985fe0cba31bcf3903dd0c1620d853d05b10c0e18283030afd18d635286988c5f171434245718832143422e42998b460a6a148c2910ae20a6202bc06100ad18a60298c2a8c3f16bc30f4625860e12ea30ac09b19dd184e2d78f2a8c2316bc719403f82aa00fa307c1551a191836030863c828b16d40a2460b8b6a3af2001c00318c918262d78ea28c0f16bc7424059809e016202dc04f00b5141e2d885068a0b16c428245038b62140a204c5b3081110162d98404892b160c24a44978b06125a08bc063022d01ce030807283df01940f7411980c60462037c06100dd0d8e0338362866f015419b433d80aa0cf20e3c053038d01c6030807084e7161c13942718b0e09c213ac58704e90f8e2c283e287c316141f043df8b0a0f7a137c58704dd0d9603383648bd716bc2f542a78b6a0a9a205c5b30815101e2d984068c0b16cc71a42ad8b6a0ab2155c5b505550aa62da82a88b5716042d543dd8b0a0f722f6c5af0bd917c62d785f08933160c24c44918b061242249c5830925180e39c872c8bfb1ce435445fb8e721c4a20bc749082d17e63a486dc8bef1d2434645e78e92) (ReplayFast.packedGroup 6 0x217a796c16f187d3cae79589e108661f72795c42b085a1f5a794c5170a2a2dd2793ca570842296278ec9590842256a78dc587082d211e4238421084e2122423cba7085a211a30cc6190b493c5e0d48f15857e195a42bc51510ae3172787c2431dc130e628e84168e2f30e438b4e3b88623c3a5c0c423085e2e024efc423085e277a37bc0c70ded120e2418e3a9e270c741ee4f0f884610a442a4f058b1e3b12781c5330b2617aa77fc3c512fd1c0612c872b0e013bf618f87289df7108c21489fc96ff108c217842916fd2f76211842917b936660b78d989df310c476e4ef78ac215942674ef58342237a57ecafd07c53bce0d388989de310a43f94eef88ce163c79e49978b1e265a386c28f06760ca43864eed8b5e16347624eeb8afe0c4c67c4aa38b462a8a4bfc58512fd3b960d48c9d993a38aa770c16705b53b7e2f4899e938b27144e64ecd8b1e3b325c8c1a912e3096413744fd8a2a13f24a9c5190a2e2452398c731083525464a8851d0a36254a4a8c9710a3e2e4227ec5190a2e25421c5c06d083213f41c54edd818e378a41cc83b1dba20e421588489dbb10b42198b72907710bc2148431107501fe022807e9db305bc1824ed7857e0c1276ac2430449378e5988de2938b14cc4e24d99857e3662768c10f0dc53b3e0d387489d9b13642d24ecb834e2382763c59d05dd348e69183e09d8b161c3664ec38e5e0f8a760c30706e13afe28a84169d7b16c423485151c9f393c2494c9d84b23272259c5b108d214542594ebb88da3ae62cf857e9d4f16dc75348fd89ce137447e4eb7994e39c26bbcd770c113ac612b8d9c9d1b3a342d54eaf89c2275a756c4e110653a9e2cd857e9d4b1ac4362c58d0d893a8e0b78ea18572356274cc16f1d230afc6ac4e8599520a3a741c1110da539b64cc8e69821e1b4a373c6e70b5516a62d48e708d77145435d4e55817e1d3a726c595057e17b2725c0bf021e053a373c4390e6a1bb437342f38bfe0bca658c5b108d6163c6584e479cea197a722c5b5147b161c51e4e35857a06f4735865e9c673dbc74681bc9c37166426a430f861e0c041514e199cee17b26f1ce711a4b1cd474586ed1a4936ae2ae83de9b3b32742d54d999cf230a26c2c7350b5532e620b84010e6a399465c85a49b03165c71d4d7f90f2031c5e44d7d8a662fea6bcc533178935de2998a14994f329c39a4d75878a31126aec3c5188a16346ae4d7387a615fa6b8c7290e69038e2bc80e3017935b607183d3017935ae2208cc49ad301340db4d678ea60b6a326c0a10c99004e23484e30025358673286f89abf006c0db4d5d9cda16926adc6d31cea0d6a42ec85d1ce132ce6598e2a9ab31b847154d57865206bc1444d5590fe031c5e74d538d62354673282709a9716042c289f89a8f0ca41d04d439332389a69ec2bd028934ee2d784170e6a06f269cc7350b4934d62cf84ec9a6705bc09a4d2f82de2cea696c8791a5314544364ad595aa14cc56e4d278a2a2efa692c3df1a47157413846d98b6a1b62690c5af0b1a1b3268ec7890b55333e2c68591133d26c62da85b1136128762d785b1143933262d886cc9987283c28a8a1886170fac18547518b2a1d42348c0910d211c8e29287228ce302443384c7b813631ea039c03100e50d161a683449983177c6294c4b886a312a32cc0950cb11aa601786a88e1710843854385812a0e1265bc02f199d328621c8ca09893149c62444978a2a125a65ac2bf0c0d1836047860c896b018c2dc85bb00ce330c72b8cc100ca32dc11b8cb5047633242b9856b0969346e2ff8d1a8e2b148c38a47a180c6019436944b5896a13543d04d1b859631c268cc01d002e06da33dc59b0cf507360c681cc9a2f11bc291833a9a2b09bc2ae83dc838f06140e34d1388aa1b8a688c04901a9343e6868c110a362e72686c5170a2a2e4a4eac34b19ad20b64ea8b4f018e20b2684c4271d21341e2bf83031a0b11e401147c98b1a3a842f547c1897e0d023dbc52508f60da412847a78f4e1edc3e081a70f911ede0d081a30fbd1e9e3d387b703521ea2175c179056217fc1754d038a3612421c4c42b0711340623384d90b4a1cd4388872b0b7a124267fc43902a1171631885c5035533ce67985aa99f30f0c1ee4cf588460f141ee4cf38e6a339621183c519c933be2f58e311ce119c601786708c5305f43144ced8c3216aa675c5670ac20fca671c15519c50d96150868906c933a6099806f812201ba672c6ed07b9338e04e877299c30de41964cdf82aa336e0528f5899b3058c7ac4cd799ae0d441a98e2099af38641aa8e1a99ab10d41ce4cd1857a3312667c133012201c2338c1330ce1198e01780910cc50d161a4834480e708240394ccd8e7616aa226c44d094a194a665c1e91c4d17be2f785aa998f16947468270998b21740de4cbf84123aca314c1cf0c5123be4778c2883e7150417b400f801e07ca65ec423170930b66168f6e997315441384cb38e6a3a2c6144cb18b4a0fc439940098da23c2c2618f1100123d621a2c3451b5532be2348515092532ae236833a990f321c6cc4ca989de13b42368288994f3a2c13a46638266198a652c58d0bd5328e1b58250994314b403d83a0993f0af47474c9d8e6a326e745826e9933069c1ad4c31986216aa331c0710cc60332191c02d00b60c8c20e86229877147461d4c978842)) (q (ReplayFast.packedGroup 6 0x299e2c68a670e0536462d0901b0afd2b5e8028ad698ff366c6c88c7f1bb9408e0d081e297bb06841ad4baf975e2f726d1c34906aa368a810c5a31ae5407e23782e30d2a0cea366c581150a1b3280dc267203d32c62c08cb09fff0f3c7ff4d9ba036366a25ec4bd0671407e13480229f8316347e04cef8b1a33ba80ec54f07b9271e21589c695af2a7c1608a44938f0ee423149c5938a271a56acad515ad406e0ed81cf1b2d40662d183d304d215fa80bc43d0f913a562d18e94a02b096c6ce501395860d6c4fd501180f630d2807c0e1052140362c386d89bdf0af41534d9b9bde31fc6cd500b84d60c0a804ca93058228ea802c2bf057a28d22f8c2bd054e2a242f850038bfa1d6205ac0b3016a15fa34dc4390d353ffe21b82c29f530f441884fa786b60af47234e7f84b609645154e7797d206f26aece771c9926be0df8e5c897b149c23784bd05460b8c15985890b7235744d74a299f5210a47d349af86020dbc11a8c40897b149c4d784d708de149c17183590a620acc2c485b9033628a425e84bf0c02178c20f843708720dbc186857f04ae39fc801843d1b3a09bc34c8fff0dea2fb42a78404a00716e42c48527056618042f1843908de0b8c21b836f003e06b4186857f04d603841f94a298a4e14c415985890b7208d45148d5d886e03e2514c527188211bc17183590b720dbc00f830d145211bc26b85890b723572800cd6106b539fe51089ff140e275c4fb89e9088239fa6aec19b1aba40046118c0717da2bd460c844106b6164c7ff50019b3a095c6304d5da00a287a514c1ad09ae1624135857f0b16066c8008a29151a400c4b84a298b4a1cd4745835b12e228ac5148a371aba289a803c3d705cd40164d98a2113920af430449af856608d411246578572195a44ec9af113a06fc4c350038d321444717873f0b4a2a346118e4d1675400650f89b3144218444cd4fff8d321444717873f0bd616946114ffd89c622527fdc59f09a13fe62c68591151d3fde26c8a149eb706a47ad4ff583ce0d64283450388d2140a7f9c4e109c623327f8c5a109a13fbe15f82d69fdb138c4654feb991217b2664c581199129962118a648cb7029c32d4f559eaa124a682c59f0afe11dc6824fe98aba101a42ec58d10b933366668492991b10a446d4497991a125a71bc5151c6d3f9e271890e9fc7160c28e8fe2999b12a46664fe59dfa1cd27f1c1a90db52f8e5f185aa9fc302847594fdf89b2138c47947018b221c0271bc5a517c738dc5f143e195ce0f827dbcfb70d313f7618f831d169133fe18f831d16892f765ee8bba80ef01dc67f4d7d9afa3022779c1a91de53f6e21489f6975f10a42108bae9fb3043c0a54ef39de6248a6d5c4011ce61bbc6d54f5d9eba146428a89729faf10a478e4fd5996a39de73b89709857069c6154faf88523eba7e9c42908422ea2375c6eb19793f460d388949f9f0c745304fcd93ee3f2e18e8cf4985725c46158be29f9332345f14bdf8b6616c45ef4fc78b6616c45f34fc58ea609c24a8c1bf096d13f627e89509d7b160c75e4fc3854601340d84fc19ce238c42f64fbf847619ea7dec359072d34862c08d209d730f0c75c4fbb87a215fa7dcc35906260e5a7dbc6f5080d39fe18c83b91cfe33d27dac6f90dde33d27d9c3b916a102060408047029d3ec61898cf49f5f10845d54fa99f522eda7d6c42b085227727d5c5d105e13ea62178b8a9f4f10ac5bc4fa588da0a2a38ec29d0e393e8e2038b7f887a0bba5b8cb7f16e1111e223806e9cc30c6467a49539cc239c248ec91d0a3e145c4af491d96ee14644a647a392a61e8c48e4605878a1812040c081029d0a6607082989f430064010832c96e33e84215842116e13e865b98425174d3dd66728f749f3f153c4bf4aa38b122a8a7cecb4108562d325f5c5b117d51b6e36d851104de155c2a886cc94730f1451c4f878b0e3e1a7cdcbc90a32258252ec5910b1e29726a3c4390a5201dc6a34f9999ea27fa7cbc2590b2209fa7cac42908462f6a7c9c24505ad3e465ed83c517713e3e214842316393e3621483e2975b10845d64a858b1a16442c78a849f17160420b4d359a6a15fa7c4c8a709ce275a68ec4df1429279e2c08d1c8f47147c4f3406780ce1e8a739c5871ce529a62d985b114d11b6e39f86da9f0f16ac7c18d9d0aae1002527c42b0842293a7c2c377073d3dfe73b82709efb307c28c89849ebf3d7c28b851912a93dee1dc8b549ef32f9c28c89689eef307428c89829eeb3d7c28b8b829ee714644984c8b991617b27b6c1a104dd3dae532842514a13da6087840a9ecf031c6994beb8b5e16cc5f54f65834225c27b1c5911d893bfe2d98efe9ec3105c35f82da9ebf2e7428f897c86eb0c041ba4f5d982214744be4d519aa2152c2ab8c2e9eb706f47abce390e6a156c64d4f558aa232327a9cca70b553d4661587489a6710b46994f4f8352069c4464f4d8b4211e42bf4f3b8352069c44b485b90b62f6c213886690b71084216885a8adf15e42b78f3a9e8f3d1c3ee842713f93d1e210842d0fb535462c08d509e8b09646174f418b021b3279fc3b908b93cf640c842110353cee0e484d48b4f16042d34d519d8a10042a88d50973716342c78b9a9e7306844784f3784b2367279ac2bf1c563a4439984591c5e181a798cf31085610b441e4f3388661ed2798cb870866) (ReplayFast.packedGroup 6 0x1142339c67300bd1f0623782888beb0bfc3e044cd8bea15fa264c4c9099a15fa2b7c2670ade3d32004c009066d44161a186748ee30c0c3b840dd83fe037238fc71f20e9440e28e851b12ad440658882bd157543fe53f8b2f05722b9287ed0fd147e0b0454c50fd857e0af451650fb87d60f942bf50f99c5629fa87bcb19104a031c4e550f588720e5a879c63121e33ba466f467380360d0206cc0d90ce50cc60268330945f023c51750ef8096035231ec15b0c7923e60d388f8a1db0a7c6a64ddb8ee6002400883369257264c49581a914dd363e15e82bf14553636214842d0f61074e05c812083a307440e98ddb1b1a07440e98ddb1b1d36565318ac305722c6a0e9c1d103ba077c0e98d949b1b075c6c647438e8633d26d6c34b068636b21c7c38f081a31ca875c16f1a1143a62178ec4a16b031c85a50e79c5639ac7134e9b8b1a3a6a7b0c5811ec1429e8538cb48967160c2594e3f8a5a38fa036c06d07193b662168ed89f8b096c7e24cd789ae0d3466b4ddb83b207840ef8ddaa1cb0a9416b50e3885a16d40b78f60825b04b40ba470d8a521c32870c021003e09aa86fc5290545414623690509857145461550dd845e08b286dd0db100e10a440150db885a10c455c50d9803e0f540908172a1af2c3c2168816a1ab21442148866a1a7170c839c4e320e5212e216842910953cf679e8ac5085a201279ec4270842201a58ecf3d085a109c58e464588aa19127f5c2bd1fd64092060c25f018209c2868c42d082d433e15e9079204935be18f8c5c8c1b317c6b78d7a8893112430650cd887a1c4a6b7c34b1add3d3e7fb8a0e99371c440c3cc9b0ab612520bec17d030e09ba79cc8a51406068c48d496b9e9e3ce44b550cb8ab609ba864c58909dd1e263c48ecca16714748594b4d969a031c41542859e5e01c204dc09b0509431e2c886e0a18b010431c50c38b420a6a860c4ef1ff542fe2ca85af05823a6a85ec52708ea0ce285dc1a71ced25462cb895084f737fc6e8827b1c1142e623a90b78a820ce276ac2b91c4e0b5c0f38ed4a16b10c473950b383523d52394c7291a7142c60888144a0e7069c7aa50218a82346a6f8c52b0675377e810802294830b042c884df190e29040de4d938b321504268430d879e0c32643c1bf20e507460e88c871b2507466ef81d503a237926efcddf03b637c26c5c04f1b15097612e82709b17014402a8d8a9eb7163428e8f5a994b110465250af8582098415350ad8a520a3a855c157013e07c27b8ce2705723dc2854c5ff059a0bba853cc89187d22a62c28431082d171685185c51219225e48088a90352225a852c1a103462842851d0a3214a23fa488c911132a06844964911834e068c48850a589b22412851c4df09c630322e2cc1309b63062272c4e5182501ce01882090b8a01ca850c42510b1427e2098c72828f3b4c0a3509d804e016a84dc2610551402e010801f20154266096803100e1425e1da83a908b9421e29190868507014402982829eaf0dac0b94f559eae15347aa4f579eae1692380c5870e013a56849901b1d29425621687e0a12711dc19f84d29cf7160c4b3854d0a96393a301c6031cf542462988608a11f0db4161508d809a40aa7ffc4551ffd18d62ca8634a117242428b88d6950316545408606a113058c66d43ab87560bec19b508788de0ce283cd0790d7d2dfe15b8b7e892f069c24b50858852378a841c9990d7e4092840c2b920e941fe215841688c31cfc29e873d0a1a05c4230907d81420b6a83dc35904a141e64cc9074a0ef031c614507584b60aa2839c26104fd41c62988ceea0df043c3054e1d868e3872836c999054d0b7616e8e92a0d710c41f150698b6a096c1f84e3b84c20ae413f4c7b874a31ea34dc07b0d35140e28a8502908f38ec4234d578a5a355a62ec51518b901ce04980729897149462546a981221aa2803c437200d37ce2958df2a08316bc81e4d018b5e410261ec5b1187931e62c18d008737054c63c400980a200221ccc39b0bba0e62142c351005a016a000cc7b0696130c307801100020a126b3cd671edd30e62c18c38a0cf11743a38e7a9d8716147615065884a1002831c5990a8e0bda830c0c71edd417e025832c9ccf399c7b746e18dc216927e2cfc5204941760b7842d08bd416e2738908a0b3307428b8ba0a0af094c11650558882181a829c33920a308dc26a5021a0364082827c2bd1cf14136147833b08e20cb277fc4231dfd3dd639a8f7512393e767ce8429085e2d126f9c473035a0cea6cfcdf303a2367a825c2bf0c313eee2d18fba9f6b3ed46ba46d983d21b6270cc2bd1c320d6a824c1e90425277e4ef89ef084a2772044c1c301120522823c25b206941160d2835aa00b0684802504383fe0b5a820c5b50b622bca81fc5b5136d40f62d985b515a140ee2a88e7a9ae7167c6b95039857a3e4a81bc42911c940be2dd902ea06b0af41545033928610a44a250318852118a817d01b18c1401e08f900698c30f3c630502d845e08d419c501f88de0cec80f8659809a0a8a044c239011208040e04033806619627e1c57b03223f0a334c01d0cd140ae18080229a77160469d430d861a0dba25ec46f097939e673c826e87ff266439583ff0551352e2c38d4aa0530a4c07b829aa04f16543905025857a0b62802cf930ea60d6a6cdc36d0e2918d64b886350e41))) (q (q (ReplayFast.packedGroup 6 0x178442e8e71087a1cd4371899920dd1ffe733914a8ecb2cbc28a8b388e330abc15989b905be096c38c8b3f148a43dc56b8765087a3dfa3b2c2af056643dc522825b0bc21b8c0878d5321351c6615782b313720b7c2f083cf0a6e1fac77c8a3a8a6f16447388c2d0e6a1ccc8a089991c5e0b0430587190c0d0b7e2e182df152626843ff80c71bc62a7a16fc2df136e1f444d58987057e05bc6ac89b485bf170c1e785370eca031c16f88128ecb378c56d8d9915f114de3b28a2685bf200440187e9102214dc15f885d219a0b7a6ccce9904b216546cc8c2f10213a665138de314691d9e4098ac31df22be23b2cac31582200c74c8ab88a6f096406388130ece201c4088765057e29547e0885d1d22058c66f853702e23b9a8b6d169157d45ae16f8a18a2d3203c06389b295030ae41308a811969441606391049eff3dfc3034f099e1219428b3c51516694596264829696d716ac38184e116d5456e2cd8646a2a727ac4218ab516162e348828ba49da314cc6774d3d9b1e2c9a697cc071a5e21fa660c19b1a7926e68ad851706f20fd415982af0bc2176c4dc915317922f3c58b8abf08de330412d8ed109ae16ac5e88d9d0e6a1ccc39f8e33133238bc29e80a2a2a726e42e182b322a62bd476e880ea2a726e4159916516da454c43f51659372456c28b837905660abc0fe916384b617842ed915f1df211bc66087bb10463b4426b84ed1102367425682bd1c6a067442e8609076a1a2a70cc88310ea164c70c40a384b640d4051916182564092051c25b057a40d45068c9f02be028a8afcbc91df221e289ccae704e526e64dc8a1e9e7f0af442e4ed1879e344c0e98ea69373456c28b8a1906f20acc15785e10bb617342ea8cc109ae16ac39a87330e7a2664717850d0a2e28641e784ed2272095c4dc85410c8926e64e489b3144226e476890349373170c21e915d1e7e117c4dc816f0fa945764d589c1193e282a660c46f0bbe1cdc660515b8a36170c8acc2b322a9455e40e80c7162145564368a0f177e3b74609515386323202882c16f1f8943fe1f480b70dc543f664f8f1f97863be44374ae3a1fa43fa38cc10f0e3120264d68abb10123be45714ead9d5a21b2764d09b054e089c7648f1ea1b30484163412d82a604b277ec51b1df9036e0aa80da9e2710a47894dad869236b285dc36721b1412628c9048a13b138c85d50998122426236fc4310dbd1b1e21686c69db70e9488244778b3e11da044cedb0111364e23a8d92a127023c84e50578b3e424a33ec5230cf93f862dc85b70ad615cc2a484d30b76395c120800487ff16d41ff4ed78b5e3b5a1fec58507f93f2615790569f7f14547e446db8b0e1b6a744c3a91fc131e62c78c78997f0b347df4c618b76318251cc423147111362268cda98af0124744412d812204b22f4c093197d14fe0b285e90a7d1ca6215831f0e5117ee2c084010b4e17ec2a68c568ae3106477f850b0ae210128a8d02501d21c0a7cfc4291f3e169a87ac40506b243d26b8cd710b55453e2fe827e990f1cd44cc909a8b2f165c6434c658b4e16942a98c6494370ac450d50a782de429a267c46d18fa08fc2674199839206625c2c3c5170a101c7ecc0bf1fb13bf62178efc991f1624647514d859e31c2835c0c720d5452e0638431026945265f781111101451e60c85331839451621a852906ce0c9c1cf514382b2055c66251419636031c41345f386d6174c2e882e304f215e42f982c2a27f160c2c28b4ea27b147c868513b989e0b8a7a4c0651e9144e62778ebb09d90c2687083089dc7096c13942959dc60a52382c5850e093a06740827ea26f16442d35135856e0cd23e0c5230f8144ce0d384029b7b0adc6de51318b6a0984395475588aa12a621a8c5a84db11541e78712814709b481a80a70cbe40d405187548807161c201841b09521444865512f8a3a06a43888e8b2197432c2494c3388ca15346198338a25b40442bc8f56a19f0af4690870310ba1cfc22c90ce8e430af4390885ca19f14f48124a8195021d5c3ae8e8b133214f48968f6e8e4310f422c86e3021e433a353c595057e09642c385af082e106c30f8e730d4e1afc29084410e4244b68128c6920692fa65f48702a25710a4762506d89ea41b27eecfdd16a20c6c5bc512988563cfa000c3a50001449e0aa8174a24b16246ab902e9fd311bc80885290f82312c022821b00f90ba62ff82e9046a0bda747ce8f0eae266430b8fe90551448e00e80211f421c34197501da03a39c250dc29d1435191e32382ee8ae30dec1c08570a2430124022814e892310042a9849095232b5c5484f7b9ef62e0a63ac2e318ea08aa47ec4e111f9328e2928ca28f6f00840fd823b0f6d447e2da8f40a23b069c88dc25b1e85125e18f8496a2330c7c6814e398aa638e26dec1e7054d36ee159814a88ef11dc19f84ce9b6f13141994201840236f46db81ff1b75445e2e885df05d144565c1851b17c1444e11f83388db3161c36c4c818862031c64083e28717147c1c551118a560a22887c531210d443604e8eb2823342bc30581ef0147028c08c510b83d242ba884c2bf1f254356068874ea0230dac3414f95a1aa10c42168bb8975b3e545d68bb89c0714b4808437587220dd26f0c09d1e21082615882ec8403080470182051bc9080610482011bc1441e1c888ea8ee306343b84f4d88b6) (ReplayFast.packedGroup 6 0xf243898d0108c2043c00e853703d63e5486d8a3b10a610b45dd4537979e3d8c6908a6288c3161c1e782b30bc2043c15783c9003a118486d91691b5511862c3825b216a118425790750a42106c7ca8429147621a2257c2bd05721ff2230c8250a6e1faa1e4c5d50bf90f1e45487070b0a0c641dc8ec308c604cc25743718c1604ac4e342df88521f7216ec16f20490b3e0b79094844310c40638a3c83d7435c2188429103505ae5e884291811028e50f887f1a5e2cec6118af504422f3a00ec16b003a028c1e781ea8443031c7e241eb8b860acc1e391590a2a21ec5e58b6915e2286418e8c8082d7028c4dc82b31079007616e801d014610f416f82cf13720f3c2e183f505660abc1b883c702d607ac11083c90ed10f1e15985e121760dac86c8017065e398a1b8cb3906e2262479f88bd10110b7600e85e1056610f416f82cf13720f3c15785db0b9a0b7423a901918c2436412b836b16720dc44c4858d1e7e30bc55480c710010dc64d28f3f13d90b7605182b30e3108863b281a50a2a2864485825b15e5069678f8a12814700741f385e1056643fc21e82df059e26e42e182af0bb617342ef88150216362c11080a3034a0b740b5846d22490b761e7836b08de406486c416b83d60dc41e4887d10261efc42987e710d220dc43b876f04b6139c6f18e2d05ba32c46ce803501861cf4230816b078e0674286836108ba0edc78843c990ba33bc15e880d0a66202a1b8c82710423b4440f41eb83d60a6c67789c51dba2c4c2998b1485372c6c77c89cc83d707ac14d905d0e123e0c738858f16ca38b4483429b94163be45dd41eb90ba33bc38182bd0e7a143482e8ad4834b177c2e685db0bc20abc15989b905be0b3c00e8221014610f42e185bd0b824494232846f08da069450c89b50fca272c5118a090e4a285a0d2c29b10ce2094408887b10ea20d43de876d1106214412d85930a660af42f88e191fd6180c83381eb034a05ac0b883c9078e0edc36a429b85360dc47b790f7018e2f1c5dc8bcb17a61c962c9853302de3faa1b8cadb153e2be45788aeb20ba1d1c781429b8d321a84717850d053641745998b371e062cfa14dcbfd18063c0c60540a38146210c5bd89eb018e454a051cb39014629144d2422185be0f3c15985e10bb6008400f801b08e24364815822118c1028e21e80a308da2e6c73887330e7a38bc2868c9f171e417442240a3887a0f3c1fa901918c2436412b83710e6e13c426b87250b560a6c39a87330e7e066c74589990dda38bc29e828904e2028c189884520d62df240ac01d0bc20acc87f843d05be0b3c2d189b9055e177c14a857b03a6099c1348a3104420c4c18090ef211a40ac892833b0082135c08681670e4a205455a884319022dea40ac815137629165548ef91001205640a8b02937745444c4c8451df22df2110c57b003a10f415982df059e26e42f082af0bb617342ea85df0512066c11081af20360a8c8a284d705361c964dd89a513da33444f5429b84ae3ac45d28b8d156a210c585816f209d00764c4801d079e178416182df05661b8c05b8725060e168c4dc82af03fa29146db829b0af6449476084f115012ce658189bb102b3be440a4a81974227a45bc9163156529161e785e105860acc37180b70e4a0c1c2e685df148a2a8c65581af203529161e785e105860acc37180b706661c92485ca1916d61cd4399873f1d162664717853d04e209bc8b580a3034e242a51dcea5208d262615985e113722622508c5db0b9a132414d47df9422280c3ef89c3142605bc8a8499da2022f0a4c4c3cf05861c641b5883d917a2e5441e8b751df2278a45ecfdd13d22de45598c8110811c6666185c322aa14548af8c1c803b0b7c1e782b30bc21b8c05b8725021e0b0c16785a30bb6173415b8233047a074c090829718c2007400b871918b2189423a8cc3021606dc0e888bd20ea1ac47c189890e0616ac7f989029313307428a8900917b22f428a88be8e33176c2f086e30566074c63080b7079e0b0c392830708da0d02167c5a30baa115416782ee85bf175416f85fd88aa456a16fc9b90b860acc15782df0e3226242fe82b9057a1ff46ca80c71bc62a422fec99d0e320abc15989b905be17f43ae8a4514b228ec5dc4a4585661c644ce85fd0eba0abc4dc82df02de1fbc51d88508ebb2eec0b788528bfb26744c48719055e0acc4dc82df0b860fd42fe875d018e05bc6f18c0a8ebb096c44187fd1bc629547158c69190d17f64ce89890e320abc15989b905be0f3c1fa85e10eba05bc0b8816b0bfa41d408782e7087a2a0442e87fa8bfb07f415782b313720b7c4c4825b0e321ac47c185fd0e061fea2fec9990d7e1ac42fe8e6512e2409c72e827105ae336c0e78f088ebb096c2e183f5148a2a0421e81590dc6043c84086b10a4239942fe875d04e2409c72683b5089929163f980c71bc629d24cec2af056626e416f898904b61c642e183cf07ea178416c86bf0d863a2c4cc850d04e241d408782e7087a117c4ce80c710d22a043f9499d97762a0452c49898e320abc15989b905be26244cf87cf132605bc8a8899c93131c6415782b313720b7c15c89891ab228ec3f3816f141526265118719055e0acc4dc82df04c2178450487e502de429c21e86e3021e420c81a4719855e1c644e589b9055e1c644c489cd05660b7c51dc5950582)) (q (ReplayFast.packedGroup 6 0xbbc5e8462f9332185c156862f0815180e0b7825b0e6a1cf439f85e71332143429e86c7055a271c16d817f00e511460b7825b0b56367439a873f0336179c4cc853d0d8e0ab416d80690c050d761e4801705660d742288ba702222122228c2b3169a005c42383c904b616d40638855078a11442d589e70e6a1bb467a8d9d0626066c247885f0f824444431846d19622182228c4e70f690d761598b4d002e211c1e480cf0baa177c51d8451056e194406387f310aa21a42d183c505de10f420386f91cca3e0c1ad85ab1d26066c26b835d1d5919461e480170566211c5a68451056e28ec12d85b5019e17545d38a591776168c177843d11ba139c2d58d9d13ce1cd40d389990c2e2ec4156840903ce13ec1ac86651769114651d81fd028a41d432186b10d6626647c184eb0a161afc2d58e7105ae07742a78bd9013a101c2058159075a114437f84a51e5e19bc35481750dbe2372317c4fb0c5d190e83c82d8844716d48718c2108364034121819b0a1e079c11180690d8d121e0d387b486bb32ac43040dd8dba0bba067c3c9002e0abc15980cf163a16d42c880dd06ba20643e983c5193a3d8c3808e710336121c2328735103a1bb43a0911086bb031c4e440dd855e2c5c067c2610b2207f415c86a71c56356452a87350e661cfc052815519be266430b86a50a7a192c3288ee91c4e426c13f82d71e42190c34b866b00ca04ac6348185013a338c0f7817506ba108420283c501ba327406746a7857209847158d5914aa1cd439f8159014a337c4cc853d1dd2389c84d82d70cd601940958c69013a338c21f81748c4b27c422089ee8c3f1bf428585210eb61892074c2d901d206f2301c1e70e3117f628b89e88b272bbc28b8ab281c715ec07144c99566146c57044bb855e2722257c111018e1ffa246c5430d4511860888fb71edd106608884271d1d0f26159916c859f261c3f480c7144d017602e829b895e209c16087ea80b3023c02c40a385b21afc3608e8b1f061ba200ecde31525005e00b85a30b3e162c15782b3003a0a6c1e480a31a961784167841908c23e5441288110d4e1fea230c5af08c210a436644619006205c3908eec883316bc1e485e1085a105c3a286bf1e96106430f843d0dc6043c3668592883316bc3668ad6859f16bc6a582cf0c063b642308ad6859f11844e5429b855e0acc00e83c9002e162c2cf85a3014616bc6a581fd053628244e087dd13e228144d5877b0efa264c6c784311482187c85f83051c820ed40ac816d1d650a6e00b85a3056600741e4858b0b3e028c2d78e7f0536201c85a8ab88537005c2d18e7f056600741e4858b0b3e028c2d7829b216a219c43087f314821ed214dc0170b460acc00e83c90b16167c0518bb91766296452088dc8147028c505886915ba2eec73f85b52169028e26480a30b6a1062051c0a30fce44ac42940a3885a1b3200bc2af05660f2400e83cf0bc2005c173843d014613246a583c90bbe0a6c50587e7139a26dc216816f0e110a6e14d886915ba12ec5dd429b8ece16d414d842d082e1c1c37b905d16350a6e409882710a616d4214912b082e30844f38f050a9e1d5c0cd84d710ee25fc655872481470a6c15782b30792028a14dc5af055e0acc00e85df0b020a6c0f584011cca1bbc69d82cf09ae2c5c4e48823018e0f8c7718313033612341478b2c859f0abc54e429b8536281c14d85e1079e005c173843d0566007486785810b5e0b3c3e8429b8bc20acc14d87470bc20f3c00b82e7087a3cfc56c429b803a3bb200bc29b0bfa005c21e801d0b5e043c362858d1e811b1615782b30bc21d7421684310d8a1d9458746c5855e0f248ae86c50eb11d963b290da8ebb1d743ee880710361d9664f8a89208d1d760f584290fb21d1e39090da85370acc1e4829b0e8e21a421488528e8f10b42188bba85370acc1e4829b08331d9c4db429b8bfa0acc15783c908320a6c4134419803a17f42c082b3079216d420b8707002e10f420c8a0b20ba1f9a20cc5fd0566005c0e9843d021e0f2400e83cf0b6a3c144f38c21033640340f385810e8a3d2c83a825b08021bbc20b87570e6a0acc2e68419095e214c43b901d15461c9624690fc8833160420c84eb056642d43ae81371ec201a438cc243044517f61598017087a0abc1e4801d0bfa220c6058a23167e2be40b7842d0b0e1c262da87e08bfb0acc00b843d021e0abc00e85af1a963e5420b84010e8a10643ab8e651e9613ac2fe8adb153e20444da8f67158117f62fe82bd0c4b40ec81a45fda1ee3dbc4e544c99106288c57c8bd3097716d41104017879e178416182b3016e0fcc2ed85cd0976005a090c5b513cd005e2f082b3016e316400b83cf07e6043c15783c9003a176c2e6862509922a8c50885fd046604840858d1903a2243c0518d2103d6436c6c68a3b1149189615981d28c071f9423087e68bfb176c2e6916489770c1c0e984ba8b27164c51a8a9120e9164e2c9860b21022cfa2c9caf9153e3cb440845378572426a230cd21085a1f4486787d284f710b44f34017879e178416182b3016e0fcc18382af0792176c2e681d3024215fc00b853708c23164312846d0996132413d87df135909ee16885c10b260a7c70b8e1504f63b7a2c9c2d1065e0a7c2c945c19d5e287a2c9ce091c0e3abc4ec831d13f114de7608475066511861e782af0566) (q (ReplayFast.packedGroup 6 0x1541d98f0c8bf70f5c1ea80228bd32a3459d82b915e916a643c85171081157e5968fed1675143e68890ef051112ee02281b6891710ac7994419a0c22efa1e4cc2314423be45e8439f95fe20cc0b78b5a83df06140f743878a4e11f40fb833886bb35f4600429b898a19ca02ec05d0536204a185ce2b1c62393212ec15902c6372a111cef31156068c0d3892282770ea432640ed81da054421b81268147451c61140738a3a146c4aa403193b22a9c5b188cf034e326426d8f50802f043c3214007800e0acc43f80070566005c09d80a304462b6c42d8bb917b604442ea80c720c201cc34c86a114ea1bd47a584eb0b4600c2111c007002e2fb41118111000e2bd2111c0a30446031c09d816f000e005c8a586611cca1bbc65e9061159d088e0038bce83073a0416c413b800e0abc59d413595ce32f2067c5b30b6a26a2053c1e70555028e0038a1e80e730a473a8536806341d48238d33056e302c5ed8f911f45001e0398031019e001c0538c3109ce0abc46540938b22331a039c0cf000e096c2da80a7002e0acc2ea85df1ede1a6437a8f4b00e6024c0518e33198e153c2c5858f17b2109c0888e7305521b4c203840b056e079c21e835909f60bbc602867917fd028e2ea82b3002e029c0678007006201cc04984e711ed024e7b78e8b0d7e144439f86a10a1a13ac3818d331cfa30b482e82b70b1610f4177914880e7033c05380071ede144439f8031002e0acc4238e2d1bc61ec2018c0a7019e00c403980170566211c6f180071ede1a84275884f21d62eaa039c2af15fd00c61578afb000e005c0188093056620aa018c2b300e600c44154073802e2f62018c0cf014e001c7b786991e96096c15482b7208e1b4c37a80310b6a17542138e7303ce2d742cd82ef087a10241ac84fb0cca2d62018cb57055e2c9c018851b0b86033c003825b014e005c15981fd1ede1a7c34c86a10a22186c7a584eb0e7e3b34039886117ae34240888fdf11e60aa409c81a705aa28bc0f24073819e029c0038f6f0d323d2c0188515002e0acc4328073012704445ec407384b642048238a731812060c6004031819e001c12d85b5014e005c15988471ce500762c08cb8800f2b6400b80a7019e0acc79e801d0566378c0038802803b005c1598f3d019e029c157801c800f05bc00382db0b521afc2a88c84800f05bc05182b70baa00c40038eb704ea162c2c686a10a1a417421e82ef15ed001e6a8816f0146122c0ee80931ce2154413886a109d6143409a813b0d924174231815d074e0e1c2f4800700e5024e39a873d0bce3a2c286813b04ba118c1c38072806305bc0518d5103fa16ac7a987350e7a179c286813502764174231815d0062024c1d383870f1e015a06ec51b1565033e053801705660abc2ea8f47019e088c4d589a1135203744d3421f85de143410f40dd82de32f437d905d0e5a1bcc21e89b70a7a166c06e4223940e005c4ff85d5055e029c0678017044605bc25d42239a12198428784eb0dde1c3c3618cbd137a0b6415b82b9043e263c7638418843f10f482e40cf85661f8a062c5410d45029e06280cf0b46005c1598f4707920abc10f80a713e226f43ec85fb02de3e24111421f9e8e26fc4fe87db13a2228c0b784e722a2088c50040a7818a033c2d1801705663d1c15783c90bc2177c1e2821f0fa61d8c3ea87dd0ec21ea41ae8e2d09ce1f9c39a830b04461bb430b80a7022605c467a8313006e0c6406587d70c820e7c7de8404873f10fc2af421f818a005c1598f47079216d42f085df0222180c4e988a509ce279c2d587350dda185c67a86b906260e0418e835913c2280c1cf821f1d09180e1e48111018a005c1598f47055e16d42f085df06163e244f385ab0e6a179c376861719ea1ae451c831307020d644e689ed0d8e01a41cf430b818a033c2d1801705663d1c1e485b50baa177c7c489e70b561cd44cc86170d7218141ac843d05de0adc15581e709f62864171857906161c9a20cc9fb057a189420c45fb93de26f41ae89fa819f0314067899a88a3138428d85fa818b0abc0628b17055e005c15980c5018e20641e28603163a0f2412d85b50bbe11440cd862f09ae16ac39a86ed19ea0c4c88887c108da2084658881e8c5f0a3c655833b0626207c232858f07f9114606383c906b6144439f84510b55180e06283c905660abc30180c722ae1eb427181a72029180e15780c5162d17be2c784df0b4903a615e80e882472f2428b8b7881c713842f78f12818b031406380e302450f362768d168247005c159885881c70acc06280c70192030c00b80bf108e0f2412d85b5019e0f1422885ab1b3a279c39a819b13321bb43d08cf50626123c30183150632048c071915906c311b488841838baa15046388dbd2179048e2d5819b0e6a160415981fd0b1e32c43958465030644443b583610799038e00b82b30bc2177c3fb886b107e1f04888847108e63e1403c812301c6008a301c2b3105a1f04888883108da32c4417445188a20acc41944518566139c3dd435d88823cfa062c0c50566213a111c5ab0e7a14342ea8c6716fe117a062c01717560f241ae80c5002e0acc423858103fa0444111845116a205bc08884e109ce180c1ad86a11d1613ac28686bf0d8e271c16d80930d25180e0b781110c860adc8a8825b0baa180c738854f0b1618bc383845f087a) (ReplayFast.packedGroup 6 0x177428980470082012c4018241039608d480781d10212054441c8d210ffd200e27284d708da16840e584d085ab139426b8cab08da0a8c16a8e9f0dbf013419642d589ca135c655866909ca162426b846d054632ac02683272036168401182d50dbe31f47f090fa8fff22ac47287bf1902230a3fec5890b7211bc80c47fb846e444a3fbc5b515851fce0b789c680ff01fc11442958af60a523f3c57b0fcd0a562b682948fd710f4838428f89ae0a3c193870c8fcf3f0c19d40bda036008c1d983d31da602f23b8c46d0b42162426b901921f61dc463e4705818e1c123f0c51b20fd1f7e3ef87e08e8f16d43a347e5885e2ec23f0c90309be303a3efc4d909c6241a3eecf9d08011f6e1588c768faf10a421788d28113003c04444bb844a12ec11447d5884610a456247d38b1a1084220895285bf10c416f47d18b6a30e2175c29d05d5118621384608ea70d6c3a98a0c85d30b2c17447bd885610a45ba47478b622b7a390cbbf22aa0f46425843110bd078e1e88d04837706ec0f145c18d4a3e5a1f0c423078a0f847b74485878a1c82240c36d04a1053603d84390299119e29e871887ff110464b439f96da2d4455283ff16be29242338aa5073e0ffc52482610b1a20cc4eb83fd818e331a1cfcb51154a0ffc5af8481073e0ff4233c5c110e2138c16082610b1a39c453387350e6626643528ec91f2d0ff621b83ff227e0b042c681bd0ec2331439a8733087a2664352860b215e043c0f382e7078644c4233846907fa42747728f251f2d0ff64e7912d14310e7e55283ff090209845af858d227e1bdc1fe8b55078a108c1cf448196be2a941ff898b213a22b21ffc03116dd0ff60188a490b2216941fe8aa507fe0b045b743ff96a209842c8913f00622dbc3a88b550b4a1cd43768cf508460ffc2428d3a87fb1cd430b86ed0dee2d3c5a98423078a32f467a89e707fa02fc1898481090710e43a343fd9f061cd489f86f70906105c1fe8b4b0d262d02240c48116bd065e0cb81fa8f6b10b42d342e98b3a0a7417447a989ca2d7c5528b6d0b561cd474589d7193223323c4c789086610b45a24789905610ac414470f8b32150419a44838e1e120c5a3477d824e053a3bdc19b0e311dbe4b88c290edb066c3b3c0bf0e311ca61b587288e331d3c78786788dd32f8c50c464d85661c62244c3a702ca1932241c51b1691120628e894a87fb108c2178b42806300c45b642a98a5a394a018c03108aa0aa21cfc483090212241fe42a985522d443b38b5f00621bdc5658a4916b610a41cf8f6313ad0e7e21a85130a3a14544a58b671ca6159c38942a9806211545528b5100621d9c21a8b5f227e1bdc5ad8429073e29242ce86e90aa20f3c1368d1305862d9c08783590a2a12cc3a285311e960aa2374c4e516a200c45528b5f0ece2d6c21486f70b4e144c28a8b6706d61c4c06283c30dd22d821cfcaff0dee38ac15c87350e7e35644cc8c390a7a0e7c713894b0ed70b5c0f38769848631023b3cb5116be1bdc7ce8b4916da3f74387876592fe153c7a0476388aa2b2a38bc42f063e19cc2a6854f0e2e340a3b0cefd1a711d7615b90748eb708ec11c82f68e8f0acc03d869b029e0d647b4474188ea414a397c1e706711ca629280c480632d442728b6d227e00c45af8aa516aa275c1e284230e5229242ce82cb159610f414e82e9055e0ac44a588330352044406384071ac23b8a394c59108460f1437b85a70b4a1cd43768721a262121467a403196a22d54272803116d91c66296807b045500c60188b5f08461bdc5b3851513cd00c65aa8b5f154a00c42728b6d13ae096c2d58d9d0e6a123c67246e993ae163c12d8f43091e31e2263c1e71a8500c62728423078a44fc3908b5f154a149437b84c70b3a106c29080310e322d8c23a80c50a820ce41ac81e70dd210f419a82b70e520a9a38cc4230dee279a018c4ad0e3200c2394c25b13b11c662118728898f108c1e285250dee1c6420b841b0e6a14843978741098e2c023a0c6f71c4e079c89b90b916c51cbe37b841b0a42291c525859908ea03142a0833906b2079c374843d066a0adc2d38551054d1c6621183c50dee119c38c82611b011c6637b871914951ca637b8788855344d4154472196922d445af913f0e422d52392cefd1b091c86212870f063e1bdc3978cf48e33163c2d3470f8a362d7a384c5fb211e008a383c4350c751bfe0f3910e8df7150463142eb85960baa37bc5b515491bce29385e28ddf11d42a083390ba2318a374c5b31c791b7e0e48ff08dbb066c64e46c9885211045c246c58a4e0ce2361c10f0a6d1aa61d283368d4f0fd41b746a38572410c7134697856e0a62349c5b320c9024e12c80928cf30acc03d852d0459021e043805a8ce7146c3944483890625fa337c2b905b119860ac81748ca3150470d4643994615e438946258c4a36cc70e8e208c83163c2c888b28c4b27546d68db088e72a941dc8ab285ab11cc0c6833a853725ac79c402584621aac14d8eb5046e18947d2810b09ca080402f8025007a08f47028dbf1b8e382407a810707ce37446ec8e1502c60b5467444e589ca18be7f98b5f09ce23fa272cb6d09ca24321d7c3a9076a0ebc711462585fe0d04020829b1d6a0bfc301c32f065a14a4655400da0d6031c89c40099bb6003400442f5848a260a02ac2f500a90ece7dd8dde80ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a844d943f9994240ac70143bf8f7a2ec200ac5910b4a1cd43888caf18ba1c6c28a87330d4a266474585b11d8a2e440548014876316c44f342f99e5644da150c51912910a0e28b8b088153145471587330b62164412c83d91d8900e64598914802b00e436784690b62164412c8c29033e1c0414182f9015200541d88689077e0fe41fd86bb0a6e0a82489c515122524b628f842f0632180a493d0b3124d249628b8a52922738dc234885703360c4c456490b8a324342469c58720d11c1e2dd8706919f152c469470d874e233a000c09700011916386847188e21912483c42121e91b9e21486e68923160c248443389c644721c5c433071523ce21485a68c7b02ac31e48d38b7a38e200cc0192245233e0ac8f4c918716d461048bd8a46407a25ec527097922ce66589a4915b19347fa869a91070ae449e487d9c1a38441a18e1287e300347e38b7113cd0c0e181905e87b31604234885707b20fc243dca730852298243bcbbf115221b2408c5bb102121d66028429179921c65e1842917f11fc668089e68fdf1fbc21884230fe11fbe52b84270fdd21a652d842914dd219e55b84211571218e793842914c921867e98bb090b700344f34855859a19ea429cae909b22b82425c8c109c62b82241c31309051ffe6088b2d177e1ffc5074849885223c2422c96119962afa421cb830a2e2f9a41fc03f1c56266a41ecf9b0a32031c6598930905f00fc41788b4907700fc53e84e3116910b641d884f085a2eda41dc4290862219241bca5b132a3b743fa4835933620c677c87f8905f137c541482d84b228ca415c35b12e228b2414c5b50b6222fa212cb8116ea10945d448278b22265a412c42b1a411f963de87e5170d20867d689f1085e278240dc81b14a210bc52c481f94e210a452f481b885610a4526480b9016296421687ee8a7f0ed429f4819903224b428a892e9033146428e8a7a89bb16bc2d88a8a899f137421884ce87a3212c1e88bb0801b00340a44807856614ac403407f80fe0892409c431018e2bf2403c679045a01d4826462f8c5e4284420462f8866109c5c1434599ae0d146d4834f1b5d0d366d18da5069a383a1e3cad308562aba006c62f08da003426b8f89078e00fc2368df10e0b066c40d43c789ae37c40cd803f09ce327445a400d801a2d4400684e711c500360068f890c5e00fc26b83c7085230045938a7312da200c56c43c78eca1c142c88a87126214641e386da8ecb16d42d88aee8e0b39c439a86ed1d1611b47a08513054632ac189819b1a29003600689d7001a252c01f8a49193a1b660d088cc878f066c3b283131f4900367c4800d0c5e11b401f84d7078e066c64e8705150e16c436c43c7878e0032301c8150ec90f1e31784d71f4a32ac29485dd0562204c2cc85b70b1200fc805860320be011c0bc8150801b18bc01f84d7001a28644cd87e3123e16c4403400d88da00340cd8cab0a260f1a006cc9d0e0a003440bc5b1150d0f1e655852910760f1c2c88f631e8a16c40638878878f20ec54387f914a629cc2d883c6902720640cd803f102e204c40f8a1913b6262c50388e91345207e0cd803f1037327452448179a0200fc2738819033618bc23684d7102e1c1445386d985623274543893102f21b642148a728db3146477f8a6b086e3b0c05f814b1466043c36c470586260c6486f8a53193a27a2006c00d193a157454389310ff214642188704903318bc26b803f195614a42898fa5062634047fc87651ce210bc39a8a53174625545ce899922162aca006cc9d001a1fe240bc03f1ff2139c45a8f890f76031c7a248158aaa0f72409c925193a244a408c3cf1a09202e2188ef09013096c00648078a3210c41b9480383d2439a3ffc2590b2216c47158ef9193a30bc39f886d033602fc29e871917263434874430b9c561cfc29e830b076a3a447f7815922191f7618c8b928fb313841cf47d79cd6442a3d7ce8b1ec91dc62da85b112791cde1598c8e8dbf3f5c78e842312c9191619390de8a9f0dbc3324547846e31b2284c8e309be2f1223bc5fd14310126022804902a10b7e16f87d9085a27c216acd1d114d00fe01f8f88851f1a742848644807f0524272846d007e135c14782d50a461cdc06242d5807e139414786df062611b426b82d51be206bc196854708ed0b563b882d51ebe3d042a7897f0db6238c0d089608ee316c482d86f6851f00fc27286df0b1216dc23690190a520ca4193828f20361dc234ec4550d391b7e27284d708da3e940cd87d689bb234421987b0899f10bc3d7403f807e052224fc49f076508762c78c1a83a3163c4bd418991ee10a4471417b9c5222520b0cc170a3225e20a4c149119a137c5b0414989ce137448240bd983e145c5d1403f81c2074427284d708da37c40d7852b054637cc0fe85a10b1209dc3ee810b020604243ff857502f605840c484cf007e1c9c0a4833f043a086c36f8c4101791ffe26b846d1be206bc29582a31be6162480c877100460a1c82b44cf87ce133a3eec4d709ca11b40e88df10b4206bc0e58e948faf135c15190df0a261b6c16ac7d71f3907460e882d509ca11b47c4819b0a52148c289858109ae072c7fd82410532095c680826f0a22399420d87dd0faf139c2efc7d711c5074626b84e51f4a16840e882ff099d074627284d71f4a180c27284d71f4a0c4c16a85290bbe) (ReplayFast.packedGroup 6 0x2e824c3c05d086225fe6ca8965a0120af415f8a268d071494627868292a31f04291902b227518ee2dc863a928f160c727494589820ce24a1c5b30b6a2b1a48ec1631ba9244e1b48682919316d457248b380e625cc28f8b929107147460947dd8fba2efa43bcbb106322e1a430c31b063a2dca422c59111e520f641c85a6906f16e423a81e289a743ec26941e39ae6078c0114831846e08fc84348199032365a40ec7c12056199240ccdf7069637ea3ffc0fb067108166ee8db9040a37b2312cd3b11c90d161a2862486ab085c0e2834303d90d4e1a987ff06aa0d3c6d047ff9b4e0d44706434d869a369c709834b1c211f0e2bd83108ef73c044bc476f87722e821a9ce131b4a0d4c70546bb8b7610dc64746738f66108c3d845038e221c6c62e8fb90a0519be85d901a8c93047c01144fd8062276a27ccb05063e2c3a241d04722c23dba0f5c9c71cbe38b200ac01503d62a1a140c7f914c23be44cd41eb83d6005443d41eb802a29cc2d8800d03d6279c00a8f7283d700544cd800d002a07ac2418a43050212464188a60890b044416442818b561cfc29e87351d1614a453082811335120e0f580150b6200342c085ab0e6a1cfc74584170a7a144c28a8819147e29bc4ca883714b60a064598de30aba02fc3bd826e83d7005440d800d002a16c449289e68357293c7b54153944e28ac5168717144900d63dc80c711c1005600a80351432164400685a50e6a3a2c39f853d0e661a944cc8883128e3d9446440af8dda121201ac035002a16440068a1904b235fc6634035802a164400680350b4a1cd439f8e8b0a7a02bc3b78a18815f02bc2958015006a164400685a50e6a1cfc29e89990566286479b819b1daa2bba057c015006a054c0578a190a26164400685a50e7e14f439a899905663cdc0cd8ed5156102be00a8153015e2dda0a9c0150b2200342d287350e223e0c0a98bf3176a146c18f842f0921054e01a801502a6286428d85130b2200342d2873f0a7a1cd44cc82b31e6e066c76a8ade82a710ac00a8591001a054c33987471d8a28620a9ca191ec616d455e40af94322e242148f630b6a2ac201acb35002b00d400a85910b62003421681530a3206ac48f4035802a07ac14081290b2200342d287330d4a1cd401a8519015e24fa140c591001a169439a89991089054e21685a6806b164400685a50e6a26642d8884511e62b64665896c802b00340f58035002a14b400381530502281c3f18ea313650a062c885a50e7e14f439a89991d163cdc614819b1daa45a20a9c5910b4a1cfc29e84fd109e054c55f401583d600d400680150502001c21c85bb191e16442d2873f0a7a1cd4745876f13321804689810f0a6e26ca140c00d05010efe4fb8cbd13fd0a062c885a50e7e14f439a8e8b0ede0a044fb4283997a33d405f8482850314b4503828313fd005600a83bf0b2200342d287351d160a04694907719850a062c885a50e6a16c445485a710ee16442d287330b620f6412c87e2802b0efc0f5800d0b62349c00a913682a705bc33740af93320ae429b8ea102a626642c882610a6e13e414080af078a192227ec5910b4a1cfc29e8735133227c455c883d1e6d0f463558d96802b0b7c00a83d087fb184427a90ae83d707ac00682a10b6216442d287351d160ff447989c10d7625121fec5910b4a1cd474582a10b62250c35d89bc83d700340f585910b4a1cd4745896483d700d40f5800d0f8613f421c80070b76323c30083fd1a251f0e2c885a50e6a3a2c4de89710f47066c34444fd8a5a2c9c1418b2087fb01ec2968007023e1e546a381ad07f107ae00681eb077f164400685a50e6a1c6c01a89130ffd07ae0f585b10b2216942d387350a2a3a2c40e4283878a22ca066c46b0a66254201cc25907f900d643080350b621644006883912fe03342d38ef90f4614643e1403590c204a41418e2b0e6a266474585b1001a0efc23f80350072096461489891c561cd44cc8519123a24d415c85371d4213e452a83c518d100d62d885170f4644dc410842b006a2ae21dfc00d09fa261c1df48618b6216440068861104217f42d34861801a0a0c430852b000e38ac39f853d0e6a266479b819b1daa262c3d18ab2931700342d88123131328a489b4861800e0a0c715873f0a7a1cd44cc800d077e1e8c4c3851513c63cdc0cd88610a263b524c3c7a30b62164489b88f3104200545c347a38b621e8a1dfc5b11e5244dc4108015077d0a0e2d88591001a169439a89870506160420b88f3085e2c124c3c5b1161e2c0c28b842b0b4d25fe006891d0b4d218628a8517155d20f60cd8ed489f316442c084f8900721847e9842317a913e687384f922611e8e28b842f226d1c0628c891e835716c47628519107a1f32066c00d0199036648b8429123503363d19136815710ac55440359e6e16442d287351d1630a401a82590e661a944cc8803057214dc8738701050202ac0bf81ab01b203324bdc9a7085226aa4b5c2b90a6e04ac86349659046272483b8b16903b270c40e90771621254e18988c6921716c4485493d8b62160475f48c78a5232a485646bb8b223d9435d48c582ce40c2459c07b0dcd224e2c885b10b4d220e4b8800d11261c047b288829127224c35188be8f7b069c4b847018b2225c430c81cf1f2d1b3e7b289608d77231c47988c48d1319e4117864c87f7)) (q (ReplayFast.packedGroup 6 0x17e449a83e319ea03245ec8b551ef644a40f58447071924d65db8bab1f661f4a421c12319ea210a432c039010202f4224c52b056611bc22487c08f132fbc67a8bd0817b180c01c8081086e1e242c4852b002a394c0bc8a2914a216442d28735133234042c888ef1ec602fc6dd810f0b26182c05e47898072020415986bb0a561a2c266c2b309991a2e23787c10b122a0c30044cd84a607d411240818c06294453d80811ebe16445288771088b2584479896c81031f044188081053e1332040c0390f820c4c3018a5112fe0ac429185910b1210dc4c785ff0b4a1cd474589990dda3d942228313129a253c49a89571f1a02fc305810f010111162c885a50e6a3a2c7b2873d0a1a266427887890856261449f84451cee1844857819d14821a2a3c4c78912b610bc432497f8b22169453d87350dda224e4b08cf512d1219669d896e8d9f3e644fb46038c06294450c85fd0b6216444f489f7085e169a301c59114a227dc2d287350dda20843e0831308de345c2dc858907ba0f0c54445558956279a266c255150112ae48f851f13d10dc60638357966234942d2433d8aaa279a02eca5113cd00e6140883900ba294401c8bc90246224a01cc59100ba294401c85a50e6a3a2c2d4907708ed00e602e8a51067a20142c88038867b164402e8a5110f221942d888f285e72a6c4d3405d80ba12444cd805d8b22345c27687c11cb63e84189852308de16e402e8a510b12169439a873d13321bb42868839099a09ac19e883722da12ac179835716f22d444278bd106e22eda255c2af10720c4c21d8c7514ee394c0f390af17a10d5e75c83dc867b20e452885910b4a1cec25587350dda17e468b84ed095a1f0418984f1140e275c45387e313d227dc0f583b907c633d40998357067a0e22266c83914a216442d287350dda3a2c3e0831300da22e426686030d9d251e4b090770f9922e647190770f75228e1d88a188f1327c47b2896c80db160452885ab0e6a228c79585f90f12279c2d88a190f820c4c50387e3123e27a41dc806c914716f450387e3123e44f44f44837998e23bc12d8a32900b28644fb8a07133616c442244cd944a29d453842d18b6a20120f1c11113fd017600a88a303c6133402e80070b121804383405d802a228c0f1829f099a1f0429180070d1e20c42378d57062629442c48c75148e0b440f38a65106e095c2d5873500ba26643768a4f054e22e2266c7c10a46001c193846f1aae16240b9844983ea31d202ec0150f82148c45187331c5e1cd437681e3062625fc02e8cf520d628dc4a3899082e716e41b58ca3202207dc01185fb02e61c4c05c84cc80b3112402c41e3802a1f0468b846f0b7216240f183cf15133e8472d826b1a69078e00a87c11146396c2378523000e291c1358c751a2e16e42c484ed03c6011c86e4a839f42396c13589da8f131bdc3c489e691470054291846f114626d400a87c114ca20c445186ef04aa0a7c1898a51150218962d587350dda236c31246ef88aa1bba451c0150f820954418829f062629444518a818d1e31fa451c5ab0e6a1bb454088e319ea41ac4514a818f6633d43d84a7b83423cda312c4cf0c06189253bc3e319ea45b442c8c8113fd297e52f895494eb147c4208ef913d129c648f906b0f9929b61ee8a251a762f424f7c5b313dd29961e68014902b205420b4a5f8f9a25b44a487f31295296625f8e590e29295e35a8fc8946f1cfc29e8735133229b45688ed51645261e8489086851713b414549679ee62a1a4a3ccf5002a261c16082bf07ba2a541e18722917322dc67a88b8911f223c2da85a70a9a16444a381a31265223e51b89410b22068c4b3407380e6223a52ac58d0b5e06f42d38735111e30e428d888894a3135c68b800c911f223c28f88d4949f367c6f3444d82c61132525cc730e29288e511893e94930d140184a4783ee31d2522c96d08522582521c88d0852222a17ac2f5121928f623a8541218128ee7ae89e6946b1504843435f86be3c8c0f740f781ee0fca17ac2f5167528c626b8d93214528ae19388c68ddf1bbc11c870e944b2de428f89609447147c5594943928623fa50bc5ff059a418a508c59104c22a82501c2ad0d7228060f389fd86b219924f8c9310a3e294a179c5990a4e150406282f31ca527ae28d8a529287146c46b48db912a147c46b46738ce6109c21888da8b2f1a942cb45538b4a169c39a85b30aa616d44a18711156e446455542f3881a0bca4f1c4d70cfa00324e9c9d31305276e1e78ea693b3307428a8c1293ab0ca4144447b8a8a094219cc33904f211ec1b749d38a3e2e824e8ccf516f1273e5fa851b171527367af89e692a3012c2378fa11cb625424dcc83913cd0c462fd83108f6f440c4dc40fb81f61edc011448181f6120401147c58f8a10c421389589397147449849bb95c2147449f47c78a6e26ec71347c58f8a108c3e349c788522b4a4e2cad908522afa4e0ca9708522a4a4dfc42f157126f67d78bd908462eda222d097088a33ba4c5cd3d131526ee0f3810f225926e65cb851f12ed26d61b5913a934710f429886429107220c4c149a18a9631923eecfdd0fb90d764cb842906b9265e5e88d7917911f0e2be87c2931f16ec64149899312304a489c47b0f6f1edc489498b95ba2cac15c8a768eb33ad41a645ed8b2a17b48a7875886230db418849898a36) (ReplayFast.packedGroup 6 0x130641c851b10820dc45bc441990da3be45df437d91ae42740d38caf1561004e2c687bb002621e219ec51b1e350c0e1be833d06060fc684e8ab286fb06f439a8e8b1e6234ec264841910d90c0e4a18302867b146c181d073099e34ea148c59114c50a2e18f89fa835700e43a689e9051606aa147c9e90517281c38b89f6835700e45074073807206ac1458073051e1edc01f90b320e62262147ca2100e706ac01f81bd0e6a16bc145803905223d6c147807306050a3e01f8f5b11660a3a148c37d007e0a4419e43c793ca0c7c4fa4291837a1cd4388829086fb00fc2c689150ec2245a145c039182a06ac01f80390b5e16340de87351d1625cc4598a0f0b4e0a2c5ee83c6835700e427281aa868b3f9c60a41fb9ffa25ca0d5c03903f606aa19ec0730b5e06f439a828b06063d6c453430391122214445842f1e350bc685989fa852330ec4fb831f13d10a3e8398d3b122e10bc48a428da1a63caa0d5c0730b020a342d781bd05161cd41478f5b03562292147c88d104a2222146c899120642cc455428b91e223542158a54840305e410441fb807207ec100828b111e23244f3428b807208040fd8d3a84031f94869882083f700e445941eb90c221da0e5c24105d902f68708c6a81330d14085887c80db0ac44c74039817a11b403691110a5600e400385a10f2a011c04c832d044a0bfc11a81cb09a9074615986ba80db07447af803900da294414683f1079e3ffc22a8ec10e4d07463e080bd0a46345c236806b14a207ec18981d1145207aa0fdc541216e031411c86b708aa31ca0f5c5ab0e6a1bb419e8a6c83a30c4c2e18a250956236c2d587351d16266437683dd0aba3db40f58a2312920a44377837d12ad01b618187c1017a345c01c806d0a4616842368541216e07ac11c8455066901b6528806b0b561cf428687350dda3a2c41c87c106261894536806d0aba3db452f40ed886e0bc205ec0ed017a0acc29584ed03a21e3440340bd817a0f347af84c11d0a0a2c2e885dd051e0fc205ec06b04aa13b41e680ed1f4207ec18984c114a216ac26e8f83017a080439c8ffe89bb16ac7ba83f0898301ac52880ed079a180414682b30d762dc42d587350dda2fac29589e710860c4c74244498a6241ea1f7c6ed10290e3e2da85b115790d5e5d581e71d050a466f782bd03ce261a076ca51079a20e414885c301d90c0e5288f5f10720a42178c45518b50a464f385b50b6228648b58d50851b28a47af87f0843b16940de821c81db048c23b828d018e16a2035c03900d60bac076806b0a563a141c780390d1e2944148829d02f2103a148cd01145202fc4f3828d82460d5c23b40ed871e3d7c5288a290fe1020e05a850e80d701ac129806b00720fbc11a8d1a80d700e4041846d05220ac4035852b044a08b488880750133168419682ff046e08ec26a406b85220ac40358e850ba2112404c406b81060a4401c846d0b1211240bc82b100d60bc42e388eb1cb60ac42d080ed0606417c14682ff04821352148c08308da0a442958a5722210a4601c808308920fbc1658d1b1596445c65584c107d20a421f7c38f1ebe294426e419984ce06620cbc5a1047208dc0fd823b032e06542b783ef2185147e2768df089bb34044dc40838072020c22484ed056203840bc8fab09b907462768e85008e4132041c0830a56295c7424083807220e422484ed0106038426e4083871e3d7c01c8a51222e0b2c11c80831a02080469d81d10b4d137614a833a88cb160474d440f81c204321c7c46f0a4640b468b87c103d60e3c22487c11cb63e8421b895102f20ac43e0815100d6011c11c881c871f1f0468b8039079a0e3c0f585a108de148c2c48c61079e074c17383e70a861d021c7cd170f8211242378523007210ec207822f071d103e291846f1a2e1f040458239071f0b8c843838f081e17d43934449853a00e21bec51f130907ae2768543149506ae83f889e819b229447988a0810306ac20b405d885634ea01cc0810072033400a82b1103607ac223837d0bfe1aec534805c86fb02040668447103629441be4447924a2a1a0f5c081103607aa1bec4dd13cd07ae066881714a22732066ca5101021f0418980cd06fa07ac68b438d94c233cc535437d903629845298a7314d62a3c7da87d306fa34ea0f5c83109da11bc52c8650819b16e401c8437019a07ac345873683d702043e0831314a229845398a3313e216d47cf40cd8072020421b85230b7229442c482b10bc617fc266881b13e234ec5474081810203340f5859114a23f1c1c641eb83d600e40668015086e16242958e531a0229442c88081071b177c84585a6819b00e40f580cd089107ae0f5808114a216447af88290bbe169a0f5c0810b2229440f580cd819a345c37784ec83d7160446d81ea819b294404085910b4a1cd44cc80cc83d716947c188ed0d26235a066c90f1182184437f90ae817b1dc47af858112da2cf44aa40818072219400a80810a56180c05e8a510b22169439a86ed05a60acc09480cd0bfe07ac18991110ada1d6c129822483d7210c1f840cd9f8e29442c885a50e6a07f412c858103d60c4c888846508da033439541eb94a216442d287350dda07ac1c640cd94a216442d2873b096203341e28bd1126a2de2066cbef17ce03345f2438d93a22e0a0f5ca510b22169439a86ed0f12210c5b8873d0a1a))) (q (q (ReplayFast.packedGroup 6 0x42cc36f819915360f1a234c5ab0e6a185c3768013087211a426e84798fa22ebc23c886288d326ac23489b689332a1400984990c2e1bb42c190b30dbe0f1c247d11b1536123c44944dd9236248c48b86c912311266267904107e21b32234c9a70d9226a21f8cefb13ed0f1e49c893b12821b2449b428f93961ef444a419988fe26ec4e58479130901ce2d587351d1601740cd80730e2211a48654073851e16ac39a871100ba066c039847f0402137450c83c710421d2411b8a3d03310f1e26e8a1909321d2429390b9078d0a3e02e819b051e0fc47aa452f8042357a1f8c47f07e20c0a240c3870901100e7b78fd920e90a062018a0a826304c44cf4201836601720f1c111147102a630489a31989004e05482810b22169439a89990402078c04980c700262c5c4b5916c8403078c00990b3002a13c41408f37034e067c2c885a50e6a266410041ef8b22169439986a50e6a266415c8e3b1c4e2844863861903de0274343844b224d08062c88823101e389c15c90c70c6e18620f1c0130502005410087e30b22169439a8999139226cc3e381e30a6d13f672689a319690b462d5873518aa279c2d98958815f16342c88131199d004e00980a989c200d623f839e8027004c28a85b1015e0b442c880350f6a30ac05488dc85a3004c28a85b105a102be00985150b620b7c89b87cf04f6264a01ac0a9109d004e27e80af002600d2248cd2d1df22f2201aca870b223cdc47781a70069004e24880130a961644168c80b13cd004e24880130402160c2d287350aa6211c20b85b30b6a0b4477c8ab6892314bc2c884908a5f0804009826d0b4a20dc39a916d1d160d6c0d3848f11720e32168c5b305a1004e0098bd11df22202057c4fd143214bc16f8201015e154c06789e68aa717fc157852d06d61c1c2b281f505c502be2c189f7133626cc2c885a50e6a02bc13689fe8a5f004c51044fd89fa42cc4988fd11e6d13f60098a19099e2884100826d019e3d1c4f344cf8a3a247a098d0b31265004e00984fd037a145439a89991d1616bc69d88a9157e27dc530860b02623dba009c4fd0a2a133c00987e289fb133c50c81bd0e6a3a2c54387bd121113660d387b8889332942248c44899f13640de873d0a1a1cd430b86ed1d16133c22f87bd1171117e42387e313fe27dc5038cbd088228e4095845e89b3133c10083cf037a1cd44cc8f57021e182c40789b31df22afa267c80b0ff2266c1b88a6089833f344ff448b99461c4c298901688f306f439a89990c2242bc29881e70f0d080623f820088d33cdc4f5420188d2138c10088d688d311a4090819b1e6e04840cd89eb1ea911a64f48201840204840cd851b0fb23d52100c74b0a360802232c19b0b0220ec1a285af0e610c6e12d882c856b16bc46441fb801a228a090c1210b8d05a600382b4824320e40fd8169007e1194090831b040308042d5446582d200fc01c84c103e50c6e839801d018e2342090c12110010a360638275091e348a0fdc51b03f641cc267851b03f641cc0b4803f08a20c7c0b4803f024222da145c4751b2107ee145828d02d200fc0fd851b0072114418d8030851705a401f851b1e56114418f88a083f7146c7958d3b051611420b4c169051a07ec0b484e308ca16442d287351d161ef401c858103e615ba232c98d13d641ca0fdc1fb051a05a20fdc51b02d2138c228831b1a7641cc01c84fc82db079c6f7416991ae017400a84f10072146c0b684d9091611942af87bb116a24140b48fe30a8228c40fd82372179119601c874a82d3243c3bc877702d105b6267851b08a20c7c18d88af0dee44da0b4c5810b5e3b5c15f816902da119430983b5184d11462c08c650a9a152c56442f38a360bca201d0b312dd0bce228831b1341080641c858105e507ce26e8a0e8357031c00ec01d0a96155c663419993ea0f1c6b841538a46314a036c4790331017602e85ff00da0b2c01c837d143607ca036c06d059a0172036c06d007201741be81f30bfe094c100406d8072017403681ab06fa054c2a98591116906ae201805d0a8200e4036837d035619042d28735112a23fc89788a683572dc401c88b3035641cc53e8a7b12e506ae4598a0f104e11a2036c03900ba0df40f981ab059a17fc297806d0ac21b5a0d5c05d0a8a100a0a9cb711f8e22cc1be85530b22054c0d588048aa72dc445985528807215402e437d8bfe00342e28a310b32150411e82f683e701740f9837d05f30abc17441f3807207cc267894313ce16d446041f38b8e07cc0d388cf21a60be44f5840285f3171c0f981a71e6d07ce4cd85c703e626c426e82f883e701742e385ff007207cc11e8603147a209a0f9c6030b1607cc413460389ba3cac2c085a505e71cd417985811e561cd42b787171e563f944f045c78072106620c8a0e8adf2a6c4d244dd8a3627a21bec03906fa22cc26e90730a0b42cc44a44dd9e56229c459891f034639ea266c71b0a0911a673d85a7034616cc48c437d807223fc01c88b31e62283c57088c3034225ca0d5d1371222230a02ec03909ca0172039c4690a2a333202ec07300ba06ac1819073121d0c0e28d8ba280e7017401c8c1480bb06ac01c81bd0e6a1c440398d0f099a0c0c02e837c899b343c5fa805d17250c0e56c909d11ed01ce03983030a4e133219ec42f06790c0e0d5803906050fc628d83f11285) (ReplayFast.packedGroup 6 0x9340dc818f003d02ee11f8eb50495015665d8054803f0d5409d82168017002c00f80d1017611bc6ab86d7018a008a05dc32706d1007e00f82b3087201ec0a7800b08de355c2c4863b024e18040b9877d0f0a02ec753400b80f610e4159852b1a8e30d40ca814f0d1206b4005419599420c9c0688194803f008400f801b07f1065636b8688824f194409384a11941002e00591450c91049e3288589056614ac32681790e9e053405880770de20a241938023032a13b440881268ca305e4328474ba0c21a6437a8f4b0d7228043694749833614f43b34017802e02fc7b786991d163d2c35f876b0cbd005e21c807b05661d3c0a78167002d1d0e15e807b0e861afc74589991ede392c83a4743a04a28340b38243029a19e40878cc087ff165416083fe8e831d0c82a473783ce27f420547318b8a385a395c587153517262c482890b9215fa209c41306dd1c1654686f380e629f236cc1b319e2181e44b8607214a3cec4904607920242944ba4467945600e20e8c2b10b1216dc2ff811a80d701ac4eb84d716da00fc1cf800d0e0a345a035cb6d13ae2a9412d806b03363672035caa503a22dbc0358aff13ae00c4303883316da00e480a86d916a22d6c84285ab017e119c39f46d992961b644eb406b83a22dbc0188b6d0b1216dc3038833056217fc08d806b0336275c80a8aa483a32db437989d716da06f439a8e8b03a2066c1ad8aa483a3074457f89d70c0e20cc5b681bd0e6a3a2c01c8aa51c6602fc0bc874f12962f7446641d196da06f439f853d16b61ea446682d30bca18043998e2f0c0e20cc5b6872b129607445aa8441193e2a92395d0391549181e30389d68e1310c41b846f79c8e3dba303cb6d1df22d4213fc59504fe400c30346f380622dbc2c68b5f13ae2a9421988cc8ddf1bb474588a9051b10c414646eb83360172079c245034241240798bdc8d171a2c59646e992d2091447646d7835e06b401146cd8afe064c05c908c80ab019402a46c992ba3bd44f946bb9eaa1ba235bc073002919de006858d0b4d156e1ac82ad03ce19920b6c55b02da30ca30ac7350e66185c717844886f70e8c1bd8614850b023c14286768d3700fc304468b91fe09144b9468782de40c2328c47121aa191224dc589064e0ca424d901b00460ecc76986508c8b37cc01181af0c8901e629581af00f23f2233dc36b117919461348d6c8c8308fc80741e3818e1bac0f1463788de26d2312c53106ba187e2378ca285430a8459a461388ea08dc4a2411b8872046a2e3c86f0b8e284a301c3270652406a2e3c0c7178516662e284e91bc9162e12a84e509de37922c1c5830fc115f615e844103c6044430f455f821e1d722a9cc070a8710a45e7451d8a3a237421188e68a3b108464644dd834e3af2267cfdb140d13065938429162d1266122891e81b311fc14d842901b2068c24c40d99486069c06c44a989523a7444a44a9834606a4453449983522282247cc0b08522f4a1b4c3690d351206504842913f111f658c8429165101de158817900ed11e62d787f688cb10f42544445980e1dbc5b643c7a06e23ea1c6c33f0f850b467c782d086fb282c21489fa8527150c3c3428b8b720a2a147c1f703310a062dc86f2823f047c24041ef847208dc149415b8afa0eca07dce8b1332100a062c1f70c990166009847f00b203ec3a680c5107503ee0ad8058815f0da401140a983ea193202cc013015201cc14f8439002a16e423f84ef1a9a016471f836b0d3a180202cc0730b561cd43768e8b002602a403d81fd053e0de46df80af00b2369c51784c10f7a3f3c1c640c58f463272057c101020e1d3a054c0730b561cd4745828f002a1494140836b03de031405780a901f507be03985ab0e6a3a2c147899908fe06cc14f84e91a9e37ac14d89e7085229740f789f6850311fc140839e851f147414784ce85a32c342108b0e81f73d0469d85b5136e42cc4a040a980e6005405785c30b7e03ec054896511e6262a02cc07b03fa0de41788058850316ac39a86ed05020b4428e89691f962582168c5ab0e6a315416889e7216627ba178c10902061d3a0f7d0b300e640cc2df801509e2004c094847f05e223cc49581ef12750bc60398015126e1f1c49340599b4e01646df42818dbe42cc1f84199886e401c384407380e60664271847f00ba1d341be85df128611920ccc01302f201cc23f81990e9e02fc3a68cb310750666039815b89c611fc3a6883b1dca2252098c75b188101ce009817900e5034e069891d1b91034e0ad815f1b9d01ce03982cd00e617fc00982b105da08d433d4073802605e4009807301a604c411c8233188104c6009807301a611fc03d874f03fa0b4c09484ef020637647048dbf0202055c03780271b4d034e069819881f704c4140884501f5066623f8f5d1a023fe440290b3088903ee178896281a701cc00980d302ce066423c84750b561cd439e850d091d034e039801308720ac41e3847d08ea2a142d2873500ee03ec068814b023e126203bc0d300ed12361b5848c878f01cc2928013056226d41e3448f950a137436f893f123e1bb42c1848e89bb42cc1f887d109b911e62bc852506d63d5c09f8cd48333059c0398469208211e436f819913cd11e62d5873d0a1a1cd4859847909bb26ac4db872d135111a629289b4878f004c21c85830b561cd4376861708d2)) (q (ReplayFast.packedGroup 6 0x2241de405580aa18c2044c6e500ab3c2c76d40519ba6427c6fc402b826619fc66f401f992632442f1400f803e029c4e2800f03d203647b882450311003e015800f143100ae4e2800f00aa029c05d84c0801f28a44de826d1452007c066800f003e015405382d1175e022440182b90b2a14741228f710dfe322a007c055003e09dc05381fd08fe03141688baf01120ae42ca826101de42bc29b806507360fc400781a91cf2091c7ea86351aba11641da83f700a200aa077c05505a2007c05389990d7e442428e40cd80aa029c06684c102d606243e38e872211033600f8a2900aa029c4e0812701e6442464484fc803f007c43d40c5831205ac4e280cd09ae03bc514852500aa029c2e184c1018a40e415e81a30d7e1af438889991c5e05b424940ef94520dac02a80a70c3e199429881e70982091481c82bd0d7e322c4cc85511bdd03364e2818901b203bc08d80a7048a28a40fe867b019a05ac3a984ce8237029c43a82bd200a2862077c0ef099d03ce56e84291585007e00f803f0aa502ee05d80f30311007e00f855281df015405380f30981007e00f818881b30154260401f899e28a41bc8055014e10b409481a1003e40544e0401f8342170c122801f0b4a17bc2a88f6d0d3e186c077902303ca084c10a81c7004e0a1200fc2450342170c39a873f0bee3a2c00f821480ab015451440cd814e07f406c829b08521b2202ac0550aa6046c01f8173014e07f42df85c30262049c1e3858d019a42cc73b88490d9104c602a8553023600fc0b98157037a1cd4745814d099d015608d813b08da10b44de8589014e07f402a8e9f1a8e40ba02ac9bd027611b429485890236154c144846700a9046e4de813b023617442468553001a029c0c78a19103e32740d08130831f05cc0538553138a05ac43d87d70379046e2a98073085a26f42dd82b1018a162408d4173942e04ee09d818882af21c4869837c829b029c2e1907317ba055a09dc13b0aa6031486984ce8277271421681d102d6154c053813b17f6137c0de87351d162f74267413b885a26f40e8816b0c4a14a405385530b8610a42848bc50c6e06f405d873503d211ac266413191ea10a44704127917610a445b40bb979210a460040a781762eb4053842d14522914093813b100502ee09880a7085a0bac2168131014e28a4522829d017615ec2b681ef04a6310205dc42d014e29145148131053a053405d812704a6310411b90c109de0d74398414d885a28a40b98a44826328a4522842d029a04c40b9c36b1c0505761b5852d03ea09e20a6c0a7085a28a45228127175a01cc401413194522914053842d083e053415485ff0ac2094c098414d814e10b45148a45024e05344388073091d0536053814d00e6154a0a6c0a7085a28a45228127083e0574434800d0b1a169439a8999029a055e4e38aba829b16ec29682b10582331421e90af0c16079c0878c41029a0b9c2b382e0814f029c51440ab829e079c73440a78156150c05340ab814e02ac522413b8b86055a055c1730852170c4fb90730311029e52281730156029c0c78c030276120412d88f91f7d063e5d6818f04da123a0c7c42d027611f4159841f0e861202053c0a70981055e1f890730a39029e52281730b86029c4bd90731175029e5228173085a01ec05582b3083e170c05383f11eaa066c0ab40a7948a029c21681730156170c0c2868903363bbc50287290d75029e21680ab014e061450540a7856606f407482bd0e6a1cfc0b389990a7a053416b8243021e029c620418584b616ac6188d9d0e921cfa0b9c42d001603120aecbc108522fda055c0ab0aa5055e326814703ce02fc38c814f1cda1afa0a3cf6f0d323d2c12d82b30c9a19e40f38243055a359c0878167029904ee560842915b502ae260803f085a02ac5b8800b00b2200a055c03f0276206c0a387e5007220840cd80ab12e2195c2ef82b90d32075c2e041478276138c2ef413b801a00fc216800b0276016443488711e6a13f4569875713321f1a09dc00d085a002c01f872910a63d3c02c8017057221a2092c16701f502ae05589bf155902ae21480aa81cb149c159822d0c7e01d414740c5977e10a45fa40bb846a08ec62040898faa219a042cfe908de40440fb8723065217ea02ac329205d007e7b6827504be14f47c98b1f02ae198c2148670801f1b7c40182d107e2218c78b8bae800b355450f40038ae6355c0058ed30b7616e4295800f08e237c4151819b062600141ba86ab042e0474035834903da0f9c0018bab159a216440489fe800b017c2dd85b906ee0224002400f8b9614ac00f800f0942086c1d0400f803e002c76984b50b9a15dc2b9856b0aea14ac2e483270d1e051c0da8055045a358c00740558b7208dc0dc80530b7607f41ba8219000a085c0e181cf00aa090412540559d1223b408988c0803f15cc6ab85cd0b7616e4005852b003e08ac04280e506ea1a3c007401f8b9614ac25083a100161a0429585cb094207f41cb801f01761aac2dd85b91cae3c1c1ac81470382070c10b824d1d5606e412583a5030a090409282a502ba0d9200fc5bb0b72172c250852b072e395c1ac800b0d02007c11e8eb5038a051c0e081c3024a0d541268eab054a057402a401f8b7616e42e584a10a560e5c72b835900161a041bc8eb50a6215ac2b984d51e0e3b4c25a81470386) (ReplayFast.packedGroup 6 0x1a64fb8525204211d451080671cc627fa033c3c50c2901864fb8a0f00e600fc2d587350dda1c5c4f484291ae21b3c66183cf0ec611d402dc48b1441015650c800d10ad012e025873500a320fc2d5404f807e266a025c9f7009e27fc1e285b30096003c2ff89c9140e17442c085f70dda185c367802f0626247c20b8c39009a283c237867d0f82135c0cd85ab0dce1cfc034853d136611ec1ac88a70d7209147c982a50421013e2ff89c9009e266c00a8e2b0be61cd426389b2809f012c0078581007e16ac4d987350b6a105c136804d9432330c0058700809717942e885d30bfe281c007804b0fc61a7413683671432003400a85b104f6330c380912508da1d52025c9c90fc605bc4fb87810f0627fc0258277007e16ac63387350e7a1cfc2f386ed0a1a14f4367868720ba0b6c18983a70142110c1d08f8100d202342428136809727243f1816f07f6266a023c16f18ce16ac15b821f0e7900ee0df8000806705743f58712805f0f14141402d88720acc03d80ab0c9900a603a8228803313d4008c2bd0d350026272800903660954008868b12e62cb447f8a0f03423cdc2cc8a7d0b4216ac6ce8ced0e76095c15b90290c3606ea008c4e5001212a40088019123e3d542d587351d1632644dd40198012139400884a9036600644e484990b15006600484e52165004628288a680130bd40d986070b1500060008dc10032365c00880091bf237ec1f383ed1bfa3734052816300cd00460088dd701e200646e68df7001237e40008dc11b2e00a440c83ab0da21ab4261862b010e336a00cc011020e375a008c0011b8200640ac8dfb0022027c22d8db9005a37d401783790d6a04a40ba866b1dd200cc01d808e806737ec0168df5005e00246fc82ff008d00be0178dcd00660fb401dcdf7007603d440c403b801237e417d8f0b0d5237ea019c0191bf6116c04f80091bf21b94724402f8002370400c8dfb08b6027c0048df9075a0f0487886e4805b00446dc80191bf6116c0048df900a20f4200ccdfd07ce006400888190d5636e200ccdfd07ce37dc0048df9000237041f483ab009a3732004c0331bae00246dc801180023704099802c801300cc6eb80551bfa056401d8dfb0066375c02a8dfd08b6012c0048df7013e0e541c980111bea33ec67e804f025205dc169802f00321884329809b094a365c3868f190bca001c07c40558012029a027c0331bae027c6fe804b08b605d2004c04f1bf600446fa8343074a00cc6eb809f07d237340aa8008809f00ec6fd80111bea0d0c1d280331bae027c1bc8dfd08b6022201dcdfb0066375c0088df50002370401d83e707d237dc6e683a5068619d4026ce5119bd00ee0198dd71bf6027c0088df51bfa056422d804b02ea04a401d8d97013600bc310404b805e199a019cdfb002237d401786210136041c6cb402f802237d43658ea91db6012c6fb40118e7200446dc402d9bf602540008dc1005e00b46cb80331bf20dfc3f6804f0c622064774804b87ce00646fe4033802200ca016c0331bf600046e081071bae03d46e6802d012a00bc02640339bf637d41c28d970066012c6fb403380aa00ca026c37f19be1abc038404b812a00046e0802f07ce37f400c864b1e5e00cc0388df506f20104612402d802237e200cc0011b820fb40474011860200046e0801100320f9c1f68dfd1b9a058c66d864b09863cbc31390931b2e01040838dd719c232da008cdfb0022012c6cb4011812a01346fb83a500023704017830100b6188431586cb09460cdc00880611b9a0fa46fe802d012e375a016c0011b8204cc22d802c812f0c046fb804d012a00046e0802f00b618ac25183a50c421b2c19b801100c203c46e6406198f6130c1d2822719b2374c6fe8aed0825012e39c8db9009a0c046fb83a500820cb41bc80011b82041c07a8dd71b9a32dc0aa804b0c59013618080011b8220640208739020e0cb46dc8dd701ea0de465b90f31b9900661f38dfd009a1a3c00c404d80c239641fa8dfb000237041d383ed1b9a11341dd845b009a375c6dc813f0d6901861c88dfb1b7202541d3804d1b9a1a3c05d404d80c200046e080a502c61dca00ccd97000237040148dd3009a0de41c88dfb017636e404a8dcd025e0064038404d86020cb41958dfb009a00e4222408fa1123732023c37906fe0cb40238db880a3026c0c5837a805b023c849802d0c4e37f42258660809f424c047868480971b2c754833700223d62016c09f004e424c31186271e5e112c03887ed025a0de402840198d5e089a000c0011bea04046cb802d01fa375c04b80eb1b9a003c05f804b00b618843118ea9083a036c3078011015a006423f8323064a0de41ef85011bf61cf47158444809700046fa80c51bf5006627784e51bfd000600c8df70202365c07e80eb1bae37340008dfa8033012c67d8cfd0c72006487780b31c8611b46b9401981a2012c31c82ff00461bc402582ff065a02c46e98cfb19fa0f9c08080eb01fa034c6cb8dcd1bae18f400c819121f500663198097009e018c1bc8ddd003242642fa8db91c021ce41d780e68163012c31c82ff065a14a467d8cfd0162008c37880cd1bae0f9c0808dfd1b2e056406a8129087205040a18db90bc6009c1f283eb089e315c102869108b637ea066c0b1027a143a062c3510202365a05dc3ed1031029e1f38df68113)))) (q (q (q (ReplayFast.packedGroup 6 0x3ce28d842b226503c638881a7030d03be06d80bf1966229a075c8f7114e036c05f88e3210a243206dc8a711c6003c4868ef90f7603ac46580ef116a38ac64e87350e7e066c4cc853d01e21a2406d40f191ae00e447f8943063e0332077c00f114e243447180eb1df21eec486803f0b561cd474588a711821cac1ad819b01de00e44a140ef914e243401f85ab0e6a3a2c460835b0336144c39f853d1196061444a800902f6082c68b87c1079a0b5c30186130d2d03ae453890d11c63be43dd800f056203ac45a803f0b561cd4745899911821cac1ad819b02f201740168439112a052c1038e6881d7229c48688e31df21eec0bc88e3121a16447388735133209dc03988ff114e3be43dd82b101de243c07584390296043c30588c081d703ac45340ef84ee01cc47f88a703a203ae36e803881b72304351889481b304d46144029856600a206ac4230d19034e01b8a1e81a316c41ec40cd8b0a0fba065c527148d00860108310818b031c1e2811108c22dfc38f40bb857a05b2059c5911e2a0afc0cd8a510c3102c60078371176d02b650c85b11d7d02ae2c48c94814f11c4322409f9d161ef204dcc23057a2cea04bc6eb195d02561678274811f196419d40898f8a19cc7a38a7b0fdd021e088874a80e3162475d40619222226c44381a911610146111890312ee0684509404d88ea1cba025c20f04e500de3c087830b0227dc01989ff0b660f1421189b3009a272450380510e6a1cf439f85e70dda185c20b850d0a7a1b3c1df80610096013c01b843f080a0e8c22e4037822a044c01b8f110b5a032a027c17120fa40c2025c04b005e00cc02887350c2e11bc291804f13fe27dc35c835908f50186088905d02de1b1c35c843f08860b6c106838280b71be43588a02809b013c50b804d009e27dc01989ff084616cc01782d500b607442aa405b936600cc4ff87e3022200bc025846f0a46013c4fb847b06b21ae437c8f830b550136157804f0bfe26cc01989ff005e27dc503804d03a21f8c08880510e6a0ba44cc86170b36266c3028b7f2135013601989f713d2014439a86ed00d21b3a025c00d1432013c4d989f7006627fc21183c50b0201842fe804d00961f8c088805b0b4a1cd44cc86170d72101c27d84f7087a0aac89882b71d8e266a02dc701009e16444cd82f900b501864fb803300c227fa027c9f7006627fc21185b31442013c0388a190e0219da027c04f144201c400681bd0e6638bc01989ff194a281a027ca2100e200340de87350dda2864017858d136627dc01989ff0846275c367831913d2002c02784f3223d01c60388a20809f28842c689b3006627fc4fb87e302221ae437c86fd1f0614842d2860b009d01c6017846f0a4600cc4ff89f7140e019c38140618b561cd421185b31f15016e278800d0b561cf428687350c2e1bb400a89c9140e00cc2fe804d0fc6117c510859d0096011a019c05b143216c40198477001a27dc4f4842f13cd016e017858900c200cc01c89b3035e016c510846f00e210f467787510a62266c6cd902e80e300bc019803900c2016c510858d1ce21cd437689f713d210bc03883dd0aba281c7c6873d0a1a17e44cc89b3035a06bc0cc87e3010e0ee40354087a06204cc095855b071101c64fb803313d201a618c806a80c327dc01989e9085e016c51084ab1a41016e017846f006600e42c489b300b6174c21b83cf0b3611544ed82ef0df60adc0e98a15049e163c1ac836d00c2229c0d785ef205e1ccc2cb899a80c31f8c4d985b513d200bc2c084ab123e20f41c5831313c5016e01789b30b6a016c4f1846f13ee00cc4f4842f00721624689869d13b60db405c86d70aa9016e017846f006600e42dd8589079e166c68986cd0d3900ce019802f08de11a2019ca19005e27dc4d980331336005402d800b03a2247c51088e9140d016e4d98033133609842c88015001a286416f805b144206f469d82c10e6a41b4304405b943216c40068435005e16244fb82a90e02016a019c00d143210d4017858900661f8c16f81fb0e02281c0308a21009616741548047139101865038a19136600342d580330fc60b7c0fd87010e7e14f401782dd139201e43378069001a28642dd802f1aee0f3c5514033801a16ac39a871b136628642d88435005e27dc005804d123e07a401983590a0e153402dc8f3140d00ce50c85b10d3a28840078676805f281c02d8a15005e27dc2c784291432330c664402f80c2283c4fb8ff70e2e27a402c8a151d9a1cf428687350c2e1bb421489b30fa2247c01782f9144100be01783130d9e0f3c0194069856e1c72030ca0f142a3b3439e850d0e6a185c37689f71fee1c5c4f4842900d2018451086010b5e30e448f8007005e0c4c36784690aca1c1a017c9f7085200bc731845e80c327244fb8ff70e2e27a402c85a3142a3b3439a86170dda10a4025826d13fe1b3c2d983131872247c01780470fc5016e50780611d5e27dc50787170b5627a439a86ed00d211d403883130d9e0f3c394805a80e301a44fb8a0f0b561cd4376871713d201c418e8e630d9d01c603489f7141e16ac39f853d0e7a143439a86170dda1c5c4f489c908521e043c18009005e1f8c0b7905d0d0e319c24482da805f00bc03d8c4b13fd01a64fb842900e101864fb8429141e01cc01f87170b5627a4030831300d201c650c8cc30761) (ReplayFast.packedGroup 6 0x1b400d803d162e01d4096873f0a7a1cd47458037157e0d6c3b68f6e80eb258409e8bbe807b034c007803300da149401e819b015205ea01ec12d0e6a3a2c01f80fd1f0e04b439a8e8b06b600fc4dd826f00f600f2036c033025a1cd4745800f00ea066c03680cf01b61b6c1ad84c881b726940f98196819f066c09687351d161604067817503a615ba067c46f0b12066c2db81af035a034c09687351d1603b2036c06d025a1cd47458075033603f4019803f001e16dc38b80cf0b1211bc06d81d3035e06b401b80ed84de095c1d940db83361b6c01b40cf825a1cd4745803f001e07b40cb8f87135901d6036801b006604b439f853d001e00e407680db032e144c45989cf03e6146c0c29085165a033c05f82431dc201d20cbc5b5032d061609687350dda146c5f0811f9cc201aa06dc0ed0b6a00e409687351d16160420b89cf03e60d6c06d8b9280eb0acc21b81511b76151403a811e81b700e42c0841703e6421405f81a701b503b601c8ad9156600fc38b8ae080db2edc03685b5157d033e15981f50c7d01b609687351d16034c55f835b033600e45bc8583177d00ce076806d001600e40cd812d0e6a3a2c01f800f006603b4036800b0072066c09687351d1600fc00780ce81db01b400d80ed038e034c01f8b2d030a2b820e3c0ed007e1d940cb80d322ce14540c28aee832f04b439a800f1f1503b60968735007e003c2c08d0f01da105c22885b50b620e3c18f8ab081db1d1c20b406d8b02003c096873500da03b47ae841681db1dc409e874680db1d942c0800f025a1cd420b85b7001e04b439a80d302ea14a474581b506b6066c03686ed01da254c106406d8b1211b480c81bb0b12119c011819700d906e65ee80ea836b06d449f4033812a00ca067c095019d05d609687351d1600fc01c819b02e905ee00d800882eb074c7c340cf8b02105c7c380ce82130d6c8b68274812b11dc1ad859281170d6c04a408980360052040c0d315ea42c443f405f8b6e017a00dc2cd0036020405585ff055e0224045810905d90226129808181020b2c68d829d0c8102060f2801b010207440ba8fc7001a022400685ab0e6a3a2c10489e702f6034c0e381a1037108260068208841b3de467a8f9a8413070c4f342059df2289a0bac1750a8a346a0bac01b02ea285c1e641f18e1233d442c41e992c21c243e64175942e052409fc19b1d1a04fa0a0c46d02823094151408183ca006c01c8cbf1d3e153c7e380810c5e3d7c42d408185d60202052c0a502e902060f2801b007232fc74f854f03363d7c7e3800d0b561cd401b8e8b0b0209bc12c808082671a54099401b803607c408a81e500e62f7c00781e88037006c0bc82cd003617fc129820883f71cac01b41f185d6006a06ec1f306b603720f7c12103363a2c2c0841703db07cc0e5c35b15c1035e14d80fc8037006c68d8073142e171403ec86d006e1c245df401b942e13bc00d81211d6a14bc1a083311491006e00d82af05d2006c50b85b700fa0ccc1a08e430b36035c2ec830880fb01f450b85c509de00c408481ec80fb006c15785ff046a072a00dc037142e006c01888fd0de6006c0398f370f4e3be4364401b807e285c277820103e2006c0f783071c8601f41cc41ef83de00c20f8c03109de285c01f834103df0a740f6c02b069907a60068a3a83cb11542cd90a883a712ac1ad8a22827f04fc01b41cd801e279a0e3c519128e3dca0e2ca711f35070e0698c9d12cd05de7268cb5076a0afc12c853d0a22187416b82d912e2397404e815902ed070601f8f86814302841d3816c8377275401c41b98f961c244af41b58a322bba0d4c12d0e6a00fc2c084171a7640f20d1c1af1aae00e2041c5890105018e0318654832b018c185419180c6193a0c7c0630a7d062e0318de08313018c855418780c61b520bbc0630c5105d60318ce282e7018c637417180c607c2073c06301cd05b60318f8082d7018c759415d9c1612846f4415788e62b620aac4271e961bd408887370da505360e6854682870d6406a40bd8dd22c82048cbab1df22162016c02d1d0e1c6202fc0bd06dd00f62ae86e68057050c70a805f007a371c3558dbf01ea041c6e8825d1bb20244015845b1c25050e0a183e71c21050e709868f1c1a0d0c03541418b3e31f209fc31b024d039626d8ece81c702fc01640658b0a19b2031c0650f3e1e0c07c806280cb038c3d2806514a216aa032c19b00c7018c03287831ab61e42071c7910e6a26643d080370f49027e0d080ea806b016423f800f013e2edc67f8035168a273c072409f813e038c7f9871681c711fc1cf809f0282003c02c8013027a1384071831d0b5615646b887350e7e144c38889990a7a12540cd8a5312aa0acc09f409f80b200d45268e2b0e6a29344ee809f11a100d601a84e1001e0bca0a0c07302822c5c02c8073161211fc3ec8716828301cc0078059160a13e45db8afb0a3603962708d7080930acc21b80e50092066209fced5156504f623f813b03fa002209dc073007e42cc06941138226281a09ace1f1c4a0d446da413386de0b8a098c5890c06127a019c9e70aae00ca097c239000e158a07ec0fd140d04b601f85aa8257174c2ea9120824f09bc069403384de00ca08dc9d920b2002c7bb41158a8a2152089cf6f15b103f61ad8ad88197032c01140858016021207cc1a701d5)) (q (ReplayFast.packedGroup 6 0x1714077879d0b4a182466281bf0e6614e437086a502b2062c4d7827d1dd20102046c4ad0b221714825404184c63362012c5ed030609fc1da853b02b2115c0b6401f803e03d4050401f804a43240208ef7011a175c2e780a10bb216242ed85c51b0632b469b8d7b0752041c0808cdd014a007a012c3e70b1213bc02080a10aca158467580a3004a1342051c0a300d6175c2ec85890b8a0ccc6b283970fb90106050810b014217642c485d700d602bc6a68d45008235042fa84bf1a7e0ccc1f38397020e35240f5845b19a501066a2806b00820d0c69f4041814217642c485d700820cac19783010d560e72057c06b015e35041a48d44815f01ac0518d3f069e3512051c0a10b124312050c0eb01421624051808d0b12028467b80b109de34da056c35100d5028e05181e103aa13bc68540a381d616240508c47016202d2050c08d0b12176c2eb80a109d2171411b8c5f1a6e02b40518cf1044a076c44a40a3811a16242ed85d7031a028a056c58903fa06cc0468d3719e207fc68f40a18b1202b405084ef018102b605680a1098a317c07581db015e33c2060c60d00d502b604680a11a6e13140468c4d1a6234ac1a5806a814302342c485db0bae02b404680a1189a339c0ef80ea8143028404685890bb6175c07581dd015a310a05ac4ef18bd02c604681d903ae3132057c08d0b12176c2eb80ad831a08dc051c4bb036502860f080ea811b02342c48565046208d4860408d8b1213a42c485c50142023412985890db102862c485c521da028411a85cf229902862c485c521da02342b285690bae02843fd8233053102862a480a31b0502362b2808d0bae40b2046c22f000200342a48d83186e347c0468c170b1230340008997001a1adc09687350e2235bc5cc80ad0142034a056c4f5001a13fc35b812d0e6a1c44249819b18ba0c4c38d88ad0ef502863778872811b003468f80010b12023429984f5182a288435b812d0e6a1c4407280ea811b163c2c48c110d6e003450c90b304ee347c1188d0b06be10cc577406da13a03aa02fc2bd060900b605f802c80af03a40b3804f857a100a01ec46f034604b43998e2f0e6a3a2c2c485b9000e1ff401e819b035a03b201ec46f03461f0401c8467010a032a018c00f06e500760d388be8003003c0008089001a04b439a8e8b0dda00c402b803d009e2864063828d0039013e0008031011204b439a800f127900f6014803100020224007803d0b62013c26c8a18807b00a4018847f00020224096803d0e69015e014803108fe0004044812d0e6a003c01e85b1009e3b2c50c403180020034036805700621c2401b403181a60004044812d0e7e14f400d8b1700ae2edc0b782d905b61cec25887351d161ccc006803101822f240758bc50f3211ac124858f157e0d6c82282bb11a606740e784b7097214d417e818680af00dc0148001011200c4276801b025a1cd43768e8b001e16040198169082e144c407835b0336027c742833b062615ec0e28547025e0a62000c00100da00dc0148013025a1cd47458057176e2b6407e9061090d015e0148013025a1cd4745803700ae32640754057957e00dc8428029002604b439a8e8b006e03ac64c916c8003000401883cd033600dc09687351d1600a40844001803600c4014829f079a20c4000819b00ae227464e82050fd1015e01883cd033600dc64e825b105e3672023c7090ff100c601880470a82166c51a905104720f9c387404781a601ac00d8089006204b439f853d0e7a143439a8e8b0bce09dc0068029001e16042cd85b70bca011c0588ef9162e05bc82e8e7d0fe60b6c231816507760edc3cc8bc9014205c4485808d094a05ac1648453208a044402b8136808f21e409687351d1611b400785810b62105c289884f101e0d6c0cd846701b500c6036805f011204b439a800f0b0202b402f8089025a1cfc29e873d0a1a1cd40068031095a003c00d859b015e2edc58b82f3016a05bc82e8e7d008e118c2e885d307762de43cc8bc9031e140a05ac029001a003c42684dd0f6102be02f8089025a1cd400680310052003c62a85bd0079017e0188029001e017c01f812d0e6a1c44376806d006e02bc18e8fcb0e120f742ac84950336069c09087290f6502be01b813d025a1cd44cc803f0052003c179854108ea25845bc884f0d8a1ca41ab8abe80db00a4390405f8052004c390404f8b7a16c40e08a18807b003c2c084170a2a124406940338b6a155c2d889b122d609c2014c04f0066022401e805f0b3607d42a28527200e0cd43ff82330051017e22a803c809f05ec01e8033011211bc291804f06d611ea027c03d0066022423785230b36013c01c847b0b1216dc02f830d0325017e33485b7036209ac2bf8411082a04ac323404f811211bc00581a3007206b422a8198807b00cc044859b0b6e151401e804f0b1211bc8438715047207e402f82f70872351c2ea80af016a0f4c2bf80b9029e441c34a87c0809f006c01980890a8a002401ec527070e07d46248339194235a43264033806601b401e800b019e244c00d846f0a4a04b439f853d0e7a143439a86171d1604a4007859b0b6e00dc06d819b08f603f41ad826f06b20dac3c78a9d0aba097c566804f01aa102c221843f022e3a5c07340db8b1204b439a86ed03760a2480d8eea819f04b439a8e8b006e25840dc8abe807b) (ReplayFast.packedGroup 6 0x11fc68785b51d16160462e8d6f082e0f6c7b789ec80b3007423f8d0f00b204b439a8a19001e1caa02cc12d0e6a1c4401f801d012d00ce00e8b79025a1cd400084790b062eda00ec00f014a01ac01b8059025a1cd44cc8e8b007e014c05480330166007455e831d193500ce01980a9014a00dc02c812d0e6a3a2c40684d906b500ce05480a5006e016409687351d1604a401986ef179102a602c812d127a1cd2052c059007e02940cd803700d604b439a8c9b063a3a2c1ad8abe814b014c05480a509e200dc000806b00b204b439a86ed1d1600fc02981fd019a0c7406480f119361efc3d6875f01821eaa066cb17157e000401b8059025a1cd4745803f00a607f41ad8c99033e23943ba8040814b00dc02c803f08fe13bc14e80f91bd501ce15884390149014e066805300e604b439a8e8b095224fc1ad8036819f0b0c01440cd8276014a065c581082e34ec81f40c9851a10c40d540c3800200a40968f830b021a4c0d4842513be108c86988d08183067c020402d9186066c01640bd878a10a42b840b5923e031c4b040b386b63dbc0cd80e2803f007c26940b1803e0a02057c01f131d029600f863a8147007c1544099803e132a049c01f1b21022600f8e3e810b007c80c406f803e0b92031c01f18c1014600f902e808f007c6834031803e15fa013c01f0af2056a012c031004e00e40128439001629444a98581001e02242d587351a02010c37683e3017e26640448d01002a0ac44f380d303863df40da8179029603ec08782c10da63dcc103892e80873e6c20b403180c600a401387c1062629446798a61008e009c528806b0f820c4c031802919e601bc39e850d0e6638bc39a861700a22edc01880d30f32010c0494047804e29443e0831300c600a4679804680df00040de82910b49018e013846f08d200e2028c0010b7a152c2df85a50e6a033423c404780022f42012c02714a20144069804700023fe42d287331c5e1cd43768e8b00021f04189803914a20094427888103e202140f48f6501d500965288001007214a43848bd1079a009455f4047808e2982028c063106a009c01c80630a523a141898a5100a216ac39a86ed001e0f8c04485b10b561cd44cc803101a61c2444083fd22d9018e530802714a2022402885b10b22169439a899917a200c41fe8abe80a328645e48a510e1221e2015c4350051009e01a8013804e01ac01580130fea265477c8a5a8057000400a812900a22c5c3c98a3f13862cbc12c802b19661cd439980c301923a2c4cc86ed0d4a2b8c54c8f9710ba3f04533817d087a058c298806f19ea0c54031406f89e200a408c8643125a2c1a028c129000201443bf899514260afc7158d5910ba3f0439a873f087a05641da89990a7a3fbc04e8191088200a421b86e30d8626b2028c009000200540fe852705662b8c01587350e661cfc74589991c5e1a9429e882b05ae066c121822503ce197c516878b15ca16440bb885d1cde0652021c4410ea210842209055194a1f4c3969129058a425c1dd818901ce010c74b81050e16101c27983cb06c500ae38190f8804f0294379859100e6009c73887351d162efc83b886c804f009c01580a509ca1c1400d8073008a06f439a8999087205e41588093017e052c087860b0b5e26ec0e6404594fe014479b402b8402009e03580a5004e01cc01588df09ce01f2015c0731df221b2013c0a500e6006c035802714fe240c71687351d1600ac0bc874f017e3dbc572402b80d6006c48184e70b2201740cd911b15c9009e38187350dda009c00f832b02f20174039806b09ca13bc01583530132047408183e707d60f9409a8193036e01143ed802908822e1c7308bb6804f04a40fe82d300f605e43a780a309ca13bc1788da71b7e3764013914300dd02960398a0e8057042c01540a381fe1394015c4ef0055028603584e701d502360358c250eb101b680280ea809b003c20b4041837a1cfc29e87331c5e1cd44cc90471c6a03a464f8a0d0022057c04e83b51e9100a60368041009a2fb459080eb14d6028405e8029016627fa014c08d00522fba050cbed011a002c01c89ff03363cdc273806a80db01045f680eb17c2016488a907313fd01060508be1011a01045f6812d0e6a3a2c0058039033601b44ff404192d22fb409687351d1603ac02089fe8143028407581a713fd02864ff8bed025a1cd4745806d86b62b32026c04d17da006c5f789ff00da2b32026cacd13fe2f845f6801b17de0134528819b17d1013600f8be1009a11bc29180a117da006c5f781bd1cee1cd40cd86ed00ba1f0468b81bb1226003c18984ed004a027c494895919f20a2a026cbe101422fb400d8bef001a06f439a8e8b009a27fa050cbed011a002c01c819b00362fbc4ff8be9159900960de87351332184401290ae805b00b40a3408d811a2fb2048c31d00d5023604889fe80a711fc004404d92d203ac020cbdd15990096298804c802709dc0098b2d004a010400083448083010400082770126004c01285c6808309dc01280130002284a012c277002a004c020805301420afc0468c3f013a13c42c880ef0f3a212c0eb8261004902867f7808d8d823e0c715405380820afc13b80150b2216943048cc50e661cfc352853d05ae0ed415f84f1187e056404e853b094e115c0b8817300a609f2020c08d04ee004c15f84ad0b22))) (q (q (ReplayFast.packedGroup 6 0x16040078417006e01544dd40198012003423785230032002400683cd0042244c291846f0ff6406c34a908704820a6200cc4ed011d005600a81210336006c01b4015801213b4075806b09ce0034024846f006e0054004867d1a2e0c4c0cd800108d20874014873519e63a2c809803d0031005601b800901d6007400a802509be21ac77c8bbc804b0054013401f803a25ca00ac0eb002a068400dc1090027144439f80010012004a00cc97101150056006800901d60f344bc87cd033617bc05a8ca68027028410e4009802a0074009801f04ae04b439a8e8b002a003423a80eb0032149401780d70d0600241b5801b005200940338074805f006400f8015000200fc00e807d04d2099c00685b90112180403b83f8804f007403e4025803a25dc7b68a128033005400c812d0e6a3a2c00a801d004a01740cd81cb005d009600f8015003a04b439a800f00020ad40f782b3001a149c12b89991d1611d42c08ae10c02105c05781f300520d6c0cd803303ce0a9c4ce83c5004d007e006801f004a001c292847500c600a42dc8001010a168401883c3025a1cd43768e8b002a007401a843900f61df405f8113197a18545e1403580021ccc71787350c2e3a2c00e81a508922edc503885f018e044a012c00d003e11d400a85b900c6168401883c3004a04b439a8e8b01ad0096006852508ea00a4000812d002a0074012401f803e003423a80630b721684018800d08ea149c00a80290786030c013c001025a00744e780258c2a305200fc015003308040044015801a148c2dc80110b4211d400a8d170cfa023c00c81310c06072400f40198b4202340378287028100560088019007200540d780218002003c09687351d1600e40cd81d3007e05d40654015803200e4250800d0a46004423a8021002a027409940218072066c2dc806b025a1cf428687350c2e3a2c3fe8475035a1b5c07e8027067e3ea4010872706b200a421e80d522522de200cc00d002204b439a8e8b0032095c30187c10336049a00cc011001a148c23a8613053208e414940159d3e119a008c02501d601ac273813e801b034c01a8011002a00940cd800f001a3e1c79b844714c2002c41a4015802200540128a190336003c00681c31f0d00562d88011001e003400a8d3b037a1cd44cc8519127e0ff47b940158022003c000800d1ff23df42d34011803200440968735001e00046808581008600d400a8417024601e429580371d162afc1ad8f6f033602fc14e80470b420d8465580e10c06126c0e48296808f00440268034803303ac0008035002204b439a8015006e00343848d011d16003c00c880f06b62f740cd87cd00f2011c026c51f0de20a7406f8294808f000c09687350dda11b42d08361010a0c4c3018cf9008d00662c085a9082d0056008829d003200a4094812d0e6a1bb400882d3006a00040068037002a066c01c800b00b1005601b812d0e6a3a2c07e835b15ee005455f4019800204b439a8e8b001e00d400680eb003211b4031806b009a00e40cd8037012a1cac5598abf02ae0c640ae8e12809b00d4294800b0c061f9c7428d470139006600780191a0204b43998e2f0e6a3a2c0078581006e025c20b8f5f1efa05842328f028033340409687351d16160400580390336025420b4015825a1cd430b86ed04ee32f46b5865b1471004600080150022003c09687350b02340420b4011802200d40268b350a2e2c240058019162d01360088015025a1cd47458035009a002c01c819b0129013600080d3002a04b439f853d0e6a26647458019109e2afc2418bd080330004069804d003245a48428ad8809b0f244404011802a03ac02680a501a60a840da812d0e7e14f40069039002238d427a897c814b0034026800f1a75013600a812d0e6a3a2c00080eb0b023df402685570b6226047b68a1c813b127474f8050812f25f45ee8aee8033005400681bd0e6a2664745906104b621e400c882280b303ac0cd81a112c23ec44634035806a012600e8418806b00d40248053001a007402bc03715c206f439a89991d1639dc05986ea806b03ac029800d037a1cd4745801d006a283c02acbdd12e5014e000801d182901260048049002a04b439a89991d16007450780b300690126000801d182a343c00a812d1f0601240298029003a16043498b9280a70acc00a812d0e6a2664745800d003a10dc50780570069012600e8b2c806b00745704019803237ba019c527205a089200ec035007e00cc3928049003a2aca024c049001e04b439a8e8b003a11fc02986eb01b9014e09681fb0e6901262da8033025a1cd47458001003a16040248303082e10bc4f6835b034e2362024c033007e1c9402a8033003a01642e1842300522c240298527025a1cfc29e87331c5e1cd44cc8711007e007464f9025141a004405d843d02ce090c2988493070e066c024812080b316d4096873f0a7a1ccc71787351d16007402981fd08fe16045848c9f204a28340088417076a02740ac879702d632640f940558b6a00cc0968f83003a11fc2c08d0f00b2025c2c68055173a100401f812d0e6a1c4462e8317064232bc2c68733003a03440c08265161204b439f853d0e6638bc64f9025141a00441da809d02b21e5c0c34055825a1cd418f833d00a9025e00e8001007e00cc04b8725173d025e00e8001007e04b439a87110066) (ReplayFast.packedGroup 6 0x1804012808b0161000e00e8003000200f400280d3003202442e1825b1902009457e81791ca90016001803d000a007c0448025003a000400c80911902034a002c0030002170c0698019007a0244002802f0022009400e825b00a22bf435f80bf0e9e059c009401199020072002c0030002145400880d3003200f404885c305f217fc039831b000a2bf2009c0630ed20b6a001c0d30052004c0128019006e00c400380030052004c0158c8f00661802018c01300620074237804d010100a600980250032170c069800500520024018801d08de096c04083c50222055432e8699009604e2014c0d30026009400c80290b3602542ff80c5003900a60698013004a0064289802900a60072014c01f000600840698013004a00640088029003a01e483081e30d3200ac02b8e2f0076011c01a8f03112210f415b80cf00ce406c38e403b80ae11b403880930c06019c1c640298022007c00180210026001406980250032144c00682590b2a00ec236859f010641dc40980d90d321a84189802b00e238bc2868e851d6a015402b859f0b8600a407b843d0bd6117429884f5015a41446c3402980ae0cfc1f386d7017200a202ac06b1b120fb405688c5021900ee00f8007002600142898549006a011c00680eb029a06fc01d81031b85004e069805503a2007400580190012004c00f802100b601846ba835902a5018637c8e650371016e237808080ab034c017801d04b6002c03080190012004c00f8055013e09bc7458e650d7e016c037820321c901be00e825b00c2002c00480130a26007c04f826f0d42140434c8f4b0dea015404680210032197c15b8cf5062619f4483843d0e1e13b2030c00b057a0024030820b040e025c50640619f4e080c3a9405d88de01bc628405380a6021c015405388de355c83080870d3201d47a582e303ce07dc369810f00c201dc02e8022806710b42cd801b0056014c02b807d019e043c05b83f30666007401986b309d6008401280451a6600ba019c053003600ac02b80cf06b201f40878055002216dc01990750ba20adc19a8531097e026425980b90002029c3f3403380a601f42af82ee8037006c08a80eb011e006c00e80d304b6009c00c8011092e0004055859b006601ec02990a88067023c019801a811f034c00e85b5001e026c6a58039880239940dc8008803700742da809b01a628a42c387451e96023c2cd801b00fa014c02b810f019e41d480682b70072079c17787270ba23b0485c8332811f026c047802681370054020803f0a8a312204bce870cbd00de01b84af0039025601580a280e3015c038407f9452010400480eb0342230c00e406383ea004a019c00b14520074069825b0b0e004c00880ab00b200641e282eb001a30f450b80468037022c00280d30036107c042401b8116006c0f38033003901360128087003100ce2cd80d30ba601ec01982b700a60bba019c0050ded006e00a8041007e178400d846f0065006e00e803f0082066c2cd80150cca0d64069808b083e17842e985dd0036018c177823300fd006e1ad86990dea166c00d843d05de0adc026401b81aa1024088801a8117177402c8439012e022c01f8015012a199451a86a709da0c3a04ac097087201040fa80148117025c04a851b0002145c008846f0116177421c805901a6010400f8019005e007425e82bd04b6079c32f85f10d6614c4285814304a1025e00c8059012a352c04580210b6602f204ac439004d022e02c80950116007a04ac43d0ba6456a047c01900d23bfa030c06100de01da046c3c50031022e22080208113179400e8049005e005c06940859c8a0072035cd8900d63712040c0750d0501f602b8053005101ae1a3806a80f70fd421d402985ce00a203bc2c7005101d61b5802880df0db4014406786ce00a2031c40d005101861ea802880bb0f5c0144059886e00a202bc3cf00510156136802880a7115401440519d16266405940018002304a026c00101010126000809a800b0004002404780023062022c0011aa9010e0008444808300044e9403f8002262201ec001110500e600085e8806f000469740358002451a018c0011eed00be0008b3a804f00045d04025800221fa010c001180d007e0008c22803b000457a401b8002214200cc001179d005600090588027000408d401180023072006c001151900264c18001806e0004050800d002a0064004800b0072066c73b8abe8003002400c8015001600e40cd800115ee004c1ad400d81a600640048011025a1cd47458015001600e40cd800106b62bdc008812d0e6a00640048e8b002a002c01c819b01fa00fc0d6800d08de068c29380670052066421e87c90a62366c0284009803600640008015001200742e280571829006e00d802900a6007c004801d0b8a2b8459682bd1ad5007e00c81fd0012003427880eb003a2fc43cd8ad9164a281c26f8a411c6a39dc537817f0081006e00a8437003a005400c82b3000200242e28c1515c2034c596821d057a03a409287348033006c00c80010012007400f8a130fbe011200fc01b001200746068021003e006c075801d0bde290439a87af1359008600d8019001203ac00e8995145a018453c84df1ced007e00f801b801a00040048149043a1cd474583cd0336006407580d306b60c6c7b6893e8033000400e8019056a04b439a8e8b01d6)) (q (ReplayFast.packedGroup 4 0x84002800101a61394079400581d6001c2958005055e0064013842f0b0a000c00d801f0b5e106c290851101a6002400e80211c8a230c05f819b02f2004400682c107fe01642014011800a0a74207868f1d0900260698019004a418400e400781a60064013842f0b0a000c00d801f0b5e106c288800917ba0072002c0d3000a0114216800301090016001802f000a007c00d800f01a6007401680d3001e000c46180d3013e0022002c0d3005e17942d780190b0a022c001801d00920014013842f00ca017c288852102ce013c003807e800b007400b806d0011000e00180410006004400c80d301360074017801f0042441400240118006005401f80110a26004c01481ad035e1ff402e80228053000c00a803f00260074069825b0f820c4c00c85c310262bf401280bf02f200aa009c003002200841578027002a00fc04d801f0032170c006859500d2010c069825910262bf401280bf00b200740bc82c102a236ec833810f087a051402b819b019e1ce43e0401181a6000c008801d004e00fc04d801f003200540268021088205e400983e1017e00a41ad819b00560034160874080571f0414e868f081d00a6001802700321a84280811e80270c4c1c087c101aa066c8004011803a000c04d801f0032000c010802f0afa0016003809b002a) (q (ReplayFast.packedGroup 1 0x106c2888521000202cc0694001800e000400e800f0006034c25488c2800f000c00c8585000a0074007800b0b6a00e406940058036007c2d7802701d6) (ReplayFast.packedGroup 0 0x34c00e8019000200942da80030441000600e85b5001e001400c85850006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30425 : (runProg 6 (evenMask 217) (s30425,get4 s30425 0) p30425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have good : Claims4 f s30425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4968 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z5396 u90 90),Z1079,Z1079⟩,⟨Z2310,(R (R (R Z5847 u56 56) u112 112) u120 120),Z2310,Z2310⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7596 u28 28),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5055 u56 56) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1364 u28 28),Z5499,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2561,Z6112,Z2561,Z2561⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5181 u84 84) u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1692 65),(R (R Z5596 u100 100) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6420,Z2735,Z2735⟩,Z3754⟩,⟨⟨(R u1 Z819 1),Z5309,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1930,Z5726,Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4987,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1121,Z1121⟩,⟨(R u62 Z2351 62),(R Z5871 u124 124),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,(R Z7825 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1458,(R Z5520 u93 93),Z1458,Z1458⟩,⟨Z2602,Z6192,Z2602,Z2602⟩,Z3569⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5206 u90 90) u124 124),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1732,(R (R Z5629 u56 56) u120 120),Z1732,Z1732⟩,⟨(R Z2795 u56 56),Z6488,(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3823⟩,⟨⟨Z875,(R (R Z5327 u90 90) u93 93),Z875,Z875⟩,⟨(R Z1976 u104 104),(R (R (R Z5750 u56 56) u120 120) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5009 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5439,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2404,Z5972,Z2404,Z2404⟩,Z3412⟩,⟨⟨Z446,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z446,Z446⟩,⟨Z1566,(R (R (R Z5549 u93 93) u106 106) u124 124),Z1566,Z1566⟩,⟨Z2646,Z6268,Z2646,Z2646⟩,Z3616⟩,⟨⟨Z683,(R Z5234 u93 93),Z683,Z683⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5653 u100 100) u106 106),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2862,(R Z6542 u28 28),Z2862,Z2862⟩,Z3866⟩,⟨⟨(R Z938 u23 23),(R (R Z5345 u90 90) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2054 u56 56),(R (R Z5777 u106 106) u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z3188 62),(R Z7097 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5037 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6024,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3454⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5153 u84 84) u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1646,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1646,Z1646⟩,⟨Z2680,Z6348,Z2680,Z2680⟩,Z3677⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z6612 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4057 u90 90)⟩,⟨⟨Z989,(R (R Z5366 u90 90) u112 112),Z989,Z989⟩,⟨Z2161,(R (R Z5825 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u126 Z3209 126),Z7510,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4973 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1088,Z1088⟩,⟨Z2319,(R (R (R Z5851 u56 56) u112 112) u120 120),Z2319,Z2319⟩,⟨Z3321,(R Z7739 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),(R Z5062 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1372,(R Z5504 u124 124),Z1372,Z1372⟩,⟨Z2572,Z6128,Z2572,Z2572⟩,Z3524⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u65 Z1700 65),(R (R Z5605 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2757,Z6440,Z2757,Z2757⟩,Z3760⟩,⟨⟨(R u1 Z828 1),(R Z5314 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1946,(R Z5734 u112 112),Z1946,Z1946⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4991 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z5423 u93 93),Z1126,Z1126⟩,⟨(R u62 Z2360 62),Z5894,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3357⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1470 u30 30),(R (R Z5532 u93 93) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2611,(R Z6216 u104 104),Z2611,Z2611⟩,Z3575⟩,⟨⟨Z652,Z5214,Z652,Z652⟩,⟨Z1757,(R (R Z5636 u112 112) u124 124),Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z6504,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩,⟨⟨Z882,(R (R Z5332 u90 90) u93 93),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z5762 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6856,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5014 u106 106) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1199,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1199,Z1199⟩,⟨Z2415,Z5980,Z2415,Z2415⟩,Z3422⟩,⟨⟨Z460,(R Z5123 u84 84),Z460,Z460⟩,⟨(R Z1579 u23 23),(R Z5561 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2655,Z6292,Z2655,Z2655⟩,Z3633⟩,⟨⟨Z700,(R (R Z5244 u56 56) u120 120),Z700,Z700⟩,⟨Z1824,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1824,Z1824⟩,⟨(R (R Z2872 u103 103) u120 120),(R Z6558 u28 28),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,Z3875⟩,⟨⟨Z958,(R (R (R Z5349 u56 56) u90 90) u120 120),Z958,Z958⟩,⟨(R u57 Z2093 57),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3197 126),(R Z7178 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4931⟩⟩,⟨⟨⟨Z247,(R Z5041 u112 112),Z247,Z247⟩,⟨(R u121 Z1277 121),Z5484,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3470⟩,⟨⟨(R u76 Z575 76),(R Z5167 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1654,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1654,Z1654⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6360,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3703⟩,⟨⟨Z761,(R (R Z5289 u56 56) u120 120),Z761,Z761⟩,⟨Z1903,(R (R Z5703 u100 100) u124 124),Z1903,Z1903⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4069⟩,⟨⟨Z1032,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1032,Z1032⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5833 u124 124),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3231,(R (R Z7526 u28 28) u104 104),Z3231,Z3231⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4977 u93 93) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1097 u30 30),(R (R Z5406 u90 90) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2332,(R (R Z5857 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3325,(R Z7752 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z336 7),(R Z5068 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5508 u124 124),Z1388,Z1388⟩,⟨Z2581,Z6162,Z2581,Z2581⟩,Z3545⟩,⟨⟨Z609,(R Z5193 u90 90),Z609,Z609⟩,⟨Z1706,(R Z5611 u106 106),Z1706,Z1706⟩,⟨Z2770,Z6452,Z2770,Z2770⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5319 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5739,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4998 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5427 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 Z2367 62),Z5918,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R Z5096 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z5538 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,Z6236,Z2626,Z2626⟩,Z3593⟩,⟨⟨Z659,(R (R Z5219 u56 56) u120 120),Z659,Z659⟩,⟨(R Z1763 u106 106),(R (R Z5644 u56 56) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2825,(R Z6514 u104 104),Z2825,Z2825⟩,Z3854⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5336 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5768 u106 106) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6867,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5019 u106 106) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5457 u112 112),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R Z2426 u43 43),(R Z5992 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3428⟩,⟨⟨(R u76 Z467 76),(R (R Z5138 u84 84) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5565 u93 93),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2661,Z6308,Z2661,Z2661⟩,Z3647⟩,⟨⟨Z704,Z5262,Z704,Z704⟩,⟨Z1831,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3879⟩,⟨⟨Z973,(R (R Z5355 u90 90) u100 100),Z973,Z973⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5787 u56 56) u106 106) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7255 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨Z269,Z5047,Z269,Z269⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5490 u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3491⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5172 u84 84) u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1658,(R (R Z5582 u93 93) u124 124),Z1658,Z1658⟩,⟨Z2719,Z6394,Z2719,Z2719⟩,Z3713⟩,⟨⟨Z778,Z5299,Z778,Z778⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5709 u106 106),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2957 121),Z6652,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4121 u84 84)⟩,⟨⟨(R Z1047 u23 23),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u107 Z2233 107),(R Z5838 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3235 u64 64),Z7586,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨Z2344,(R (R (R Z5866 u56 56) u120 120) u124 124),Z2344,Z2344⟩,⟨Z3333,(R Z7798 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),(R Z5072 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5515 u93 93),Z1392,Z1392⟩,⟨Z2586,Z6176,Z2586,Z2586⟩,Z3563⟩,⟨⟨Z621,(R Z5200 u90 90),Z621,Z621⟩,⟨Z1723,(R (R Z5615 u106 106) u124 124),Z1723,Z1723⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3789⟩,⟨⟨Z859,(R Z5323 u90 90),Z859,Z859⟩,⟨(R Z1972 u104 104),(R (R Z5744 u56 56) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3055 121),Z6816,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4577 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5002 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5432,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u126 Z2394 126),Z5956,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R Z5107 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R (R Z5544 u93 93) u106 106) u112 112),Z1554,Z1554⟩,⟨Z2637,Z6252,Z2637,Z2637⟩,Z3611⟩,⟨⟨(R Z677 u30 30),(R Z5227 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1788,Z5649,Z1788,Z1788⟩,⟨Z2842,Z6528,Z2842,Z2842⟩,Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5340 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2041,(R (R (R Z5772 u106 106) u112 112) u124 124),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5033 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5466 u106 106) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2458,Z6008,Z2458,Z2458⟩,Z3446⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5147 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z6332 u104 104),Z2668,Z2668⟩,Z3663⟩,⟨⟨(R u7 Z714 7),(R Z5269 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R (R Z5689 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z6584 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3883⟩,⟨⟨Z980,(R (R (R Z5361 u90 90) u100 100) u124 124),Z980,Z980⟩,⟨Z2141,(R (R (R Z5820 u56 56) u112 112) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3205 126),(R Z7451 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨Z292,(R (R Z5051 u56 56) u120 120),Z292,Z292⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R u121 Z2548 121),Z6092,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3501⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1668 1),(R (R Z5586 u93 93) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2726,Z6408,Z2726,Z2726⟩,Z3737⟩,⟨⟨(R u76 Z796 76),(R (R Z5304 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1924,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6680 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u87 Z1062 87),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z2300,(R Z5842 u112 112),Z2300,Z2300⟩,⟨Z3259,(R Z7591 u28 28),Z3259,Z3259⟩,(R (R Z4963 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4969 u93 93) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1080,(R (R Z5397 u90 90) u112 112),Z1080,Z1080⟩,⟨Z2313,(R (R Z5848 u112 112) u124 124),Z2313,Z2313⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5056 u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1365 u28 28),(R (R Z5500 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2563,Z6116,Z2563,Z2563⟩,Z3519⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5182 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u65 Z1694 65),(R Z5598 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,Z6424,Z2740,Z2740⟩,Z3756⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1931,(R (R Z5729 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6710,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4988 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,(R (R Z5417 u90 90) u124 124),Z1123,Z1123⟩,⟨(R u62 Z2354 62),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,(R Z7834 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z387,(R (R Z5080 u84 84) u90 90),Z387,Z387⟩,⟨Z1459,(R (R Z5528 u93 93) u100 100),Z1459,Z1459⟩,⟨Z2607,Z6200,Z2607,Z2607⟩,Z3570⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5207 u90 90),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1735,Z5631,Z1735,Z1735⟩,⟨(R u126 Z2803 126),Z6492,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩,⟨⟨Z877,(R (R (R Z5328 u90 90) u93 93) u100 100),Z877,Z877⟩,⟨(R u7 Z1981 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5010 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R (R Z5440 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2405,Z5974,Z2405,Z2405⟩,Z3413⟩,⟨⟨Z450,(R (R Z5114 u84 84) u93 93),Z450,Z450⟩,⟨Z1569,(R (R Z5550 u93 93) u106 106),Z1569,Z1569⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,Z3618⟩,⟨⟨Z684,(R Z5237 u106 106),Z684,Z684⟩,⟨Z1819,(R Z5655 u100 100),Z1819,Z1819⟩,⟨(R u87 Z2864 87),(R Z6548 u28 28),(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z3868⟩,⟨⟨(R Z940 u23 23),(R Z5346 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2083,(R Z5778 u106 106),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z7106,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5038 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5472 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6028,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3456⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1649,(R (R Z5575 u93 93) u124 124),Z1649,Z1649⟩,⟨Z2681,Z6352,Z2681,Z2681⟩,Z3689⟩,⟨⟨(R u7 Z723 7),(R Z5276 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R (R Z5700 u100 100) u124 124),Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6620,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z992 u28 28),(R Z5367 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2162 u44 44),Z5828,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3210 126),(R Z7512 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4974 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1089,(R (R Z5402 u90 90) u112 112),Z1089,Z1089⟩,⟨Z2320,(R (R Z5852 u112 112) u124 124),Z2320,Z2320⟩,⟨Z3322,(R (R Z7743 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5063 u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z5505,Z1373,Z1373⟩,⟨Z2573,Z6136,Z2573,Z2573⟩,Z3525⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5189 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u65 Z1701 65),(R Z5606 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2766,Z6442,Z2766,Z2766⟩,Z3762⟩,⟨⟨(R u1 Z830 1),(R (R Z5315 u90 90) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1949,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1949,Z1949⟩,⟨Z3018,Z6757,Z3018,Z3018⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4995 u100 100) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5424 u93 93) u112 112),Z1127,Z1127⟩,⟨(R u62 Z2362 62),Z5898,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R Z5087 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R Z5534 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2612,Z6224,Z2612,Z2612⟩,Z3579⟩,⟨⟨Z653,(R Z5215 u112 112),Z653,Z653⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5637 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u126 Z2816 126),Z6506,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩,⟨⟨Z887,(R (R (R Z5333 u90 90) u93 93) u112 112),Z887,Z887⟩,⟨(R u7 Z1990 7),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6858 u104 104),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5015 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u23 23),(R (R Z5452 u100 100) u124 124),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2417,Z5984,Z2417,Z2417⟩,Z3424⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1586,(R Z5562 u93 93),Z1586,Z1586⟩,⟨Z2656,Z6296,Z2656,Z2656⟩,Z3642⟩,⟨⟨Z701,(R (R (R Z5255 u56 56) u100 100) u120 120),Z701,Z701⟩,⟨Z1825,(R (R Z5664 u100 100) u106 106),Z1825,Z1825⟩,⟨(R u57 Z2938 57),(R Z6560 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩,⟨⟨(R u87 Z961 87),(R (R Z5350 u90 90) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2100 57),(R (R Z5784 u106 106) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),Z7200,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4933⟩⟩,⟨⟨⟨Z259,Z5042,Z259,Z259⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5485 u56 56) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3471⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5168 u84 84),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1655,(R (R Z5579 u93 93) u124 124),Z1655,Z1655⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6364 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3707⟩,⟨⟨Z768,(R Z5292 u112 112),Z768,Z768⟩,⟨Z1905,(R Z5704 u100 100),Z1905,Z1905⟩,⟨(R u121 Z2954 121),(R Z6636 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4097⟩,⟨⟨Z1041,(R (R Z5371 u90 90) u124 124),Z1041,Z1041⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5834,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7529 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4978 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R Z5407 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2336,(R (R (R Z5860 u56 56) u120 120) u124 124),Z2336,Z2336⟩,⟨Z3326,(R (R Z7761 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z5069 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R (R Z5511 u93 93) u106 106),Z1389,Z1389⟩,⟨Z2582,Z6164,Z2582,Z2582⟩,Z3546⟩,⟨⟨Z615,(R (R Z5196 u90 90) u100 100),Z615,Z615⟩,⟨Z1712,(R Z5612 u106 106),Z1712,Z1712⟩,⟨Z2772,(R Z6456 u28 28),Z2772,Z2772⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R (R Z5320 u90 90) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1959,(R (R Z5740 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u57 Z3029 57),Z6804,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4445⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 Z2368 62),Z5930,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3376⟩,⟨⟨(R u65 Z421 65),(R Z5097 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2631,Z6240,Z2631,Z2631⟩,Z3595⟩,⟨⟨Z663,Z5221,Z663,Z663⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5645 u124 124),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2836,(R Z6516 u104 104),Z2836,Z2836⟩,Z3858⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6876 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5020 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1210 87),(R (R Z5461 u56 56) u120 120),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2427 u43 43),Z5996,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3430⟩,⟨⟨(R u76 Z477 76),(R (R Z5141 u84 84) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1606,(R (R Z5566 u93 93) u112 112),Z1606,Z1606⟩,⟨Z2663,(R Z6310 u28 28),Z2663,Z2663⟩,Z3649⟩,⟨⟨(R u7 Z707 7),Z5264,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R Z5681 u100 100),Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z6572,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3880⟩,⟨⟨Z974,(R (R (R Z5356 u90 90) u100 100) u112 112),Z974,Z974⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5788 u106 106) u124 124),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5048 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1312 u28 28),(R (R (R Z5491 u56 56) u112 112) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2542 121),Z6060,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3493⟩,⟨⟨(R u76 Z580 76),(R (R Z5173 u84 84) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1659,(R Z5583 u93 93),Z1659,Z1659⟩,⟨Z2722,Z6400,Z2722,Z2722⟩,Z3715⟩,⟨⟨(R Z779 u12 12),(R (R Z5300 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5710 u106 106) u112 112),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2958 121),(R Z6656 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5376 u90 90) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u107 Z2241 107),(R Z5839 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3245,(R Z7588 u28 28),Z3245,Z3245⟩,(R Z4959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4984 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5413 u90 90) u124 124),Z1108,Z1108⟩,⟨Z2346,(R (R Z5867 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3337,Z7801,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5073 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5517 u93 93),Z1393,Z1393⟩,⟨Z2589,Z6180,Z2589,Z2589⟩,Z3564⟩,⟨⟨Z623,(R (R Z5201 u90 90) u112 112),Z623,Z623⟩,⟨Z1724,(R Z5616 u106 106),Z1724,Z1724⟩,⟨(R u62 Z2789 62),(R Z6476 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3803⟩,⟨⟨Z864,(R (R (R Z5324 u56 56) u90 90) u120 120),Z864,Z864⟩,⟨(R Z1973 u104 104),Z5746,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5005 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5433 u106 106),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5960,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,(R (R Z5545 u93 93) u106 106),Z1556,Z1556⟩,⟨Z2642,(R Z6256 u28 28),Z2642,Z2642⟩,Z3613⟩,⟨⟨(R Z678 u30 30),(R (R Z5228 u93 93) u112 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1790 u43 43),(R (R (R Z5650 u56 56) u120 120) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6532,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3862⟩,⟨⟨Z917,(R Z5341 u90 90),Z917,Z917⟩,⟨Z2048,(R (R Z5773 u106 106) u112 112),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6980,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5034 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5467 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2463,(R Z6012 u104 104),Z2463,Z2463⟩,Z3447⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5149 u84 84) u106 106),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5570 u93 93) u112 112) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2670,Z6340,Z2670,Z2670⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5270 u106 106) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6592,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3885⟩,⟨⟨Z982,(R (R Z5362 u90 90) u100 100),Z982,Z982⟩,⟨Z2154,(R (R Z5821 u112 112) u124 124),Z2154,Z2154⟩,⟨(R u126 Z3206 126),Z7490,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4944 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5052 u124 124),Z293,Z293⟩,⟨Z1358,Z5495,Z1358,Z1358⟩,⟨(R u121 Z2550 121),Z6100,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3503⟩,⟨⟨(R u76 Z584 76),(R (R Z5177 u84 84) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),(R (R Z5591 u100 100) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2729,(R Z6410 u28 28),Z2729,Z2729⟩,Z3739⟩,⟨⟨Z811,Z5306,Z811,Z811⟩,⟨Z1925,(R (R Z5715 u106 106) u124 124),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z6682 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4285 u90 90) u112 112)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5381 u90 90) u106 106),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2302,(R (R (R Z5844 u56 56) u112 112) u120 120),Z2302,Z2302⟩,⟨Z3260,(R (R Z7592 u28 28) u104 104),Z3260,Z3260⟩,(R Z4964 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4971 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R (R Z5398 u90 90) u112 112),Z1082,Z1082⟩,⟨Z2316,(R Z5849 u112 112),Z2316,Z2316⟩,⟨Z3319,(R Z7695 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5057 u84 84) u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1366 u28 28),Z5502,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2566,Z6120,Z2566,Z2566⟩,Z3521⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1695 65),(R Z5601 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2741,Z6428,Z2741,Z2741⟩,Z3757⟩,⟨⟨(R u1 Z823 1),(R (R Z5311 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6712,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4989 u124 124),Z35,Z35⟩,⟨Z1124,(R Z5420 u93 93),Z1124,Z1124⟩,⟨(R u62 Z2356 62),Z5882,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,(R Z7846 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1461,Z1461⟩,⟨Z2608,Z6208,Z2608,Z2608⟩,Z3572⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5210 u100 100),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1736,(R Z5632 u112 112),Z1736,Z1736⟩,⟨(R u126 Z2806 126),(R Z6496 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3825⟩,⟨⟨Z878,(R (R Z5329 u90 90) u93 93),Z878,Z878⟩,⟨(R u7 Z1984 7),(R Z5752 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6843 u28 28) u104 104),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R (R Z4723 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5441 u124 124),Z1193,Z1193⟩,⟨Z2409,Z5976,Z2409,Z2409⟩,Z3415⟩,⟨⟨Z457,(R (R Z5117 u84 84) u106 106),Z457,Z457⟩,⟨Z1572,(R (R Z5559 u93 93) u112 112),Z1572,Z1572⟩,⟨Z2649,(R Z6276 u104 104),Z2649,Z2649⟩,Z3619⟩,⟨⟨Z689,(R Z5240 u112 112),Z689,Z689⟩,⟨Z1821,(R (R Z5656 u100 100) u112 112),Z1821,Z1821⟩,⟨(R u87 Z2866 87),(R (R Z6550 u28 28) u104 104),(R u87 Z2866 87),(R u87 Z2866 87)⟩,Z3873⟩,⟨⟨(R Z942 u23 23),(R Z5347 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u57 Z2089 57),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7130 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5481 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,Z3458⟩,⟨⟨(R u76 Z573 76),(R (R Z5156 u84 84) u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1652,(R Z5576 u93 93),Z1652,Z1652⟩,⟨Z2682,Z6356,Z2682,Z2682⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R Z5285 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z5701 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6622,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4065 u93 93)⟩,⟨⟨(R Z996 u28 28),(R Z5368 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5829 u56 56) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩,(R (R Z4950 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4975 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1092,(R Z5404 u90 90),Z1092,Z1092⟩,⟨Z2323,(R (R Z5854 u56 56) u120 120),Z2323,Z2323⟩,⟨Z3323,(R Z7746 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5066 u84 84) u112 112),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1378,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1378,Z1378⟩,⟨Z2576,(R Z6152 u104 104),Z2576,Z2576⟩,Z3528⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1703 65),(R Z5609 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2767,Z6444,Z2767,Z2767⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5316 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1950,(R (R Z5736 u112 112) u124 124),Z1950,Z1950⟩,⟨(R u57 Z3019 57),Z6793,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4996 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z5425 u93 93),Z1128,Z1128⟩,⟨(R u62 Z2364 62),Z5906,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3372⟩,⟨⟨(R u1 Z402 1),(R (R Z5090 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1472 u30 30),(R (R Z5535 u93 93) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,Z3589⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5640 u56 56) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u126 Z2818 126),Z6508,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩,⟨⟨Z897,(R (R Z5334 u90 90) u93 93),Z897,Z897⟩,⟨(R u7 Z1992 7),(R (R Z5766 u106 106) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3124,Z6861,Z3124,Z3124⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5017 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5454 u106 106),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z2423 u43 43),Z5986,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3425⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u87 Z1588 87),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2659,Z6300,Z2659,Z2659⟩,Z3644⟩,⟨⟨Z702,(R Z5258 u106 106),Z702,Z702⟩,⟨Z1828,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R Z6562 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3877⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5351 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2105 u43 43),(R Z5785 u106 106),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3199 126),(R Z7217 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5044 u56 56) u120 120),Z267,Z267⟩,⟨Z1296,Z5487,Z1296,Z1296⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3472⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1656,(R Z5580 u93 93),Z1656,Z1656⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6368,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,Z3708⟩,⟨⟨Z772,(R (R (R Z5295 u56 56) u112 112) u120 120),Z772,Z772⟩,⟨Z1914,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z6644,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4115 u124 124)⟩,⟨⟨(R Z1044 u23 23),(R Z5372 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7568 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4980,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2339,(R (R Z5861 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3328,(R Z7766 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z5513 u93 93),Z1390,Z1390⟩,⟨Z2584,Z6168,Z2584,Z2584⟩,Z3548⟩,⟨⟨Z618,(R Z5197 u90 90),Z618,Z618⟩,⟨Z1714,(R Z5613 u106 106),Z1714,Z1714⟩,⟨(R u62 Z2777 62),Z6460,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩,⟨⟨(R u65 Z854 65),(R Z5321 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1960,(R Z5741 u124 124),Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z6807,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4455⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5000 u100 100) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5429 u93 93) u124 124),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u126 Z2382 126),Z5942,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5540 u93 93) u124 124),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,Z3596⟩,⟨⟨(R Z675 u30 30),(R Z5224 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1765,(R (R Z5647 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2837,Z6524,Z2837,Z2837⟩,Z3859⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5338 u90 90) u93 93) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5770 u106 106) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6881,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5029 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5463,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2439 107),Z6000,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3443⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5142 u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1614,(R (R Z5567 u93 93) u112 112),Z1614,Z1614⟩,⟨Z2665,Z6316,Z2665,Z2665⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R (R Z5265 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1837,Z1837⟩,⟨(R u57 Z2943 57),Z6576,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3881⟩,⟨⟨Z976,(R (R Z5357 u90 90) u100 100),Z976,Z976⟩,⟨(R u121 Z2126 121),(R Z5817 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R Z7359 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨Z290,(R Z5049 u124 124),Z290,Z290⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5492 u112 112) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),Z6068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5174 u84 84) u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2723,Z6404,Z2723,Z2723⟩,Z3733⟩,⟨⟨(R Z780 u12 12),(R Z5301 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1922 u69 69),(R Z5711 u106 106),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4149 u84 84) u106 106)⟩,⟨⟨(R u87 Z1053 87),(R (R Z5377 u90 90) u106 106),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2295,(R (R (R Z5840 u56 56) u112 112) u120 120),Z2295,Z2295⟩,⟨Z3254,(R Z7589 u28 28),Z3254,Z3254⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5414 u90 90),Z1114,Z1114⟩,⟨Z2347,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2347,Z2347⟩,⟨Z3339,(R Z7810 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2590,Z6184,Z2590,Z2590⟩,Z3566⟩,⟨⟨Z625,(R Z5204 u90 90),Z625,Z625⟩,⟨Z1726,(R Z5625 u112 112),Z1726,Z1726⟩,⟨(R u62 Z2790 62),Z6484,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3806⟩,⟨⟨Z866,(R (R Z5325 u90 90) u124 124),Z866,Z866⟩,⟨(R Z1974 u104 104),(R (R Z5747 u56 56) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3057 121),Z6837,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5435,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,Z3388⟩,⟨⟨Z436,(R (R Z5109 u84 84) u93 93),Z436,Z436⟩,⟨Z1557,(R (R Z5547 u93 93) u106 106),Z1557,Z1557⟩,⟨Z2644,Z6260,Z2644,Z2644⟩,Z3614⟩,⟨⟨Z679,(R Z5231 u93 93),Z679,Z679⟩,⟨(R Z1791 u43 43),(R (R Z5651 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6536 u28 28),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3863⟩,⟨⟨Z919,(R (R Z5342 u90 90) u106 106),Z919,Z919⟩,⟨Z2052,(R Z5774 u106 106),Z2052,Z2052⟩,⟨(R u62 Z3181 62),Z6990,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨Z164,Z5035,Z164,Z164⟩,⟨(R u57 Z1244 57),(R Z5468 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6020,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3451⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5150 u84 84) u106 106) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,(R (R Z5571 u93 93) u112 112),Z1637,Z1637⟩,⟨Z2674,Z6342,Z2674,Z2674⟩,Z3672⟩,⟨⟨(R u7 Z719 7),(R Z5271 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,(R (R Z5692 u100 100) u112 112),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6596,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3886⟩,⟨⟨Z983,(R (R Z5363 u90 90) u106 106),Z983,Z983⟩,⟨(R Z2157 u44 44),(R Z5822 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3207 126),(R Z7491 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5053,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1362 u28 28),(R (R Z5496 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2551 121),Z6104,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3505⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5178 u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u1 Z1674 1),(R Z5594 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2731,(R Z6412 u28 28),Z2731,Z2731⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R (R Z5307 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1927,(R Z5716 u106 106),Z1927,Z1927⟩,⟨(R u121 Z2963 121),(R Z6688 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4287 u90 90) u112 112)⟩,⟨⟨Z1076,(R (R Z5390 u90 90) u112 112),Z1076,Z1076⟩,⟨Z2304,(R (R Z5845 u112 112) u124 124),Z2304,Z2304⟩,⟨Z3263,(R Z7594 u28 28),Z3263,Z3263⟩,Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4972 u93 93) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1083,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1083,Z1083⟩,⟨Z2318,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z2318,Z2318⟩,⟨Z3320,(R Z7733 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z304 7),(R Z5058 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,(R (R Z5503 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2567,Z6124,Z2567,Z2567⟩,Z3522⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5186 u84 84),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,(R Z6432 u104 104),Z2744,Z2744⟩,Z3759⟩,⟨⟨(R u1 Z825 1),(R (R Z5313 u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1940,(R Z5732 u112 112),Z1940,Z1940⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6736,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R Z5421 u93 93) u106 106),Z1125,Z1125⟩,⟨(R u62 Z2358 62),Z5890,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3355⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2610,Z6212,Z2610,Z2610⟩,Z3574⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5212 u106 106),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1744,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1744,Z1744⟩,⟨(R u126 Z2807 126),Z6500,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩,⟨⟨Z879,(R (R (R Z5330 u90 90) u93 93) u106 106),Z879,Z879⟩,⟨(R u7 Z1986 7),(R (R Z5761 u106 106) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6846 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5013 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,(R Z5449 u100 100),Z1196,Z1196⟩,⟨Z2411,Z5978,Z2411,Z2411⟩,Z3417⟩,⟨⟨Z459,(R (R Z5120 u84 84) u112 112),Z459,Z459⟩,⟨(R Z1574 u23 23),(R Z5560 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2651,Z6284,Z2651,Z2651⟩,Z3620⟩,⟨⟨Z699,Z5243,Z699,Z699⟩,⟨Z1822,(R Z5657 u100 100),Z1822,Z1822⟩,⟨(R u87 Z2869 87),(R (R Z6552 u28 28) u104 104),(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z3874⟩,⟨⟨(R Z943 u23 23),(R Z5348 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2091 57),(R (R Z5781 u106 106) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),(R Z7135 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5040 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3469⟩,⟨⟨(R u76 Z574 76),(R (R Z5165 u84 84) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1653,(R Z5577 u93 93),Z1653,Z1653⟩,⟨Z2686,Z6358,Z2686,Z2686⟩,Z3696⟩,⟨⟨Z758,Z5288,Z758,Z758⟩,⟨Z1902,(R (R (R Z5702 u56 56) u100 100) u120 120),Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z6628,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4067 u93 93)⟩,⟨⟨Z1023,(R Z5369 u90 90),Z1023,Z1023⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5832 u56 56) u120 120),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3229,(R Z7522 u28 28),Z3229,Z3229⟩,(R Z4951 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨Z2326,Z5856,Z2326,Z2326⟩,⟨Z3324,(R (R Z7749 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z335 7),(R Z5067 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R Z5507 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2579,Z6160,Z2579,Z2579⟩,Z3531⟩,⟨⟨Z599,(R (R (R Z5191 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5610 u106 106) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2769,Z6448,Z2769,Z2769⟩,Z3764⟩,⟨⟨(R u65 Z843 65),(R (R Z5317 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,(R Z5737 u112 112),Z1955,Z1955⟩,⟨(R u57 Z3020 57),Z6795,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4409 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4997 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5426 u93 93),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u62 Z2365 62),(R Z5914 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3373⟩,⟨⟨(R u1 Z405 1),(R (R Z5092 u84 84) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R Z5536 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,Z6232,Z2623,Z2623⟩,Z3591⟩,⟨⟨Z657,Z5218,Z657,Z657⟩,⟨(R (R Z1762 u100 100) u106 106),Z5642,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2821 u120 120),Z6512,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3840⟩,⟨⟨Z909,(R (R Z5335 u90 90) u93 93),Z909,Z909⟩,⟨(R u7 Z1993 7),(R Z5767 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5456,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2425,Z5988,Z2425,Z2425⟩,Z3427⟩,⟨⟨(R Z463 u12 12),(R (R (R Z5136 u84 84) u100 100) u124 124),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u87 Z1597 87),(R (R Z5564 u93 93) u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2660,Z6304,Z2660,Z2660⟩,Z3645⟩,⟨⟨Z703,(R Z5261 u112 112),Z703,Z703⟩,⟨Z1830,(R (R Z5666 u100 100) u106 106),Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R Z6563 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3878⟩,⟨⟨Z971,(R (R Z5352 u90 90) u100 100),Z971,Z971⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7254 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨Z268,Z5046,Z268,Z268⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5488 u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),Z6052,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3475⟩,⟨⟨(R u76 Z578 76),(R Z5171 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1657,(R (R (R Z5581 u56 56) u93 93) u120 120),Z1657,Z1657⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6392,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,Z3710⟩,⟨⟨Z774,(R Z5297 u112 112),Z774,Z774⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),Z6646,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4119⟩,⟨⟨(R Z1046 u23 23),(R (R Z5374 u90 90) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u107 Z2230 107),(R (R Z5836 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),(R Z7578 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4956 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4981 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5410 u90 90) u124 124),Z1103,Z1103⟩,⟨Z2342,(R (R Z5863 u56 56) u120 120),Z2342,Z2342⟩,⟨Z3331,(R Z7768 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5071 u84 84) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R (R Z5514 u93 93) u112 112),Z1391,Z1391⟩,⟨Z2585,Z6172,Z2585,Z2585⟩,Z3550⟩,⟨⟨Z620,(R (R Z5198 u90 90) u106 106),Z620,Z620⟩,⟨Z1720,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1720,Z1720⟩,⟨(R u62 Z2780 62),Z6468,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩,⟨⟨(R u65 Z856 65),(R Z5322 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1971 u104 104),Z5742,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5001 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5430 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u126 Z2384 126),Z5947,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5105 u84 84) u93 93) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5543 u93 93) u106 106),Z1553,Z1553⟩,⟨Z2635,Z6248,Z2635,Z2635⟩,Z3610⟩,⟨⟨(R Z676 u30 30),(R (R Z5225 u93 93) u106 106),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1787 u43 43),(R Z5648 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2839,Z6526,Z2839,Z2839⟩,Z3860⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5339 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2035,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6957,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z141,Z5032,Z141,Z141⟩,⟨Z1235,(R Z5465 u106 106),Z1235,Z1235⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6004,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3445⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6328,Z2666,Z2666⟩,Z3656⟩,⟨⟨(R u7 Z713 7),Z5267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1839 u44 44),(R (R Z5687 u100 100) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2944 57),Z6580,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3882⟩,⟨⟨Z977,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z977,Z977⟩,⟨(R u121 Z2128 121),(R Z5818 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨Z291,Z5050,Z291,Z291⟩,⟨Z1341,(R Z5493 u112 112),Z1341,Z1341⟩,⟨(R u121 Z2547 121),(R Z6084 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3500⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u1 Z1666 1),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2725,Z6406,Z2725,Z2725⟩,Z3735⟩,⟨⟨(R Z783 u12 12),Z5302,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5713 u106 106),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨Z1056,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z1056,Z1056⟩,⟨Z2299,(R (R Z5841 u112 112) u124 124),Z2299,Z2299⟩,⟨Z3258,(R Z7590 u28 28),Z3258,Z3258⟩,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z1119,Z1119⟩,⟨Z2348,(R (R Z5870 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3341,Z7815,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5077 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5519 u93 93) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2596,Z6188,Z2596,Z2596⟩,Z3568⟩,⟨⟨Z632,(R (R (R Z5205 u56 56) u90 90) u120 120),Z632,Z632⟩,⟨Z1729,Z5628,Z1729,Z1729⟩,⟨(R u62 Z2792 62),Z6486,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3813⟩,⟨⟨Z873,(R Z5326 u90 90),Z873,Z873⟩,⟨Z1975,Z5749,Z1975,Z1975⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5007,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5437,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2403,Z5968,Z2403,Z2403⟩,Z3390⟩,⟨⟨Z440,(R (R Z5111 u84 84) u93 93),Z440,Z440⟩,⟨Z1560,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z1560,Z1560⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,Z3615⟩,⟨⟨Z680,(R (R (R Z5232 u56 56) u93 93) u120 120),Z680,Z680⟩,⟨(R u107 Z1805 107),(R Z5652 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6538 u28 28),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3864⟩,⟨⟨Z926,(R Z5344 u90 90),Z926,Z926⟩,⟨(R Z2053 u56 56),(R (R (R Z5776 u56 56) u106 106) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3182 62),(R Z6999 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5036 u112 112),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u57 Z1245 57),(R Z5469 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6022,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3452⟩,⟨⟨(R u76 Z522 76),(R (R Z5151 u84 84) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1638,(R Z5573 u93 93),Z1638,Z1638⟩,⟨Z2675,Z6344,Z2675,Z2675⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R Z5273 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z6600,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4049 u84 84)⟩,⟨⟨Z986,(R Z5365 u90 90),Z986,Z986⟩,⟨(R Z2159 u44 44),Z5824,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3208 126),Z7499,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5054 u56 56) u120 120) u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),Z5498,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,Z6108,Z2560,Z2560⟩,Z3512⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,Z6416,Z2732,Z2732⟩,Z3752⟩,⟨⟨(R u1 Z817 1),(R Z5308 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5725 u112 112),Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z6704,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4289 u90 90)⟩,⟨⟨Z1077,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1077,Z1077⟩,⟨Z2308,(R Z5846 u112 112),Z2308,Z2308⟩,⟨(R u126 Z3294 126),(R Z7595 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4966 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30425 ok30425)
