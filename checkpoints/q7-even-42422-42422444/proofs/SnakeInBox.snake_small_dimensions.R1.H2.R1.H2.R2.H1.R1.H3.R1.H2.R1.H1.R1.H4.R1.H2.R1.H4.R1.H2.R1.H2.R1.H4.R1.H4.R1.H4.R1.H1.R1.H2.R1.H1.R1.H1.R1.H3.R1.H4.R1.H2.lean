import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34887 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 9150548916650155622428) (lf 2214846491) (lf 2214846491)) (node (lf 4094124061) (lf 8191210127429340741640) (lf 4094124061) (lf 4094124061)) (lf 6376087639)) (node (node (lf 614411) (lf 864774700399067160) (lf 614411) (lf 614411)) (node (lf 11476983971) (lf 8486322028001467220020) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 8191246163922941165590) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 197919610052710)) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 59926672416811) (lf 8265096208204882935862) (lf 59926672416811) (lf 59926672416811)) (lf 101553901350691461298487312) (lf 958517)) (node (node (lf 1677910025) (lf 136349643374616) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3375389))) (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 14966579355) (lf 7527091331768779194412) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 7969660049559096819724) (lf 105015911309487) (lf 105015911309487)) (lf 53332690018337)) (node (node (lf 7527046286980775231620) (lf 954848891969896476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482917) (lf 116560312827956) (lf 1482917) (lf 1482917)) (node (lf 13893214411) (lf 7969930278730879074340) (lf 13893214411) (lf 13893214411)) (lf 15973564586)) (node (node (lf 46732801155093) (lf 7084252369413516525592) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 6107603027) (lf 1117028512710705334)) (node (node (lf 88520954912905) (lf 6862963500321660567580) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 8043735291414593568844) (lf 1499191) (lf 1499191)) (lf 12691792317210438565912) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 87046201075363972785569808) (lf 8855301941074556616748) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11806208975238779502624) (lf 8191327223218675843084) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123709622460577)) (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (node (lf 15503646887) (lf 8855392017465150701620) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 8560289153779092930622) (lf 112713566560397) (lf 112713566560397)) (lf 16040911023)) (node (node (lf 7822230220957885309074) (lf 7527082313574408159256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 131954281152576) (lf 12819226791) (lf 12819226791)) (lf 12544308436063486509076) (lf 210014103650366)) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220062870) (lf 9150566961834990714964) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1117015867454570648) (lf 3227961))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 7084274890716363292816) (lf 8043735273822407524396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161600707) (lf 7674755343157132083220) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798886)) (node (node (lf 5435957257) (lf 1008911876090232839) (lf 5435957257) (lf 5435957257)) (node (lf 127554490237064) (lf 7822284278442500816950) (lf 127554490237064) (lf 127554490237064)) (lf 14027448523) (lf 132506789224625)) (node (node (lf 100615985504407) (lf 7822257240352062128152) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 8855401031261475225664) (lf 11879686289) (lf 11879686289)) (lf 103367511432038939215151174) (lf 3211535)) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 9150621008329054142554) (lf 34638576050203) (lf 34638576050203)) (lf 1794205) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 8855446047466539712540) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 5534689831825006821388) (lf 4094074925) (lf 4094074925)) (lf 123710025162959)) (node (node (lf 1663115) (lf 963853892201398296) (lf 1663115) (lf 1663115)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 6272613645666841002010) (lf 127008023044291) (lf 127008023044291)) (lf 16175145191)) (node (node (lf 10403094675) (lf 1080980467862077524) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238057828838834188) (lf 9150566945342316298294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132506252353743) (lf 8121147479)) (node (node (lf 1677893641) (lf 8486457120597125791768) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 9076798001593970114710) (lf 3522845))) (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 9150404810258172526636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 7969669056758351577100) (lf 864796144299327646) (lf 864796144299327646)) (lf 1585320401457315872)) (node (node (lf 647185) (lf 819754097288069172) (lf 647185) (lf 647185)) (node (lf 12148056197) (lf 126455917625396) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 8191246172719034187814) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999)) (node (node (lf 99516339626131) (lf 8855139800492854706200) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8855355991966666555450) (lf 4228243499) (lf 4228243499)) (lf 14698586323) (lf 136905775456473)) (node (node (lf 720660063086346376) (lf 7822194192156302082076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 8855401037858544992332) (lf 34638307581975) (lf 34638307581975)) (lf 119311441764505) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 117659287601196) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953567392) (lf 8191029990041315360788) (lf 12953567392) (lf 12953567392)) (lf 1900708)) (node (node (lf 1302663) (lf 963870384875814966) (lf 1302663) (lf 1302663)) (node (lf 11879637157) (lf 8486466143189543338036) (lf 11879637157) (lf 11879637157)) (node (lf 936861435992506508) (lf 8781650087062056714310) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856913457)) (node (node (lf 1237015) (lf 8855247886883911794712) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 8265060184905422045248) (lf 62126769446957) (lf 62126769446957)) (lf 14564368581) (lf 3318163)) (node (node (lf 120409073885339) (lf 100066027552796) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362526745) (lf 8486484176279750525014) (lf 4362526745) (lf 4362526745)) (lf 1558297154224275530) (lf 3391803))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624741008) (lf 9150548925446248644652) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758931139) (lf 8781695095570539806740) (lf 13758931139) (lf 13758931139)) (lf 128108608413863)) (node (node (lf 9731940489) (lf 13690830855) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 8855301946572114755638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13893198023) (lf 1085498367650955440)) (node (node (lf 118209782210711) (lf 7822284261949826400280) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460881) (lf 9150620994035402981440) (lf 12953460881) (lf 12953460881)) (lf 135804653084887) (lf 3326223)) (node (node (lf 10478020865789331144716) (lf 131951865233436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276715) (lf 5534689829625983565832) (lf 105015911276715) (lf 105015911276715)) (lf 1745101) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 4362592315) (lf 6124985642184786214924) (lf 4362592315) (lf 4362592315)) (lf 1008928926708973774)) (node (node (lf 112711552868493) (lf 1008889885857349643) (lf 112711552868493) (lf 112711552868493)) (node (lf 1315079680977813508) (lf 7527136372163099492404) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1035945575395639430) (lf 7010510430214329516058) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712081641)) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 97318390243469) (lf 105565599039546) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353681) (lf 974903)) (node (node (lf 5972959257) (lf 8265105198911463276568) (lf 5972959257) (lf 5972959257)) (node (lf 4094074917) (lf 131956025983066) (lf 4094074917) (lf 4094074917)) (lf 48934106603545) (lf 3293473))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 7822257251347178405932) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 6272613637970259607564) (lf 1581121) (lf 1581121)) (lf 15101321425)) (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (node (lf 10847144907794593103878) (lf 8043699249423435006004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 8781650069469870669862) (lf 44535388921869) (lf 44535388921869)) (lf 7449927727)) (node (node (lf 99516071190661) (lf 94568200896536) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 8855401027962940342330) (lf 7449600047) (lf 7449600047)) (lf 14430134467) (lf 16712007896)) (node (node (lf 972865490711134344) (lf 9150359765465805717532) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (lf 136904298930389) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 136350985551916) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 6272613642368306118676) (lf 4765294659) (lf 4765294659)) (lf 1892455)) (node (node (lf 1695903) (lf 1116992772475125814) (lf 1695903) (lf 1695903)) (node (lf 15637815463) (lf 8855419039062914973748) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 8781650096957661364312) (lf 6376005711) (lf 6376005711)) (lf 62129454063665)) (node (node (lf 84022336846697872777953286) (lf 7527091320773662916632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 7896161332227578953792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 52232775721031) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 7822257242551085383708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705077) (lf 8855446079352376918102) (lf 8120705077) (lf 8120705077)) (lf 14698504347) (lf 3309887))) (node (node (node (lf 1188963496369373188) (lf 1105931) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2885984291) (lf 9150666019036560490540) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 8191075027137100775446) (lf 14295801989) (lf 14295801989)) (lf 135805189808295)) (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (node (lf 11611234467) (lf 117659958689846) (lf 11611234467) (lf 11611234467)) (lf 16040714439) (lf 679987)) (node (node (lf 7896026205551489900678) (lf 8855301930079440338968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 123158993305676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 122609976631495) (lf 3277079)) (node (node (lf 10805813403) (lf 8265060165114212745244) (lf 10805813403) (lf 10805813403)) (node (lf 104466155454634) (lf 5903633718300100444168) (lf 104466155454634) (lf 104466155454634)) (lf 1826911) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 8855247897879028072492) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 7231790286609372577804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1008928926440472734)) (node (node (lf 6346382602072256233604) (lf 1116976279532273688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 7969849211738563002400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040681643)) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119165653132) (lf 117660227125306) (lf 95119165653132) (lf 95119165653132)) (lf 1080987069898670224) (lf 16712130743)) (node (node (lf 119307280507029) (lf 8486484142194890063896) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148162724) (lf 136354475212896) (lf 12148162724) (lf 12148162724)) (lf 66526963769429) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 105564659515436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 7969741114352389636108) (lf 35738356162593) (lf 35738356162593)) (lf 123710025113761)) (node (node (lf 1187979) (lf 981883683873701940) (lf 1187979) (lf 1187979)) (node (lf 12282290339) (lf 7896161325630509187124) (lf 12282290339) (lf 12282290339)) (node (lf 12249124497688531386380) (lf 7969930285327948841008) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175194287)) (node (node (lf 117110136348821) (lf 9150359763266782461976) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (lf 1744981) (lf 7449862207)) (node (node (lf 32437539397651) (lf 98966515908636) (lf 32437539397651) (lf 32437539397651)) (node (lf 855784546461073558) (lf 8486466160781729382484) (lf 855784546461073558) (lf 855784546461073558)) (lf 1117015867454570708) (lf 3391797))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 106113677861009) (lf 8265060173910305767468) (lf 106113677861009) (lf 106113677861009)) (node (lf 13356277955) (lf 8781397857995132813332) (lf 13356277955) (lf 13356277955)) (lf 65427989127239)) (node (node (lf 1140957193) (lf 12885426183) (lf 1140957193) (lf 1140957193)) (node (lf 15637717129) (lf 9150666023434607001652) (lf 15637717129) (lf 15637717129)) (lf 7449731147) (lf 13577312604388730732592)) (node (node (lf 84023517546408279781031942) (lf 8264961083723387158552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 9150539929242110165056) (lf 12953460911) (lf 12953460911)) (lf 47834326425623) (lf 3293449)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 1405189058732671000) (lf 9150666042126304673878) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 999919527894007962) (lf 3195205))) (node (node (node (lf 684626317392527492) (lf 810731504870522904) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6644097059) (lf 7822239241346715402292) (lf 6644097059) (lf 6644097059)) (node (lf 56630687948871) (lf 7305766419586253045782) (lf 56630687948871) (lf 56630687948871)) (lf 1108013067185733798)) (node (node (lf 14027071633) (lf 16107044871) (lf 14027071633) (lf 14027071633)) (node (lf 6862972516324592599178) (lf 131953610063926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 62128917192783) (lf 1728691)) (node (node (lf 1677910037) (lf 117657945423896) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 122609976533143) (lf 3195163)) (node (node (lf 10805813389) (lf 9150539909450900865052) (lf 10805813389) (lf 10805813389)) (node (lf 855786745484361882) (lf 8191029983444245594120) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690001999) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 8265123215508996046876) (lf 2214846487) (lf 2214846487)) (node (lf 4362575925) (lf 8191246156226359771144) (lf 4362575925) (lf 4362575925)) (lf 6376054863)) (node (node (lf 1155211) (lf 864774695634010123) (lf 1155211) (lf 1155211)) (node (lf 12013854883) (lf 8855256909476329340980) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8191291199919214952470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 197920146923622)) (node (node (lf 1812127763) (lf 1080976068271767559) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 8855392018564662329398) (lf 26941055082509) (lf 26941055082509)) (lf 12396716473473078771728) (lf 2023543)) (node (node (lf 48929945346057) (lf 8855355973274968883224) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550856883) (lf 119861129461846) (lf 12550856883) (lf 12550856883)) (lf 9076798002144061571222) (lf 3391773))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12819095703) (lf 7822239236948668891180) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8191020978444014092300) (lf 105015911309471) (lf 105015911309471)) (lf 53332689952801)) (node (node (lf 139275) (lf 963856091224653852) (lf 139275) (lf 139275)) (node (lf 1351813) (lf 117659824472116) (lf 1351813) (lf 1351813)) (node (lf 14698520779) (lf 7453340380972290916390) (lf 14698520779) (lf 14698520779)) (lf 7584194637)) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 7822338323837052616762) (lf 4228259887) (lf 4228259887)) (lf 6107619411) (lf 2039929)) (node (node (lf 119307817394325) (lf 7084324429206577840156) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309031) (lf 8855392030659290234956) (lf 4228309031) (lf 4228309031)) (lf 12691900407449987498008) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631641) (lf 9150449846254446313516) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 5903633724897170210836) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976446263456)) (node (node (lf 1302667) (lf 12214255627) (lf 1302667) (lf 1302667)) (node (lf 127005875298467) (lf 9150539922645040398388) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432133) (lf 8191291226307494019142) (lf 14027432133) (lf 14027432133)) (lf 1080995317645164718)) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (lf 119311307530437) (lf 3187075)) (node (node (lf 102815008792731) (lf 9150395794262824747036) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362526773) (lf 8855446078252865290324) (lf 4362526773) (lf 4362526773)) (lf 1117015867454554264) (lf 3277113))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 8855392013067104190508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161633475) (lf 7969903248337021779988) (lf 14161633475) (lf 14161633475)) (lf 131407277777095)) (node (node (lf 3288604689) (lf 1008911876090232843) (lf 3288604689) (lf 3288604689)) (node (lf 127555161342088) (lf 8043645207327418089526) (lf 127555161342088) (lf 127555161342088)) (lf 14027448519) (lf 132507124957392)) (node (node (lf 118208171548823) (lf 7896044216647034552344) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686381) (lf 9150548936441364922432) (lf 16174686381) (lf 16174686381)) (lf 103367511432038939215151126) (lf 3244303)) (node (node (lf 33537319477269) (lf 117658213859356) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584834534455804051498) (lf 9150621011627589025888) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1843413) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 6862999537914772619308) (lf 4228112411) (lf 4228112411)) (node (lf 4094074909) (lf 5682263784414951669772) (lf 4094074909) (lf 4094074909)) (lf 123710025162911)) (node (node (lf 42334217805837) (lf 981868290710913048) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140078338083) (lf 8264979113515059462196) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023109831) (lf 6493974574551758274586) (lf 127008023109831) (lf 127008023109831)) (lf 1908967)) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307602444) (lf 9150593966940080570422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 132506252353741) (lf 8121147447)) (node (node (lf 5972893717) (lf 8855392002071987912728) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 1777753) (lf 3178785))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 7084387488397454164012) (lf 1318945) (lf 1318945)) (node (lf 864796144299262110) (lf 6272586616372495335436) (lf 864796144299262110) (lf 864796144299262110)) (lf 12986944728738332016672)) (node (node (lf 253963) (lf 837768495797583924) (lf 253963) (lf 253963)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8191291208715307974694) (lf 1679437) (lf 1679437)) (lf 7584211047)) (node (node (lf 117110136283283) (lf 9150287705672744402968) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 7896161328929044070458) (lf 7449468971) (lf 7449468971)) (lf 14295916739) (lf 16712122600)) (node (node (lf 7969714099905612644488) (lf 7895981168451274506268) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 9150548943038434689100) (lf 105015642841255) (lf 105015642841255)) (lf 136904298930391) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454623) (lf 123156845821996) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 6272586620770541846548) (lf 106115624206496) (lf 106115624206496)) (lf 15570862244)) (node (node (lf 1433735) (lf 981884783385329718) (lf 1433735) (lf 1433735)) (node (lf 11208532105) (lf 8855401024664405458996) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 8191327257303536304202) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 9150395792063801491480) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215908654132681342992) (lf 8486421113790339317824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14564368533) (lf 3350935)) (node (node (lf 102815008776339) (lf 9150404801462079504412) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705079) (lf 8855419057754612645974) (lf 8120705079) (lf 8120705079)) (lf 1558297154224275482) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 8486484153190006341676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295802051) (lf 7010456384819777716246) (lf 14295802051) (lf 14295802051)) (lf 135805726941383)) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (node (lf 10994466657705893576714) (lf 9150449851752004452406) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14966972619) (lf 132506722107568)) (node (node (lf 6715326495144419672198) (lf 7896071238244798824472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174817457) (lf 9150666030031676768320) (lf 16174817457) (lf 16174817457)) (lf 122610110881943) (lf 3162391)) (node (node (lf 10478020867438799912972) (lf 136349911810076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911276699) (lf 5903624711100845686792) (lf 105015911276699) (lf 105015911276699)) (lf 1745053) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 6272559594774731063308) (lf 4362592311) (lf 4362592311)) (lf 8265145767599913156766)) (node (node (lf 95118293049477) (lf 1035911486239457304) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185315) (lf 7822284277342989189172) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575865442438) (lf 8191327230915257237530) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974505)) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 14161207443) (lf 14161207443)) (node (lf 792728653582860428) (lf 9150449853951027707962) (lf 792728653582860428) (lf 792728653582860428)) (lf 1080987069898670284) (lf 7986798647)) (node (node (lf 5972893705) (lf 8486466127796380549144) (lf 5972893705) (lf 5972893705)) (node (lf 4094074901) (lf 136354072559706) (lf 4094074901) (lf 4094074901)) (lf 66526963769431) (lf 3326241))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 8486340038001930223660) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592317) (lf 6493974566855176880140) (lf 4362592317) (lf 4362592317)) (lf 15101321377)) (node (node (lf 647199) (lf 12080734260) (lf 647199) (lf 647199)) (node (lf 10847144912192639614982) (lf 8265060178308352278580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 8191327239711350259754) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143398363182)) (node (node (lf 117108257235077) (lf 7527046284777389129752) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 8265123232001670463546) (lf 11879702699) (lf 11879702699)) (lf 14430134419) (lf 958525)) (node (node (lf 972865490711117960) (lf 6715425576528734748700) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322663) (lf 9150666036628746534988) (lf 135802505322663) (lf 135802505322663)) (lf 123709622493337) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 7822338316140471222316) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 6493974571253223391252) (lf 5033730115) (lf 5033730115)) (lf 57731273482311)) (node (node (lf 1695919) (lf 864793392365174842) (lf 1695919) (lf 1695919)) (node (lf 15637733513) (lf 9150566944242804670516) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 8781695136252470034526) (lf 7449747535) (lf 7449747535)) (lf 13577312605488510992464)) (node (node (lf 84023517438318590189256710) (lf 7822239225953552613400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333678096) (lf 8043735284817523802176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232775720983) (lf 3211529)) (node (node (lf 8043618172539944263818) (lf 8486340029205837201436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120606745) (lf 9150593984532266614870) (lf 8120606745) (lf 8120606745)) (lf 122610245066955) (lf 3350935))) (node (node (node (lf 1188963496839159814) (lf 702645113813434392) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3422855203) (lf 7084369478396991160372) (lf 3422855203) (lf 3422855203)) (node (lf 954875284410613892) (lf 7453232285785140805654) (lf 954875284410613892) (lf 954875284410613892)) (lf 1108016365787996358)) (node (node (lf 11879456905) (lf 15033171979) (lf 11879456905) (lf 11879456905)) (node (lf 12550774955) (lf 119858981978166) (lf 12550774955) (lf 12550774955)) (lf 16040845519) (lf 13651122103079349665842)) (node (node (lf 7896026205551422750854) (lf 9150449835259330035736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (lf 122609976631447) (lf 3293463)) (node (node (lf 10537361557) (lf 8043735265026314502172) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454618) (lf 7305586267904576503816) (lf 104466155454618) (lf 104466155454618)) (lf 53332690034775) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 9150395803058917769260) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 7305577262904345001996) (lf 106115691405495) (lf 106115691405495)) (lf 1004422578034032798)) (node (node (lf 7526974222789667537028) (lf 810733703893778460) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185285) (lf 8855301945472603127860) (lf 11611185285) (lf 11611185285)) (node (lf 12175202411205714526218) (lf 8191210140623480274976) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1949898)) (node (node (lf 1220629) (lf 6346382606463792283672) (lf 1220629) (lf 1220629)) (node (lf 96768634421388) (lf 123157785346106) (lf 96768634421388) (lf 96768634421388)) (lf 1080987069898653840) (lf 16577781975)) (node (node (lf 88520954929289) (lf 9150620972045170425880) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148162708) (lf 131956831289446) (lf 12148162708) (lf 12148162708)) (lf 53332287332377) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 87046201075363972919820312) (lf 7527136367765052981292) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362575921) (lf 7674638245168773726220) (lf 4362575921) (lf 4362575921)) (lf 15101272273)) (node (node (lf 1187975) (lf 1116991672695062580) (lf 1187975) (lf 1187975)) (node (lf 15503515811) (lf 8043735278220454035508) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531337228) (lf 8191327243009885143088) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 132507192058063)) (node (node (lf 117110136283269) (lf 6715425574329711493144) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 117660629778496) (lf 11745452199) (lf 11745452199)) (lf 12544308436063486623812) (lf 210014640652382)) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161190) (lf 8855401042256591503444) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1008925627905638552) (lf 3424565))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 123705863905425) (lf 8486421102795223040044) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 7969786154746709934100) (lf 13624713411) (lf 13624713411)) (lf 57731273252903)) (node (node (lf 3288473613) (lf 12886007872) (lf 3288473613) (lf 3288473613)) (node (lf 15637815433) (lf 102266795671606) (lf 15637815433) (lf 15637815433)) (lf 6375989319) (lf 132507192074449)) (node (node (lf 87421443301523) (lf 8855256894083166552088) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 8043744292016778559552) (lf 16174686383) (lf 16174686383)) (lf 65427317907527) (lf 3326217)) (node (node (lf 18143888236565) (lf 8855301932278463594524) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (lf 1843419) (lf 3227973))) (node (node (node (lf 106507) (lf 819738704125280280) (lf 106507) (lf 106507)) (node (lf 11208532131) (lf 7896026217641687826484) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512300269574) (lf 7453340372176197894166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1108016365720617126)) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 62128917192781) (lf 16510501042)) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (lf 135804653068439) (lf 3244315)) (node (node (lf 10537312397) (lf 8043744272225569259548) (lf 10537312397) (lf 10537312397)) (node (lf 4362575931) (lf 7674566185375712411656) (lf 4362575931) (lf 4362575931)) (lf 6510338135) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 8486484144393913319452) (lf 4228128799) (lf 4228128799)) (node (lf 4362575917) (lf 8191291192222633558024) (lf 4362575917) (lf 4362575917)) (lf 105784551419033653416149022)) (node (node (lf 1269899) (lf 10201653272) (lf 1269899) (lf 1269899)) (node (lf 12013887651) (lf 9150404814656219037748) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 8191327228716233981974) (lf 118211393151171) (lf 118211393151171)) (lf 1621361844068098150)) (node (node (lf 3422740499) (lf 963886877550231636) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 9150539923744552026166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123709085573325) (lf 991351)) (node (node (lf 5972893719) (lf 9150503878454858579992) (lf 5972893719) (lf 5972893719)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (lf 9076770979996205891734) (lf 3440925))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 14966579351) (lf 8043600165833586163756) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 8559955859918876213260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287299617)) (node (node (lf 253969) (lf 954857688062918700) (lf 253969) (lf 253969)) (node (lf 12148121765) (lf 119858847760436) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 7969849215037097885734) (lf 14698537163) (lf 14698537163)) (lf 7584194605)) (node (node (lf 99516071190675) (lf 8043483061248158040088) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 7896125300132025040954) (lf 7449485359) (lf 7449485359)) (lf 5839151123) (lf 8121032793)) (node (node (lf 119307280490633) (lf 94568469331996) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309015) (lf 9150539935839179931724) (lf 4228309015) (lf 4228309015)) (lf 123709622509781) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910173) (lf 112161729380396) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115624206496) (lf 6272568606372032331796) (lf 106115624206496) (lf 106115624206496)) (lf 15637979301)) (node (node (lf 1433739) (lf 12214951990) (lf 1433739) (lf 1433739)) (node (lf 127005875364007) (lf 8043744285419708792884) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 8191327255104513048646) (lf 114912724033677) (lf 114912724033677)) (lf 1974385)) (node (node (lf 7822230220957683957892) (lf 8043591147639215128600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 7822338327135587500096) (lf 16040583343) (lf 16040583343)) (lf 14295916741) (lf 3195139)) (node (node (lf 102814874558611) (lf 6863008536317934354460) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421721) (lf 9150593983432754987092) (lf 3691421721) (lf 3691421721)) (lf 1794139) (lf 3309881))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624773784) (lf 9150539918246993887276) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 7969930269934786052116) (lf 1613893) (lf 1613893)) (lf 131407277777063)) (node (node (lf 5436088337) (lf 1080969471201902599) (lf 5436088337) (lf 5436088337)) (node (lf 127555161325704) (lf 8265006136212335362102) (lf 127555161325704) (lf 127555161325704)) (lf 14966989007) (lf 132507124957360)) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766673) (lf 9150566950839874437184) (lf 106114751766673) (lf 106114751766673)) (lf 119311441748167) (lf 3260687)) (node (node (lf 33537050976269) (lf 123155772080156) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455804051482) (lf 666609718516678668) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1843405) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 7084360466799689891884) (lf 6375596059) (lf 6375596059)) (node (lf 4094009373) (lf 5903624713299868942348) (lf 4094009373) (lf 4094009373)) (lf 122610245099727)) (node (node (lf 80999653353768227677749252) (lf 1008889885857349639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078338053) (lf 9150422829054728552500) (lf 29140078338053) (lf 29140078338053)) (node (lf 963883583311200390) (lf 7010483408616565243930) (lf 963883583311200390) (lf 963883583311200390)) (lf 136905372803303)) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556881) (lf 974951)) (node (node (lf 2214797321) (lf 9150539907251877609496) (lf 2214797321) (lf 2214797321)) (node (lf 6863008549520194945170) (lf 123159932829786) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332287348821) (lf 3244321))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 102266124582956) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144030826654) (lf 7010456379322219577356) (lf 864796144030826654) (lf 864796144030826654)) (lf 1585320401054597152)) (node (node (lf 385035) (lf 864790093561856052) (lf 385035) (lf 385035)) (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 8191327237512327004198) (lf 44535388921925) (lf 44535388921925)) (lf 7584211023)) (node (node (lf 99516339658901) (lf 6641602569237720039448) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 8265096210403906191418) (lf 4228243495) (lf 4228243495)) (lf 14295916691) (lf 16712122584)) (node (node (lf 972865490711134356) (lf 8486276978811053899804) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841239) (lf 8855419052257054507084) (lf 105015642841239) (lf 105015642841239)) (lf 123709622509721) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 88521223381137) (lf 126455380754476) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953452704) (lf 7010456383720266088468) (lf 12953452704) (lf 12953452704)) (lf 1605796)) (node (node (lf 1695879) (lf 1035927978913873974) (lf 1695879) (lf 1695879)) (node (lf 15637733541) (lf 9150548929844295155764) (lf 15637733541) (lf 15637733541)) (node (lf 5436465227) (lf 8191327260602071187536) (lf 5436465227) (lf 5436465227)) (lf 62129722695761)) (node (node (lf 47830836387863) (lf 7084369463003828371480) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161333678124) (lf 8855355995265201438784) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 972894631594852500) (lf 3482023)) (node (node (lf 120409073868947) (lf 7084387479601361141788) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623129) (lf 9150566962934502342742) (lf 8120623129) (lf 8120623129)) (lf 14967070923) (lf 3244351))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 8855419034664868462636) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 7674566193072293806102) (lf 14295867589) (lf 14295867589)) (lf 135805726941351)) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 10994520702000933650442) (lf 112162400469046) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 16040714443) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 8043645190834743672856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (lf 135804250415303) (lf 3211543)) (node (node (lf 88521223397525) (lf 7896125283639350624284) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 6272559592575707807752) (lf 105015911211163) (lf 105015911211163)) (lf 1679517) (lf 3244363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 7896017206044386557996) (lf 10805829787) (lf 10805829787)) (node (lf 4362592287) (lf 6493920523659648335884) (lf 4362592287) (lf 4362592287)) (lf 1008928926708973726)) (node (node (lf 112711552835717) (lf 1035911486507892760) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351843) (lf 8043645206227906461748) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 7969786161343779700768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2040041)) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 12013756563) (lf 12013756563)) (node (lf 96768634470564) (lf 112162668904506) (lf 96768634470564) (lf 96768634470564)) (lf 1008921229322190992) (lf 16712130791)) (node (node (lf 88520954929301) (lf 8855401009271242670104) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025196665124454420) (lf 126458870415456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53332287348761) (lf 3195173))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 8855274919476792344620) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592305) (lf 7010483400919983849484) (lf 4362592305) (lf 4362592305)) (lf 123710025179345)) (node (node (lf 647215) (lf 954862086109429812) (lf 647215) (lf 647215)) (node (lf 10847144912193109417990) (lf 8855355988668131672116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 7969849220534656024624) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343)) (node (node (lf 117110136316053) (lf 7822194189957278826520) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 8855419042361449857082) (lf 11879702695) (lf 11879702695)) (lf 14698569875) (lf 892989)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8043744303011894837332) (lf 135802505322647) (lf 135802505322647)) (lf 136903762026649) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 7896125292435443646508) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 7010483405318030360596) (lf 5033746499) (lf 5033746499)) (lf 61029942616135)) (node (node (lf 7600842271574581133446) (lf 954865384644313146) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879620745) (lf 9150593965840568942644) (lf 11879620745) (lf 11879620745)) (lf 5302214727) (lf 13577312605488510992432)) (node (node (lf 84023517546404981246148614) (lf 7896026202248525037592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124835161333661712) (lf 8265096213702441074752) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 48934106488855) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 8855274910680699322396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705049) (lf 8855473100950141190230) (lf 8120705049) (lf 8120705049)) (lf 122610245066907) (lf 3522881))) (node (node (node (lf 10268778629) (lf 702645114081869848) (lf 10268778629) (lf 10268778629)) (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7969741119849947774998) (lf 1630279) (lf 1630279)) (lf 1108016365787996326)) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (node (lf 12550791339) (lf 123157516910646) (lf 12550791339) (lf 12550791339)) (lf 1712209) (lf 2023635)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 131955086458956) (lf 3691421747) (lf 3691421747)) (lf 118211661586583) (lf 3326231)) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 7674521149379438624776) (lf 104466155389082) (lf 104466155389082)) (lf 6510338139) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 6863008545114027376684) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 7453151215494289850380) (lf 106115691372719) (lf 106115691372719)) (lf 1843297)) (node (node (lf 7527046280383705464964) (lf 819740903148535836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417381) (lf 9150449850652492824628) (lf 1417381) (lf 1417381)) (node (lf 12175256455500821782538) (lf 8191291205416773091360) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1949866)) (node (node (lf 29139004497941) (lf 6641530511643681980440) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 1728595) (lf 16577781943)) (node (node (lf 119307817394327) (lf 6641602571436743295004) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517749035156) (lf 136354877866086) (lf 99517749035156) (lf 99517749035156)) (lf 66526426865689) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 87046201075363972919820304) (lf 7822284272944942678060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575905) (lf 8191210129628363997196) (lf 4362575905) (lf 4362575905)) (lf 15101272225)) (node (node (lf 1302673) (lf 1116991672963498036) (lf 1302673) (lf 1302673)) (node (lf 12282355879) (lf 8265096207105371308084) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 7969930293024530235454) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 7084360455804573614104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (lf 12544308436063486623764) (lf 210014640652350)) (node (node (lf 50031738740763) (lf 8043591149838238384156) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161174) (lf 9150548947436481200212) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9150593986187843240088) (lf 3522869))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 123708011454617) (lf 9150503889449974857772) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 7969885233938512265236) (lf 14161584323) (lf 14161584323)) (lf 65428391780423)) (node (node (lf 2214731785) (lf 12885426187) (lf 2214731785) (lf 2214731785)) (node (lf 96768164659336) (lf 105565330604086) (lf 96768164659336) (lf 96768164659336)) (lf 7449731143) (lf 132507192074417)) (node (node (lf 100615582834835) (lf 9150404799263056248856) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 8265105220901695832128) (lf 132504104607919) (lf 132504104607919)) (lf 52232641372183) (lf 3195149)) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 8855446081551400173658) (lf 34638710399003) (lf 34638710399003)) (lf 1794261) (lf 3162439))) (node (node (node (lf 221195) (lf 837753102634795032) (lf 221195) (lf 221195)) (node (lf 11476967587) (lf 8043600170231632674868) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 7969849206241004863510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 16107044875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 8855355989767643299894) (lf 26941055131685) (lf 26941055131685)) (lf 12396644407632502292496) (lf 991349)) (node (node (lf 2214797335) (lf 126454038577176) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 135804116066455) (lf 3277083)) (node (node (lf 720662262378037388) (lf 8265105201110486532124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124085) (lf 7969714090555602108424) (lf 4094124085) (lf 4094124085)) (lf 53332690001951) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 4362575901) (lf 8191327221019652587528) (lf 4362575901) (lf 4362575901)) (lf 123710025195735)) (node (node (lf 1400971) (lf 954846692946640920) (lf 1400971) (lf 1400971)) (node (lf 801734203301724323) (lf 7084387492795500675124) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127007486173379) (lf 8781650060673777647638) (lf 127007486173379) (lf 127007486173379)) (lf 197920146980969)) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651596) (lf 8486466144289054965814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 132505178595533) (lf 8121147495)) (node (node (lf 2214797333) (lf 8043735262827291246616) (lf 2214797333) (lf 2214797333)) (node (lf 12282388627) (lf 126458199326806) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061472918) (lf 3490077))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 14966841503) (lf 8855256905078282829868) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327662) (lf 8781316788803793485836) (lf 864796144299327662) (lf 864796144299327662)) (lf 1585320401457315920)) (node (node (lf 385041) (lf 963864887317676076) (lf 385041) (lf 385041)) (node (lf 11611185285) (lf 123157382692916) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 8191210143922015158310) (lf 14698504387) (lf 14698504387)) (lf 7315497005)) (node (node (lf 117108257235091) (lf 8486204919017992585240) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 8043699252721969889338) (lf 3154468903) (lf 3154468903)) (lf 14430150867) (lf 13872496543863466164312)) (node (node (lf 119307817394313) (lf 7527046286976412385308) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691307031) (lf 8486466156383682871372) (lf 3691307031) (lf 3691307031)) (lf 136903762043093) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 116559775957036) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953567408) (lf 7969669061156398088212) (lf 12953567408) (lf 12953567408)) (lf 1900740)) (node (node (lf 1695883) (lf 954863185621057590) (lf 1695883) (lf 1695883)) (node (lf 8486322024707295297670) (lf 8265105214304626065460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931085) (lf 8560289158177139441734) (lf 13758931085) (lf 13758931085)) (lf 62129856913489)) (node (node (lf 7822230220957885309060) (lf 8486313005409049673752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 7896125303430559924288) (lf 1450033) (lf 1450033)) (lf 117112149942421) (lf 3252619)) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120623157) (lf 9150621005030519259220) (lf 8120623157) (lf 8120623157)) (lf 52232909840411) (lf 3359035))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773776) (lf 8855401020266358947884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459208065340948484) (lf 8191327227616722354196) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 135805324288199)) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 8486367065097252634678) (lf 1400875) (lf 1400875)) (lf 16040730831) (lf 132507124760752)) (node (node (lf 118209782145171) (lf 7527136356769936703512) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607917) (lf 9150593972437638709312) (lf 132504104607917) (lf 132504104607917)) (lf 122610110881991) (lf 3293455)) (node (node (lf 10478020867438799962132) (lf 126454307012636) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584825526706189451290) (lf 5460866824533992112136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1843357) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 6051198665889813790732) (lf 1564735) (lf 1564735)) (lf 122610245099679)) (node (node (lf 95118293082253) (lf 1008889888475185176) (lf 95118293082253) (lf 95118293082253)) (node (lf 1315075282931302404) (lf 105565196386356) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035941177349128326) (lf 7969714100451206758426) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712016103)) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 9150666024534118629430) (lf 97318390292621) (lf 97318390292621)) (lf 132505178579089) (lf 974935)) (node (node (lf 48930482233353) (lf 8043744270026546003992) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 66526426882133) (lf 3277089))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 18143888220177) (lf 7527109346167288709164) (lf 18143888220177) (lf 18143888220177)) (node (lf 860289795624386718) (lf 7969687071156861091852) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101321433)) (node (node (lf 647179) (lf 12080021511) (lf 647179) (lf 647179)) (node (lf 10846928735012479320070) (lf 7822338320538517733428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162635) (lf 8560289140584953397286) (lf 59928820162635) (lf 59928820162635)) (lf 7449927759)) (node (node (lf 117108525703317) (lf 6715389545532692463640) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 8855392020763685584954) (lf 7449468967) (lf 7449468967)) (lf 14698602707) (lf 136905708339416)) (node (node (lf 972861642219094152) (lf 8855211860285916020764) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 8855446073854818779212) (lf 100617327796375) (lf 100617327796375)) (lf 136903762043033) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 131952938975276) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 7969687075554907602964) (lf 1597507) (lf 1597507)) (lf 15570862244)) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 11879637129) (lf 8265123228703135580212) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 8781650092559614853200) (lf 5436465223) (lf 5436465223)) (lf 62129722499121)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126800) (lf 9150503900445091135552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1761367) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 102265050841116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362510361) (lf 8486511197877514797142) (lf 4362510361) (lf 4362510361)) (lf 14967070875) (lf 3277119))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2617548835) (lf 8855446056262632734764) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 7969714098252183502870) (lf 13758931077) (lf 13758931077)) (lf 131407143297191)) (node (node (lf 14026940557) (lf 15033171975) (lf 14026940557) (lf 14026940557)) (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (lf 14966972615) (lf 811091)) (node (node (lf 7896026202252887867526) (lf 8486367048604578218008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607889) (lf 119860458373196) (lf 132504104607889) (lf 132504104607889)) (lf 119311441649815) (lf 3227927)) (node (node (lf 88521223397517) (lf 8043699236229295472668) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 7969660047360073564168) (lf 102816351084699) (lf 102816351084699)) (lf 1008926177527169180) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 8486313016404165951532) (lf 10805829783) (lf 10805829783)) (node (lf 4228341815) (lf 7010429357724455305228) (lf 4228341815) (lf 4228341815)) (lf 1008928926708908190)) (node (node (lf 112711552966797) (lf 1080947482513244184) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056227) (lf 8265006135112823734324) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8191147090228696973344) (lf 1663051) (lf 1663051)) (lf 16712081641)) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470540) (lf 116560715481146) (lf 96768634470540) (lf 96768634470540)) (lf 1080978823360118928) (lf 16712130775)) (node (node (lf 84122774184073) (lf 8265123213309972791320) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (lf 66526426882073) (lf 3162407))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 9150422824656682041388) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592289) (lf 7969714092754625363980) (lf 4362592289) (lf 4362592289)) (lf 123710025179297)) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 9150503893848021368884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531386436) (lf 8191210149419573297200) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16175194319)) (node (node (lf 99516339626117) (lf 7895981166252251250712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 112163071557696) (lf 12819243183) (lf 12819243183)) (lf 8043744303020015894674) (lf 208914994790460)) (node (node (lf 32437673631771) (lf 7084360458003596869660) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968320663) (lf 8265105231896812109908) (lf 135801968320663) (lf 135801968320663)) (lf 136904298930329) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 8043699245025388494892) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570617411) (lf 7969714097152671875092) (lf 5570617411) (lf 5570617411)) (lf 61029942616103)) (node (node (lf 1187857) (lf 963872583899070522) (lf 1187857) (lf 1187857)) (node (lf 15637815461) (lf 9150620987438333214772) (lf 15637815461) (lf 15637815461)) (lf 6375989323) (lf 13577312605488510795824)) (node (node (lf 84023517546408279848181766) (lf 8043600154838469885976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 8855392024062220468288) (lf 11879702701) (lf 11879702701)) (lf 52232641470535) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 9150422815860589019164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405158271735988248) (lf 9150621006130030886998) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 122610245001371) (lf 3547567))) (node (node (node (lf 10268844169) (lf 774702707851493400) (lf 10268844169) (lf 10268844169)) (node (lf 3422871587) (lf 7527091336166825705524) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 8191102048734865047574) (lf 56630687883331) (lf 56630687883331)) (lf 1071984270166769830)) (node (node (lf 11879587985) (lf 15435874315) (lf 11879587985) (lf 11879587985)) (node (lf 12550758563) (lf 126456051843126) (lf 12550758563) (lf 12550758563)) (lf 53331750412365) (lf 2023603)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (lf 135804653068487) (lf 3162395)) (node (node (lf 10805813397) (lf 8855392004271011168284) (lf 10805813397) (lf 10805813397)) (node (lf 102816283967642) (lf 7969669054559328321544) (lf 102816283967642) (lf 102816283967642)) (lf 53332690034719) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 7674512144379207122956) (lf 106115691372703) (lf 106115691372703)) (lf 53332690018385)) (node (node (lf 7527046286980976582794) (lf 10470088732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148056197) (lf 112162266251316) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 8191327234213792120864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1654954)) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 5839167571) (lf 16577650871)) (node (node (lf 119307280507017) (lf 6715389547731715719196) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148048020) (lf 136355548954736) (lf 12148048020) (lf 12148048020)) (lf 66526963769369) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 8486367059599694495788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 7969930265536739541004) (lf 4362477601) (lf 4362477601)) (lf 15101206689)) (node (node (lf 1433745) (lf 864791193073483830) (lf 1433745) (lf 1433745)) (node (lf 15503581351) (lf 8486457135990288580660) (lf 15503581351) (lf 15503581351)) (node (lf 13758980293) (lf 8191327250706466537534) (lf 13758980293) (lf 13758980293)) (lf 16040911055)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 12544308434414017740820) (lf 210014640521278)) (node (node (lf 85231410240267290920763402) (lf 8486313007608072929308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 8265123246295321624660) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1117012018962530456) (lf 3178809))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 123708011454609) (lf 7896161321232462676012) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8191246162823429537812) (lf 13624729795) (lf 13624729795)) (lf 61029808136231)) (node (node (lf 3288473609) (lf 963875882433953856) (lf 3288473609) (lf 3288473609)) (node (lf 127555161342116) (lf 7527136373262611120182) (lf 127555161342116) (lf 127555161342116)) (lf 7449862223) (lf 132507191877809)) (node (node (lf 118207768879251) (lf 7084387477402337886232) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460909) (lf 8486466149786613104704) (lf 12953460909) (lf 12953460909)) (lf 65426780905495) (lf 3162383)) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115739) (lf 9150593986731289870426) (lf 34638576115739) (lf 34638576115739)) (lf 1794253) (lf 3211591))) (node (node (node (lf 352267) (lf 864774695634010119) (lf 352267) (lf 352267)) (node (lf 12013838499) (lf 8264961099116549947444) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504384708614) (lf 8191210135125922136086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528037642343)) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 33538393350187) (lf 9150503894947532996662) (lf 33538393350187) (lf 33538393350187)) (lf 12396716465226540220432) (lf 958549)) (node (node (lf 48930482233367) (lf 131951596797976) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 3326235)) (node (node (lf 1302559) (lf 8855401011470265925660) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 8191075019440519381000) (lf 4094124077) (lf 4094124077)) (lf 6510338079) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p34887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146b34d2d86d61baa3f0c0b71b32054a3b1c0b70ebe1d8c42988450ea21f84036800708f51f7669687dc9c5b02dc3af876310a621143a887e11c5a11ea71ac3b1085d16962d284729c67019419a80d49c6321543ec846680e701cc6e5823e9c4f082c03e8e269c5f0164716c00700dd38ae30e85029c530ea43cf4e27820638961d48dc69c470ec41714e2181be13543a34e1f86a634bc6b24e1d899a016422a847c9c37016423e4e198fea13fa70bc6c506a51da63b480b69c2b02dc3af88530ea201ba1efc05902f6054a1eec3df07ba33b2709c45b0c8d38463118d088e8f01643a34e0f85fa0d2a6f6c17b1bd938363af80b69c1702dc3af88530f5a382621f83529acf359c1584e0783021e7a6ffc0591bfd38161f084189c071d543d84e0180b201ca6ffc03b00d537f60bd80dd06421e7a6fdc059007a01b26cbc43906a535ce31185028f3f01643ae88170f3e0abc00780051ae51d7602c87590ee61d726c1cd9705691f3e41987ce9aef02dc6bb823e8e8b36743bd4015802a02dc6c187448f53205c3d44df980c608942b5816c8fb721143ed47e78fa61f9a3b0c761016d342605b85031a121d7a6fbc3390dc537d66e582369be7040c0a842e987c20ba26f8c5230be6172a6f7c07f05d11f2642d87c89bdb016406e8203046e05446f5cd9d0f1937a633484929bcf08ac2244de58e6e212442d88589bc7103c224474f8e9e200a6f0c8691023216c408484b909a212a3b3c767016d202e405882310d91ffe42d87fe8f471e8c696834a8f3721143cd8d649bbf1c3c2fd873e9bbb087c217404d81d6013242bc8570e6d219643388651aa5376e27380d49bb313cc30b474b81d21d2a6ebc0b71b061e926eac8530f45374e31a85849ba310c41a94dcf84ea197c15b4dcd908a1e6a6e5c78d0eab21143aa4dc982f608da6e3c05b016e36640ac4dc581ce02da3e3c8670f8d370e07c864104d13706068842e9b7f1e946d2834e9b7b35841a74ced8de61cdc67688409b7736dc39f4db98dfa354c6dbc73719da219242ec85d0e6d36d642a87a49b2f365c3cd4db384ae11326d5c05d1b55364e34986e48f2f0a7418a474b8106011404c47498fce02dc3a587688e871e5c3cf87430e921d443f28d929b631d8c05b4747816e1d7c3b187430e8e1d443f08d939b2601ba6d7c8450fc136b63cf88170fc936ae13a82b09b5311542ae84829b4f06046af41a1808e06823b7c05b01be060405b875f0ec61d0c3a387510ede1d76035800302a10d461a880b6811b02341a5875d1b4b21543d74da38112368627080d49b3f366405b4d959b2a02da6cec8450edd366e071843f1ac536663b78d97908a1d8a6cac7651a4a05421a8c76706a21ed63a487b49b27001c23e404d810607d4026476b90a61daa6c8c05b007603740bd8d5f80d602dc6af87508efb20cc3be4d8f88ca19326b7cd6f0f2d363610481509b17018403c4d89887e0d2a6c3c8530f2d1de642a87789b0b214c3ee4d8390aa1d826c0c7430f1608e26bfc0e31af535b605b8d6d0ecd35f602e843f055e08dc3cb88530f1535ee11b8d79816e35de6af878a83a702140e94d75820e05aa3b8c77110661e726b9c15100d635c63b58d6f90a61d426b6c2af1ad71d243cf4d6986820efa6b3c79f016e1d243b34d6584ea0aba6b1c34b1ac302dc3d68d5f90a61d7a026c04d0131357634a872a907b1b543a6c74d1079356e382873d19c7338c393442985420e620ebc08503ad109e21480cf084d0a0e14186fa8e9f1d3c4284d5980ee06c2118c2310c51355e0b283be9aab06ec0f34d538e0a1cfa3dcc85b0f71354607c82669a9f08ac2264d4d8e321cb26a5c7170b5e1cb26a4c7110e7d351e09a839a9087210c3794d458f0a200642688009a87045437d468d8d1a350638a872a900f15843fe87bb90ce201a1b7c84d0f750d761b7835d01a934fe0a785629a7b0cf417c4d3b8e761b4c69cc86510ce20e240fc6270a37212c426881e8a27144c060851a9a6f006c01784729a6b15e42b881189a67179413282630432111a2c3c45f0b0d34c61a78d2f8f2e34b642987ac8f97214c3e54d2b818203441314d2980ce123c38d848c8343018407881a100f1349e3f18d2590661dc2691c6670df534861be83989a3f031c066803284ff09fc37d4d1d80ce13a42464d1b8e2e1842687c06101f2343a62fc4f301a931266338c490aaa317a68cc21b0c25345e38a872e8a0313342804d15805e11740a283970df5344e07882170336098a688c0f100c2343e0d380789a1b068c2e1481390a6204a135c0bb0192099a132c26b017a0992685c63909ca1462684c8530fe9341e19c86c28b0f022427484a88b03161c37a85809a0b160c2c0871b1a0533de044845b19ed340e271861580ce116424746118c2a03443084d0189c6146267fc21b0c7233f6272861699f70184271848e99f3018407a807899ef12f427084a899eb138c2464cf38a6214cc37c8cf1873233be1548297006533b6433885699d70a0417c4305860a33a639b87ab107e217a673c6f90dea0b041df4ce58cde336a671c84719c3219c4324cdf822e0742296c52d1786163c5e8452d8b2616645dd452b8a5614b40194cdd87f60f8a66dc28106760b1a2e4c5f30a46172225bc6a3096d336659d85931679335e5788cd58b262bd2393c6fd0e4d) (ReplayFast.packedGroup 6 0x349c0ac4f09864610e420c4f07807a3c1606f806e9e070c8c21c87670fa21062780c03d08fa3bfe722806c808b011404d4c7b98e631ea77ec10f1cd1344e2ed8d129df7175466f4ef98d8e19543594ef7874a054277ac3710dba0b82779c11506fa073a778c20f07520542777c16b02e615ac0d94eed8e4a1a126dfc2fd04e236fa6b6c07d00ba0cb41058d6c87830c9c13a83e107520f02775c55302b119ae33586fa9dd3118437d4ee78fce11ea6ebc07f06520f846eb4ee59ade0ac2771c3a91be61dc41574ee19c4e11ca76fc4431dbb08642154edb886e01aa76cc26f1bfe35bc1574ed789e2123a74fce9f05653b561bd83989da713bc24a4ed180c6088c06a4ecf8c7209a2766c7511b0e3b0a765c75b0ff6140a764c22502d53b1e1d381509d8b0e9c6b24e83864e09d403f805d1b621d9c6e687a91d053b0e1d18d649cc3018c7304ec18c72099a75fc7530f2a0a3a75ec3e1041606fa75dc337044e394a62fc22718bd3ae609f814702160e6275bc45108f53ad635b80d49d671f4c3d04107820e05ca758c05708e535d611180631ae93abe328848e9d5b05b4017848c9d57006c6c54ea98562004c23e4ea789e63a22752c45909193a8e1d082b49d430c8432b86c90d65317e1a28c5e9d3313bc74c4e9f9b5a120274ec3a71b1a3a6e3b882b49b97372c7004e998af2124a74bc3a71b193a561bb83e29d2715e424642398c4a08e2748c4e30a293a3e22c856709193a3622c84729a630c8432b86c91a620ac2745c55d02b138664118e189d130d143614e8788b21252742c2751b0e3754741c2af05da0e841ed84249d031d540374e7f89e2185273ec223020e05aa73dc3451cf313c406a4dbf863e36fc1754e77868a10b273ac3a71ce735943b88d8c9ce31dac6c64e6f87b610c42124e578eaa38023d1c07f05fa09c43d14e43831201b271fc0490ec9389e22e86fa9c4301b46b88d8c9c3f36dc39d430390be02364108626807f036c01f83030119386e07c85149c1b01246c54dfd9b9a35926e7c17b1b1936a617d8e6687830bb43d38dcd055d0ee61dc86f70781365e15a8d919b5a11f26c1c72507b135f60718d7c80e7016403947a3863e1e8a046c07b0119359e02e8d669ae701746c14d1580aa3452699c0811c41219e26a8e4290c70c8470f474380be1d0a430c2031b210ba603f82e890b713446b948598646365a42ac0811c7d214e1968e26909b017c6e7484589ae36a2421c5ed1a6505de1018176907f019c72b43df84060f7a41bc2031bf920d62678e1a80df0164037407180b201c2036c05900d906fe03e81be855f017415742eb80fe0baa0e0c07d038111fe02f847e88fb017c23e449b8102126a23dc05f08f5120e02f84828903017c24042b380ba0aca15bc05d056d0ac602e82b0856b017415a415980b605620a9c05b02a5055602d815482af016c0ab415180b6054224cc08109311276040849c896f13ec25b43958e020e522a0c6ff0a8114fe37f853e8a7b1bfc29e42ed80fe0bb224fc081093d14ee37f853a906721344214809909a2022417c85b10b11fc642d87f08f07216c3c14829908a20a23e0c8450f81208e4298e0c8fd3214c41747d790a61fa23eac7d70fa91ef63eb87bc8f131f5c3c4482190462082401c82310051e1e4118786904b20fc41247f3907e1fca379c8670de51f4e3e98836905b1f4c41648198fa62062407c7d3101d1fee3e987fa902f205c41a482b902e20aa3e2c8170f8920564198814901b20cc40647c390661f0a3c7c8330f1d1f6642a87d88f2b21543ca473790c61cda42fc8610e6d216642c87369083217c39b46f390821bca035c0dd00b201aa736c3e104160ca420c4d6580ba35926c6c10300b636326f4c4e31bd134f60438d3c99eb019c67a4d0181ea3402685c0f91a1512a604484a88143020c050409d81060272672c06519c90b1e03282c685f3021c17c4ceb810e33aa247c067091d05ae031816a82e3018c0b8417380c605ca04dc083013502660418098813f020c04f416f80c605ba0b6c06302d9337e0428cde83a302140e841cf810a073a0eac08503a9124603384908927019c249448d80ce123268ec45f1a3939ae0258d1099b7019466d4df5808a03a46c54d75868a376a3d1c7a305d501ae6fa806a832b085c03181951ae901ce31280728f5720fc3d54e6980c6085c0cd816a9ccf0c8c0718439069536961d1879a8f4b36943d24df3841601741d48df29ccb0084017848e9cc7190428c4e07843618dc1314e058c6e099224ac06709291f4640b87d09b8b037c703479b865a0174105879b1c0936061d3879e98e70e8c1d28c728fdf1f4c3f7477790a61dda3afc0e3010237143128d810ebd05de080817702a1398610b80d49cbf13cc7194e5d82ba04626ebcdd705d9396e0258cf89c6f017471b476581e2362a03cc06100f102de3b280b69b8b13346e240798b5a01e272cc05d0752360a72bc0fb1cab138c06a4e5381f6394627280d49c9f0d6c06a479b8f361f32726c0591abd392e36584fe9c9318dc2c24e4780fe371a722cd850ea1390e02c80810e92387270fc0591c3d39062a7861a9bd301946f44deb9bd608fa71fc455093d360e6c180b69acb0c9c6b24e3d81f638e271dc7df0fd721543f54e39810e0ccc06a4e3787460ada6ccc059016e1d7c429875100de)) (q (ReplayFast.packedGroup 6 0x1dc40ac4569819a032430c85691ab918ae421862b019a02ec44085e90a2922060318061113d210e030862b02ea018c2dd87170e56220444f80bb019a146428a86e11085220631581750b761c5c39580cd017622045fa4911819a032c03380650ca21b0c4888caf1952195465849119222331c32b8cc89223196c32f8cd2913f320c0c08c04911f194406680cb0176019c03285190d8632ac661865f199d18ae34a862a91031a4428c487d80ca018c818462b8c5640d44609035019203342d7861901960194031887d085a31fc20988da90fb032406685af0c3222042c5872b0dee1c0c38a887d111e16d42c588eb11e2189c40e84490ffe093c0d18f6f113e0e6c09188b0911f0324066861900ca243c48886271036338439d865f0caa32ba43ec40f10fa23c2440c06700ca018c64083a7195121f6381808d811a1cfa315c58b019a0324447903510f6220439586f70e2e222430c862b081e40da315c88f019202ec032806318fe105c43e83f3089206d411582630c56072440e888b102237c2440c87b111e162c4408413206f3524046c08d10d940d638c872aa06723c4442823511b531b6152864c97f70194031837b077d2fd6031806118da2fd40be8bfa98db06340c08c6ca06332ac1d38c82852309bc3ef87e50f2a35ac415829105660f1c341502f8eae1f8c23d800700d940b634c86729e130814784502b8642359a6c0c1811b011d0e3a182b0a0530e0c1f9502784de409619782b0a047050c2f5813c9d033a043fc5021803e009401580310a56153280fc7db0fd94076495892107a2247280dc0d1018206741344e35868238d2260c4c12033116c2544d7b840a10dc6bd45d58baa075a80bc43506a540562e381c0a02708240818158a023016c1088766a01f14c437d45878bae161a806c327056d402e089857502e540261078158a00f0f44565500580c605b401380d4a00724bc045891ea0031c1c3934fff8a4e3ff638f86fa9ff708647ca4ff98e0a1c9a7fbc40d1fed3d46324864700ae3d427fbc6a7011621043f984ba9feb1c7c2bf4d4583d6351429f4ff380a2028261ac083010e30d27f8c58b08ca1532772cee500dd3fbe12e8448994f047c4024c7f98fe0e9c653430389f60c0a7f6cf970c513fae2d58f489fd309740d64fe786d63f9612e844c8e7b338439e4fe3826a3cea7f0c6a90e793f7e35a86e49fbb19f47edc2a10c9130c639b878903d130ae0438c2b186207740ef8c50986330ac04180871826076c6184fd98a4214f2402c51f0b2214f23dec7bd10093f5e348872e9fab21043a686d2991320f44204c4b86d6111a615c083010e02146158c8903c2312a7e4c0890d3d3c4626a8f109b6f36dc39e4c8d8106021c1b38316986b0a6418c4c2d985a3f2462a81df186930b66168c8c9fa719f47e8c2a105c13f3e12784489f9b0224043869e9f971d3c29e4f2f9e5e2172626cf4b0a7530b662681e118593f260ed81dd182d30de0ef8c369f8f37ec7e2cd7102a13f0e028809c850b0a1437d45f38b92164c2f98811103a18a27e0c07f063e1d9a7dfc4d508aa120c71dce3b093d3ef631b86189f77136422a865f09053ee632f84809f6f040c3f04fb58102135c4114fb3865a084c6d84fb182620e7a187c0ed061e02727d7c21f07da073a7d6c70d0e793eae07b8fa9843203527d3c0f7043603527d2c4f109253e8e199830d1f4309f417c4f9f8d562e7a432c865108d3e7629885770df512c625884ad18313bfe77f847a830730840c18c089bc337842e54f9b81f203ac60f4efb899e3bec2404c5986420c9462c4f998cde0b1a7cbc82110bd3e56043833d01a93e4e080810318153e4631981f904cd1f8602d87e09f1f015c0194f8d8e3a1bea7c5c31f06961e946f742eb863e09c417e82ea9f13137432a847c9f0f1b2c1a94f85843a043c0b94f838ace13bc2494f5b89d23d6a6cfc2031b3e055a7c0c21f07da0cf42124f7f87da34f27bec0ed01393dee0fb84489ef3106c1c183f09eef0cdc2174f6d887a3db27bacce10e753dce2db87309bcf103c6f34f7184ba3d8263dcf670b1a17ec7b7840f0ffe31ea63ac3a518e93dbe28f858d0a793d9e28f8f669edb16342fd8ddf1ed718a47b4c82110d93d9e2c68ddf0a7a3d96400886a9ec7093c7b0c35f08993d7e38c8f24828f04240e74141828e006c0a04f5d854a0e627adc45f091d3d6637f88409eaf21043a686d89eab03bc04e4f5380a213047a8c45b08e53d3e34886489e9b1a443984f4b9006217a7a4c7170e593d1e28f8f458ffe14ea7a1c2a5073d3d060b28f3f8e3e162279ec71f07793cee150839e861333a41844f398c92191c02b845d08e53cde1bd839c9e6b17c46a94f338e3e05941de425784ae1122798c71f02ca16a42c14f2f900214f2796c36b08993cae19e842a9e531f643fb4f2786ce1132792c6910e550f9e1f387c70f013c8e179869c9e4337943934f1f85e60fc2651c37707cd01ee040807b19453c761af8446994713ec25c444b8456112a63dc81d1bce18a2639cc7b18e60e9c6514f1b88ca191a78cc4e50a2203526eec33d07da377278bc05d0fca36bc6b58db11e2b002c1584f1380a2026a760c0f91d8130ee07080d901be30ea788c4551e1f11f477dce4500dd095627782150ae23bec2ea82550c253c3610d80f91ca13c2e02d855d108a) (ReplayFast.packedGroup 6 0x300a7ebc7171fad43de2978ff4989b1bfc62650f58242248a851d0a3072943ce38f81650b0543c61ae844c9c9f0db472750ef89ea1aa437150ed809e0282875c6f70e5543a634886e2a1cf1a4c3714fe18cfa3f8437150e5881a101c5064a3d8806102451e50e389ea1baa870c38308360fca184c08b0611437e22d90dd8d26191a863c4730c9942ee1e88aaea16342c456190c716b142c685d90b0a1af435c1ca49c793ba271c4db50db87862c2a86cc2c10cf1435e378853ea1ab0f0c57f50d39e7e3fd40b285c2a1a31a2432446e789c21b9a7a5cf4b0a81433e1c18f8ca19b0fa437d50cb8bf63fb2864c3d11609431e1e18b0496130f0c58450c58466327a28dc6290a361c9a861c6fd0e0222ea860c21f08552c4e20183fd162542fe017801f028542f61e883d312d142ee1e88ae1878e2b824b8c3d307a225c24b6c3d312d92b8e1e38ae2a1730d7c18d50b78a6200ca85ac29d0c9942ce1e58a98a1632a4c1e58a78a143428454b4a7d879629f2857c24301a942b633f9000a15716645cb50a98d5619fc6ad50a7877a429610e810f03a1428e378853ca1430f2c53f509f8816100c4ee509d9386101c54e509b8e1a1aac39d5099865a36025dac5f50bf62ed284bc3e9088d42562c98b78a12700cc1c590918a661bea5e7c601179d423e37b83f2a11b039c70c46e789da1b9a826d04d0361328e1fe8ca2a1170f0c467508982463dba843c80310a23fe24e3c3c7138d421623782a7854e1932841c6fd0dfe2b0a840c6ab1f5941fe10a80d49b3f016c6cf507d8cb6338a838c59320e141ee41788491ff141be8378a87080226da62ac367088d314e629843518a941e60848144a0ef16642c68b8a95b32a6c54183cb15b141d610a8266a0e7048c4e6c90b078e231a49dc94b127a0f2c49d43e787fa102c20189cc86ef0ddc1f381e8a0e31aac2fd8ce2a0df101c1fd89b4a0db16645564eef844a3bba6ebc20b1bad01ce07080729db7063476d502f81c240ba80bc323202d3e1e0738f869f6701747d94efb81c23bea6c4c0e31b113c2e1088f0a9df3137477c4ee3865a3b8a6e2c3211b89219e070886690c7037c4314d558802355280ac20d20293bae1088eea9f7313747dc4f9184363e427d5c3371f553ef610d8fbc9def083c77b407b8d4601ea174c32905d1216e072885a90b3038c42c506b89aa2152426c32b1099211602f88448933133424c502584424092617c221185d33262f18cc89c6b088c71a4f9986863e6273bc2271ced3b0610d8ec082ef016c0bb45d584421752675c33b19d541a632f87429d1f13bc747506789f6189a832c383077520160908804a0c71a3c6a047638ec600040068efea0c3208c006847aa0bf0e9c824505d8772233a5ffcbff0565416e0bd8c70a0b3037c3a14e43874e060408080391c86054405880a520af0ad46b7806c9c8700e43b98d251ad61d5c15a80a71c8541561d388c0a0a735c403650518df20efa827c45108fd41360b881070365412e17e8e668e872ffc3a1504984de0aba823c4f3201b089c30b4c8f84ea40325d0c053028929865d086a714c130de205840d1435076e0ed8c37191d2fa64408bf702f22fba0c5c18b17d141164c0867f12f9410e8218a8f07a62592821c3d107aa24fa820cd5b1131175608b85d4a07f02d405982af207b1dc40ab40e984de0cb4157404581d20112671c70519c61cea81dc45919e9126622984ad093140e61fb842ea06f198c76b5033865a0e8c6b95031831a037403650298086119a812c4eb0bae185a76dc2051db53ede111842c9f2f09ec1634f4985e60c523a2c7450381342619180e70da23422623cbef0302311a5e2c5910b2a165c5e2490f8096362a483c90f120e164c482490f8b32163c4874f458cbe40920f7c1ef01353c3e290853a9e0321242908f449b5709bc8154cd39f2e18b2668c1d91f5d333e31a85c50c2530be2eb81d08a6f0e847c041e18a6e1bea0edc1e103b630ba664c06300ce160406680c90bba185a663c211198715740a94cb1897a33dc2ee8472995f009400b85df0a9211ca2d9c021002e05142d9813c99570ea441b4ca98df21bdc2c44c8781be0c8441187e10ea2000c0364c8384ea359a379c3271b5509e6008848283930724814427784f209dc3794c818fd61e62638c32d1c51310e60682031811301e0068482980b1dac0a848cd8e0a1cea447c3a9065a367a2b4c2091f6d09a634a8c03111e23340c080c90ad202ec447817504d240cc06680c900c618646384bff8026001478748cd819215a405d888f02ea09a40308c05119a2ffa602c569111e05d481948cd919a1caa447c569111e033406580c900ca018c81a842d1182236c44284130b5e186463f491190423dbc314811b0e2b08ac0d445698ad21a543958715119a23d427a8d2d12212fae031806117d5300e38b872a97e3147c29d488f97e21cb403180670b02033406587150e621a5c36188ed111e23ec35588f497f3114478048cd819a032438b861890fb019c0318061180e2fe42aa8c028ad315a443e872c911f019c0318cd119921554643487d8ad22fc406680bb0e2a1c6439886970a32223c43e88cc97e303340648f490c3118ae0c28bf08ad315a43154beb91022fac0c38bf582fa2fa25f5c0631102018444fcbf102f22faa440c18d031206046214843856e))) (q (q (ReplayFast.packedGroup 6 0xae414351e59cd60b828bfc70522fd478e33686faa3c306941714025802e009423950c79ea2431a746c69321a20b048ee82a31d19477e113842aa3bb1c7433c51db84a611328ecc16303612f7e1b58cef04a63cb25dac05502852d965b28bb517bd475e1c18abca3ab0e0c5714abd8e3e403a154cabd1e1e2b3a094c2a90251474e1fd8a0aa3a32ce42c78b3aa39f1ad434e50918e364242863cbc1218d470604491c0a39b089c1f951cba3363ff2534c67714d234727fec52f1ff945265349148a3930ccc19c869ca38f0ccc17c5167817a459a8e2c21d02d93f7e0e181fc988f1a247ef418995ba0f344b24179988e06240bc8bf695ab2e6456a8b80a387087c0eb51c188b600ca58dc45b0dce12a258bcb1b0b322c5a863c69b234e007401890c6a37f054c0048822a1bf437c2544e9587fa3a52231c463095146f60318223022642dc0b951bb9686104c57d5171817a45c2841c701210545fe387917ea37313bc24751b78aba15a2887c58b0b0241da5e0c69b0d3e09f48d344a7894e1a6a286c50d221e2f028dac6b50d3546765778af50b322bea677c6eb233a1b92121c1c30846090c0b08228825333bc8d08128a3671c748cd86fa95b7104456d51b188b2468289bd1a70d3544d689b9134a35f0efc8d6c1130df546ae05f80bd085504a6094839aa3531c7c84851a78d3e469635c82f8a347292c2cc8a46a3430dfc1c08032a3370e148cd519f80ca032c8c44d079a0e1a728cec4e70a29466e1c38032a333139428a514ba29625dc2cf8b7aa29716742cc897a990f17843084bcd80ba321a5dac5fb179926465da89909f5b05ac2c04973a2962e024b4c96912e52f8638f8533070e1bea5dfd06d07a22efa3a0c7411f5a2f842fa8be2a32f090c114519582ca0ee266ec12d073d32de2e18f410b71326e8368bbf192b0f441e18afa977f2d0c59c859916792ede21a84371929265e2088cdc93232edc3008bbe931f263c4cb86011321325e64b8435087e326a64bccb7086e325a3b1c05f0ec5464e2e38fbea32305a479f410b8216043437d50af849a42ba8c7c41718fd341e34f84ed1a0e191c22d85ed0bc212a2683c69f09da0a7418a86dd1a0d463613a8dd6a3171044840518980c6032421583b8a30f182c0b48588a30b1a8c7904d078c920c543458d06a30717842f682f30d3a1a7c27684a908b642d24b9c97316b125a64b4858f12d216744b5518187a2283a5b3d17516ad2d8e2cb898a92d32d442cb896894bf2e044c08591171525ce5b1859112e524de52f858f0b3a24da52fca5f0b2e24d255ccb67157129a638d867494cb2994534859112713b262c28ec90afd446e2048a3894e7446c49dc72312760f54539517f8e1a2f5a8bec0bf017a10b28bdc459092145e61718e0d05bd34fe3008d3e9797148428f8bca9fc31c1442488691fc21c9a8bbc337085945d61e88ac096b7148428f8b5a9a7f148c69f51738e1e202c39d4de18e1e18042918de10e7545c6060861a977b16dc396450d8a42148c5de45058a1a141406a480b9016158a2e5c6f10b951e4e3fd8792a1ab039470c50c9879a25225b3c3d116a12a165758a8496132c245a74ae38e3e355a56acf6717152a565b38ad494fb2a541e88a7c952b2b8c54a4b09a1aa2ada569cb0915a52b8657083cb219229e2570cae1152545be07386cb064a36f25aacb5507a22af239ec73d10713dae7b5873e99a713ec669516d8bea17ec5e5498f8bea17ec4c74e7980ce39e28b5cee9092945a62c1858509de185a8b3c0d10a2943be40e886921dd0df61be8428a2cb1c142028fed22c710dc6dd5161869232228afc72b0e621c5c2dd50ef8e1e17ec877515d8bf6426a8adc4651e1d45663868b86a2af0d2436a5155849e3cb27e7c41b20ca0ee438f8fcf02d9454e00e803108e545463768c4ca29f1a4c151864ea29b11a43264a4394862a742028a1aa29726042cd8b98a0db2a9c8368aa0a12b410c5568981079e2d0a49dcaeb127541de8a59077212a2e025e2d14b20ee44dc4c68bc51779452e5bd8b990b1e2e128a4c48d0ced451e0318061035d451627d8a9ea2871bf441751418b262a8a542c94b150a0f2454e513f941e1014547513d8bf617d4562513b9f0a06a21fac3f307ea021c1c45139810a021c1fa51378b3e164c4bc513592f6165c5c2438987120e2c0194aeb95d610c488d83c3079e2572575d11b15d60f144b9513387121bea898c5b50e6144be38e82c10d1619d2896c41b20c944ae2738518a2531aac33f86d295cb2d9c1e383d115c9449e33c8675224b13c42465123878e289a890c5fb0b26338a347c68f1a2d12e627d808b097108c62fd8230a23f106c2244f7590ae1c3435585fb1ee9436e2fa8dba97a71e2439b4a3f881228fa4d8c4091361290e201840914852d9e86d8b6696cb18042fa8bd296132c245b2511d87aa251a50bca99080a285a88dc3d1078e0f4c4a651198b163c8637e8f2095ff0f1457f5117852a192288ac6890c8d444e38d86fa94e70f34539511187061c6437d481f903e3fe21fcc38307f1443e28f8bcca1cb43944ce8405136d268e201840b0812268a877c73b21de189a886c5211899442e2ae8c22a21320ac3f251078bf61cea882c41b189537de6fb86eaa2071a4c3755101870643fe38e83bea1fb0a2432450fb8b5e1c5c39750f98d22) (ReplayFast.packedGroup 6 0x23c40108017241e482c2da91fe8be709ac0f6858b019a032430c88f100ca018c03081a9045617cc9058629103633846ef840f240a4172396c383077d17ce48588f084d721f447841ed819a032430c871911e2018c03081ed035e09ac2f9872d10fb226490682688e5b16540bc45f38e5a2452135c06300c206bc13588890b3e05e2135c06300c206bc03380650b2605e4906887d198a32b46428c491232390a0fac5dd241d07b606680c90c3223c4010801704d605140a185f30bf621f4134891700c632140328cad02ea01840d883a703da07d46498c4101b200dc71045f38042005c1358143028a23c438c88b71116239c03180610be5222e031806104d224542f9c3d12406237a135c7190bba483c134826b116e2454486811b00ca018c03083d1078e0f4c46f88c911120ee4896812f0362103c46b88a30456354c6aa878310d109ae2ee920f04d20334064861911fe21f438788f10192019c03280630042005c2c98cc5195a321448c8559122209ac0ec813d03a205d46498d8d0ee635ac74e82b3014e0014710426b8e1e23c42c98065195a018c6428067198a1564488891904d621f413490c3019603240108017004617cc09e889d03a205d46498209020636343b687730ef235ac0df8c8f07b632cc6e282f923120d7c65d45f38e1e23c42c98065195a018c6428067198a1564488887d025e17cc0bd820307a237b4001806a8be71c3c478859300ca32b40318c8500ce33142ac891110fa327c0f681f51926310406c85f307a6222a2f9c5930e1e17cc31484d51036338413b8d6d0e7d09ae43e870f04d223c40328063117622e42c98523195a321448888a904d6226c0978cae84d722e447880c9004207640e88c93037622ac870826b218a22b2473c72d24151c6683e87190e5309a447f47198e5241f447388f123f6422c38c8717240e0f0c45b508b8e52239c45d89150e3e422a8fdc5fb11e1239e47888e704d21c5c2fd88dea0fb1ca446d852587a222c2080c1010a4a158a6c8c4dd04de3642394d1fb20fa22c439483c711821c74904840f10ca19f447dc06500c223d485482e306d623ea908c3b905c6103c33e8864a3f723c439491fb0b2623b2904c06500c60ee26f8c1bb1be147d61e383d310f541f68fd920f11621ca439188f107a6483483e85dd0b7141f603180610042005c0d781b1049e17740a248cb878e232a657c18110f1246632f907c922348146a983a710151ca68fd88f10e5222ec45b890b8bf609a2394c8f124121ca48fd920b019a032430c890b122a245c033806500c632bc6568c85198a246443489110ffe201444c49198e061cfc39d83a90cbe233c38e8918995f482439491fb0b712446031806110d221b43ff89108e5347ec478826923ea1ca49078caf0c8d483e47885fb0bea24328fac719240e032403180610042005c1e2920d23ea4132906c5fb111148268fd9208a41717ec48a520991fe23c413485fb0bea177448652078bf62322902c06500c631de1d283a318ed47e68fc88b0a3ef008400b91f6a407093c0d851fb8e2e47ec47f5201835247fe2f08144a3fb048c2a051fb91621c7c8fcc3c7118147de0d891f5835e093c0a24bfb8e3e2fea8f9c5f110c947c615082dc86f70dec21451d98d2a40d28ebc51f1f973f2c393514f86ce1b9284fc347088d245e2a789071216163448b509da13e4272817c4cf205d3e1e1928f869b8b0e9c6e250e58e2e453a4d1c9a321c93e460758f90977b1c645de488f80ba223a6cac05b1b293c0e1028f029deb0ce477a4e85864e3a126bec3211af946ee1d180e8a32f0c8c3b387b5202d364632f8d911e8946163ce875700da00141584eff82f640bc69283df0022000c77f456980fa15a28a7c5ab0e5d428602a84729fc30e041cd4fdf81f2376a220c6930c910d26202834908813d56200882e9a9319fc8c24cb586723e9a64cc3590889321e78d8c4c90cb21947fc4bdf8bea3522012c6931fb617b4012416782ce16148dc8582976f1c741608167077d2bae8cd91a895cb059487986f91e792b8637a86f702312b56237914e804b1a4c0128a85853a1922012c5eb004924ee38e82c1224d1d062358646804b1a4c0128f512369090e5db8cb5087e3262012c5e70049070e57290a0804b070c8f78693218e191c3248f511a6e0094239869b0d3e00ac35b86b917be2a1483b82431276321c1c185e11c4e1d045da86eb22ce3d5470d8e5b02da2fa40fe898f07da325c4b24741a15e2e940d883b705c5090e34991ef0386431c3248647004a11cc7a8869b0d3e1adc35c8bdf150a00ac1b68e3905aa17843089095048642bc0d9811b0e8246ec56a4a8580562b848eb893b99b60b8c5d28a8515d624ea5d2c07719dd2b861b68e3905aa425485791d88e830c3c1e583d114e90c3e54783c715b9070e2dc85c323de1a4c86386471ea20094239869b0d3e00ac35b86b903860c3c8eb8cda861f42bc17191e100ee3f0c7ef80d483871a4c86385c323de191c239802b1ea21a6c35c80250d6e42bc79686a90d3e119432485b906da0b2436f830f1c7217848ea81c303fa046c2e185b902c6162c8418ae1148646ec3a08a5110d21ffc41785410d4e2e92570cae10a821ff43ff8ce11fc2233420785f1232d47be34991ed854619228f5c471229d44ee89d81fca3d30ee41648648a3cf)) (q (ReplayFast.packedGroup 6 0x133c02f800d24d612043f28daf1056205c3fc8db10d0a3a2c28184150bfe36e2935c00d0d960c940738ef9069e101432a84cf00be2f9493587f9106236c42818e8b0bfa1c3c20a8dbaa4d71b2c32a88290d013be619287ad0fd23be2934cc150d96039c32e8c2524d238be3f287591c5e3e22934c65524cf20ac340465d864a039c9038c110d96133c5f282cd181e00ec03787510eb21d6c3f487b50ff60d3c1a988b70a060bec353840505fa10d46098c1705023dfc605807d0d6622b432e85ff1b75499616982d918223644607526386a6498621f8c0ca4bf139492ec6350c31496e637848ca2973f3436386c9183e305419b883e9c93197c22884dd090531be2bc8bfd8e72308a5a7c4d301c21b2c7658e00952339242c44973a29625ca259c4b315220f4c1e78b4e95232a441ea8ab6950f12d41ff8405150d15c62b88577050518ae3158bfd030231ba315c1930c55372606e8dc8a4b33e5c1724c618afa1bea515d19b1e7926160b4871f0b0524d649a8985135204844ce4985823a047c5094935926a246c091892c92cf19bc7d244b5880610241fe8a2a896726144a083d112cd12b62568c610966307a256c4b5095a307292bc32311593a060708e8118a149560bd8156a44711447c451cd840615540ab5159899e189428150eb82ca16e26c9c4df104531de02a814498a312b46c94c0382b604621fbcc7718fd0fc61fb821f07e127d61248642937f249c4fa8121137d18be395862f18a2300a56dc41315b53d968e48d1b8d721b92601c71709ca346c30c85df22cd18be3178730939f101c1fd89ce8c5f18bc32348818e1e4562317c62f1101227e7b28f0e910343ac60141879102061c44f4c038a92300c2dd50eb8dc61adc37592550b6e16d42d786192446177c8a986490d3e0c3489b90eb239949562db85af0c21488e2518f50991712fc2e691fa98a318d43984c4584ba1112619c2a1121530ae33e864897db13ec31648d18812022c09181ea83bb147c2c7853c83b7076c0ee41b9878a2342041c083010a07f404381b917d921d61af922283bf0b0417140d9806e1a1c06c882d0eb506e60438c2b18a231140bd8874836f30cc0ef8c8a802b06dc0dc8014a4a71bdc33c52518bb61862927c12702be16a40d742a788e20a9a7a4c2f31e92493618c80ed0135492e37e867f19114926206882ea48f0e9c6f552458c46081c11f524389da3a22250c4a10d3549062788e60a47f175c68c523d84de0aca91dc59d127d48e61798f78a46f0b6c226523595420f4459c52338ea201b2918ce4500e124562628f12920f241c48a49f993f204844e1522f82d600b4163522d849e06ca915c35b057a0b8a6b0c0e71ac148a61b0831aa44f159c68e5225821600ca911c29d06352bae5758032996b13cc65a522189e613ac34d51cd8442473290fc52f08c52fce02c805b00be2fca01fc323007d380e7018dfea43b149c90dc71f02ca161290cc5f51199202e387880b0e7d407e2ed85e703a1119e229849b203e119a798c5271e61201e5f8851f100d0de620b837907c5485e0b281aea42b0e8c9075213810e0cfc7ef499b97ae266c2c88bc6a41f0cb415a520d8cb6408a905c2fb07b60be26cbc65b065a365a903c4dd20d1036606c806ea40b138c2494c9985820b7a634c65b0cbe31a262bc2cf2189313e07a8cf50056035420e8c9883bb308462781dd18ad480e3c787b297ef05f40c6819117ed47fe14282f8a3f713ac80c51c5850a34f2701ce030695469e3c7823e8897103c22551998e161c245784bf5822605ca0c3c187045622045fa518988d600ca862c3b1088935861928d611f0d3e2e13882fd1f151e8e60a8c0f0f46304a1e0cc171812302c60883c1182537ae1018deaa187080c0be8deb9bd605426b1c07f063e0bf46b1509f863e0d4a67ec22519f908e60728238a117043c8e2508782e205bc05e8eaaa0fb13a422f8494a0bb195c81390598f4220b434042918cb60a4423e50239e2e11f474ec00d0026359a745c6a50d65394626f84d30c4d392e6fa82dc95bf392c56f83d114ed392e1e583c71521390e0b281b09c2b04d41cf4da1995e466c5714d93899a13fa6aec6bb0ce9355615090eb0731354e15f80d4996746840198125073532be2448678995b147c2c78c9fa10e14f2532c6f90dee160a49bc93714c9321632391a7097a431a624c6a91ab51b9e37386b70d352da635b869c961b091c48cc41f08892446207909e921b0dac6c9490b8d16192247dd0630d2a40d466d82de91cf093c22248df80ae47021fac06307ea043c01948d786424162467cb0d16d20f0c56b48bf842a021407c8da0916f039c72548ad80b23852455c6690c29226e25690289117133c2aa8eb690fb03d403082271ca11cb6043833b01a91ca626a845508f509ae0878c2e84d308240a941f584223a2a0f6c0f50c6a4662065c1f504d207b438c88b10196019403183d1078e09ac45f872d231109ae47883c7118217ec2c5806700ca018c1dc840f10ca19f433c88fa83eb09a40f688b70e46162c032806300c216e42e083d1078e237c46483b9081e09ac0d4844305c619f40fa886484d71c8c2a585b884d309a448a87191ab909a6394826b02ea07b42e08269241e05d406480bb17d61784131472984d605d40108017204517ce1e288ce84d71ca413581ed0be6) (q (ReplayFast.packedGroup 6 0xc052820f042202140368c1718462f9c1a080f105a621f462f8c251a12307a69dcd6d1822061469d8be701be37fc3a8876b02aa055c00880b308f534ee0c28d3b099e039c23d800d1b3e30341698c8b184934ee0328185183e32c405984dd09aa136c0ab8c27183a308c3b98343011238243da87c51e1a305c606843510b2399c1ec8d830e0a1a9469d4cb19d6e3064025872908f630742278cb09adb061419083a704de412481f879d0f4234943f38155002211ea45bc00f055d09e63548d6d116e302416d8c15251e05d444d832509ba197c1d382b50f3a1e8469287e704f20552947c0f1121e3064228928f19f2197460f528f81e2243c60c8d6d0092303c62c889a9b5b0bac6094c599c92197c3f28d6b204d22de6138d6d01e2066c4878c19116e307c16c8cf9181e006c16d82d31cd230546088c59074239246d69048916f401461384dd1ada03c40cd890f1832114423d8daf0ff213d410b92910d96039c45b8c210a0612b430e861f184613ac2e686169adb03c42a78d6d1812066c947890f08a23062947c217033605b400d8cf9183e1974802c2db18293ca622a84d50e5211f43ef8c270cbe226e1698c108fbf153c3ef8d6d1812085c44d4d6d8a9e03c42aa855d1842308c0d386371c0e17ac2dd489b81e2066c0b6908b02e2401400d8c0b07420ce41a2833f068633e460a8c171826304460f80e704ea35b23efc54f01a213cc61185510aba308460481a702da006c688404388a2133c7e68d090522305407386d124d6196c6088343008611ec3ec84ed183a3144794889a8fb303c40308e6101aa302410d910a8087010c22887df0fb2226c60e87e70eb61f94415929317ce342414884ed182a1b449478680a5270384037528f8caa309c32d8c11068601943f3875b1b5e3f34267805f01ce3c1c9478be701e203540ff82191b620c8c60b4291991630847358c1908a2133c16a8c0f00860a4474fc2cf182134266458c211cd630642288d089917322c60c84512525342661386c71d15322e7e680f100c2133c02f9293001a004c22a8c1d19163a7c27692990cb611dc60883431cc2035460481ff043608646118c170c3e342460a92970eea1c940c2880f0b454a660788061099e12042a785550aa2302461182170336422c8028cb518be302c1a18c15182e082c60880e72055322e9498455183a133c6138655253212042a88c8b18454a66363865525314a4e9498c270caa3e2436392998fca20ac776529381e2133c74f847d08f6196c2a785550aa230446048c230686085c0cd84f320093a7e7e680f100c2133c3f187e51b5e34946b587f91d3e4a5c60a929325294a5e0788061067232d47d580d51cc2308c60b821518123e4c1d281f49d3f36bc3fc87e51ad61f8c40684cf01a613cc61185510c3e4a5460a87250b46061416a8c09181e0b3c608865b237609bc74f8c170742110c7db529581ce1b4428152938c3e308c10d80d5063a0cfc1a18c13182209d432d82b0a52339ac60c8451082a19746125265984239ac60c465da4ca1972947c081183a01fc6098415251b1a646134eb385fa0d3a2fec4dd106a38742408ef9183a17f47598c229d1719547458f88a517347460d528982fa3632941c05d0ed2359c3f78013093d43069418be7086210fc60a90c1181601f46b3826f250b0b5460750c1866e320c60983ed2181320e03f8c82a50701740c69283250a48cc03f807d08620e846098f8118154a1e2b58618a50b06348c2878f1b0208dc60481d924660e8c60b928300fe01f46098c0b021e3eba941c8231ace1d440029030a50301fc0408c13183a13847ca5233856a35cc6c38001246520c616c8c250d920cbc26e865f24fe20c4359527f8cbe13746d78dcd08fa49f60098f44a4f71054612905924f30b645f3505981ce0cbc9034fc9844e139403080f51f2a3f2462f4e0989aa133c60e8c1f011221f26e8c6c90cae3f341908ea109ba134c26f8c1b183e308c033822720b2001413a8c13067a3c3443e8c0d17ce382403782b50eb20e843da8dd108594166364865706424164158527787aa3802704cdcd0f62382293ac32100ba49ce3b39271902e1aca936cc1f0ca20c847728fcd00d20d1c6cc84cf09a6134460d8c271846019c6858c0d01fa317c60b8cab181215e468e4ee58002002c7724d0b8ca2086c27780670cde30441908fcd1a163c3406a8c1f01e22f9c937926d183949be04084cd1b3149b6277821b00ce3f3468580d501e22f9c3378c111a3a15e46e2cdc51811342e3318c250cde30443288345067e1af460b8c130de637343d88d0b183e1b4480b4e299812060c714516f840608046048c0b0bda09aa759c4cf22de20c43f48daf0fea11f445b801308a212ac7598c18a2df0c9436584cf0d653ace2758089064a1b2c26791fb0bae302c10582010412305c6068c0922de304432f86b31d660ac28b7c06303fe1054612834101aa03c432ec65d17cd3be622a8c1d08a230640088007001a105461283250d96039c267805f0ed202dc3b38e190ff61f4c3be87a90956140c30e86b30cbe304477c8c2323f640942e28c0b0c8a070460783db05d6304c67582fb22dd3be607386cb0a060c9430f885b1842303473588ad17cd105677c8f870caa1b2c267841524d711f4745d2670fc91056365832501ce3be41a784050caa) (ReplayFast.packedGroup 6 0xfb42ea84ef044e3e5406b805b010213343b487ef0ebe308474792b7983212c4229c45309351d7e06b805b099a020405b878f010e05fc312875f047e07642188faf1f02006c01791b2a513016c7ad91b91f0630740178c211f5e05fc0ec875ea0bf307c0739004a05f153c19791bf205e195c61282d920be303a8dfc79d1a4a0e9c0ab502f865e0e9c15a4dcb8022004c0a98771056135163f187e51a4a35ac0a98b5d801e0ac2409c7f90fea36748df480d97fe1686328865b0d861b74612455b80c203cc06a427787420ec49448c0884d7179c135424d984609342a88c21033a303410385570ab6361c92e83a102ea016406b85a1182e0ec46088e010eae1d6c3c787fb04ee208c00582ae84ef081c06b80c1017a02ec5f283211c7a0cbc60f862310b608fc27e843d0d4620bc42b883b04ee1b5432d82b28b43081c3e5925d02ba0e840ba805901ae02f421b84bf255e305407d8c1f0c46372c11f44bf80fa02b40008c0b083201ac1ed845783b2073a126cc2324ba093461188131b0a030430e825b181a081c30285c508f61ca42278451183a10ee25484bf183109360b2925d1b0a0934606820702ea035c06080bd01761d8c21d8c1f01f638f460a8c11087e431459d443b8c462e12126c17504563e6c12680f704b2096c0ce8c151842187c2a889fd205e2d7475b847b101a10ec22b8d450b414ad606b8e00a56701a407b81a924ba05940ba80d701824ac47528c1b08aa3912958c0fb183e03dc60680d7018202f460c84b11bf61d443ad87d70ff6126427e85c50c3a188c3098c22a55f081419188229c8b11f47228e00a5430ec460b8343075e0edc92e815d02c2018c0ba83a1011213b406a80d7254230840ce8c0d1af64a9634c8c129af710dc102807f065202dc6bd87cf03b239b420c8c0b07b6073a951c07f065236c2950c0d7011201a40ba858b036603dc60a84351d3e1d5c3e18d83184a1a64945c2cd0f4549760b0806302ea0e84265902117ce4974952928b1836135426e92a3183a309c608808906860352945c1650996124c0318165204249740d992ab183e2f9c054816102ea0e849508c2709b2137c60e8c2301124a2c78682c518214a8632892130cde304c60892a1191d4aae05480b3099e133426884d3183630746118c27011241f465a8d0b182949768108be7015202d4265816502ea0e8492e8c1f099e13342698c1b183a309c752907d183219443378dfb18221d446c382b4a4bb40845f380a9016a132c0b2816102ea415c60d84db24ba308a82bc3a11d4a48142468c190ca21c74774803d075e415c6085021833e4082945c1652556308c9458069099613d40b2816102ea0e84957925d03654abe0318f9b25454aae26d928a9c7b0c841938c151c7a304a954c4e724b940860b2819b2552307c8108c17075a0ed49558c1b09ba4ab66b68345184d4aae7748cf4a553059495452a582ca4a940d980f5183e4aa626784cd18364a9e68e8c1ca54b02a40598f9b01ee133c26684d109a6305460d8c1d1846309c685907ca043408407a81b2a04340840d952a3815202d426584d509ba3074613808901aa0cfc6098275055e4a866b78e00a04330340b2815d02c2018c0ba83a10166132c6108437189e306c26a84db09ba30746118c27011203541a1833f067230446098c1504ea35f43cd81d9185e302a627cc4f19ea40ec902902123a21a3c5a1529f833a37e27c7ce271f1d3a7e0328dff00da303c01a827b007a00cc7138c18918705d40c98df918411f7e23e865b1d3d1d267358c19034e18dc94f8c1b01e2381c9508c1f099e114402f80611a22383400c801b181e37e40218c09184a09e416d82d3184e30546088c5f0fbe039c94c83a7182e0ee423d88c3041e1d22950c5ed03d94a7e7c1856720c61702852c1ff040608046048c0b033e15ac087816c8cbb039422a805f099a020416d8c15253219743f687f91b62081410382030402305c6118c091816043c8529159253b30840cf8df8a14b13343658c27093e171485285e7208d4a461d88c108cbb133422a8daf08fa1944072805f01024a6432e8c23040e188c41187f510b64a4436286cb017e03043618c268cbb4a646d787290a9e373432e82050406080460b8c0918163e141d083b118224a6e824929a8cbb197494dc2d9181d197694c805f0102133407288230f5a11546e6929905a619746088c27087e46ec6d58353182e19443628ea6a5330c8444d4f2984de0c84267805f01ce030427984ed184630740408f29181a081c31188231b621fd46d79290a52f10fc11f5291899e13f439484b10aba1544487928f9812067c6104f298102133c02f8f290fca36bc6b58db1055e084410683a118123bf46054f2988aa3ca423e865b1849495e02f8c1501ce00ec03787511b0a361c92b8c11064209bc82c82af184e0e8427984ed184630747da8729042208342a78c091f0a302a92bcc1501ce00ec037875b0ff61d446c284cb251e19449348c2709e613b46118c1d01021ca42a7855d0aa23024610819d245e422c1d88c0b182e082c92b528f8996039c70e8c1d09da309c36585fd8bfa140a885c03b1e2138260b98c089b3f317c8854d6d89b638246114d3b9ada30440c28d9f1a760c7c1928c13184e1ca481fc6991839367e03287e30fce34943ad9013239a05540ab8c0b181a))))) (q (q (q (ReplayFast.packedGroup 6 0x140682e8c0e84f309d41908043184a3f34078806102ea066c60483a724260abc06a879d068a1f0c60b84351b05010e2808c1b008609e460b4501913603c416c8c0f0556140460b832d05b630541d191bb086a1e746e68d250f861ec43ec8c271dd640dc609801f05fa362c688834b0336308482f85f718111f6616c8c0f0a02305c8dd8dcd0f621e743e18d2505b6305421a83a305563e1c60f87d918121ab42fb8c208fb30b646078501182e46ec6e687b105b6305421a8f87183e138c10b819b18de3ab22fbcc170292061410783b907b2055c2a98cd50c72308a13cc2d30fb23042021c279184e006460882d905b6303c60a85f709ce3ca460f401980320d0410c80f100c20b2c16782d3181e30546128fcd1052035460d8d0909ce307c0218c8b24c934267e68061184e342432a86c9183e3c3468784e11846308460e87250aa21ca4884868480330d0410c8061003201240258c0f18320b3c1698c15184a20a460d84510086307c7ef8c270d923a2a414c06101e208647e6834101aa138c60f84f1184e1b1c2748c1d09de308c265867d059e305437480e71052308473584c909622dd2414c7250c3e140c343c7f910521a1a74dce9b02ad140628085f69ddb0cdc10c80f300c20b5416d8c0f184a09bc7e68e7b05663eac41f87a109e2307c4168c270d8e3bb2972ce6b05aa0b6c32552e39eb6307295dc48f08b23062356c20f064610d495d8be701be36040c08c110eba1f443da841906960d4c1ed82fb0d8a33ac609807f0ede132c3568c27068619bc36152bb868e03c40d387491c1a362c6118019003e4aec0688739091e309c331866f05bd4aee03383470e72309c2788ed7206e035415f82dea4270c7c0ff821b0432085410b8c23182e302c604843507c20e947c984190f9a36740fa8eab18353bae27880f100c2021c7fd833f182e0354730832d03fe086c10a8c091846302c1d48f931d561dcc3e887b51ad64124607827d05aa305421a82b5083219441ed86c305f21b1417d834c9d57404c775854f1842344400f91248fb30b6460791bb0f3a34943cc8db505b630541d18279184e3aac6098087067e484c0688215042e1f6495d8c0aa4270cfc04380f100c2484c60f8f2901a93aae16c82eb181d39a67e680d48bef01840788ffb18260b6460782db182a0c9c13782ab1cd20abc3cc8db505d5140644d84e909c613bc265806101e208647558c27200a0cbc16c8c0f04de0aac02e8c1d0102308c60f80e70d964b8c60c84b11cd20abc3cc87a11b9a1fac3fd8db1093217dc28052e3981e09bc15580f1121e066c7348c09055e35ac8084eab868a40dc278802b01a939ee7e6865b0cae306c73d8c269cd30e840788c11074e3024734819b1d554b860718c0d01ce307c05380d700c21bcc15a82b1182609bc0438c0f07460e9c60b8c091ff635d42718c271062306a939c0d3019e1ce461186190c3a18e431a8c0d184210e40bf823ea4e30cec609807f066a30541a18c2700b60c7407384d30d9649ca92dcc270d96134c0738651063a034c2a7925b1812016c10792df18220cec60992711f814b7e107805b0752210c6d88dc71b9a003c15b48438012002c42152dd8d96039c18e8341067a3044609927b181e1bcc6978eb2a4b7122492d52db863a0cd419b8c11182e09d41d492d9856e1dc4809508d8d96423296bc2e70d821a7296ac6c50d964b4628c8c1ea59f080c1028dbd98120ec460b434f80fe19bc60d805f0cca309406b80c1017a02fc05c92cf17ce03d4078855b183e303460a84cf0da20c7c17e8dbd069e081c3db8c230ff642948ac8c20a59f09c406b803b00de1d443a992cf0f2a305417e828ea59f03ec60f92cf099e134c60d866f184d4b3e07b8c0d01f6307c06b80c1017a1dac6c2803b0ca201fc9678c1b1df620d4949854f00221d5c3c792d101620ca41958c17184e19b49698c0902f615740a88c23074239dc30c84310c3a08fa969c3b102e646b608891aca5a301644308823181208041028c0b182e0ec47c252cf81f6307c01d92930ca21d443ac8d8710564b34608866f0cd2309c61286c70d014b36138832705614b2e07d8c1f099a133c26884d3183a306c6118c2708be15e48924d6f9ade01ba715c0f317ce00ec07b8c0d01f6307c06b80bf040605ec9658c111c56133426792cd183a306c163907d0742153c0368d7124a938ae06b80f317ce03dc60692cb182205ec101803b00fe030405f8e2b18364b3c16383a100da21843a883290ed6305c0ab83ab0766153c8b54e2b81ee30340798be702f6080c03f805901f6307c06b80c1017a3bfc2ae8dff0a9e308c3a8875b0eaa208c3fd92a30656305c6138ea70d8a38ac30c52cf8062030424752cd899a133c2688c1d1836308c2b8907ca597080c1938d80a59305d40bd8e6f82d630226f7c31f05fa380c7378dee9c13153c2ae8e08a58f084410682071812302c6068efd24ae2f9a962c341005a045437d91a90e360b1a961cd850ed64afc1d083b118124b060c08156a57f339466d8c1b257b194424052bba026302295cc579184538462688e10a513089c928861a8bab0fb42ea8227067a10bc1d58d4387661bea3afc3ed00ce089c2778f9501ae1d7c60a80f317ce350c747cd811821350e1b08cea8ebf0fb42ea82270ebe307468e85d70aee350c0eb475fa512) (ReplayFast.packedGroup 6 0x12bc60a465388aa02d423e87e70eb6029c7e6831f1e22380460980350502336c3368181181238d48de90cc8aaf3f34053831d01f638cc41f84e709c2306c6138c1d0caa0b3c5f384af8592442c607443d8cb62ffa1eec0f71cc109ce01d92930eb220ac1398c270d8e1954340427381a2133c01d92930eb61fec3a887771b0a038419a84ed09e630746118e1d0e5215442ae85570ca21964329854f1842302413984ff10b612bc606819d07b909ce32880d1018200ec94987570f1e1d4c3ca87510eee0cd45f286c50d9a0f740ce8c0d0f7e10c421e837119da0bec139828e87bb2f940b6922f211603fc1d88c0b202a0f7460b47bf81c206349224453868613d416982d1059a19945f38c151876303c01d845318364a4c3ab878f0f4a034492b84f3181a308c0c68207087e188c11f47a586861b0a229c03b0cca13d4278861518324a4c3a88dd50fae0bac6098699183a12b426684528f0b1b1c3658781984a1d961688c148e9330642288e8a8abf0b3c1698c15082a3092082c019181a05f4030855f0cbe196c6138c250cba30743a480f3182a0c8421f9049020a1e723a4c4ed01120d1406a821f181639cc952455f84de006460680e502fa080c03082b30f3a3494082815702a2430421f855d1f260cbc60a8c23010a309c0798c5e8ab309bc7a290490566309c18e832109ce168460a43c18782307c148c05f00323034101817d099e03943568c11074a10dc08285590ee636743e887c50f1a4a8c1ec83d7047e08dc1c8862303d201f405b8323052107a60f4878119c21f1c6518419066223322acc019181a080c02f815702a215740048f93184602dc042822106460cc460a8c2701e6397a082c019181a0394267817d04062f94692878f0f86055c0a88d8d046e0f5c2ae855f0ab203fc00881051f2607642058c23185e07a460e87850f1219744198737184a194c366926a8d5b0e94137832d055e1e746e68d251b621a3e004815087830e9400c8c0d02fa080c1e08c1104de0cb41578ee30f3a302c69281570a9e1574611822124bd0f0616990fc86ef038c19183a5086e0a240be820305f60c4c73382e70f621eb43d98d9d0f821f2c3c78d8d07ae106411b839106ed0d3623282890c95010e16784448033010c13c82cb0032193a078c3a51811006613c82cf182a0b2c60780f11836006460b8e6b0eca30840cd8c09074a0ba62aa8d3a81e309e40788291859e3052078c0f1008630947e6827905220f04613819b0eca006460b86c9069a10d4174434d984a309c3648323068e306426584ef09c613a46118c1f0dd2307426484ad04260204481908c85d309e41658c0f0032305c19182171f9a03c403080d50e5a0af46098efd05fa09c4605834d0f4a0ba21e0c34324810a4613c8019182e010c6128fcd01e230241488c2304361d242778c211c66305434783a5086a0f02347c27900c203c410d8fcd01aa0d0c6138e33182a1d246108019182e1f043d887bf0ed6086c10783a5086a06147c38157183e153c341c6390c310a4613c8019182e302414885018e72309a148c2910ee61f1413c8019182e010c61282cf182a0e9421a86ad18420f060c28d82852309e400c8c171f9a03c4030834309e2035410a8c0b1f260e94755427981e2304428082791842069c1488c1b1dd634447068c13003e00d460782751dae194437987990f2a0a3c17e92e518290a4613c8c210e92308c7358c190a0230440218c251f9a03c4030865b08a2136c23e87e51b5e35ac3fc86f318260cfc1e08c09042e39847ef84ed183e30741488c1501ce1b4462843c19822010c612865b04f230847358c1908a21d2461184db08fa1f946b587e31a4a0e9c159800f03e909e62808c11008630947e680f100c21a0c60c87df183e139c3478c1b08a209e46098ffb067e305c7868e611846302426d83a91b2d09e66088043184a1a3c60d865b0a021f7c60f84e70d0630647e680f100c20f0406783450672305c60a82790fd21bcc60487a10fce413c2a7855102e2422c61183a118163b3c218879a8fd30ea46b287a10fce155482743c185ce139c1e08fde8fbf14046088043184a3f3407880611916306c2788eeb18261f7c06a83c19cc2086410a83c08fbf14046088043184a0d1419c8c17182a039c36883a3202e34bc6b2468f8a0213c40218fcd01e21a3c604819b1cc2383419c82de8d1f010c34180f10d1e1f66706864a8d1f30442808eeb182613c47e6817504f2305473a8339181608542ad46838b1614046088043184a1d940cd8c09074e1c943418c1f1916306c2788eeb08b2304c76b912504f21a3c60a8afb1dda4652341c043184a1d943928c11033630241d3858b0e621a0c60d865b0aaa2e7457d8b8b24a62b8a341c50109ce1d940cd8c0902ea30447e68eeb1a0640ec60986510a9e09e437991bf182a07fc96b883e8a03010c61285011cd630843928c11184e195c3ec8c0f204e1e8441686828ecb012c3b247d98a0239ac6108043184a3044613865705aa305436487e88a03010c6128c11184e195c3ec87df1842140416a8c150fd31c9434288271b0e1fa490a92e11ba2305a3efcc270fb2010c6128c110a02069c71f47d99832010c6128c110cae1b1436386c9183e305416a8c0f204e1e843f3882d0bee30843a486411846340426f8c1b08a21f7a2fbc7250d05)) (q (ReplayFast.packedGroup 6 0x1efc30e8c09183e0874605807d19161b7c613878109be36c2645c0d1017a14624b5c21701e21e8a441c883069f038c06f80a3981a00645f3401590fe1dac00a81ff0446087c49e8c091f26306c0518153184e0d3c7cc4883910610fc21a8c0d0432305a441c87f0ed607fc4b587b10f661d543c7828b17ce00641658c0d181e08fc4418c8b1835220e30e8019181a0d1c0ff80d1017a24f460b84451986308c3118883183e33563628518998708941108c091f263bda441c05f0032303426d8621232e308444183c1033e3022645c015198619bc61380a31812088c1128c8a9987034406782c70062123a4b5c347002a25ac6618c1b19aa303c172866919b6304c18f8e0e99ab09ec1668f99184a11e46134cc392d62f9c145875500b221fc3b5801503fe033c49e8c1706460d2c66182cd1f2e30943288d971846136c6d8800d1c89330e5f3834710fe1f2c00a81ff181e0b9414682fd074a304c6048cdb044a199461dc501184525ae43f876b002a006416982cb181a30946078479184e24846098ce51836017c49e8c170d32307404084d5255d24f60ff8223043e089c6048f931986308a43fc01503fe1d443c587ad05162f9c00c82cf0596303460a8c0f087e038c11f861d10fe336c6098921863e0bf46c4487f85a630941678c150032303421f80e308f2309c328866f0cda306c43f8859213e305c6098223043e089c8168c091816308c60e855d232521fe06880bd0d8a1b449684479864a30ea145c28b182a0b24607803b00e10a2e06f8e00802b00545f3828b0592305406f84790c071d447004479802a0a2c1668c251b2e308c5f382c9182a037c02c83a10ed60ddc3d18c17181a246421a8829181205a40b0896b1106180c957428b802a2f9c1d08c0f007601c43a8876b06ee305c00a8c0f08f230541688c2517ce00ec1d081ff0ed61e8c60680dd086e20a48188c090eae05a40b0878f0f8608fc6c183d90c3a0a2a3d1c217042a30246c68c0a88f300545f3803b074207fc06f806d0ea21f2c3b58377051a305a1bbc2190446087c6068cd518110a3606f84350646380c20c82fb05fa1e8a00ac2c1074207fc00c82cf059600546068c0f1812028c6138919051a06b41bb87731b1a055c605854f043e3e9460b83c118350dde0518c27182a10fc0718c0f05820ae41d087d10f6a11e460b83771e12412c3d1cc1307b633aa23ccc1501a2108c74486c506aa1e8c17d8d3c851b00646068c15087e2592145c7230b82308200ac2cb1e6e0b041d08019181a0b3c60a843f01c6303c0ff80d10446087486283af076e05a40b08c17181607f443f893d12d624848b5888312de0c8c60d847908ee366c781828b051a005271ac18117cd37460be8c0c9b3f40146124d97844a089c10d8c091052303269dc21703223032697cc210306063c10b8c0c9a23063460682171a1f06046044d099812085c0c68c0c9947137426f84d918363146611922718391fa62ae84808147028c10c821f044e30346058c230fd201f40bd882717cd028e60b83310146006416982cf181a309460a817d08721b2407183a506a61ec46ce8d8d18161ce465140a3982e2f9c628807d000200240518c0b042a30340bd806d1a031d443b58ef698a32f9c0c08c1718a2303410d8bfc98a32f9c60b8331029208ac4148c2505a20b3460a81a9088a303c21c886118a21abc4b747e9843e089c6058c2300fa1fa4413c4df05a60b3c6128c15064a1b24071843f20221ed41a947e9844e308c26f821f181601f40ff80d117ce03743c091b70fd2306a3c0c325104e1e02676c3a5182d31465f3882910c2309426e8669183525363228c189053305c1d28829184e2f9c06e81ff129a303c01d8e2100da302c3a882210ed6308c92a854f0aba259c60d494d9052309c5f380dd182e314460d894d1c02308c3a882210ed633566e78c0a99470884611483397ce305c21c832301ba20cc607803b1c060bf46098ce519b6306c32886991e223072414cbe701ba20a4605822119172ff460b4c5190660e845f380dd0456052460b81ff0cde0b2460a844503521d7421c896f0f6a1f141ec867f202d253606e81ff0aba136c3b1832305923052414cc17104e253460d84dd10512536354894d05021a724a6c103182e209c5f3882909b230744a68c0f00760e947104c3b8d920d4a4a6c45f03fe03440648fcd17ce20cc1d08fc71832015c8e0919b120746a424648338456052460b82c9182a11140d48439074a2532414c10300fa07fc1d28d94904f034405e80c90cfa2f9c053832b06620c946098c17182a3fec111821f044e30346048f93184605ec1648c0f007601b43a8876b07be331c2a78c1b1d4a192a3f4c07d0ad239342a7803d0fbf3a9460c477780ce3f3406a8f95063a0d0419b8c131822305413a8e7b05621e843e98ea08bff0cbc26584ef09c613a46118c1f183a038493785ff0a051d4e32a923109010d3e1408c1304f6303c01480230ea619bc1a78d9f18351d4e1408c1304f6303c2a780310052008c3668c1b0aba15546118c2109e6317c1138e2b1f7a4aa407e46cd89e21252329c32b184e0c7c60a834f1c5512be05a80a7063a01947e68455095e194466d82c71f2e304c0168c0f063e00ec60a806f0ea2361423d854f0ca630242ae8e2b0cb3317c6114653844605ca257c0a70ca6) (ReplayFast.packedGroup 6 0x4b7c32d8c2505b20f046074215803a307c2678015182209e410a821b04322f9c6058c23182e03842ae88528473007460f84cf002a30442aa8239181a09e410a821917ce302c60b80e110a508e62aa801d183e133c00a8c1100ba07fc072862502fe09a43ba8d9d0fce1fec407878d08f612047dc84fd22b2168c11c823f001a1a8c2038db10642492a134c17f002a30448e6893d1051007600e87b3182a09a45f3801518220a2c6048223182e46ec942428b851e09a45f38019003a1ecc60a828b184a005460880bd02920e9c0d682d5181e09bc15988b7069b007c6c5428f803a1ecc60a828b184a09a45f380151822034405e82d5181e46ec1378c17044630241d382af056615641978651116e306c613801f09261b7c03c8518803b09a45f38019181a005460881ff01a21e7469287c30f9e0074604817d069a3a5c1d38c23181605440ab821f01fe153c2ae8c170772306c19684370832124c67a83d707b600c42308739071e0e343358c26803b0a2c612826917ce005460880d1017a007461087d90ca2196c45b8c1b003e124c0b18d8a803b00546088223182e0cb410e8c0b04d22f9c3d98c1505aa303c137879d0f9e1e643ca8019181a07fc05e80cf033e362c1d184371b4a007401a84191826482c14747d98f4220b414585f718491ece1348be700323034071828b184a005460881ff01a202f44b585190c3a1f640ba87b3198633ac60b8439047e1e343e083a3242a19fc1ec4ceb82ea187400c8c0d01c600546088223043e30247c9843f248d330e0ba8019181a038c0ff879d0f1e4a5a3ecc0bd051609a45f38e5b0fb122de328865b116d25ae36287b2916f33ec60d47b3802a09a45f3828b0f660d1c16f47b380323034071801518220c840ff80bd1c1a05d421f83530f621ecc6ce8dcd0f1e08fc1a68c230c4230840cf8c09074e22dc0a8434d844e330c60b428b84d22f9c00c8c0d002a304416d8c150642038c1348be705b2303c00c8c0d002a3044145817d1812088c10e822512d6305c6058c231b9a01f46458fb2851700546088d091846322c1a6807d0012302c10e821f1812305c14583a919d534266848225181134261108c0b044e305c00a8c11075237cc675c77119d5322e26d8c8b183533ae00a8c1104d24a6c5f3434d84d22f9c16c8c0f002a304402e81ff016e1d9c6928d6b12d60d34604496b802a30441118c17074641221a6c26917ce0b646078015182201740ff828b1f26087c3568c168517005460881ff1d8d09a600a8c110516305c111821f0f02302460582691a4a3a5a134c269184a0a2c60b822718461e0410f8219181a03744b58c1b1916302c03e8015182201740ff87571bfe303c1a680b69917137c26b8bcd984e322c60e434d802a3044190834c92d70a2c60b821f181601f410c8c0d01ba089c611822318123e4c3c08269184a005460881ff09b615746638bcd1a4a30543ab8dff0f470b5c607428b84d2309400a8c1103fe034405e832d0f46302410e8225042e302c6118c0d00fa03744b5828b182a1b8421b8ceb0f1608fc30e851899d70054608805d03fe3ed44118c1d09be136c6138c1b1917117c81b428b92d61e8c6048217181a037410e8c0b00fa08946118269184a07fc06880bd08720a2c11f861d0a320054608832d00ba07fc36286db10b2309c6c987ac851725ac3d18c09042e303406e821d181601f41128c23002a3044196805d03fe1e2c3c78823230a136c328828b183525ae68487a39a22005460883a9065a07fc4b587a3181a03746c0496b8ee635ac00a8c11075209a461281ff18e203a406f8c0f069b0b5c60a4269802a304413480dd181a085c10a82191812302c60b83a91a221e8c7718d25000a1d5c0384269869a005460881ff04d2306c32d9023065a305c3c0893d110735c470042699a2209a23c0c219044630340bd8c0884d3220c60e8081002a30443c08c23069a07fc06880c9018609a4610896b1bf637fc0368c19181e00d40028ea508b2340c38d85650ca21bec6b3902b07120c9c60a8fa3182525ae040801518221d443aa876b1f66305c111821f18123a5c6054269802a30443c08c231c021d443aa876b1f66305c111821f1812302c2a98f9304d1220e22f8015182219f40688f5b1a5219444418c19007a01bc3a88d870de6304c34c8674910712f48b3887f8bc63d421a6c87f184e02a43c08c2309b6306c1a6875109ae307422f8e0100de34bc01a803d1832347425e85a522cd1e0600a8c1103fe0894113821b18121e0460b487f815202d400a8c1103fe137c6518c23044a089c7148c1690530ea460b434d9b0e1dac05a801518220d3432886f305620ad4609800f105230241d48c170432089c6068c2307be135c2a792a69053089461184d7207d0d363b580a9002a30440ff834d182e0a2c6118225043630243c0d05b18190d3610c8223043e089c6068c091f26308c1ef84d70a9e41f460e428b89ae4b8a00ac0150516303400c82171a1e2f9a145c01503fe08ac1458be705a60b3c0be8c25182a302421f80e3044608741128c17088a302c611807d069a307c26886d1232e1bac472434d85162f9c16582d3002a05d472d8c19069a303a145c18d002b07fc43f876b1106305416882cf184a2f9c00a8d9700b20a2c60b8c230eae1d543c7896b181a037421b823f1052))) (q (q (ReplayFast.packedGroup 6 0x116425884fc892713c400a83391f9a156a230cc1104de306c7a287a10fce3ee42308c230aa2157494744619822306c1378f450f3a34946e684dd065e05d402e8019181a02f460f80a3075a30840cf90a5181236c41d3868e875b028c6088c1b04de3d143d087fb003230348ac86cb0d8e367a1bbc3391bb50d369518c12862703740c7806c855b1aa423a86771822194400c8be709ba064c14590270f450a2e3d08d870fce1d4423e800700e108960ce8dc284430b6c1678676842b30941398c0e83db10c40518443181a081c6bc87be81c30384082c2d11821038616d8be70ca2133c051805f002a197c61384f306723a9c60b80e11c720354609808504ea375c60540e1865a018c604820f1b0102f607a84e5003a306c00c8c0d00c2005405e8c251f9a03540708c1501c604147e48343067e305c6088c13040a10e432d86f30f3a37343c787b1047e427c30e8cd4820b309460d8c270caa305403080f5002a3f3406a81050e5a0b2c15f8c130626303c17e8a4c820b306c6138c15182220c416f40e180c2139407a80151f9a035460d8019181a38cc75d83391822305c634867706b210dc59f40bda00a0b6460780f509ca007460d8019181a038c94c82d3182210fc05e8c271f921b6c60b8519040a46ec30e91a70f3902f600c8c0d087e09bc0718061002a3d143ce8dcd0f1e1ec4490835318264b547ca861d182e081411f401d80323034030801509de0074017801f01c2309416d8c15020a33e405e81ad184210fc2bc8c4f02e5041616d8c152532006460680e308be30740408459183211840178015183e132425684cd020a308431284fd11d21fdc3fa87eb10464abc24c82030402305c2e28c0918163a642bc8173219e470a082d299003230340718f83214a198c3348c2718221b2c02e8e0a81c3007422f8c1d0102116460c844f005613bc00c8c0d00c200540708c1f099212b405184cd12ea04147c190a50ca207b40798e330ab638e4608831d1906304a0f6c8e9183e028c33e8061182a1b448cb8b75182e1ba403b8c5e820b307c051867d00323034610862509fa1fe43ed9029181e0b5460a86d10dd62dd2070c01d08c200bc2778019181a018400a80bd184203846048e990af205cc6278f8d086e0eb460b40e1803a005405e80f5003e362c00c8149035902f627785670c6a07b42ef8612803b13bc00c8c0d00c200548dc848d0a9e159c2bc8c2118120074608866f0cd2309c6128fcd01c202f460f80f51aa502f626980bc81c3005418e8325020902f6101805b0146189436388130a050076070801d183e13bc00c8c0d002a3f3405e831d064204162ad8c14817b46e432884ef091a153c2bc8c09040602f460b80a3190615a4609875f1815038600c8c0d09de12342bc8c090406153c8dc8651016a0e9c74d40bd875240f4907401d80323034277848d0af23024101854f23721944030801501ea00746138fc9182e3f341d480d502ae0cfc3b98c13015b35ac647401d803230346048203205d005600e8c1f015a133460e84d11846041460d8015244e308200ac0151822007460f80ad09a2308c1138c17044a30241d4821b181a08847c980a30c4a05fc21b8dea815b007460f80a3042a0384606828b17ce02b460b8223181205f41138c230c46087c7c98c0b002a30441d38e971bd61dcc21f8d6b182a0b5491e8c0e815b007460f80a3042a0a2c5f380ad01c230340828c1b002a304402e81ff01a202f419680b70f1e0ab460482251846188c21b823f02ea0ddc2b7834d09190dde69d8c20855b0054608801d183e028c05681ff065a3962056c01d183e028c0828c1b002a3044068808100fa02b460e8c0b08be087410f8c09182e4b7c147c54f09190a2e0708c0d003a307c051801518220a2c03e80010012302c10e821f1812305c0bd90531de10a2e00e8c1f0146085400a8c1103fe36641968c170446087c3c08c09181609e670087510ed63a5a134c94d181d038600e8c1f0146005460881ff04f2085c10c8be71812426460b40a381c2039405142158ca208545f38019181a041460d801d183e005460880d1017a123c2498f5b003e1164230854f183a13246c58081096205d40b18c09111e305c10f82271816176461185c716dd08563288105183607fc0688215091e3d6c22c8c1d1832020401e88ac842b0054608832d055a305c3c0888306ed041600a8c11020a30241118c17065a007460f8217181a039410a8be7099e1d0c32f8c27003a307c0828c09042e3034072821d181601f40ff8015182201741118c17065a08946118e110d8a034406782398ca21b0a10ac0151822017400e8c1f020a302410b8c0d01ca133c10e8c0b00fa07fc1118c17065a36c46e68daf017a08540cf82391b160e8402590871832153c75b4215803a307c0828c09042e30341128c230c46308432182150aa225ec0b18b84842b30840828d3b1811041600e8c1f099e0054608805d03fe085460680e5020a157461182270442305c6058f93065a0ea403e8db11b2a37340ba817b17ce08e600a8c11017a38340748c0e820b007460f8215181a03942678239182e087c605810502fa15a2082c01518220c8460a8239182e007460f8215181a133c0728eff17ce005460882d5181e0e9c0824239803a307c10a8c0d099e039477f8be70472308400a8c11065a) (ReplayFast.packedGroup 6 0x1b325fecc0b16e3017434c918d182525ae4b58c2309b6306c63086cc92d7005449e8c1b099e307c36185110df615ec30c493d8af21b32414c021004e005406b80a301aa139c60f477d8042009c00a8c270efa035c05180d5183e13945fe477d984e043c605820b06ca304402e807d06561df441487671b6235ac6d7893d0a9e31bc60d865f0906004c71b493d97fa0d94608810f181601f41058829005e3b4c481cc1b0cbe40ca414c111021e137c26e84d91846306c60e8d3520f91df6613836518220174087802f002a46b438d871d02e21df426984dd183e33d460d477d984e302c105807d065602dc3be878f0e72308c9108175041603fc0108027002a035430d86190b8a187412d81c1181a104411f48138222043c01784df09a613746118c1f183634d467a474789ba157c5f3926905a21d1c32a8c2486cb0d940888113076e1bea1b2c113022200b41638365183619c633886fa86cb044c088802d058e478c6138651021e302c195847506ca08845f389031052083461184eb09ca307460f881324d1240e26e80a3183e13842728c1d184611542e38e3b08f920a68f1822117ce309c26e865100fa1d1a110cc2709ba017c23a807d003208841698c0d182a3094100843f01c61d9c3da847886cb044c088802d058e478c6138021004e005406a836517ce157c07a8c1e86cb009c010801501aa035c0898111005a0b1c8f18c2709ba19440878c0b00fa0cac1b287468fb330942abc2cd181d0d960138021002a03541068201184630347cd8fa724d10cae016831d06ca0cac6138557058e1f6460481110226478a3ecc027063a008400a832b184e00b41b28557058e1afc06a8665184a1ad43ec8c1b016203fc41488b717ce0604474c015198e054c611854f0aaa186461086370c6a03f41b48794916f006416780f500ee303460a8c1f02fa1b444bf488f802a07d40a881591846153c2aa8619184218dc6e84829863a0cac613802d06ca155c16386650ca21f6460d80b5014e1dd469287e70eae11f4003806f10522f9a40ccc1f1f3603d46068be702f638022abc3a10656309c1b280b1014e03fc2ab8c150646305c1d88c0910322f9c16988298596192240cc181110605422abc01505920b3c1688c0f17ce30940088557183d0cae3ec8c1b06ca02d4053831d005a1aa41988325182e30541958c1d08aa204c1d88c09059e0b445f38c2503021954722481398360b1c16486510442303c8858be686570c9460a832b18260cc460b86a90fb2306c1b2831d004e00b400a8813058e0b2411082d1181e2f9c612902d0aae10b46ee8ae1183e0da41398ed090270c9460a8331182e0d9405383a1070e0ec41d986fb1812045c60582c9059e303c5f3803b030238823ecc365101e309c19887d9182d203e017802d1f3219bc1c3880e8fb3009c18e8021002a1f6460e84e901aa0c9460a881306d245f2409c7d9183a13a401783871205203e8d486cc8fef0fb460547db8042009c07a8e548fb30d9424b802f0f66309c3378ed68f671aa434d477f82b2349c394436598220c9c609832d182e0d941f6802f004e008400d83890f6600b43bf8c23251214cc849857b02311dfe608832718260cbc6138699183a0cb460b836507da302c1ed8321182a009c3d980211f5630342ff8c1f016a02c407f802f0c46171c80a877f0fde206424f860508aa153c8928c1a86cb30441908c15002a009c18e87b3065a305c01080d5064e304c0168d3d06ca3caa3d9c021182217fc60f8321182a0cb460b832f184e029c18e80ff002a13cc61187b3085e3b7c21583a1070e30342188623235e0ed48618c088f670cbc61384ed183a13c460d845509e6308c1938c13065a305c05a80ff07b60fb460585c7202a1dfc3f7849e8bff0cbc613801509ce38f2142c2810062123c27486a08053195c19782b10f421fec2ff40238ca21aa4018802d002a028c0118c0902e605ac805848b0e3605d4142827f050645246098c0f18220b6c5f387db2599008e328802305763042011c7b3014609b40148023002a0cbc3ec807f0102304c60e833304fa13a4607855b01aa2f9c07b8c0d056205ec3edcd870ea237fa3ecc32f00b6134c051826d1b6237341d382b68f6700a401182110406083c6118c0d182e13bc7d54781865e157432f92d888af016c02e929118110e4626984dd09b2307c60d8c1d011220fa039c17b040603fc0018f9308ae01aa008c3430076028c00a82d1184a3f341c8806f1c661d443ab80f706da0da46c2876b0f1e30340c6807318121e5400887810d8501ce606818d014600543d98c17040a10dc3df8073047e308c610861d250d1ece1d8917c8f2b30341018ef702a2305c1d0917c8207083c3aa805b01464a8c60980870ea2361400a80090022000c0818823065a0c8c6088c15059e2f9c3c082c919b60b446078c2507220e8471981e901ee30321c8c4f104e6306a0f4c7570f861e3c3a887cb041e05ec21b8edb0f7e0f641eb839103d11e06328866f106a306a3afc03b0d1f0b2460745a389a60cc46d8455998263b3460b44c9814613d460e84ad099a13f224cc019181a308431284f5092630542f882070c86134405184991eb619443378c1111e636aa24cc4f509e2307424c8c110cde123c22c84c909622dc224cc08109a2028c02e83211b563ed432887f5091e)) (q (ReplayFast.packedGroup 6 0x5541d080e3181200b406982c7074e30420aac15509de308c0718c09099608442718c1f014603fc19584e9183a02046ca81750182006c6c58e3482ab038c604832b005e006c00a848d091e153c32882b7183e05545f380190fb603d46068d8b04060afc0ba8e9b182105561b28c15005e1234299854f091e038c60480ff02aa159c611821102b234940c0834f0ca2038c604832b230a3044338866f022a309c60584df0ad105561b28c15069e00bc24685331a52038c2c18183110605521b2c2b7183e0084013801501f60ddc71c869c856f00bc2478651091a038c604832b01460ed4611856718421dec5f3877702aa060c60a87731a4a0d946b58757182201b400282b68ef7006400e817f18191dde017848d076a308c2b380e302aa34940c1875707210ed6051802f091e194424685330a9e038c604832b01fe08442688dc700fa210c6058c11022a19c21c8c34f1c010d9600a83b5066a0e441b246cd8d9a01ba3b8cf050d9b0014157415581c6302407f854f0ace060c0aa466b9dca35ca1dac0e3181203fc01783b5066a0cdc1998c11182e304c246848f0a9e194480486678ee2323a1dac0e318120cac07f8021004e005406a855b01ae03dc5f38c0d02f6080c0a88d951a4a00043ab806c86cb203c61340f181c603c2105c671091d05c627784e91846171c60e4113858e12541d0854f2025043e3bd8dcd04ea0ea415740e381c6044c613834318220d1460b833f18263b0c0718113184e0d0c608810f18160d1460b833f18260f8413a832b16e1044e0718113182a0cdc1998335182e304c60881710f32082c32883a3191d082e0b8879901c6044c60a833518220cdc60b83331826082c60d83a31099082e07180d31cc905c60878c0b01c6044c60a8337182e0ccc60983e1066a304413a832b12d5044e0b88c1b0226304407180d3005e0afc2474171822630440b88be700b2043c60580e30682305c19d8c1307c20d3c105807d065613743b387b5086a0d3c7c584790fb105c60878c0b01c6044c6088341182e0cec60983e1182e00646068439069e3e2c1658c0e82270d3c10580e301a6043c605807d065600bc0898c2309be05c45f3836518363abc1a78c8318260cf48198c1686cb0d3c32f8dab1062303a0b8c20b00ba043c605807d065636c46d787671ad600541b28c1b0cbe3d146b98013000a0e842418d5f0a9e05d40b843658416043c605807d0656038c06982ad9b3222b432881fd807a4aea089c02f0226134c26e8c1f0cd6306a089c05d069e082c071810f181601f40898111065600bc3b38d6b03fa305c105810f181601f407180d3005e3a4c48141fd81a602fc19e8c1304ea3d140fe8c1a8417038c06980bf021e302c0898111065600bc0108027014a02cc10682010416308c6068c1718be00641a08c2717ce30440fe9207183507f600a87770af23094691849481c7043c605802f01c60ab460d81fd041a3a4c61141fd804e008400a80e301aa0ed46068f9b03fa309c1ee8c150d96134c06b83651822043c605807d0cce49d21dac1fd184e204c1da466b8af233d2333c2ad1836038c0178eae876b043c605820101c60ab460d802f1d5e0d94608805d021e302c03e832b004e008400a80e301aa035c3b38817055a306c0fe8c270d9a305c0898111005e1acc37d914b0afa30943338494855b07f461380270042005407180d501ae0d94608810f18160cac32f84dd055a30341009022855b035c117c019240e2f9a0fec11302221bec071822f0d861b1400a810f0222044c3668c1703fa3074013802101aa035c605832b01fe0ed4217842d07b610c41ae8c1506a61ebc3bc9015184615ec944422f802a043c08881130d9a305c0fe8c1d0ca219ac1178c1a83fb1a640fe86fa845f009c010801501c6035406b83651822043c605832b09aa408c1008c0d00321d0c5f341fd876a40e2071c8550d9a305c1b28c11021e302c0898015014620a460f8c2709c613942708c1b1846176460e865f0b8e038c5f380df01ba30546068443044a30841568b8e81c7302c0518c1f09c230742728c230b8e138c6138019181a07f40718c15045e0b6c33b422f803230340718c151822028c60f84e31836197c502822f05aa26642308c0e90ab132c1b28c11021e302c1958855041a08046118c0d09e613bc00c8c27183641a45f3485589960d94608805d021e302c03e832b0ece36c43b48d6b1b5e1fbc3be8c2710aa13a460d865f24fa132c23e4855821e302c03e832b09960d94608805d0ed21fbc34d877d899613c427984ed1836308c42a8c1c8d9b0d94608805d021e302c03e832b04161df441486cd099613c427984ed0ed2306c6118c1d0fde21562e388548d9b1df4414810f1816082c1b28c1100fa044c088832b002a1b34328866b18362ff4609893d0d32308c60e84db0b8e4a0a5fec32b04ea0f843798b718f3225ae6da82ec927b1bec38d925117f91b360138021002a03543be8829021e302c1b28c1102260444017896b0d9a2dc460e46cd805e1df4366893d183620a40878c0b00fa0cac1058365182201740888113004e008400a80d512d61da43f78455002a127c2e286fb17fb15ec30d46cd8efa20a40878c0b00fa0cac10583651822017401781110226009c010801501aa25ac3b487ef18462ff460e85c70df6127c22a8c1b0afa) (q (ReplayFast.packedGroup 6 0x6fc60a8501184d03c60e28c1102a6306c0108027002a305c07882b701ae028c1a78c1f182a0ddc19a8c27037e140632a842585a2309215bcc1702a6306c07f80e3181203c4108855d0656371c1a885008443194460341c58fb6088460a815318360714613865f056e038c60482110aba0cac07f81bf1086371a15bc1531836038c60480ff06660cdc6098c170752199c0fa41c5844230540718c090422054c60d855d021e302c19580ff002a0ce441483510fc2371c15b817507420ea46068c17088603dc21281c504c10ade1108c15067220a40718c090422054c60d855d065603fc3bb422181c6302410881531836157419580ff069e08845f38019181a0adc61383510eef05f43f0435180fe020481f8c12856f0d3c0718c090422054c60d855d06560a3e32f815484430d3c0718c09065608446c041559e2e3a74241410f821e088461381551822038c60482090656009c00a833910520a3c2ad8d8117cd0a3e1108c2701c63024104807d02a6306c02d832b099613b42798769183a308c3f384550aba11ea087c0e31812055460883a7182a043c0aa8c1102a6306c0718c090042009c00a828f182e0adc26584cf1ada03547cd8be7106e303215bcc15051e305c1a78221184e038c604820900fa054c60d832b01fe371c2a7855d184613cc944428f821e0d3c1108c2702aa30440718c09041201f40a98c1b00b60cac0108027002a0a3c3b08853102e1fac2a7855d1826308c3be80d50d32307422a849f0b8a45c2147c1531836038c6048021004e005426584cf01aa307c07a8f9b17ce32ac606410f869e088461381551822038c0da8ae1181208240a98c1b065603fc00a80d3068a0cfc60b8c1307520f8408788170382136c26785c51846307c30d8dd90a66374a110c1551822038c604820902a6306c195865f09ba0a3c15b8c15069e08841d48777182d0ade14780d302a6306c0aa8c110cbe038c604820901fe005419983371826305c13a92db07c20ea43c0854f0aaa21341108c2318421e640518779183e333c0e0428f82a6306c0aa8c110cbe038c604828f074e06fa147c0e31812055460883a70443054c60d84dd01c63024104832b00fa0554608865f1ae506fe0a98c1b01c6302407f8021004e005406b80a301aa307c27284e118463c2c60e415582a6306c0718c0901fe0084013802d002a05540df80d701460d3c60f8c15066a38cc1bb8e53058e13846138c2307420b4460e8c250caa3c2a0dfc1b502aa06fc0718c0904420cec1a083351826305c60a83a5102d08861108c2700fa038c60482090656016c0da8155037e02dc6928153183603fc0168015058e0e841c387471b8e07d408c8c1f0a9e155461185351842139431a8612844301f40718c0904120cac02d81b502aa06fc05b8d2502a6306c07f802d06860b1c1d0828e837f054c60d80e30042009c01680150996137426d8c2718460d0c16380d5070e046429a853322e105560da81bf06820d440718c09041201f40a98c1b00b60cac15b8c2702aa088426e82cd17ce208c6078751030237fa15bc2b7183e06d40df834106a2038c604820902a6306c07f8021004e00542738fdf01aa303440c80f50ea22f9c3b5817b11d10ade16082b7182a06d40df834106a219440718c09041201f40a98c1b00b60cac26787470ece1da461387b50fce199461286d10fd20d4c61184311ced0ade0da81bf06820d440718c09041201f40a98c1b06560adc60f82c90e8e0b3c6078c2700222f9a15bc1b502a6038c0108027002a03ec1bb82b686a3054c071834f1052305415bc2d102a906fe15b8c25037e0d3c3b241bf856e30943b280e31812194460b82b7184a199461380f100b6054c60d84dd04120cac03e88230f1603fc6e3854f101e1554610855d184600b440b8c13037e0f6c17c82fb2442054c60d84dd01c63024104807d00b60cac00a841106a21b2c30c8635183d06fe0a98c1b01c6302403e820901fe0cac6e38555184215746118d9502ea016c3b387d10ec21de47818419037e303421881d91c09205e0a98c1b01c6302403e820901fe0cac6e38555184215746118d9502ea016c3b387d10ec21de475e83e11cda076478184311c0a3032407c209066a49c460a9273183d0ade60b81b502a6306c0718c090042009c00a867d02aa0d0c41482b70996133c06a8c1f1f36206407d80f5181a1d4460a8be70ed6373c0bd83a110650ade0718153036a19f40aa834310523024104807d1836016c19580ff016e3494078828f83ea308c279888e82ab2b84339415382aa054c0788c1682a7038c604805b02a60adc1478c11101e302c104832b00fa21543b388170cd230943378c270ca200548a586b290ab0adc1478c11057e0084013801501ae028c06a881389c6307a407c115022e19c23edc0e3074e30223bbc337067a3054609834f1905161e6ee8c0a851f038c60483a702a9054e0aa80e318120a3c676815317ce132c0108027002a161c06a8f95068a1a722c3c0f5003a307c2688c22851f054c5f38019181a038c0be8c0882a7038c604818102a602a47004153805e132c07f80b301c630243a8876b051e054a2b4c0e31812008401380150ad10ade01782b7091d15a675d80fb182e38cc1d48c1089ff1b143658ea7184d0ed601e80a31d0213fc60e84ab0b0d0d961f68c12856f) (ReplayFast.packedGroup 6 0x302a078c0fb06ed038e5f380a9016602d40788fcd002a038c19c8e5281e3019474740e3981a2f9c60a817b015202cc0788c1101c6305c21c810f074203fc30e86351bd608fc61080030f1a1d5418940ff8742303421c8be7016e052405984cb002a186430b80ff0a9e1c7c2e2852f1f26302c92a876d0ee61de43e887b5038239b41ed8c131b5247fa087cbe702f620ca07fc4cb002a186430b9025183a135460d866f0ace15c4163810f0d85038e6068be701e230442658015016e052407f8619208e038c8128c1d09aa306c33785670ae20b1c744810f984206ac2ee8f5f12e5038e00a84cb0c32153c05b817b015202b47c98c0b01c60f6c1ef842f1a4a0eac1d987571d3d03fe6068be702f6052426580150c6a141478c8c2103563a9c337866d183613542aa8979183a487c2c240f1815202cc05a8d8081c702cc2658619208e153c2e2874507bd02de1a18345182232ac60b40ad802a009c010802f01c630240a98c1b021e302c05684cb09ba136c26a84cf184e308c60e8c1f0bae12a467f9025181a18d42828c2106860ce41a2817f1822305460b80bd19562f9a056c0ad01e2308c0a68c2706a206fc08a80e318120cac07f80b7181a080c3bb40b7815a0534613835101e2308c0df8115016e30440a98c1b01c6302402d832b0042009c00c8cb517ce305471681590fca1f9c6b5875b0ee2052c700415982a6306c0a68c2701e2308c08a84f3021e302c017872908f6307422885d70875053605680f11846054c60d80b71822197c0df811501c630241958155040608bc60640ad822a02dc60881531836038c604832b029a02b40e28c270cbe4b7c60b8337067a305460992dd0de6307c3d087e71f76392460e8cf7183102b60698115016e30440788c2302a6306c0718c0901fe0294051834f183e30542b48339066605646138c130ee6197c05641c5822a02dc60880e318120cac07f8345067e305c609820f0752391a0a6c115016e30440788c23021e302c0718c09065603fc2eb8c1d010205340e28c27068a305c1078e24838b043c60580f11846175c60e85c5022a02dc60881531836197c7df414d81a604540788c2301c6302407f80a501460d3c60f8c150ad205643b687eb0299045605b8c1101e2308c0a98c1b01c6302400a854f0aaa308408a80a3069e06fc60f8c1501a618d42b483390666184c6138c130cbe323c640814c822b054c60d80e318121554610854f016e30440788c23065604541018c0d0032199c5f39207184d04560718c09016e30441d381531836038c60485551842153c0788c23065603fc08a8c2706a2199c6e88d94822b045405b8c1102a6306c195865f1ae603c4611810f1816008401380150102307427585d722e2035208ac0f11846043c605801501a604540408c1d0bae186a08ac0b71822038c604805b065636c46e68115184e0cfc6b28c12822b054c60d832b0cbe0ad205bc0f1184602dc19d8c1300fe0cac19a8c15069e038c604805b0682305c10787690fde053406980ff002a04546068e410eed05360878c0b02a6306c2e285d720d6307208ac0b70676304c03f832b066a30541a780e31812016c1a08c17041e1da43f780d301e2308c0878c0b02a6306c08a854f0aaa308431b85011a32045e60e85c520d5045600c8be7016e0cd460a834f01c630241a08c17041e0cec609807f0686309c05f80f11846043c605815318360cac07f87e102ea060c7039269038e33fc60f40b781e2308c0878c0b022e04540718c09065603fc0108027005a00540df80b7029a309c8f1835109e60b1c06a83a11b8e080c1078c0d182e4b148b88619039a097c215414d816e07140788c23037e054c60d80e31812120c5f38eff029a303210ac1811c0105362418be702a6306c010802724d20b2416882151f4d02de0e280f1184606fc0878c0b02a6306c0718c090656153c2aa8c21056e053405b8c2709062f9c0bd8c0d0c6e140460e80810e8d02de0718c09056e05340a780f1184606fc0a98c1b00b60cac07f835109e602dc692888e856f07140788c23037e043c6058117022a038c604832b01fe00b415b8be7003230341018483184e478c1a882c707423652241c1530abe306a15bc1531836038c60485551842153c0e280f1184606fc0878c0b065603fc0168483056e080c60686370b9e1842333c4f31f791406275923e890703c4611810f181600bc00a80810002307403684eb0bae12a43ad861309561fec30e84fc856f016c6ca87691c9a0e843f38007058e194441a41c581e2308c0df810f1816054c60d80e31812016c1958021004e005460f8f0d09ca303406a820301ea2f9c0bd81c50a9e155461086350c26175c60e808110461d4440c41c582a6306c1958762837f0084013801501ae028c06a84e5183d03c60878c0b022e04540a98c1b01c63024016855d038a30440788341037e0e8416391e3184e0adc1a78c1505920b441678c0f184a2f9c01d81810ea50ade0878c0b01e206fc1d0802d038a30441a082c7022e04548f18ddd182601fc613865101c6302410881531836157402d832b01fe00843f087690e8e1f9c60f8845183a05f445f8c0c837f071460880f10682038c604821102a6306c2ae810f1816045c08a832b01fe00b40fa87750fce06fc6e3800d090619446a182c6837f054c60d834f1052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc3c687910f821ed430d83d887f3305c609808518160fe41f0844511a5020e18f807f031a4b3c11583a1069e01a405683b107660eac0418c0903521dbc21f85f91d3e0b0444a45f989960e8400a87510eae1dac3c78157047e153c30e85f90e8b186461140738582305421f818d259e08ac1d0834f00d202b400a80870e8a1d1c60b83b107660eac60481a91d3e25bc3a8841b0ed601cc0a84747858230543a288f7010e0ae415e843f031a4b3c115805900d2103c1918641088a0be44b782fb035249746cd4745810e0ae415e818d069e020c60b83230c820be417d8d890e5f395c3d84641831a4b3c1d0834f015a0f6c1c18f090f9a1f443aa875d1d3e0edc6044083887e0634967822b07420d3c03480ad07620ecc1d58c0903521d743da87c507b2186c60980831d3e1d443ab876b0f1e36346e48cd11815186e21f834f213e248433f87d88bef0b3461241e9a4ba06a2008c0f7181a06341648c0f007603dc60680fb183e01a406b80ad03d2336c0088c1300da309c715875b0f0a30243fd885b0ad33bbc61141e981f6307c07b8c0d259e0e841648c0f00b2035c05680151c021d443aa87cb03d230241d88c17086e12fc2d18011184d07a606b80fb183e0b246078e010ea21dac07b8c0d074200ec7158d8d1826302c0f48281182e0d847bf455f84da37bc6094505982a14143ab87c30cfa01a42c580bf03261c9492c83a11b0610d460b83b1076606bc39789808a0b035c15b443b984a0b3460785050ea2361461282cd181e14143ac87b500d2035c06080b90abe0f5c21d8c17182a0c8c3d284351c2d157e61282cd181e14143a88dd50e5230741688555982a303c34c8dac8a0b00ec241c0d700dd10ee1a1858b00ca02b400a854f0aaa15446048c2302da13cc7d381b287af02b400a854f0aaa30241d8817286ef0c841a780ad002a1d546e68e010ee205d40c18351874205aa195c459069e4a542818c250d9640dc613432989ea0c841a7865124de49b460e4313984a198c6134301983200f427f8e8125c50bfe604820f1c5108e63a887d7099a185495b42259a0630620d5cc131f5e302a035c1ab182a309436d84e709ea005411280b9017602fc7cd80f5181a2f9c1948c1106260cac60482ff18260c040358207184615ac954406b87420c840c6843f069e1aa45f28239183200f4818806b0eae1d643e187b507ae0d2c1a9840b0d4a3f5211cc321031a0d3c1d08ed9181e09f40568057238200cc60e84591836135411c9232860330546068be718220cac6048321031a0d3c05680151dde05cc611854f0ade322c103876318350bfe0d58c1509ea30941128f9b181a03d45f384e70db60ca4608832b18120c8402c818d087e0d3c056807f05fe0e847778c231916081c6b18d5f181e00f44a642ff83563054190843f069e1aa427a8be51aca218c6e687b106960c0417f8fd486570e9c41b431389ce1b6c11284f51f3603d41948c11182a303421f80ad002a30840d9832b18260c4c6b28ec5074239ba195c22501ea139c36d8be70652304460a80bf0d8619443318c1b11ae135481f4329817e19943614225982a139c00a822518420ca4734806100c62f9c0d7818311090c4e190834f06250ca61a7831d068a0cfc1a18c17182630441d184351aca0c4e6e68d870f621d441a582fd181e0b645f382b783263802112c6db09ce146460a834f002a18d43208c23181a322c103843f044a304402e82b71cd20d1419f8c1718260e8c6fe92a2856f0184031828b9b8a2f9a112cc15069e0054032872d251506ae61286db09ce03ec0acc5170bca146206ec06300d20d3c60a80a3183e035c00a8fcd039a0ddc41f817f184e306c3f28655105606ac06e8c0d0146307c00a81590449071605680150a9e15440b6819d184102a67e6834f182a028c60f801500d2073441f8c1b0152029c6048d0f038a15746118e5300ca304432d83a705160ad20e2cd0f18123f341a78c150146307c00a8069039a20fc60d80a9014a029c0e28c231ca60194608865b1b96351423e41c59a1e30247e6834f182a028c60f801500d2073441f8c1b015207140bf87e900ca196c60841c58fc61f9c692875b038a331a0accfcd069e30540518c1f002a01a40e6883f1836037460680a90886305c15b815918210ade32d828b242907365f380dd181a0d3c60a80a3183e02a406b80ad002a034c19c83350666309c6088c130cae1bcc3d087e7039a306c7c48fb905161154228854f02ea307460c816d097a060c3208514839b2f9c1a78c15066a304419c8c270cae0ccc60986f30f4220b419b8c1701ba30340e6822f033a06aa117c0ad002a31bc0b641cd98120d3c60a833518220ce461386570666304c3798d870ea21e746928337182e060477b81c5800601c20dfcbe701ba30340ac8c111f9a0d3c60a80a3183e035c00a806306ee309c32b92150f421f9c416817f06b208940d5c5f7184105fe00a80d70146307c7e6834f182a0ddc613883f01aa306c2708f8908aa30720accfcd069e30540518c1f01ae0054032833506ee394c61d415380b2336c7cb8c13181e01fc194803b1abd04569338758821f375408a810f1825045626c8765050202041a3834f022a0b3466d83b108ae302441182091816053618d8f7e822b361432886691836115423e410f8eca0bac2ab40ff83ae) (ReplayFast.packedGroup 6 0x2bc604820302fa08fc60d84150522067c24a8c27182e188c03b8658847f003461286d1069e00646068499047e1e343c88d9d0f6a427c42c835508f2304c60b82fb184e0a046728f7f04ee302a24cc019181a188c00e8c22892b016c6088019181a02bc604817d040610fc1658c0f069e00346128fcd00c210541488c27182e067c3118c2318be22dc7968964833f133c11f8793252902be00c8c0d00b6304421f800d184a1b4405680150ada02bc0b592cf0762305c1918859092a1edc60d87fb099e4a52057c56d0032303402d8c11087e0b2c607800d184a1b441a78175033e308439280af18361a1c8ac40af89ea0064606801d1846190c2688207093223cc4778d61184d016e0068c250da2006460680ad002a0c8402d8c090ada02bc60d81910f6e1fec94a885b184615e40b9902102d909ae2b7816c83230d3c00c9262815f0c84267865b252a1fe46d78dcd1d51016e190834f001a309400c8c0d0406016c60d84cf2419016e00c8c0d04060c8402e800d184a1b441a7805b015e308470584cd09a23142057c05b00323034101832100ba003461286d1069e38443bd8c2280b7020460e807d181601fc60980af003230341018321069e34747ad854f0ca2210c96f83a11bba305a006c019181a0034604805b0406064460f80a305b60b4c16c8c151822303c0be9299087e0e9c824879d1b9a35ac692878f0f6205442fc8353001213e43b34191a00a19f40358c27001a302400c8c0d01ea05f405e8c2309be0b64607820300b6018400a834f25320b4c60883a720921ab46e68c17250236c2006c67d04d6153c0068c1f05b201ac6078c27032230840cf856f1cb6306c1698c1918b230420c8c67d001a307c0358c2704d603d42d28c230ae20b646078019181a018400a81910c42175c27182db182a17e43c887b51242304c39c8f95182d175e00c8c0d04d6003460f85a5184618840c8867d00d6309c26f85710a9e306c2eb804b18323adc3f1878f200a17e61a792968baf19f40358c2705b2303c07a8d8b05a611822d2c019181a02f42b583ea8ae300646068207184642942b2c0bd07d70644610400d84d6006460680ad002a003410382050402308c60b8c0b0af215ec60d865d183a13ac8b785d70952075c1f5900e88af13b419c855a84d702b400a816d0aca307c00c84571836303432e8c1d001a303400a82070402308c60584eb04d6175c309456588ae306c056801502e640840cf8c2102ea006460680bd1846081c310855105b630541a7843f047e1e346d78cb088af02b400a8173033e30840ba8019181a018400e8c23040e003460f84e3189e10fc802400da00a15b494c83470032303405184f5015a00540068c1b087e12540ba819f003a08fc61186430f1613442b28d1d02e630747da8457088a23822b2c019181a10fc0ba823f0f164a641a381650aca208c02e889a8acb01fc03e88e31826302c6ee8444892b303405184f5015a00540b6856f0af23084611864303221344448888d1aed003600c8c0d087e197460e84951832116c0258089099e017c2b6929900c2028c05680150aca003477c8823184e1e2c3fa84ed047e13f40ba84ab02da05ac8e584a88adb006460680ad0c46189494e8c228acb0064606843f0cba307405684951832018402591c104da116c267805f253200542b28daf1b9a11ec2a7817307420b4c1578c108acb028c05680150f1a1fe46d8823f09fa23cc0ba8191095605b42d28c20892b133c02f92990032303405180ad002a114424a819f05b205b40b58c0f0a9e0e8423d87e51b5e35ac6d8843f2092237462b8c10892b0064606865d183a133c02f9299014630843128191087e0b4c11f8c110f1a1e2c93f8823184e01fc9524351983630441a88c0f04de125461390591e8a2f9c6e680190f62303421f8f8686a30c8402f80a3099602b400a927b184e13b42798c1d1846020422a835120461d9c4118db10cb635ac3a88daf184a11ec70483a10d9a49e21a8c0ad002a081c1088c0d181200640e28be70e521f943f38d6b0eb63804366817506a11256190834709da30742798c230102028c26580d3002a3ca45f3803b24ae22b41038c0c89230d1c61384ed183a13cc611808100be028c265827b0502303c609831f09221d9c3d482ea8923034c00a8391258d0f8660a86d109ea19f41a784f10dd20f8413d8281181e0fe66df8c1287c313a460e808109de308c2788c270da2132c1a780ad058e0e4411c8be700323034413843f1812358462b88e4872308441098dbc8473016404083250996423445684b1006a116468f42378226308c26880a30592303c01d823709e213a46138c1d05a23094363806f1d021d443ad8c190ed61fec22c85030c3e3084248854f0ade15942b68c090506084416383a12581044e2778113046f3f340f441139f063084277806500b2005460a8237092a153c2bc85711812060c1c887510eb61d543b587fb04720b1c08983a11816055c04280b3041e035460b850509fe30941da88ab183108e6051834106760d0c60b8c13184e083c03f85a2846f116460c803d08be307427780a3047201ba0f4c015002238ca041c3db1e1101a6609822b182a020c60b843907f2190460a8083182e10e40c692cf04560e841a7805900d202b400a84451af60b040f4895f12de0f8460581cf03b2)) (q (ReplayFast.packedGroup 6 0x2f9c0118c2505ae303c01d80291822005408a8c1b00ce38e418c837125260cdc2ac411581e2307c0068be70046309416b8c0f007600a460880150cbe0384613929318463bd43a883191b0a38e434c8063183a30242ae872881e3008c61286e102b103769648c0c817b081c1088c0d181218f480d40af8c3e3b2c94940a9895a119a053c26f00763afc949406f80ce01bc06a40718ca200540358c270cbe306c271883f00df00ac2474029884a008e0068be7002a3f3401186510052304403281e90592303c0378c1b0caa309c07880a680df0cd40068be7046e204a014c0231f9a005432b865b184e306c19c8e788047008c47a802300ce0194031867d24a643fc014405da47a00ec6b7402980460194608806320aa3022011c05d184e3f3433e800d17ce00540378023182219dc19780291c72035460981cd066e1bcc60b8d870ea238040ba822f1812060c10783a9194619aa011c06f00ba309c7e6800d17ce02b400a8e330046306c05e8c1f09c2307422a8f890fce1d6c16082c9181e00ec0578071015205d40b540bd814602bc3474023866a3f340568015107e121c60f80bd006a347c1618022817b00345f383351f9a005441f8c1f0d8e0454949406f9f9a00345f3801500de30440f483350592303c05e80af183620fc11b8c1e817b00345f38015015203740ba922f076206fc60b40af801a2f9c01d8f11183a1384053c273183d01be02e8c271f9a00345f38015065e00a471c80d5182607343798d870ea201bc60d84dd0e8501be0068be703fa01ba014c32f1f9a00345f3801501a6132c0538743183620fc27784e9183e308c60e86c724de00a4106821304ea302c60b8c1307da3e8c1378c0e814f00345f380ad002a02a40bf80dd0fca05d46b58ea302d501767e6800d17ce00540788339183e035405184cb09e213b42798c1b183a308c70e80810fca36bc3f38d6b0eb63c4401d8c0f059230440068be7015a00547d9843d1c02305c1d092c9085a016e2218c0c803b4b4c60b4019a5723022006cfcd003230340308015003a3054079805b0146307c0788c27001a138c41f833706b6146460b8739184602f431a83ea801b007460a82d5181e0b3c6088015001a30947e6806100b6028c60f80f1184e195c813879d0f9e029405380f300323034056805d1c72156c6098337182e0e8c21b879b0832302c1ed81cf00bf17840eb405d9836007460a82d5181e0b3c6088015001a30947e6806100b6028c60f80f1184e195c81387a10fce02b427084e5183a308c7dd88450a9e3024230816c80b7007460a82d5181e0b3c608826f01e600346128fcd0032303403080ad002a016c2ad84cb00ba02c42ff832f065a0c9c60f8c27182e304c249845709e639ec60d8c1d18461154311847d0fc61f9440a8d6b05660e8470486050b8e161a02ec00d184a3f3400a801d182a016c2ad84cb059e304400c8c0d00ba309c24984f31836308c32d8207204501760068c251f9a005400e8c1500b6156c26582cf1822017416a8c0f0032303432b90271b9a017c6d882071846139485284ef183e0eb4610405f984a304432b86a9010223dc60e84e90ced016e00e8c15059e30440068c250032303418e8339066e0ccc6138c171826195c1028c8309a6137c6518c1f0aca308a00ec00d184a3f3400c8c0d00c200541a7805b183e03d402f84e301aa0c740578c27022e0b2c7068c1102ea017432b843f0ae2007423c8c230f621ed426f8dcd1e2a1d9a08bc00d184a02bc61386c91f9a018402d8c1f01ea005402f84e301aa0d3c607811718221cb41fc4117801a3094364831d069e0064606865704de0ac46988dcd05fa1ec46098859067a305a057c00d1f9a018402d8c1f01ea005402f84e301aa0d1c1a182df003230347e6806100b6307c07a801500be138c06a8345182e081421c834318220cfc6098275063a02b47068175074636941578d7d18161e740ec87cf0107020c0e7405f80b6307c07a834f1f9a00646068061015a005460d80af00be045c61384e701aa0d0c19f83451822304c60b807f04ea1bcc21c820520561e7426a84db0f1e3074611823d03b230bc6d28c0a822f017c60d805b183e00346128019181a1b2419287491cb605d405e8c23040e064490185f880bf016c60f8c1b015e0d3c0068c250032303430e805f02ea08d472d8c1908a2045c61384790fba3e2208bc019181a08d430e80af01ea0d3c7e68061002a139c06a831d06860cfc6088c130de637343d88cd506a502be07a800d184a3f3403080150cb619546088c270686376a02fcc1b015e302402d8c1f01ea00347e68061002a045c02f807f010223dc6098c1d09c20354396833f0ced045e26d80bd1845017e00c8c0d022e305c21c832300be03d41a7800d184a4abc3d6819108f21b148958c26822f017c07a834f001a30947e68019181a018400a92811aea309c364832509ba06443d787ad0fd6208c10382011846302c67e9025022d02be1a38019181a10fc0578c17088a0e940be82cb181e0f041748c2082fb305c1d2814907722b72057c019181a080c02d8c1f01ea0d3c1a3800d184a018400a9281015e304416f85ff0cb60e9c41892ad1ae502be00a806101ea4a047e68019181a0d0443e80d51846139c4138c2680b70d3c0068c251f9a0064606806100b630441658c0f087e) (ReplayFast.packedGroup 6 0xc841a7800d17ce02f405b82ff182e02a460d8067002a134426f84d7183e309c60e83451b4502de05e8c09099602a460d8067004600345f380151946309c0638c2309a2135c60f8c1d1b463d6c05b86bd1cc63032063cca3184e02f460480b30152306c011834f001a159c0638c1f01c6342c7d240c7801a2f9c05980a91836008c0148c11099a3074194907c817b02a460d8067001a2f9c0118029182202b400a80bd02d605b41d085750af2308c26884df09ae307c6138c1d1f9a117c6d1833f182635946c387511e0a3c1c01a8c1923363e3468140bd8152306c033800d17ce008c0148c11069e02b400a817524ba05cc2bc8c2309a2137c26b8c1f184e30747e68da31c0235d419f8558815302b400a80a9016602f4063854f02da49740b940a9805230440548c1f01c2008c190800d17ce0d3c3a14105874202b400a8175029639ba078c19d02d9038632f80e0818f02f403180f109aa031c60e40f18152307c011802918220c841a78155051e038632d806b184d031e0548c1f002a368c0548c1f004600a46088321001a2f9c1a79207184e01ac19f865b18261bcc3d08d870fce1d4423f80071e0902f601180291822003414540a988ea008c0148c11064200345f3834f002a41641a884cf184e02a46098087067e03540318c09018e21c402c88231b6222b471687511b9a0014700814f055d02a60148c11001a2f9c0118321099e4164613847506a202b413a80a9182e0d1405e80c718123b44042808918163074106820108aa308c606929f06ee1e9c3f682ed037a127a063c0ad002a082410882031816308c60681f10b9e074205ec029182209d403f84cf001a2f9c0118321069e01640568015104636c471687511b9a153c70082af02ea053c05e40a98052304413a807f099e00345f3802306420d3c02c80ad002a02a44118db11c5a1d446e6854f1c020abc0ba83a9017b05b460440a9899e00345f3802300523044190834f015a00541078c0901520abc3d08d870ea23c14700800702ea05b42a78ee6815300a41d18c10814f00345f392930eb210d43da8f868147044c611402980520cec037c3430d39016e8e780bc8053019400a8029183e368c60e806f00b6306a037c029183e019400a84e31cd1016e0148c1f00ca005402d8c2309ca39a202dc4d5010200a460f806500460d3c0068be700b630940358c27064a01bc456803b0aad01be0068be7015a00541c882130422305c604810f02d61d4402ec1751c01016e22a8023069e00345f380151f9a03542738c270caa1b247178f890f6a20ac3f384790d0a1d6c93b402980ca008c1a78347001a2f9c02c801500b630947e686d101aa132c01483e118361054613849109e613b41638c23183a0e841c8808100ba30241d89197182d01762ae877f0e52000c3f3875b252500a60068be7184a008c1a780ad002a017460d866f09de13a42458c271846307416082bb02e600a411c405d8046105435f8c2680b7008c02d8c1b00ba19443328c2700de00345f380a9252501be36584cf001a2f9c1a787510eb636143fd85fc80bb016c60d8023068e0b34607800d17ce00ec94987590f6a49a4613834f08a61b140378c1300ba336a037c31f1d6501760328023068e00345f380150e5a01cc92b8c0c80b7008c1a7800d17ce016405680150cd20b340898c0f184600ec268805b184e0a1419286cb058e02bc1d0839118423d6c60e80810ede04546af405b8cd20054278806e80530844604402380ba307c60a805b00ce00a40118c25002a0b5c1688c0f1822028c3a88d87259a409c6098c2709e238e2051c00d17ce00ec949405d982a016c0118c250dc2138c0ac405b804630940828c1b00463094053805b0dc2028c60e80bd18321144035805d184d02f625e85168147306c011805b00d6309c612845500bb36443d1405b814e306c0148023184a005460f80a3017a30740708c13010e38e47198c1100b6031c02e405b80c630240068be71c3a1f9c3ad80a300b6219c1968c1708862fac700405b8406083c02d40e1817a307460d8c1f004630940828029001a2f9c70e87e51ad61bca05ec0bd183d0176014800d17ce00541998e3906e2018c1868c09181e0e9c02e40bd814e00540448e331822306c01480bd184e4a94267800d17ce028c1938742818f1b7405e8c26814f306c0148023014d02f6197800d17ce028c90340a9807a00ec13440a781a603340638c25001a2f9c00a82d705a2303c608803b014e309c81387a11b0e1f9c3a89031181a4a4c60f8e5309c2308c60e88451f76071460440a7801a2f9c01d80ad002a01ac2798c1f1846028c77d8e0907420172038c4f5015100a60118c2505ae303c0148c110ca20054053835900e2307c05e8c1b00de028c0068be700b2132c27784e909e2308c60e8c2701020cbc0f68c171f6637348dd40bd804600a4608835900e2307c1b58431001a2f9c61282d7181e00ec070929318461d443ab8d870f1e46ec3df805b80b6305a053c00d17ce008c61282d7181e00a460880f101a601c460f80bd06e20bec05340bd8146132c0068be705ae303c01d865100b202b400a86c50dba309c197865f18363d6c2778c1d184602040578c21017a357c6c0811582ea09ac60440f1805230443288023184a005407886dd06b6309c037865f183503c60788c1f001a))) (q (q (ReplayFast.packedGroup 6 0x5940ba8c150a9e007461184db00460c9418f8c27257e304a011c00d17ce30546ea800501ae02fc00a8023182e00a43289259059a336c163855f181d00a626d8d850901008e26d8d85000a035c05f800d17ce016410988230442054a00ec00f0a9e001405f800d015a15cc2bd8eef05063e6c16384cf2579003e00280d7017602e40068be7015a00540b9816d074205d492e800f1836007460a802318220ec41db83af182e0c8c21a8e9f0ea21d5c3ac87cb049a1f0c3da83d906a600a4607827b1f1e30645fc867f0bed00a60ba83a1000a03040068be7002a0a349678c0d04b61862011c01d001e306c056801502e605b40ba800501ae03040068be70046038407e825b1c021d4430c824c8047007460a8321001a2f9c0078c1b015a00540b9816d24ba001406b8742803b003c60d80ad002a05cc0b6925d02ea0e8400280d7001a2f9c00e8c170762304470087511b0e2ffc00280c1017e197c2d08c26803b001407b8c0d001e306c056801502e605b492e81750742035c0068be700b2081400e8c11065a3b6460780230cbe196c6138c250c8a30649588dfb183a1d5434c834c8047001406b800d17ce0cb407b8c0d040a19aa00ec00501ee3034102800d17ce03ec60f80ad002a05cc0b681750742035c02c80110ca210dc9598c1d256a4a843a88755184e1f2c25f85a2801f02b400a817302da49740ba8005018200345f3800f01e23a9400e80fd25624a9a00ec0ad002a05b40ba8173000a035c06080bb001a2f9c07d9057182a481471e83230e3a0074608400f815a00540b68005001a003c00ccf9b0365003e056801502da0014006800f00463052007c019184e00345f38c2109ea02b400a817302da49740ba800501ae03041a380fd04b638043ad87fb001e4a541958c251832198c83e84c8803330840148019182900a600680ad002a05b4002802381ee06ca00cc00d17ce13d4056801502da05d400280c1068e03f412d8b4f001f187c3a24005801a2f9c0568015004602a460d805b183e003c00284ef09e2308c6138207042230346048019005203c4610861f169d00a600780a9183600142778c230422302424580c68033003c0548c1b000a13bc6118211181200345f380ad002a05d40c9816d0ade3082002c0a9183600a4608800f000a30241078c17002a019c7ca8c1301fe1d446c38ec4800b006402d8c1f016e02a460d80230052304419080ad002a05cc1d080ff0ea2361c15782b5000a194483e8e87183a01c460c40ff8032016c60f80a9183600345f380bd0fbd00660548c1b00ce00345f38023005230441a780150032305c7ca8c1301fe19443798d870ea204142b78115856e3082082c0150152306c0338019182e3e5460980ff001e30241048c0b010a4b5c06a40ff8032305c007805b183e02a460d800d17ce008c0638c090422308c30a8300818f016c60f80b70152306c0148c1100460d3c0068be70ade15e46108c230c3e3d6c1bb8c1d0ff213f419584b08033003c0548c1b041e084c00c400f80b6307c05b80a91836019c011802918220c840068be7069e00540638c13001e306401e80bd115a1d44040800b1b0e307415784e91f2a0e8c60b400f818e304c043805b183e02dc0548c1b00ce008c0148c11064200345f3834f00b2005422c800f1b62020460e84e91f2a035460b833f01fe496c68e40ff8152306c0408c1d09d21852007c0c71826021c02d8c1f0152306c0338023002a003c2478f9501aa123460b833f24b5003e6e6800d17ce0164011834f016e00a460883210152306c2748c1d01021d843bc84ef18463ed43d6805b183e13c461386cb06a610c406980c71826005407f8c17085a3cac1d083db07da0abc605800f02e2070207fc02300523044190834f001a2f9c02c80a9183613a460e84ef18463ed43d6805b183e13c461386cb202d031e02d8c1f016e02a460d802300523044190800d17ce0d3c02c801500fe09d46418fc11b6219443d48755017a306422c8ed7091e309c0698d6105da10c42088e83182d02f601e929280b702dc0548c1b00ce008c0148c11064200345f3834f00b20054271805b1f9a035419f8c1300fe02f46d88c830eaa19447838224817b016c0548c1b00ce138c00a8fcd01aa0d1405e405b8152306c2718067001a2f9c011802918220d3c00a80c7017a3e5460980ff0ca2340c60c803d00b61fb43aa8dcd00da04146b2405b8152306c27180ff0ca2123c227920500b6307406380b7093612ac74881151846081c31f8c0c822b15e431c8c42821f080c60640ff80b6307461380a91836138c00a8067018e02f47ca8c130052304413a80b700460c8405686f30f321e846da87eb0fa60bb435983db0d8a145c255849d0b8a06f407f40c7804600a46088321069e016c60e8081001a2f9c05b80a91836138c15640bd982e138c00a820f042608146048c23181a15e4341405b8152306c7ad8651184e016c60b80a91836347405b8023069e00a460883210a9e4b7c6378c0880b702a460d84e300ce00345f380230052304400a8f9518263d6c328805b0de630646c3803d0ea23c1205bc0150152306c03380c70996008c0148c1106420d3c0068be7017a02dc17f8c171f2a1a72063c0c71846008c0148c1106420d3c0068be7017a02dc17f8c170152306c0338fcd18bd031e01180291822) (ReplayFast.packedGroup 6 0x303c1d08018802702b400a807f010201f46098c1d18160fb42e881d68013001c6048009181e09bc00987511b0e0e9c15740138012303c0068be70076008a004c00d17ce001c60481810002001c604800501ae00345f3805917ca004c60a80090862016c3a887570eb200a43c787b5181a0d2c1a982031b921a94411840d00fa30c2014cd870ed6001c6048005015a094c7628e97035500260098c150002001c6048005017e00345f380150052002410482110406302c6118c0d1f36016c3a8875b1b0e1fec02e8c1b20b2309c73b83a1085635941b2405d800a001c6048203181a3e6c1088c230412302c00080c1017602e40068be7015a095402e8c19076a1b44365831309fd017602b8459006609b413f82b10aee1944743405b800a035c0068e0117cd002600480048053001c604800501ae00345f3807f00fa02ac6098c0b0a6e1e7a009c0071812001406b800d17ce03dc60682031b01002e0038c09000a03dc60682030013035c0068be700b2208c3014001800e302400280d7001a2f9c60b820f0002305407b8c0d02f600246388c108013001c604800d17ce00140008c1501ee30340bd8c1701ae0b24607803b10c201b40048d008003001406b800d17ce01640038c09182e083c0008db11b9a208c3a8800b18220ea43b8400b8016001c6048c17041e00345f38059000a035c00088230ea2003c60c8013006a00ec607801984f6001405f80bb017200345f380ad058e194401991c108b230746998c1a8027001c6048c17041e00345f38059000a035c0008da6801f00345f3803d002500060058c17000e302400280bb001a2f9c056807f010200040048c13183a003c607827d11be306400987510ed6060477b4013800a035c0068be7015a005405e806d1f360372007cc17001a2f9c0038c09030200345f38009000e3024107800501ae0e9400e400b800e302460b820f000a035c05d800d17ce02b41d0800b1822004c03f80810012304c60e82810032306446f8c0f001e3e6c606817b0039003e056807f18260a040408c1d000a02ec46f8c0f00fa302c00480010742001c604820f01ae03040068be709ea003c07e801d030600a43a8876b2012153c7528c1b03ea308c31b8500805300345f380238906001200ec1511ae237fa00cc013001200041d080071812083c00280d7001a2f9c00c8c1501ee30340bd8fc500d90066009807d181600241d080071812083c002800d17ce02b400a80191f3630340bd843902a237b43b981d90fa2020a00cc3a1000e30240068be700321dac0c08150803300345f387510179004e0038c09041e00345f383a1001e1dbc60a401184f63e3a007c0110009002e00382ab0771001e002800d17ce001c07b8c0d031a00a40098d87000a001c00780d7018202fc0068be700320e8438f801d18220da4011838300160cbc61386fb101a15d460d400b803a30440098d8700320e846b28c13000a001c1b48023001e1c7c01480f7181a035c0068be700b20abc005882320ca08043fb4029800a4b2c0034023803a30440098d8700320e846b28c13000a001c7d18c0f01d246ac60b401d803200140038011801a2f9c16080108033006400e8c1080330054056816b000a001c07b800f001a00640098d85000a001c07b8c0d01f6307c007854f01ae00345f380ad099e3ee43948c27183a1a6460983270ec6081c2b4401d802a02b40b58007001a2f9c1648c0f007600140068be7000e004432880fb183e03dc007854f1df600660d9856f1835004e3a88005000e03dc60680d7001a2f9c0c68e00800f003c0038c1b0af2308c2b78c21001a2f9c60a80191822001406b83770f1a1fe40098c1f09a2187c27e850306564a5425886cb179a3092009c00f000e306c2bc8c230ade308460a800d17ce001407c8c0d031e081c31085f8800f305400c8c110642003c2a780070ea236146c3801d01c20ac4009847e803b003c2a780070ea236143948c1d182a00646088321001a2f9c00280d7240e309c6c38dd5017e02ec0568015183e03f42678eb708f6306400982af0aaa0e8446f816b04fa096460983a31d0a305a003c00d17ce001406b80ad002a001c02e816a800f00345f38c1500323044007854f000a035c1d08007184615ac08a4007864200345f3800509b600741038c0d1f364a4c3b880071dce1e8200ec00501ae00345f3805902aa03840148c1e80333054007854f000a035c05c800d17ce01640568015003205ac38f83b1075e305c191801d1836008c3a88e9f118606346118c0d09b60e447cd80299c5a00049494023803a306c0068be7182a0054056801902d60ec460b8323001e153c00280d700b236140118c25005214146108df91846136c1c890608053005405682c102d5008e00a80ad02d60ebc007871f0a9e008c32880290df615cc61140238cfa1f2c0068be7002a02b40b583b1182e10d4191800501ae01641668c0f004630846fc8c2309b60e446b18fb51826307439c928c804700345f3803b074200140c9843b051a309c96780a71f36303200ec015015a00640b583af001e1c7c00280c10aea3ba41054019982a003c00280d7017e02ec05c800d17ce02b40b2801d183615bc2ba857d0af230841418c23058e3e642448669184e00cc61284df006a1b240578018803b05d400280d7001a2f9c3018d85001e)) (q (ReplayFast.packedGroup 6 0x16a490e41ab8e3632ba0cfc6951aa903be077891483371c1c6a44193870e46ba0c8c6fd20f5063e3878d3e81bf037c788418d8e3e461a07bc0f714bd062e5c185fb171903ae0758f12830b29f4569418381d607ba0c0c6f520a102362fd808c82ff11947fb417d86d2476a086d14f021a01ca07ec6ab01f901fe351807e82f71bfc7974179886a20f202fc6ff00bd05c620686a510b9056610f81d282af139c00341558b563f5a0a9ce8d2229053e2d68580829b1c8c012414b86be1e5a090c12303cd045e56c811715d20f44587411787860f1c5b541158e361612089c207040a2192087c40d011633a4185410d89ce312c79680f9000d0416353924882071a4c54240ff8d3e1a6c19f86c281fb1cf436940f781ee165c2ce8b7881ef25dc2c7897881e30bdc14340e985ba038e1a082c681c316c439840dd881e17c457240d788360e0c79940c78c3e426a05ec8690f9220442e583e4816f019c8d840b58dfe3d2a059c9bf0166047c09189468167262408e8abe8163066c1dc40af8172030c13340ad821a42da021c043077102ae12c8d58815304240e840498e360b046ab919502ca475437c85830b0a46ac2778227091203548d9833700ea012416e40a783862a52051c69f063213b426040838b323c82040c2f3063101fe27d86d280e70d9c37540718d723ad2036d1a1073901ae24486728093014c02481ae80d31bf4644405f823e3cba02ec05d023e04844e0405d93ee0474560405b80b227cc08e8aba80b3047c09089bc807b2f242fd8bda807745b45ee40358d563782014c6f50df20ef2008c0650021008e5fb862a803b1034353830880331aa434e401585e61a7a009c4a30d3d003e0778098801b2d9439d400b853a242a004c179030a064c0c54007868a3ea2002c3390dbe0dc2001c6c309da1a7a000c0071812004c676800b1822001c604800d17ce0024606817b0002001406b80ad002a000c1648c0f0076194c0368c130ea21dac00783691f261e52001c0130742002c608800d17ce00240008005182a03f4192831f0006309c6098c1b00d6336c257867d0cda40b460e4013800e30240068be7001230340bd8001000a035c05680150026305418f83231826305c700800f0ea239c46054013801630440008007181200140098c130ca61a3a009c013182e002c6088007181200345f38009181a05ec00280d7015a00540078c0b0ebe3882009c00501f6307c0058c11000e30240068be7001230340bd8001016a02c406b83310ebe309c036875102063012005c001015a00541968327182e304c0058c0b001f0fb402f8fae8017001c6048005001a2f9c0048c0d02f6035c13c40098002001407b8c150646305c18f8c13064a309c1908c11016a02c40038c09001a2f9c0018c1b00121d44961854f07ae1574610866718450026002800d17ce001c60480d70429000e0008323182e0c7c6098325184e0c8460880b50162001c604800501ae030405c800d17ce02b43378ce507560ecc8b581810a9e3a7c96187508003001c604800501ae00345f380010166000c00e8f9a800700040068029000a03f40048c1d181a002c60d800718122f9c0098c1100061d443b58d871a3a3d6c2a7865116ba0f7a004c0071812003426c84d70011000e60680131822001c604800d17ce05ec014800501fa0064000800b1836035c036800f00063064681903b0ca2153c8c28d2507bd004e0038c09001a2f9c0bd8029182a0064000800b1836001406b8023181e09ec1668f99184a309c39780128047001c604800d17ce05ec0148c150032001406b80bf002a37fc3a887591baa1ed401a8c132096008c60b40358eb21ed40148c15003200040058c1b000a035c66d8ce50cd2309c61286c908f22164218917d182d00a600080b3000e302400280d7001a2f9c07d8c1f003b00a47474019800202cc0038c09000a035c0068be707420064608801d01ee30340bd879e803b00041d08019182200742688c2309ea002c60d80b3000e302400280d7017600345f380fd25561e7c2b38182803b001c6048005001a2f9c60f8f9b01f6303441b8c1480330e840058c1b0166001c604800501ae00345f38019181e00a460f8f9b01f630340bd8dff003a1d7403487511f261ed43b581570a9e37a4612803512ce309a01ac0050052307c07d8c151f36303436484df10b2308c2ea8c168053002c60d800d17ce13442698c23184e19bc08940198016306c002800d17ce0b241608019181a3e6c26880a2803300345f3807300d1004e00280d709a611e47cd92608017001c6048005001a133c26e84db183e3e6c004cc2701c6308a000c007181200345f38181000e302400c810f0032016c3a88d851baa001c604821118460824605800100123044009800b182a00a41d583b3006a306c01e8c0f05d6304c140814c807b00147cd8007181202ec05c800d17ce02b40088c1908a2222c23d8c210a9e49a43338c26806b00147cd8007181208446118209181600345f3811304aa19c2014c0051f36006402d875910561d446ea800718120824605800100123044009800b182a035c05f800d17ce02b400a80291826008c6078f97059a194461286d10d0100a67d782531f01008e1388dee803300040048c110026002c60a80071812001406b800d17ce01646af8035000600f401d8d951832) (q (ReplayFast.packedGroup 6 0x170c03280230012110c7bd406581922212010c5e7002f23fc0648885002e04d45fd8332802f005c01080c9027a04e409a80c900ce019403180cd10f247d40c0871f0476162c2c240cd802e0084064813d07a6032405d831700ca018c1a28beb019a22a209ac0c9026a032c00b8021027a04fc5f5806300c218f400441438b7e002209fc13f019204d406581430476178c18c423b862e019403183b9081e02ec1b580c900ce0ca438e867b23ba1aa433e9040828747d443c413f802e00840648135027a04e645d80c9113202ec18b806500c62fac22183b90be504d679d837b019204d409c8873027e08ec180884b028508ee064823a8287032405d831706d6225c1af88770dfa05c209fc06500c23f4a09cc333026b03240108017027e178c09c40cd88860ee2064c0c9028623fc066867d01760c5c1b5835f05ae0c4c18f8241026a0c72120c0c90286162c12082df019504d67fc88490dfa0c8409a80ca8643008400b8909114a22840a286a51a423d5446a431f8192050c18f43138176033416b831706be0dac064814311fe19f4189831f863e032a189c8f10b323fe442487ff10960c4c08d831d873e032a189c6fd1ede244c45381711145032606680bb062e032416b83131daa34847bb8fee86270c4c1904143865a0cac47888ff019a19f405d8317066e0dac1af82d712122294352833b116a050c18e89cc86770cac0338063063e2fec1cc88a1118e1be437b840d0e1644642c2433791fe033433e88f10b320cdc382872710921ffc05d82d7073e046c6c78540866f0cac47888ff019a19f405d831700ca018c0308021002e0d340a281a90456110c1dc834b0dda1c2c19b833b11510d2e031806507721c64478859900ce146c2f885890a5e17d41a5434d8e3223c447f8599019a19f418b806700ca018c030824f0352046c19b851d0b1217c4432840f077247e219bc0cd0cfa23fc2cc8c9e866b147c0bd40cd91fe033419a8336819b033419ac06500c23f42066c0cd06270cd42f385b2819b0c4c05d831700c6018401080170b7247e490480cd088648021a5c8cb11710cde190831700c601848fb83138656032a0a1c59911d502ee0a185e3017508ee442859711d902ee0a1806700c608ec47f83130656149c664858b1e761c642c485f101762fac1a2834a8177032405d85eb04c50c4e11d8f3b019508ee11d88fe8273032405d806300c2032c09c813504c60c4c44c423b82860cdc11d434b80ca018c030921110f50d161e683c710f10cde19588f100ca018444282e30b3e19f418e8333879a230211dc143062e032405d80cb027204d4131844c828708ec032806123e20c5c0108017028a0cbc0a1423b91fe01940318061066623c419b81af0352162c2dc822b05c619f418e88c10e16146c2f8823b07360f1c458431d80ca018c1dc831d081e47ca19dd07311390cde199806300c2170c0048884866723fc0318061066a22145f580090c6e0ccc2df831d23ea22c219ac31700c6018412e81a886670c5c03380630736113437c86f704ba2a442df432f849e1132196c5ad06410cae2d48cc8819b0334064861706390ca644c88972152224a180c3010e4d0c9e7bb84488483245c483423b80ce018c65440a58482029411d431f862e018c030824f063d0c8e2db8321862e018c030825d03610c6618c88890b1e221a04bc09706350c7e09681a8863b019c032806303023cfa18cc59d0b2e241218bc319062e0df48cf4317862e236c47f83cb11810c6618b88db0a4a23fa18bc06500c60c5c0c09111233d0c5e46d88c10786067c45843138b82008a185c9af08162862184c6fb07de47fa180c7090e16232217fc36905d90bf664883a718d50bb612c844c85bf04d48a38fcd026a0e7c6a386f90a9a015c1c082df23110bae34d869f067e47fa174ca1d081a271216fc37f1a8d0b3e205829a857744cc84942b78b5a27d215aca030c0227f2159caab05630f1c57c4085810a41fa134d13d04d22b3a157c5af1a2d0ab60458000853747f409181c4836f06dc616429199be0fca147c5d309d6118a146ca070c022802145c71f0b0a1be414242879c621db2142cabd15d50a0e2918b5285031aac90c427f8432099a100c20101fd09ee5d08c770c9909e62638f1284ef10041fe89c284eb1ffc8fe427387a22aaa138ccdb05b909be1798316836f10dc2078435036e314a136c58f16c509ae29a8118800f111c2268259000d09a63008ac684b70184023922484ab0ff44d0424d8a5e160a11fc05d1252048c4a4423d881a28c211cca2914360f1449c42378a9e44d45cc8595130108d63808bd303d508be89a8b8a844b15442a98c7884431bdc33a42158dba1a72109c4ed2031084617891e6841f0e1c72e420d8a423f2a105c72320d9082667b869a81df0a741b1864f220603bc18d42038c162612100c6c10d3507c6014834103010316062919b03e107f6149829b006507d669b8c7683e31c7c6b48a2a83df0314215405b80b6261c091894483db07b44fc811f023a2b0a0f6c98d1256048c4a541e983b640740f489c307aa26da0f4d01d07a60f3c4ee41d78a161baa0e9c6951509073e119851a839b2b7c584406f99b601bc16341c58f7a0e520e1c127026600ca0e0c6a522ad055e07c8156837f1c3c883406b8e3601aa07dc2fb150d001607d8004837b) (ReplayFast.packedGroup 6 0x4203bc1ad035e01dc83a40118022005c1108723004a3f7433e81010e823f348f582df0206268c1f586fd01ce0f4416142ff934a1a9c4ef42c393722a7c5538aa3046617ec54283d7045b1a9c50740e78d8a1bf433e8b3713b2237459e88d9167617ec3238649150a11941448a390d4e3fdc08790cb1b72039c27b822d232d04067ee87230022005c33e8f39074a0b0c83b8100858743cc90d83bf2371040600b82210e4600941618fdd027e1c140ba83a107a22a8454f8aa705fe2a8c08086a70206283a17fcfdd05fd0b0e7ee867d05850efe22c8646874b1c8c00b8221004a1c8c2dc858b05ff19f479c87230dfa0b0c1e88a9f154e191c542827f141e116435390d30be24592161c13f166e276459c8a8f0246191c542846514721a9c05a427f8c8e3ac432442218cfa0dac17f8cee83ff149c87991b9243506068b38d50809b15243234017809a17a400b8c2b0542410a086c96507a224fa00bcad50cfa445c7e6836b121a043437584e70a1e362c91581151232321400b90e081b73f3433e83210c8d031601980ab88d2191a03ec46d0c8d013639180251f9a19f406285e90b72077c234846f05be445c019815d185602ac02681af035a01dc165907503020462026cc2b0cfa013416a86eb03be11bc2348fcd0cfa445c019815d1856013416583b900ee0a7425e850707222f02026c723004a077c23785e90cfa3f3423480c50b7202ac88b803302ba06c402686eb044247a2026cc2b053a1c8c06285e90b72077c23784691f9a19f488b803302ba06c4026801122f62fcc91580251fb641e405586c51d8204540ff821923d212f42ef872320ee16e40c58c93198a31046658cbb197e01f426a80db232d02ae33e836b121a1bac0558c4a8483460451c422186da09fa039d14f00e6055c62a40c58bd200440b28fcd0cfa0314323846908de445c110828a818b0044062871f0e463f3433e81df08d211bc16f911715c600cc15e8f330a66088465b82bb23bd08866818ed70dc5077e33e8646822b143c28380d4818b19f4323846f08d219f406285071a5900467e6867d0e3a44548688057002208840a98011022901ae06080d104cd0046391911521a2015c7e6867d0022077c03542218e82449c16183a4822b445433e8469127501ae03587410a4e0c72035c71d08e63ce42e181ab00d6122408a857e80233f3488a90d100ae11a416f867d0e3a3e345f0801104420efa062cfcd05be059479980c5083e0902203c96f07a62a621fcc3f91772165c4c443f98b3a163c4c943ef8806285a0bdc40b024605ea0a4c51f0bf6202c7b38f6b0236052438a43eb9e6206f47ce91b887cb103c79a43e187a244721efc3d115910f6e21b862887af101c7f643c1a1160ee21dec7051b6d02ae20e8b0d1f9a19f427380d5015603d471142ed82ae1132120cfcd04820bb406a43bb8d76122c33943b58a5e183c8c843b3931e0f4c13443ad8d6a1b8a1d4c5290df50e9611b831c840b3d1c43441018bf61bf442b885f1b763fb467087bb1006081408081be82a311945f8410183ba147c5f881010ac2158c0a88d2724450e764c888cc8723108421180d482770e0c1dd83bf08423b42095c13b02550456337811502d20ebc7fe8dd8844315d48ee41df85821c747e6867d02ca2b8c191919503be440411080750d7a0b8476e80530351077e33e836b03be0b0438e8fcd07222c3403b841d1aba03521c8c2c10e3a3f3433e83bb21b20ee411084f102c21af406a832900ee077a1c4c10903a90e1e1c1841b214e43821bbd00716c10da630390f686cf1a9c087412b825600ca02fc51f00bd09ae20e83591889071e0e3826a86cb1a8c66941c58a3e048c0e2853c86c70b7c142413f827e27642058a8e827304e489f435da0da0f1c8ce43578a62444a12fc25f06ab0da4226435393ce103452641bb93ce102c55440bd8802105c5ef85f5037602f2126c6070499062e0c585f50c022e121a8c35f1c9642e2195c32b13c10d3e57d8cad15e10d3635f86c101a90cee56d8add15b6105c58840cb8676032c544434b878e283a07cc0f904e506261b4835901a90086010818916850d161ab836101a904d64e781351621098606080d104c10cee1fe840914590cde19b83c3079e253a19bca75079224fa199c3c7151d019e0338b94865b08bc87a432b93d6163c4f140ed88161034507408581da027a00bc01701090a2e00b828a850b005c1424007802e001a15dc017057507f600b81fc8387005c0e140c5802e03120abc01702ad043600b810c8653005c727406d802e01b2056c0170159012600b80488647005c6d04071802e01c2190c0171f1d0c7e00b88de863b005c8d94319802e32ca18bc017215d0c4e00b91c08253005c0944301802e468216fc017233509ce00b90f084df005c1c44241802e0d7211dc01719e5035600b80d48067005c0194237802e14aa117c123023e24fa09fc403080e26e209ec273168104e6201911a826b0fec20089d8819b0f4c1e3894e81970ffc1fe8a0e81932e0459c83cb15dd02ee2e38b82811f02847f9804f0c99019e5cd84b716e5019600b8cf080c7023c1374061846e08ba010c02113020f2457d402187960f544a740178042018400b888511620f148ec88c080c3005c1918d4b019600860cf8017802e17ac00b80bb062e032403180610042))))) (q (q (q (ReplayFast.packedGroup 6 0x2554300895684470a8476a8fcd07320dfc690849305ba12541118259048e01bc15f80d508fe111a24ad06301d1124e14f82a107320dfc1c08d2106be471c248c64d06261a7a200c4010c9901ce6468072891f0e641bf80e88747123c1d383a318f9123e63a8ca487ef062c1fb448da332475a244c6a50105121e5f88a66847b08f442e4481924624c4082897484c702fc067826284473f9422285b9044500e65cb848113d100de01c80370001120e17180e3088d03a6074844680ab015402b839e88fb3cec150847d0c9900ee8b68bd10c0200ea240cb1f15f202f45c8447f81a6370223ec64502560e6223dd0ab16fd11e616f8ffe88eb1c1c3848b5e88cf1c242c98f20864b10d436a43018e464672103c4fb0d4601fc5f690670db2394419282071afd01b661a82a500da04c46368469060101b6152914d054a30d4842806c828f3bcc0a344639546163c550428396b60a0a180c3010731118624484578b863b22196c00b053a0e2a11fca231fb2289202ec23f00ba262a117c22f065a26e21c5c3150636336c72541cb8716072a077c69301dd050e1ff8142856f182c15b40a381461a72191c71f06450fe61fc899a88ab0eec46743f5a2720fd2229d1a314a1114635384b888033cec02a8eb8847b1144200823c88a327441ff89a8889f10044cf443f8ffe054221ec43d0b1e16744b1443d92c2165c5954091812248a221dc6fb1c4e151c85044398e4644d42f180f685070a0c5a8406586020192216c29d06be0b921f7c3ef147e285a212ca3d142610145494319863227541ff89ae863310042068a3480cb0c64016806486230c447be4223a09a088c0d8429f853e3ec2136c26d177616744ca436386c626741ff89b487af0f5c2cc859f12a5108e504859313fd077609181dc883309740d94415979614ea1f3c3e720dd0fae92c82e286431c1c19043d792b21674580403d807a17d45e743d587aa26b42008a3287ab10341ff89d287770eec1e390b287772b9c1e88a8087370f7c5af434186d60b941718f970682111a0a3c147073504a60948390875b1be41c08ec887230e641cf8137060103ee25a80fb23a628321c7d00312a10d8e206840114150c86384870b160d0c2e0088af70cfe2be2162c34721c50b0e161840508062862161ca4108122a6a14dc2a119b904ae235837f025509fe13f83c7219109fe54183d312b5072e0e58c0284d7050400041ff878e2ad20efc0ed134a10244dc41c59e1e2b420ddc30b04d610344e040e781ce14ea0a7c40b0389050e20684091369043e33c8459224d04060b2814e808714cc0804011808606ec008867d06f6043c0a1893b08d6077a087caab0cfe2aa2021c1ff008619fc0dd867d03be1194236846b12762dcc2f586a30cfe1bf433e89e70c922a141448a4d1fee1b4408741ff808619fc0dd81430cfa0f4c0ff897c80870f4c008867d150a3f3432381bb0e82445c1c8864902c211b40f4838f0dfa25fc5c48a4f16ea070c2f1815d0d4e2e5c2fd8593219636e409e822b081e010c0d4426b871e102418541ff8b521d040ff41bb837609ac1b1829a84d7004413f81bb87a606ec135867f03d22df433e83210c8d06ee13582c308060ff4204867f071e1c8c1d690450376293458e82c5167d0eb638e82c10016032c8968138858709ac0f483630cfa2a1416143a58d4a1a8c52d42c38cfa19fc5c38a4d0d4a0b0a135c3d3002209ac5bf43918812293a135c39106c619f43248a8500220e3c4bf813d04ba09ac88f8fa102750e4633e864706c60e4400881e90a5a11943828b97171217ec5f888070ffa195467081be872300445cd43638cfa191c0f483218e3a0bb6160867908b224ea162c41b06be239a161c51f0b1e321a14dc67f06f62aa213fc37b155508761af8db283d31c7c7e6867d0c92191c5f08a85222e058418f832108ba0e0c175416788b20a2a0a1c67d058206ac5f0814282c30a8c14a803282873f3433e890b222e0a8c019413b80061a72086c41d0771036e234836281430ebc0d74017a17a0a6a008c0170bc6004200bc723004a19f4077801104fe1c8c0128fcd0cfa17947ee8c2b0546028400b86eb21ce37dc1b682c901b6191c35b90c700e207d41c881e90771036e615867d0022005c37582c906da439c2f28fcd0e3e1adc09d90c6802f1c8c0128011002e179461582a301423f7433e827f222e3f34288850902861b940b38647218e01c469b81f507060e4406d867d021a05841db9178821b1c8c1dc82cb0219059e28485111f9a19f40b38165043a362c124d22b01a9050e2848fdd04fe1c8c7e6867d06b60b54194821d0c8e07d40f4810d8492050c086421d82d2059a0f4c7231f9a0f740b0821d01ee16fc0f4427f9f9a19f40a9c36b121a312c17686ea802f19f438e91150582054c2348017224d092612481a8831b14442848ed082cf1c7c2858f3902ce18d479f8d030c8d005e33e83ad0cfa005c38f83bb1f9a142c2888f3904fe0354244818c8537250c1ea8a9284e72a2c2088a9684431adc80c40e78a42147c56286f10a42147c14d89fa802f1c7435e82c50ce900467ee8011002e039c82141679e721614323845904fd040638f816681cf3f3433e836b121a1bac8b384e71c3609ca008c67d222e005c39180251f9a0884080874123d608dc0e182df0066057408c80770b16) (ReplayFast.packedGroup 6 0x293a0c2c26d064e042e5f8830e81ab1a8c15240c993de27b42e489f08123042c064818505e2177c048858b0c9a242c05f8469210a11b47e680210e46028c14b82ef006629cc64d815f0b02182c30480d485e31934085846d0622061648584410c9a042c23684650042177c0c2413785e6028a085c10b01920bf432680210e46110448581370bb6326a09bc08107ce1c8c09680c11e260c6c1a383bb022e2b7c35586a32495042e06482a70c9a11ac7e6810b026e0bc401986490042110448585dd025a03047898a7306360b6c927410b82160bf4188c021022347441e884628217193423580c9054e0bf47e687230882242c390810b0bba04b2085c58b01a604ec17882371a3e1bec08581110872178c188409b80a2026c029c05302550bf6064864d004202041f38c2b08820bf2040cf4900a20202064c6490d16192434980c8842f06cc0d7821702e50c3e18a8ba8833709b43528f0f033503260108c2b0e461bf41dd81170d56090435280c9061d0d5635286a314890d3e50c91fd135d0ce629d826d03210c9e352854117e226ac0918a14830b1c8c1dd81172162061478090ac863309b43528bf114a90c5613686a7090d0c4603581ac85fb1c8c08b8adf0d460642074c6fb075203a409682f701a604ea174c4b705af01fc24b87b2857f448c50c42a584761a9c1e38a1885431a94351819b134e29546f88a58853f25fc2ce8b7e853704b48fd80d11f590a66624869c807b00f4355803a846316541184215a38e085212cc259145e1a8c51a429785e2028a138c04f062109b61368ba30d4e298a136c6a50d46294a12cc6a70d4a2ca2129c2e907fe113a11dca270d4e2bf20cfc19f14ba1a8c53842278d4e1a944c1419b8e6a29ac536819b14ad08965d78bad0b922ea20cbc1970c99088e237864c83c30afc89b41c1808e034c096402186f600820d8c6011c3d069615c82bd008d06860b78bc50b7a2fa20cfc6a70d4a2eca0cbce2703c105660ac83b8832b0f041f9414780e21a7209ac2c9059a1b92095c69d010e129c01940e38e4610f44b4893704da0fe48c586ab01c504a627980fe824b1a9c42e41078b16160407b40e39a720702064c40522c102fe7ad8e7f0d3502ee2da8f4c816b0b54094406d9c1a0b5428886ea8043067c0104053817e0304361402180a60a6c010406586720dc2010c0030041014e1be8053053e04947ae82991e861be41b986f71c2a046c5428103001630d4636819f00da19f409b806508ca116c22c82e719b61a6c07f812b0d520344279838901c6041c001833b084e02d4064834f05fa31fc6398225017502d6001833b084e04d412c81470a8202d43fe86a30f8e0f8c58f41479ab62e02095c12b0d3504de926831482630114138412b81fe034427981470bb104961508053073e0e641bf86f70df204c4092864d06260baa094c2d9174903f62a0898a81d33f3411b40b797c617ec5eb40539f9a014a02ac5bb21f2170a029c2a108020e641cf812b0c99011e17c813a8063111c16483b880471c3407e401f9f9a0a12001c00300463f3421482a11e7608ec37b81a1003e06940cb858500aa48dc325401f8342011c1aa400386f6014c2f380530046000c1528c6d186a08ec66e8d21073e0e641c884590dee07dc05b400380a6008c00190f90049000e1be819f1f9a014c0948031004608ec2f58003049e04dc00f82a101d1007e01180530bd63f3412785c3048a088c12983590852035437b8a6509de0eb2001c44d1e763f3402981290062471c00f802f0006008a09bc02f0e361182001c4910d3a47241cb8137000502de2248e7d0b12089c14b405386f60a8405b802300a60d7c0d840539f9a0e6437b86f9073e1134247819500a62a420d8c0b700460d6416b8443063216b40d88163085d0c6605b85e308010b5e1ac839f1a420e641bf91c7016e097c7e686f70df2008c224819504962a4406a848b1eb6121476b86a0852f0c9c2264053852e014c1cb8136852f0b9433482dc816f0dec05b426395f2098c57640b7833e0a8405b8fcd07320154326425b86323c8205bcc33016e0d6414b825b016e0d7c1ac8fcd00460b5c690839f073208ec37b838106fe47fc22b81310921038e071858884b730cc05b835904b60a5e150839905c20dfc163425b9f9a11f205bc0b70542123a05bc0b71e760a84011871b07320b9416e86f90cd2113468681950b09038e0cc857e816f3cec7f1842906fe0e5c16e80b701c6096c16340b788520e5c34582e480ab015405b4223832a3f840b54137852e42441ab8032825b406407f4023825a008c111839f05aa11341278e3e825b008c111812d026e06841aac3551b1510be76a8d21085d008e0cf80230446179c2dc8fe30b81008e0cf82a10c92088c2f682230936179c03084930cfa17ac3228ed5073e046c011898112ee12344bc40238926088c2f5849b1daa34dc0b7839f03ee008a24dc12d245912665cf8b7709f62e620abc6e5089a055c223449592fe25d427d897a8447088c24982a107320e7c7e6812a874f263c6664247988230e461483a7048d124e150864c80e701cc79342bf96d212a2131c4fb15e9096e13184448447088c15083991a420e7c7e686f90dee0dfc12d82bf05d6116c32642bf85420e7c11181a11ec1088e11182a1080109665768b15231e2dbc3008b6c848f)) (q (ReplayFast.packedGroup 6 0x4b406080a70e460764289915308ca10c40108c2b03823f0c20d88e70b863fe40b583d3092a32e465e8c3f007e328203fc64d1216454c22080a708ca19240168021185607d409580a105b60b441af91c91f9a1c8c0238383083643847fe8195077206d42dc870503660f74393822b094a211c34d8ce10d5201fc4f281bf13c501fe39381730e6a06ec03f840b030d05ce39388490f063c840f3826d02460242095c90b0882193409590b91e260304096412b8c9a34dc8a9812d038203440b940a18c9a34dc8a9890b0882028404d90b88143193469b9153005a192405082d300961244095833f05f2106c1dc8d130889028639180a7005a1934220890b032e16e401081f522a6119461582dd057a028437e8705008e1c9c870884921160682050c1af01420edc37d87050a3a1c9c42487ff0a7609b403f8f20832f02fc69b91531ffa14bc1c190d30c1a03fc04d83132172012c0d282dc82e70744870414d892a0e9a075c2451231029e2f185e70c9a00b4053835f01d5029e3268d37014e242c2208116807300e402e854081d70c6c075844c822f454c2ed81c0814f438488f824b203d00b601685eb032e05cc016802118561c8c0ff8adf0c9a05340058465022e11542f3830103c6029a0ffc173005a002c1af832f0715078e0f190ac82e700b42f58197044e0c043828c2b00421c8c0168227004a065c0b9864d08ca07fc39388490ffe06442f08393081208fa0ffca8303fe3fe20cbc02d0bd630ac01082270e4600b401283c7032e1934232870b0e4e17840b542278bce00b20ffca7703c629fa0b9c173047507960ff81e4838b41b40b5c8490ffe0aa40b581e30389085e351831884172cbc5f88b30829b053401641ff90921ffc0ff81e3164e3c3c59141ff96663c3c59641e5966a3c3c59741c5838a2b020f1c84f0e9a21243f882e88123024450c86a71569066e1168a9e832f0084105418790a2208442487ff0fe215040f181e5030e2acc8a2862c830f057c25d41738d4a1a8c510416b955e3c3c558415fa28a2a9a07ec3550549024635186a5142100b6048802d2172052c005835f026101fe03f840b081226a203fca13081a26ea037c06f0816102448d406f925a103448e4053881a102c508402d80421c8c037802d06ba1104010864d005a119461586fd1ff221243ff8053037620bc136823b069e1a9c0ff405380421934016844100de30ac7fc884f0e9a21243ff87f108ca00e48a1805301da277a029c0d5092e1a6c354807f00a5035625b805381da279201cc26d0d461a944d391fd142100b62ee864d08e211ac220806f00a6192434584651f9a02440108c2b025a034c09d802d01aa111c1a382db249e00cc17b80390dfa0d5407e882f108220ec3f9806681ab149c7e6847f07da0bdc15d81c30066057c570402d88820084159844100a6193423584710c921a2c05f80d50b1605ac01681c1025a0304487806f01a604ec66d8c2b02e6061c1a982dd0d560d1c36a883919c2426c84085f1081e0fd42c0418788821924345864d08ca30ac37e882f108220ec3f982dd068e019e36a86a90d36125c355806682d704b4068816b05361604279869a82e71a8c3528933079a288206ac44100a6193423584710c921a2c09680d3027601bc7e68091004230ac06a85a91ff221243e48cdb05ce1c14293817303763c8411d818705ee09bc0e1803302be04641f683a2830f08ec0dd837904b105ce7fc884719c21c14293816f1e4203f417b826f038600cc927815f05b604641f6844682df1a8c0b740d5888230ac382802102e606ec15f8f21044e03541e98ab482e7192434584410c9a04b4069813b19b6030448782dd068e30ac010806f1ff2213c3a688490dfa05cc36c8481079a0f4c8a28a7e82e7211c67080d502df1a941d28a570502296207ec363078e094a037c5db0042024402987230c9a1104324868b0bc634dc0fa80bf025a034430480fd02d6041c03740fd8b5a106416d8fe480df0244220802100a61934324868b0bc634dc09680d10c1203040fa80bf08ca30ac487816b0b0218f42248187081e3fe442487ff00de017407e406f9ff221243ff819b21520644076892680a71934324868b088202440108c2b0e461c8403781730bba454c0fa8d3720ee16e47fc884910961ffc0cb8053042e0b6c0258ee1212e1242029c4410e4601bc324868b185619340b985dd20ee3fe442485b91a6e00840fa915302de08f40258053121d08f637e81a1801212020cbcd3722a6119437e838d0df6147429d826d047905ce220872300de192434587210c9a11940108c2b025a034c068813b19b6091c8a981f51a6e41dc0cb85b9038205cc7fc83e91092213c3ff874d034206bc1d1804b06261a6c3548263082a2c0a131c19b04c61b4a0d0c7231a6e030437e8d2b121e068424042478e461a2c3908fcd08d611c407482fd048d03a613780e8848f1c8c7fc8849102204b4069813b19b60344390832108fe47fc2a18bf50746094c7908259054208ea037c6490e4611043268091004201bc2ed858b0d1604b42f180d103ea34dc07b81731fd101be2ed86490d1619342f1915300de34dc01081f501221c8c390808f088204b40cb81c101a6034409d817307d21124223825d0c7a18cc16d800907460e3c12342fd99ae0f1c178d141154d0a965ba82978d4e) (ReplayFast.packedGroup 6 0x5c01c8009005a0084088802b00d5005e00480210096005c2328039088230ac04d87070e4e21243ff8f0f0216178439181c507a225b2025c723001200b401c80250216192402c80bf230611940108c2b1a0e1784177812d01a210ac05380b10e4e212442381c5020e1f243ff8ce107fa028c790402b84a2454c2d681651c8606b402590a10056059a02cc7230012038c0108039004a03f407d8465005a30ac03580f100b1038e391802d00720094010800901fa03ec2328c2b01e2038c02cc01701d2016207ec0090216008423290430e46008401c8025005a0e0c0048c2b00d61c8c2f080ff01621c9c42481c50ffe0f4414180fc81ff1c7c0b28f3d0df6103c28e80ff03220b0c85483ee81ff1bf439a826d012214ec1e88801020203fa085c5e70071041e42487ff03c9029e0b28029232a434c168831b05a63e440fd80a682031a943518a3a81ff2d340928a4081c7162c07180bf22a60da40e040fd867214ec21240f1a2a634dc0d2804701a6472407f82dd00ea0c4a051c0a3230603c4351811717e242ec08040f1841603c48ba810081e314ec5f886f101fa041a051c26d042e042a04dc3e1080d00e604d8021001204bc01c802d18560354220913501e204ac1f380a3032103c64d1819101d31c8c25980910d4625c204dc009088204bc010802d007203540588c2b0286193423584711f9a026c1f38f21014702c40a18727108e338407483d1014503a608380f11681026e16f80e901361bd40e1803302ba39742a48076828733641e882f0825f178c01c40d59f9a035432640f18d462d248ae8b4a81472aac544918b1551026e15c80f080b71a7c110869c80b31bf4417884922a21c9a01cc021001200e409583e70c9a1194615844100b2044402d819102020f44550405b81621c9c424884719c21ffc37e8bf1105e041c1e88117159501660048723088219342328039025600b40108c2b0136176c051805b002e162c38287270e9e0162095c0810c99045e08386a3174e462c592410796c21a8c5a3410196ae1a8c5a240fd932e1044173829880b7193404080a30bb604b413086090c86139c10440598a823c3c02c805b1249026e5f0864d1f9a17bc2978ffd070a026c05f90d306360ed43068344814719340b2871f0b5a093405182ef017e040490d91df005102c6384870707be11d2035c723177d00f60b285ad035d00e6010803d001202c432684651856110439189a312e63fe442487ff032200e4136403d820e02c432684650c9200240168021185602fc22080fd0e3e059401e86f907063cfc8e28ea70d3900f60b2871f15c63ff416882d3025a01ac01e40fd8e4603f2083c0b10c9a00240168021185611042328723029a0e0c79980fda0ee03f2058c64d08ca00240108c2b0e46045c097812b088205b40048021022e04bc0958441005a10841c1864d22a602fc2328fcd18561c8c38f8ffd050a1bec096804b0a3a03043048371028602c4083414393463fe442487ff067104be32691530c9234f40a1869f24861a72095c64d004207d42328649001200b46158441025647542d682d3242d045e3268441022e00840168009025e11043268c2b08ca1c8c0b5816d81ee03f20b5c3830e3e3ff437d812d01a20a42097c64d22a600842328649001200b4615812f028605360d291950255050e10a91370bb62c6a097c02d070619340108465001230ac2208f330257044407ec7050e4e21243ff89a3030a3c8206ac47108d611e2064cf31037a46e4235864c81630ec416e40a984962462053c1b321d606a2050c3630286102c12a407f8d163262033c5270b521c7c0b29168807b06a416e83ab087500ee12e85ad02ca06b2004c90b0c92193401e82db0012029c016846b1f9a11c416f8fff007644d42c58067025e48b2033c0a7005a0024326846b08e23f3416f803b1ffe00f48e4834708ca008461586fd088204ec1af82e701fa077c417884110761eac3f98067149e2dd4183808b084500f6485803c807f1bf41de403d801217ac053802d0012193423584711f9a0b7c01d858b1ffe44d458685dd00421924220812d01a6030409d8f132172077c01f81a505ba014c20780fd0e0a1bf46db803d1b71014e0588444807f106c87082f707ea01fc05482d3035d00ee01d802d0c9a00242358fcd08e2151418e403b807e00b4004864d08d63f3423882df1ffe029c3248c2b088204b401d80d306be0b4409d807f0bd61c14393884719c2212440880a100a60322050c70504b602840c886ab07a903260b78297044900ee00485eb005a0024326846b1f9a11c416f8fff18561104053803f025a030423280211e2642e402987050e4e211c67080a1007608ac222840f007a1cfa029c4970d361aa4050403b8e0a1c9c42488110fe200ec0dd80d500a6032201dc7050e4e211c670884910223c840b7803b044a146c3538a6e8143062c671407f88360bdc1fa83b8807f1774004c0a70c9a00b4391890b017e00242c5897320ee059490d910f0a5e00a414790470d3500263268d3722a600b448584410c9201fc2f0812d01a200241af82d11f9e0702004c441005a01fc485864d0bc204b406880c1014e1c8c05f85131a6e0084615803f2172024c7a984730d3611743548dd9196e3fd46ad840f11ce42fc487816d0012053201fc64d121600b403f84410bc2))) (q (q (ReplayFast.packedGroup 6 0x1fc069868b035600aa017c02f0079034e01a807f01a6033c2d6802f0bce00f62f181650b5a09ec01e807500660a2c22c864d05b2191a03fc07f013600d48ec85e514a20094349908308823d44144869f05ce2ddc00e89ea80ff00ec03f80d723b22ab206bc09b006a00ec8ec8b9f23b22e748ec8b8b23b2420c521870f01ae1a942f280dd16861aac0b68db71726103c20881c9164103763528b43170227ac5bb87370d5636dc3c4843711a1035e8ec8a5081a700ec063d1d9212900ee01a803b018d023e28482488077179c7f580630bc600ec0f681410bca27ac069808f0001034e528808b16ed031e01a80c706d602a448691030a2201c2065c08b000202163a5808521da0b92018d0e10836422c01840c7806a031c5de85e32106018c0b385e5033e2e7c12e885719c22e746f19080818f00d48ec81670136179c06385e5033d031e0f68b8101ee0cd45c5409b8bc600d6063803501a62a9c1e8809b1679031e01a80d323b22e5c5258aa708121a941e883d3167a25ec0318b950e0e031c35586fd019600fc70f858b01b9031e0318b95172e292c20486ab0e0e292c35280110dfa064470f90770bba062a01ac035037600d406991d90136031c008802502862a8c54789b90e0a17ec0e740c781a60f448ec803501361c1436280110dfa00940a181c704822cec46e88d9167e27647fc85fb2242212428d881f0d5e1ac40828146806b031c06b803501a60f44087813d0272090455486a501fd031e06b803501a60044087813d0272090459f86a5018d035e01a80d300221bf409e8143027209047fc86a51bc9031e37e8112806b00d408780d323b2031c5558a0f0d4a032c2cf906d00ce24fa065c011032206c406540c7806a043c06991d907a6031c4bf80d700ce11ec0e840c78e0a004437e80e50312035c0e8859908a62c5c5be86a501e2031a0e8c705002207443934189926225dc204848881cb0044033893112fa10243528188806b034c03187050022079407280cb03be1024870841b03922aac5518aa9036a00d455240e58dfa03945c48b870d4a044e0c8882f018d03962c985fb08ce2194671851b103e1a9435383310226039426988f911fa38620f2ca4f149241c452641c392f225fc8ae897c828f044c86a40d3a3b22e640a381bb01a5051e8ec8aad01a64764528809b212a2d0c2048b8b0e0200944f581c3025e051c35387ff16ee17a48448b808387162c0e1907681a7476455680d303ca043e8ec8063021e42520f2d1d914a210240698701173e294435281e903c72e743868b9f0d56387c0a485f5093207862ef8b9281a747640f08a4314a22e2c5cf8aad0d4a17ec387870103c62e74069912e83c729443528f75171507868ec8aad23b20782086c1a5021a011a0f0c70114a22e2c5cf80630d4a10247ba8b9c83771a4c88b81bb03c107464238ce103a10316349911715aa03120f0c693222e11045f08bc1063e191a0e8c0cf02ca011c0d2805903e246547ad83e51e8106ae15181aa83631c7c1c18f7905ee44b40d88285059a088c004409b8d26445c1b59105121a440c04d91050bba1a4c3a0890d222e46942f481e083570b040d582df176e05820e3c71d222a1a2417641c38d26445c8f58741006608dc0e1815d00ee083a0c9c0110321062637e86c5029217a424a406781921774033410f8d1600ac16082a3064501fe38e868b00560b0433c8193038d018e38e868b225e0b048ee84f100fe0624031810f0c8d01fe160871d0d16064c8ee807f038f0efc0b041c58bba01820dec5fb0379070637f8701154106f63138f69213506ee1c181b18c8e192402b8284834324d4352805c832f22046db419580e21b8a0c3c58d030d06360a789e882d305a41c98c7a830f04bc2198f6c82d317ec38790cb1bce36ea031c41f02d20ee201cc3831e3e108401c836100c506161fd83fd1539059e61b81670836095c4d889c282e718440b941798932144c632417396ca319a0b7c5bb1a9904a61c2812880c318445b28513093201842e08ccc82db1c3c0d8403b8042179c01d416b84ee2a3420589d682cf059c50d83ff1519059e20483fd146d056610281be828f20744348146829b1c34355884102f236da0a4c6ab1fa9051e2fd83db1bbd04ae355812a827743cc90d8f5b01f504ce25182ea825f1c3c2fd9163219504ae1929080824f049c09981c303fa0b7c108412985260842092c15d02b2083a08bc15d038d033e1c280ce82171c7c01791690a6200ca033cf31037a13bc2d48067201a086c8ca82cb1c85012616085ad02ca46548ea8ce7040607bc024409785b60b6404b40a78a22029c0c64029885600a207fc6ab01fd041e5dd8bc30bf6377c225862881ff492c21a803e81fb0f444ed8b6103ba2d5a07dc1290d3503ce30b8dd9094103c61fe882e80f72144410884f0e9a21243f8807b040d03a6251801481c70b2453440d38d52387a067c2b915c5031e434883b018e44a2053c0cf067a051a051d23b154100ee12e85ad0076390c01780750289010e1e683d30b2e29ea017c02f0085026e36d8c84811b1c3c0a4406b8d460c0a032c40b0469017e2c8805e80b3034c100404b8e1e023201cc2f31e460fc41a6813a802f005c005802d805a002400b802ba1a21a2c03f82c1225e0b840798064802f005c2f58038802f193400480212086) (ReplayFast.packedGroup 6 0x18bc2f385e10512021c017811b03ee07cc5da8f2d21f63d348f08f2503320ca43818229081e070409c818b0e7e387c434819b0f721ffc1ca90d706ea2bba017c69122be43ec18b82e304e244ea016c27d05f23e8c68d402b86be0cb2014c51f0e1a17ec2c681bf02b245cc434886b10da1ffc40488211ede1584314804102ee11dc143402387ae2572006cfcd0042003200fd145155500463558158801b004400f802900560034016800b0b5a0944011402d803e00a4015821d005a0032015c00d0052007c005802b0b5a033c017402b80560034014802d9fd64252015c00d0052007c01580348053007c0068029053a005c094803c8053003400f800b053a00e40648d4b008e00b40b290b50092460c05f85e1025a034401490d323f603ea024c0bf019217bc29790d30b9a03ea023c0cf007b42d484280da8073007c00680c7005b002c38f8875005600b40b280cf00ce2f8485a80bf00a211cc189853101f61622016c02b06be0a740a588fb10ea002c289849906a20ae401680eb0126178406a85c302160ebc142402d853a0d7c0a588fb005a25cc0f685c302823192016c29d01a900ae43a8095005a033c015402d90ea025414e8351057200ae06d90b4805307c40144023819e059472181ad00ea02b409d400d801a004600f8f5f004a03ba006c02b003e0a7401180170bd200347b88111001602c40088129216a4214232846900661c9c0ae8849109e1ffc412802d06ee04440588011005a0e6c85486ab081e0ee415586610dde14ec55c402d97e248d2011c02b001a008c5de8b9e804700ac0068bbd1716007c015800d177a3dc4011829d0c9219f485a802d2106002c01e8b43173a05343518b77173a119401c804716862e045568b212316104443487c90ffe3a5429f82e70246341c195403d803e00ac0068bbd1ee2008c14e86490cfa42d4232802d2106002c01e86a316ee002c5ce90b508ca2e045f887fd19c2426c30081e0808f03a409b40398bbe1432011d09d0072008a01ec85d10ae21044008ce10e9a2fc45e3812b16b100b62f1800c804706145898a8c801b476400f800b053a008c83b800d007a2f645dd8bd51596004400b90010bda21244ff87ff005a47f201ec03d001a476401185b920ee007c01580111ff2211c67088490ffe0a7400b8129216a1924842846508d200cc0ae80470a76150428e811b0bbe06bc09b809705a60492023c29d002e002c5dc86ab0bbe0e7201ec00d23b22e2a006d1d90046007c14e800d002e2e7c14e8017093241dc005803d173900b623290b4801b00348ec801f001645fc0119077053a42d432484650cfa00b43938849108e21443ff8ce110422fc45b3835f020d00b600691d9173d003600f829d0c9219f485a846523b2002c8bf802320ee00345ce872710921ffc5f88b7c801b007c14e86490cfa42d4232800b23b2008c2dc907700561aac01685ed0bbe04dc0068ff921524484671884904e62d5413a82b4801b45fc83b800d10d23d1c5c0402d853a192433e90b5001645fc841835f10ea17b491c8b0d098a177c079802d0e4e4484671884913ca264413487ff03b900b60b58b651c3e33343678cba8047007c14e85e9002e47645c591d9003e0a742f48017173e4764011802b003e0a742f480170932002c09490b50bd60a9c235909d046e00cc093815d041e01dc2c5803d17c62b5c5d880b7005900f60de8b98804700ac00f829d0bd2476400b8175074210c41ec87c10f1a0a742f48a850cfa0d7c00b8499001600f45d58bd9159a2f5c35187010292008c205840f11ce280201ec29d0bd2005c24c851310ea0d7c218829d0bd2005c0ba8129216a0a9c23582370066049c16f815d041e060c0d48445035a0114207858b03b2045c3088b650096029464e402d8e0201aa015c02b0bce007c016802b23b2425401ac87504be3c4c85a402d8bca00ae00f802d23b200ac14e80170bc20182016c5ed0057031c00f802b005a05bc2de8141178a0a7400481ed02f100b6015801f06be0a740a5800911f60712015c5e902de2f1400f85bd001621d46fa842d0cfa00ac7fc884719c2177c0a083b30c22319c02e909b016500ae5e281410b7a07b42ef8172803f00d42f38035003e00ac2d680cf008e0124017402b806a00f4023802b00221c8c34981c7004a02c44d185e5005a0a242f18111009e1c9c32388491ea21a6c23287ff0d52176c0738ce314c2180455c404f8222268c0c9403d806a179c023802b002200d401e85e302223fe442487ff009e02441e8810101f9013e4d18190808f00d400f8fe7006a179c01a801f0056018c2f1825d223e00f4016804f0b160a540868047034a057420e835900a62e840d9404f805a0a2412e911f01421c142f180110e4e21243dc87ff0322024413690a302460bfa00fc02b003e410a018c6fd105e21a43559081122201a200fc0350056007c1b580a90062005c349910300da14440474031806a007c1b5850b2205007e01a85e7006a176c018871f070e028401580350bc600f400b828900221bf4031804f0b160a7c1aa80a3105e0f4c434871f052a0a8c5f0801f008e058437c805908be15fc2f8909b12f900c6015803d002e00c4050809b002e0a24008872301ee013e38287271e422124136809103421ee43ff90a2807b179401a403b8132013c324402b8076)) (q (ReplayFast.packedGroup 6 0x111416e824f008901460298029088e007c20487010082012c0088b770d460164420874d09320d1c36b8f570cfa1aa400880510d36038c324405980a60044014801f1fde00c2029c041009600445bb86a3003e003457d80290e02103c0298b9900b2017452884090e22436c2ee8b9280bb002c0a5887506be0a742f5813080b300440258029003e00c4006805914a2002c0a5887506be0a7466d82dd1ec6011202cc04b00222ddc020840f0d46007c0068afb0e0210243888db70d52014434d868b1ea1014e207801f002200c40148f7114a21024020804b16ee1a8c0068afb06ea1c0438885e300a636dc144890b00a1014e5bb86a30e022e0442e836f072a048c2f389ea8097012c38285e9001a007c02583c715de17b44e481230816014c2f4800d003e012c1e38aef0bda27240918029002200c402086a5143e002c7b885df061646741068af280a70f1c380800d10ba0dbc40080530e4a30ac14490a280a7020c2f28af4809717b4008800d15f600a400f803113d6012c5288f71053a2e6402e85df164202f45c9404b8bd200445c089eb003e048c205800d15f60dd438080410d4a17945cc817106de0e54144890b0c9219f40f14031801a03340068afb078a260200fc0110052000c006804114ea2ab41e6801f155200c44dc85ed00062ab44dc867f115e10c454f85eb0bce2a9c836807b215900c6008802900062ab4020801f155219fc0068a75079a24fc37e8031153e005c3518289053a283c0768367105e21041a3883b0fe63f9454f8aa705ae1142018c5e90052000c0208011155a003453a83cd127e007c55480310dfa41b455090ad1092212c3ff8171141e177c85a915b154900c633f80031ee2283c07686a50061007e00680110052000c5568a75079a24fc37e890b00160a24507801f154e179c4dc85e500062a7c1b383471fc9007e014800300222ab40058a0f0d161bf4025864708ca014c03e85eb003e26e2029c68b0c8e119402080030016283c352890b05461bf44598aa100a626e40ef8c4d221a147428f8aa5009e1c6c00f80ab057604ca00fca9f003e3fda029c00315421a2c32384650bda3d4434d85e10d522a9444f921880971874014800300222ab40058a0f0d161bf483685e90bd6191c54f801f02fe26e2008c695001a0104398872b0b161c5c02780110096014c434886d0ffe208402c83c500be03844028aee80bf00341e2915f15ea17ec833807d15d901663958717009e1cc42c5805901c225ec2fd906700fa25d202cc7ff12ee0544323405380960044014872b0e2e013c398858b1a820104029897d038642044bd840f04ae038478e892312ee24c428f86a502f5014e3958717009e3504001800d078a2bdc840915d081e2bd478e825701c2287c4e481df15de1a9402f404b802200a43958717009e1cc42c58d41000600340208a75155224fc324804b19c21eec8ae818f154e176c552404b852a000c3958a85141e1a946a08aa90d5624fc38b804f1072012c4dc817d0bda383424183470dae179c0af404b90361ff41188ca7154e0384550401180521cac38b804f0e62162c6a08003008244c47b9801115522a8455386ab1e360562008ca850052000c89881c11ee61cac38b804f0e063504020801116fa2dec52386ab0bf61a942048e1e80233dcc3958717009e1cc42c58d4100961a943238a4d14961194008404b9a821cc42c5872b0e2e013c7b980032262070402581691729012e398858b0e561c5c027851f0e063dcc0019131038205ec355816914962794204804a80530104010802900b2018434a800d15ba0f144b28f73167a1c443808d4b009e17ec0298b3f0d56018c54281391c3d018e35281d31471014e02c906300c100a602c80610d2a1c04006833708060f0c7b98af51a96013c0148af700a6002c3528a1e80531aac01486a31ee900a657680290bd22bba030c00d192a003456e83c716850166547800d14ea0f2c55683370d2a01647b98aa680b32a3c0068a7507962ab419b8d4b009e01643998735027e061c2f58aa080b3104c6a5804f1bbe21bc3ea85fb0e2201640e98a0e80b31a941a48dbb046607042f589b880a7345c157858b025e013a020c00d00822be4555805300062d02020c041173e00341584041801a2be402c897f00a62d040018aab06ea1a54898873116fe162c2db8a85172e293c324828900c2352c020406180062aac38081690d4e2dd42f6818c80bb460c179864d026e004c040405980b200845554059801a0f1457c405380420f0c55540519f3e2e72027c04100422a8a025c5e10316387a020c04b16761c040208b87001a2bc438983c7078a2e2c4bc86950e561cc489885b716f22a145248409009e2e2435586a510be387c0cb87870316103c20b8b190bc2423c22489e3036a08ac090404f801a2bc41e38b8b00962cec1e289790d2a44c45bc87310b160dd422091550c8e0a244f18465059d012e00683c315e101267a686971e5a069c1a0404180422a8c0068af1078e418c5c5403d81120104709803d095203040688194808f247449683671281008e01183d7160a166c58540418c8e138480c803d8bba3d4201cc00d0e4100d60109094805f009434886470bce17b401782d5016a396c375402f80421a4401682f50bda17ac79c91111ea246d47cb86470d361adc3548d3708ca) (q (ReplayFast.packedGroup 6 0xe0018064800300c434880010e6200142d7801a800b1a4488b801506b63d7c34682c70e62003c00291e50c9d001600a836b1ebe1a44398800f003e1cac1b6810300020014008908f0bc241d2002c01506d63d7c3488731001e007c39586f505aa0db4081872300021b14002807d001616ec00e81a3067617b413380af0396031200fc21922ed002e0fc803a800b0054348810321ba1cc4007911706b63d7c34682c706da0dac0108001000a43a4109802304ca099c0ce821907ee0062002c001000a002c0c0400f801e00541b58f5f22ee087c061842706b63edc3489117003e47ac3a0823704de00cc2a58118803f162c00a800f081e008400085bb1e9e0b540018aa7009e0234550400f801e007c0138fcd0189009e00086910042445c00a8f5f0e621cac8f690dd1e9e0b54007801f0b760c4c37a836d02061c8c362809d004e00a40d481450bc20072014cf850bb200760c5801c804f0054348872b23da040c0008021222e0dac7af873121ba3d3c16a800f003e16ec189833b004607d40d48f85211d008e017869e801f1a44007401f8d22437439880010b7634dc013801506b61a447a782d5003e04541b68194803f056c11481090351005634880010dd6005407a8cef0986437200ac69120c60b8c00a82e4803b30f460080d91981006e2d3915e8033000c53a40139fee0b141b34011805a2f04009803c801700bc34e40078d8a0022001c00b001a0024462801100c22434349800306d634b427380068023002434980030002003457a8f4d0176352c2c58aef009e437421f90ee80170dd41e1800900021a4c005853900223c947a6915f0e2e162c86e8649009e11941448bf1029e1ff43ff8ce1003243bc59e4019800224348aa86a9037e2792008c009078e0042005c009078e002c008c90100220182005c0090d260f141e180190016259200cc00920c6003405d80491671005e3498072802b40d402240018bca47bc34980011f9a1bac0ab80010c8e178c69b8f390bb6016c58d86eb0c76179c7b28c47002e1cc400c81d5002a00e41844019801a000432385db0dd614442f382790c761cc42f184730c6218fc7e68649188e005c3908d15006a06b40538021003204445a181b7051a325a00cc1db0486271a000c69310fe1a6c36e86490d3e0c34010836b0c9200bc14482e7001a00042f18f73210601840e689b9003a283a00bcfcd02aa005c00c869b0d6e1b7c194836b056e00d200cc5db21be142435b90e6802f1b9c00b85db21bd005e623800d002e3f3434f869b05ea006403885e322061b6c32486471e72015c1f5860b00f2396c0b18d04803314448814017a1ba11042ed864500b62a1401640118d26054a005cd41000200341b583410dd61b9c07a80510a29000e00880030015003e02687308017002c0088001001224341b586eb19de459c27380b901f1002e00885ed0012002c000800d00a201cc02f890d06d62b54375850f001e362c8bc83410cde194403e91150282008c0318055097a31745f78c5b18c600dc06f40118016003400883cf004229d2008c00d15b9002e006894e8003002c2f38923000217940058974800300040088035001a00aa008c1d30003002c49885e70042022c00884ab010a01742f384ab010a008404580e10282007c00040118e4600d40018019078e002c00685e512a2179c00b829d125e0a2448f840b0dfa0f1c3918035001a004409185e312a500662f2800b0bce005c48e89410e460a74037892d0d4e0a2401a86fd008e00741a382e7088e103c00c803e8017010c00590e5001a012c00d81b91179006e00590e5006a097c0348d8b003600a400590e50086012c01a85e30bce37d402c805f001a019c0458875047101a6025800b21ca00d4021825f0bce10b42f2800d0472017c04f806701160172033c00d15fe2ada02ec5e300b307b4135404b8096010e00590e5000600d2005c0590006019c021805d00d20f14035800b143501ae034806700ba0f142f3805f05f6178c0f681410bca032c55b4069801a019c02e8afa80cf01a4025c3cd07a6003453a4043801a019c010806b07a6010c2f18a7880870084033800d00d60f4c53d8a810bce010c02e805f194e200c42890ad04fe012c036864880d7019c02e800d15f501a6001805880cf01741e683c500cb0084556405f80be0f141e680211385017e00689cb07a600844d9405d8bce003402e89c900ba038402c8d4100bd018e08f811d14f1017e2f3800302820034004801f00e6287c1b5834103ae37d41568aec80bb179c0708059000605046a0800d078a002400f89b906d601cc1a081d7141e37d41568a9e80b300840068059066e2b7202cc3c507922a3a029c36b22050146348872b0e621c5c03e85ba809700341a09094808b3e5c1a1813480631a44317402981560584324401f845e25dc4f0811d1541004604586a70e6e0d9c3c483471a9e07aa004c041001a00a4008801f0e0200c40258045078e00245768289053a1a8c50f840900a20d1c1b389c90bd62bbc7ac83050e9a0b9c02985e715e9014e35184fb00321b5a028c009053a287c57682950546014419789c880a3113435184090e02217c3c3808b118a08ac12e806511a22bd408d8aef09f60d9411b8ff11fed011602580290022007c018800d00a60144528800b029621d41af829d19b6) (ReplayFast.packedGroup 2 0xc00380010081000e00680050042002400c800b00060d2c00b83328017008400c83cb0005001600180210032002c1e5800480171a4c0044005800600840048019000a0f1c54786470986014a002c0090c8e119432482890006008401280190dfa0f1c4dc8013153d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34887 : (runProg 6 (evenMask 217) (s34887,get4 s34887 0) p34887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h84 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s34887 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z5027,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1510 62),Z6853,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2413 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3998,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),Z5322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),Z7275,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,⟨⟨(R u1 Z389 1),(R (R Z4508 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1080,Z5466,Z1080,Z1080⟩,Z2054,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z554 28),(R (R Z4847 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),(R (R Z5670 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2237,Z3451⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z5211,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z6897,Z1590,Z1590⟩,Z2461⟩,⟨⟨Z298,Z4082,Z298,Z298⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5353 u36 36) u100 100),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u117 Z1900 117),Z7557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨Z456,Z4738,Z456,Z456⟩,⟨(R u7 Z1135 7),(R (R Z5530 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2089 57),(R Z3069 u127 127)⟩,⟨⟨Z583,Z4923,Z583,Z583⟩,⟨Z1341,Z5709,Z1341,Z1341⟩,(R Z2264 u36 36),Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z5244,Z784,Z784⟩,⟨(R Z1630 u64 64),Z7031,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2498⟩,⟨⟨(R u71 Z322 71),(R (R Z4322 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z952 84),Z5379,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z7794,Z1957,Z1957⟩,(R u117 Z2864 117)⟩,⟨⟨Z489,Z4788,Z489,Z489⟩,⟨(R u71 Z1172 71),(R (R Z5595 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2162 u46 46),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨(R Z1392 u92 92),Z5766,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2293 u100 100),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z805,Z5269,Z805,Z805⟩,⟨(R u65 Z1700 65),Z7158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2635⟩,⟨⟨(R u7 Z341 7),Z4441,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5433,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u71 Z2007 71),Z2923⟩,⟨⟨Z525,Z4816,Z525,Z525⟩,⟨(R u84 Z1220 84),Z5622,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2210,Z3384⟩,⟨⟨Z663,(R (R Z4992 u36 36) u100 100),Z663,Z663⟩,⟨Z1461,Z5830,Z1461,Z1461⟩,(R u126 (R u110 Z2384 110) 126),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z5039,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1518 62),Z6884,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2432⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4014,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,(R (R Z5328 u36 36) u100 100),Z864,Z864⟩,⟨Z1805,Z7295,Z1805,Z1805⟩,(R u114 Z2693 114)⟩,⟨⟨(R u65 Z418 65),Z4578,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1101,Z5486,Z1101,Z1101⟩,Z2064,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z560 28),Z4863,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1279 121),(R (R Z5677 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2241,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z754,Z5220,Z754,Z754⟩,⟨(R Z1602 u127 127),Z6913,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R Z2477 u46 46) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4254,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u114 Z910 114),(R (R Z5358 u36 36) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1919,Z7615,Z1919,Z1919⟩,Z2825⟩,⟨⟨Z472,Z4748,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5539,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2115 121),Z3105⟩,⟨⟨(R Z593 u92 92),Z4927,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1358,Z5722,Z1358,Z1358⟩,Z2272,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,(R (R Z5249 u36 36) u100 100),Z791,Z791⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7050,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z327 71),Z4334,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z997 84),Z5385,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1973 u118 118),Z7831,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2885⟩,⟨⟨Z493,Z4796,Z493,Z493⟩,⟨Z1197,Z5601,Z1197,Z1197⟩,(R u110 Z2173 110),Z3326⟩,⟨⟨Z635,(R (R Z4954 u36 36) u100 100),Z635,Z635⟩,⟨(R u28 Z1400 28),Z5791,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R (R Z2316 u46 46) u61 61),Z3591⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z809,Z5283,Z809,Z809⟩,⟨(R u114 Z1744 114),Z7172,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2649⟩,⟨⟨(R u71 Z361 71),(R (R Z4469 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,Z5440,Z1044,Z1044⟩,(R u71 Z2016 71),(R Z2929 u128 128)⟩,⟨⟨Z538,Z4828,Z538,Z538⟩,⟨(R u84 Z1225 84),Z5645,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2221,Z3390⟩,⟨⟨(R Z677 u46 46),(R (R Z4999 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1484,Z6731,Z1484,Z1484⟩,(R u126 (R u110 Z2391 110) 126),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1557 63),Z6888,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2448 u127 127)⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,⟨(R (R Z888 u20 20) u50 50),Z5341,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1815 u100 100),Z7323,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1114,(R (R Z5509 u36 36) u100 100),Z1114,Z1114⟩,Z2076,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u28 Z565 28),Z4869,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1299 28),(R (R Z5684 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2246,Z3473⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,Z5225,Z771,Z771⟩,⟨Z1606,Z6934,Z1606,Z1606⟩,(R u110 Z2482 110)⟩,⟨⟨(R u7 Z314 7),(R (R Z4266 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z940 u20 20),Z5365,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z7631,Z1928,Z1928⟩,(R u63 Z2843 63)⟩,⟨⟨Z480,(R (R Z4772 u36 36) u100 100),Z480,Z480⟩,⟨(R u7 Z1149 7),Z5556,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2123 121),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4935,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,Z2280,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R (R Z5256 u36 36) u100 100),Z797,Z797⟩,⟨(R u1 Z1663 1),Z7070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613⟩,⟨⟨(R u71 Z331 71),Z4364,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1003 84),Z5394,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z7850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897⟩,⟨⟨Z514,Z4802,Z514,Z514⟩,⟨Z1206,Z5608,Z1206,Z1206⟩,Z2194,Z3351⟩,⟨⟨Z647,Z4969,Z647,Z647⟩,⟨(R u28 Z1407 28),Z5799,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u110 Z2330 110),Z3611⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3927 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z817 1),Z5310,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1758 114),Z7199,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2659⟩,⟨⟨(R u71 Z365 71),(R (R Z4486 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u117 Z1056 117),(R (R Z5445 u36 36) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2022 71),(R u57 Z2947 57)⟩,⟨⟨Z544,Z4835,Z544,Z544⟩,⟨Z1232,(R (R Z5656 u36 36) u100 100),Z1232,Z1232⟩,Z2226,Z3427⟩,⟨⟨(R u110 Z682 110),Z5005,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6749,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2401,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z5205,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z6893,Z1574,Z1574⟩,(R Z2452 u127 127)⟩,⟨⟨Z294,Z4042,Z294,Z294⟩,⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,Z7457,Z1893,Z1893⟩,(R u117 Z2761 117)⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5523 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2081 u100 100),(R u121 Z3048 121)⟩,⟨⟨Z576,Z4878,Z576,Z576⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5691 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2254,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,(R (R Z5235 u36 36) u100 100),Z780,Z780⟩,⟨Z1614,Z6967,Z1614,Z1614⟩,Z2489⟩,⟨⟨(R u71 Z318 71),Z4282,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z945 84),Z5373,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1948 u46 46),Z7723,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2855 117)⟩,⟨⟨Z485,Z4782,Z485,Z485⟩,⟨(R u71 Z1165 71),(R (R Z5588 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2136,(R u63 Z3231 63)⟩,⟨⟨Z605,(R (R Z4940 u36 36) u100 100),Z605,Z605⟩,⟨(R Z1388 u92 92),Z5756,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2289 u100 100),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,Z5261,Z801,Z801⟩,⟨(R u65 Z1689 65),Z7106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2621⟩,⟨⟨(R u7 Z335 7),(R (R Z4421 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1012 84),Z5415,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u7 Z1993 7),(R Z2904 u64 64)⟩,⟨⟨Z519,Z4806,Z519,Z519⟩,⟨(R u84 Z1213 84),Z5615,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2204,Z3357⟩,⟨⟨Z652,(R (R Z4979 u36 36) u100 100),Z652,Z652⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5814,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R Z2347 u125 125),Z3633⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3986,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u1 Z827 1),Z5317,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1782,Z7258,Z1782,Z1782⟩,(R Z2663 u113 113)⟩,⟨⟨(R u71 Z369 71),(R (R Z4501 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1070,(R (R Z5451 u36 36) u100 100),Z1070,Z1070⟩,Z2038,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z549 28),(R (R Z4840 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),(R (R Z5663 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2233,Z3443⟩,⟨⟨(R u110 Z693 110),Z5019,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1499 u125 125),Z6761,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2406,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5029,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1513 62),Z6866,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u63 Z2418 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3999,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z851 65),Z5324,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z7284,Z1791,Z1791⟩,(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,⟨⟨(R u1 Z398 1),Z4541,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,Z5470,Z1088,Z1088⟩,(R Z2055 u36 36),Z3018⟩,⟨⟨Z555,Z4856,Z555,Z555⟩,⟨(R u121 Z1274 121),(R (R Z5672 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2238,Z3452⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z5212,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z6898,Z1591,Z1591⟩,Z2463⟩,⟨⟨(R u7 Z302 7),Z4086,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5354 u36 36) u100 100),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u117 Z1905 117),Z7599,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 Z2786 62)⟩,⟨⟨Z459,(R (R Z4739 u36 36) u100 100),Z459,Z459⟩,⟨(R u7 Z1137 7),Z5532,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2095 57),Z3071⟩,⟨⟨Z585,Z4924,Z585,Z585⟩,⟨(R u28 Z1346 28),Z5714,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2267 u36 36),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,Z5245,Z785,Z785⟩,⟨Z1640,Z7038,Z1640,Z1640⟩,(R Z2505 u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4323 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z958,Z5380,Z958,Z958⟩,⟨(R u110 Z1961 110),Z7824,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R Z2876 u127 127)⟩,⟨⟨Z490,Z4789,Z490,Z490⟩,⟨(R u71 Z1174 71),(R (R Z5596 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2164,Z3318⟩,⟨⟨Z628,Z4950,Z628,Z628⟩,⟨(R u28 Z1395 28),Z5771,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2294 u100 100),Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,Z5274,Z806,Z806⟩,⟨(R u65 Z1703 65),Z7159,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2645⟩,⟨⟨(R u7 Z342 7),Z4443,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5435,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u71 Z2010 71),(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z526,Z4817,Z526,Z526⟩,⟨(R u84 Z1221 84),Z5623,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2212,Z3385⟩,⟨⟨Z664,(R (R Z4993 u36 36) u100 100),Z664,Z664⟩,⟨(R Z1469 u61 61),Z5845,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 (R u110 Z2386 110) 126),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z5194,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1519 62),Z6885,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2434⟩,⟨⟨Z267,Z4018,Z267,Z267⟩,⟨Z869,Z5333,Z869,Z869⟩,⟨Z1808,Z7296,Z1808,Z1808⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1102,Z5492,Z1102,Z1102⟩,Z2070,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z562 28),Z4865,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1280 121),(R (R Z5678 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2242,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z5222,Z758,Z758⟩,⟨(R Z1603 u127 127),Z6920,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2479 u64 64)⟩,⟨⟨(R u7 Z308 7),Z4258,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z917,(R (R Z5360 u36 36) u100 100),Z917,Z917⟩,⟨Z1924,Z7624,Z1924,Z1924⟩,(R u63 Z2830 63)⟩,⟨⟨Z476,Z4749,Z476,Z476⟩,⟨(R u7 Z1145 7),Z5542,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2117 121),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z594,Z4928,Z594,Z594⟩,⟨Z1378,Z5723,Z1378,Z1378⟩,Z2274,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z794,(R (R Z5251 u36 36) u100 100),Z794,Z794⟩,⟨(R (R Z1656 u94 94) u128 128),Z7056,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z328 71),Z4338,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z999 84),Z5387,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z7837,Z1977,Z1977⟩,Z2888⟩,⟨⟨Z499,Z4797,Z499,Z499⟩,⟨(R Z1203 u20 20),Z5603,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u110 Z2175 110),Z3328⟩,⟨⟨Z637,Z4964,Z637,Z637⟩,⟨(R u28 Z1401 28),Z5793,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2318 u46 46) u61 61),Z3606⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z810,Z5287,Z810,Z810⟩,⟨(R u114 Z1746 114),Z7179,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2656⟩,⟨⟨(R u71 Z362 71),(R (R Z4474 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1046 u53 53),Z5441,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u71 Z2018 71),(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z540,Z4829,Z540,Z540⟩,⟨(R u84 Z1226 84),Z5650,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2222,Z3422⟩,⟨⟨(R Z678 u46 46),(R (R Z5000 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1485,Z6733,Z1485,Z1485⟩,(R u126 (R u110 Z2393 110) 126),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),Z6889,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2449⟩,⟨⟨Z290,Z4030,Z290,Z290⟩,⟨(R u84 Z891 84),Z5342,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1816 u100 100),Z7392,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u65 Z428 65),Z4610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1123 u94 94),Z5519,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2077 u100 100),(R u57 Z3033 57)⟩,⟨⟨(R u28 Z566 28),Z4871,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1300 28),(R (R Z5685 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2248,Z3475⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z774,Z5230,Z774,Z774⟩,⟨(R u28 Z1607 28),Z6935,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u110 Z2484 110)⟩,⟨⟨(R u7 Z315 7),(R (R Z4268 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z941 u20 20),Z5366,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z7682,Z1931,Z1931⟩,(R Z2848 u53 53)⟩,⟨⟨Z481,Z4773,Z481,Z481⟩,⟨(R u71 Z1158 71),Z5559,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2125 121),(R u62 Z3190 62)⟩,⟨⟨(R Z598 u92 92),Z4937,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1385,Z5750,Z1385,Z1385⟩,Z2281,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z798,Z5258,Z798,Z798⟩,⟨(R u1 Z1666 1),Z7071,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2616⟩,⟨⟨(R u71 Z332 71),Z4372,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1006 84),Z5395,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),Z7852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2899 u64 64)⟩,⟨⟨Z515,Z4803,Z515,Z515⟩,⟨(R Z1207 u20 20),Z5609,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2196,Z3352⟩,⟨⟨Z649,Z4974,Z649,Z649⟩,⟨(R u28 Z1410 28),Z5800,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2332,Z3613⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3974,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z819 1),Z5314,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u100 100),Z7221,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2660 u113 113)⟩,⟨⟨(R u71 Z366 71),(R (R Z4487 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u117 Z1058 117),(R (R Z5446 u36 36) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2023 71),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z545,Z4836,Z545,Z545⟩,⟨Z1235,(R (R Z5658 u36 36) u100 100),Z1235,Z1235⟩,Z2228,Z3428⟩,⟨⟨(R u110 Z685 110),Z5013,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6757,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2402,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z5206,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,Z6894,Z1580,Z1580⟩,(R Z2453 u127 127)⟩,⟨⟨Z295,Z4058,Z295,Z295⟩,⟨(R u84 Z902 84),Z5349,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1894 u53 53),Z7458,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z440,Z4734,Z440,Z440⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5525 u36 36) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2082 u100 100),(R u121 Z3058 121)⟩,⟨⟨Z577,Z4896,Z577,Z577⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5699 u36 36) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2255,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z781,Z5236,Z781,Z781⟩,⟨(R u28 Z1617 28),Z6987,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u110 Z2491 110)⟩,⟨⟨(R u71 Z319 71),Z4306,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z947 84),Z5374,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1950 u46 46),Z7727,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2857⟩,⟨⟨Z486,Z4784,Z486,Z486⟩,⟨(R u71 Z1167 71),(R (R Z5589 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2157 u46 46),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨(R Z1389 u92 92),Z5758,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2290 u100 100),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z802,Z5263,Z802,Z802⟩,⟨(R u65 Z1692 65),Z7124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2623⟩,⟨⟨(R u7 Z337 7),(R (R Z4422 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1015 84),(R (R Z5419 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u7 Z1995 7),Z2910⟩,⟨⟨Z520,Z4810,Z520,Z520⟩,⟨(R u84 Z1215 84),Z5617,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2206,Z3359⟩,⟨⟨Z653,Z4988,Z653,Z653⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,(R u126 (R u110 Z2377 110) 126),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3990,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z5318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u36 36),Z7259,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2665 u113 113)⟩,⟨⟨(R u71 Z370 71),(R (R Z4502 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,(R (R Z5452 u36 36) u100 100),Z1076,Z1076⟩,Z2044,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z551,(R (R Z4842 u36 36) u100 100),Z551,Z551⟩,⟨(R u121 Z1265 121),(R (R Z5665 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2234,Z3445⟩,⟨⟨(R u110 Z696 110),Z5021,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u62 Z1504 62),Z6788,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u63 Z2407 63),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z5031,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1515 62),Z6875,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2423⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4002 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z854 65),Z5325,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z7287,Z1802,Z1802⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u1 Z401 1),Z4554,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1098,Z5471,Z1098,Z1098⟩,Z2058,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u28 Z556 28),Z4857,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1276 121),(R (R Z5673 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2239,Z3454⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z5214,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z6899,Z1600,Z1600⟩,Z2472⟩,⟨⟨(R u7 Z304 7),Z4214,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u114 Z908 114),(R (R Z5355 u36 36) u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u117 Z1911 117),Z7601,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 Z2787 62)⟩,⟨⟨Z469,Z4743,Z469,Z469⟩,⟨(R u7 Z1139 7),Z5533,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2099 57),(R u28 Z3091 28)⟩,⟨⟨Z587,(R (R Z4925 u36 36) u100 100),Z587,Z587⟩,⟨(R u28 Z1347 28),Z5715,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2269,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z787,(R (R Z5247 u36 36) u100 100),Z787,Z787⟩,⟨(R (R Z1653 u92 92) u94 94),Z7041,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u114 Z2602 114)⟩,⟨⟨(R u71 Z325 71),(R (R Z4324 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z961,Z5382,Z961,Z961⟩,⟨Z1963,Z7827,Z1963,Z1963⟩,Z2878⟩,⟨⟨Z491,Z4791,Z491,Z491⟩,⟨(R u71 Z1175 71),Z5598,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u110 Z2167 110),Z3319⟩,⟨⟨Z631,Z4952,Z631,Z631⟩,⟨(R u28 Z1397 28),Z5772,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2295,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z807,Z5275,Z807,Z807⟩,⟨Z1712,Z7163,Z1712,Z1712⟩,Z2646⟩,⟨⟨(R u7 Z343 7),Z4457,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5436,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u71 Z2012 71),(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z529,(R (R Z4826 u36 36) u100 100),Z529,Z529⟩,⟨Z1222,Z5630,Z1222,Z1222⟩,Z2217,Z3386⟩,⟨⟨Z669,(R (R Z4995 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1470 u61 61),Z6029,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 (R u110 Z2388 110) 126),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5195,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1520 62),Z6886,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2438⟩,⟨⟨Z268,Z4021,Z268,Z268⟩,⟨Z881,Z5338,Z881,Z881⟩,⟨(R Z1813 u100 100),Z7298,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2697⟩,⟨⟨(R u65 Z422 65),Z4590,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,Z2071,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u28 Z563 28),Z4866,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1282,(R (R Z5680 u36 36) u100 100),Z1282,Z1282⟩,Z2243,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z762,(R (R Z5223 u36 36) u100 100),Z762,Z762⟩,⟨(R Z1604 u127 127),Z6923,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2480 u46 46) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4262,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z935,(R (R Z5361 u36 36) u100 100),Z935,Z935⟩,⟨Z1925,Z7627,Z1925,Z1925⟩,(R u63 Z2833 63)⟩,⟨⟨Z478,Z4768,Z478,Z478⟩,⟨(R u7 Z1146 7),Z5544,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2119 121),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4932,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1379,Z5729,Z1379,Z1379⟩,Z2275,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z795,(R (R Z5253 u36 36) u100 100),Z795,Z795⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7059,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z329 71),Z4350,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1000 84),Z5388,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1981 7),Z7843,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2890⟩,⟨⟨Z500,Z4800,Z500,Z500⟩,⟨(R Z1204 u20 20),Z5605,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R Z2186 u122 122),Z3335⟩,⟨⟨Z644,Z4966,Z644,Z644⟩,⟨(R u28 Z1404 28),Z5794,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u110 Z2323 110),Z3609⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z811,Z5289,Z811,Z811⟩,⟨(R u114 Z1755 114),Z7197,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2657⟩,⟨⟨(R u71 Z363 71),(R (R Z4478 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1049 u53 53),(R (R Z5443 u36 36) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u71 Z2019 71),(R u57 Z2940 57)⟩,⟨⟨Z541,Z4830,Z541,Z541⟩,⟨(R u84 Z1227 84),(R (R Z5654 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2223,Z3424⟩,⟨⟨Z679,Z5003,Z679,Z679⟩,⟨Z1487,Z6736,Z1487,Z1487⟩,(R u126 (R u110 Z2394 110) 126),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z5199,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1563 63),Z6890,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2450 u127 127)⟩,⟨⟨Z292,Z4032,Z292,Z292⟩,⟨(R u114 (R u84 Z894 84) 114),Z5344,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1817,Z7440,Z1817,Z1817⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5521 u36 36) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2078 u100 100),(R u121 Z3046 121)⟩,⟨⟨Z573,Z4873,Z573,Z573⟩,⟨Z1313,(R (R Z5688 u36 36) u100 100),Z1313,Z1313⟩,Z2249,Z3489⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z777,Z5232,Z777,Z777⟩,⟨(R u28 Z1611 28),Z6937,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2485⟩,⟨⟨(R u7 Z316 7),Z4274,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z942 u20 20),Z5370,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,Z7701,Z1937,Z1937⟩,(R u117 Z2852 117)⟩,⟨⟨Z482,Z4774,Z482,Z482⟩,⟨(R u71 Z1161 71),Z5563,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2128 121),(R u62 Z3192 62)⟩,⟨⟨Z599,Z4938,Z599,Z599⟩,⟨Z1386,Z5753,Z1386,Z1386⟩,Z2284,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,Z5259,Z799,Z799⟩,⟨(R u1 Z1672 1),Z7073,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2619⟩,⟨⟨(R u71 Z333 71),Z4382,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1008 84),Z5401,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1990 7),(R Z2900 u64 64)⟩,⟨⟨Z517,Z4804,Z517,Z517⟩,⟨(R Z1208 u20 20),Z5610,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2198,Z3353⟩,⟨⟨Z650,Z4976,Z650,Z650⟩,⟨(R u28 Z1413 28),Z5808,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2334,Z3619⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3976,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z823 1),(R (R Z5315 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z7223,Z1765,Z1765⟩,(R Z2661 u113 113)⟩,⟨⟨(R u71 Z367 71),(R (R Z4494 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u117 Z1064 117),(R (R Z5447 u36 36) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2030,(R u121 Z2956 121)⟩,⟨⟨Z546,(R (R Z4838 u36 36) u100 100),Z546,Z546⟩,⟨(R u57 Z1239 57),(R (R Z5660 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2230,Z3430⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),Z6759,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u63 Z2404 63),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z5208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,Z6895,Z1584,Z1584⟩,Z2454⟩,⟨⟨Z296,Z4062,Z296,Z296⟩,⟨(R u114 (R u84 Z903 84) 114),Z5350,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1895 u53 53),Z7480,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z452,Z4735,Z452,Z452⟩,⟨Z1129,(R (R Z5527 u36 36) u100 100),Z1129,Z1129⟩,Z2083,(R u121 Z3059 121)⟩,⟨⟨Z579,Z4921,Z579,Z579⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5700 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2258,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z782,Z5237,Z782,Z782⟩,⟨(R u28 Z1618 28),Z7006,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R u110 Z2493 110)⟩,⟨⟨(R u71 Z320 71),Z4308,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z948 84),Z5375,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,Z7787,Z1951,Z1951⟩,Z2858⟩,⟨⟨Z487,Z4786,Z487,Z487⟩,⟨(R u71 Z1169 71),(R (R Z5591 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2159 u46 46),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z615,Z4944,Z615,Z615⟩,⟨(R Z1390 u92 92),Z5759,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2291,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z803,Z5266,Z803,Z803⟩,⟨(R u65 Z1694 65),Z7154,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2630⟩,⟨⟨(R u7 Z339 7),(R (R Z4423 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5431 u36 36) u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u7 Z1996 7),Z2911⟩,⟨⟨Z522,Z4811,Z522,Z522⟩,⟨Z1217,Z5618,Z1217,Z1217⟩,Z2207,Z3373⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨Z1450,Z5820,Z1450,Z1450⟩,(R u126 (R u110 Z2380 110) 126),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3994,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z5319,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u36 36),Z7261,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2666⟩,⟨⟨Z386,(R (R Z4503 u36 36) u100 100),Z386,Z386⟩,⟨Z1077,Z5461,Z1077,Z1077⟩,(R Z2052 u36 36),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z552 28),(R (R Z4844 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1268 121),(R (R Z5667 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2235,Z3446⟩,⟨⟨(R Z699 u94 94),Z5022,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1507 62),Z6789,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2408,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1516 62),Z6878,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2428⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4010,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z859 u113 113),Z5327,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1803,Z7291,Z1803,Z1803⟩,(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1100,Z5476,Z1100,Z1100⟩,Z2059,(R u57 Z3020 57)⟩,⟨⟨(R u28 Z558 28),Z4860,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1277 121),(R (R Z5675 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2240,Z3456⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z5219,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u127 127),Z6900,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2475 u46 46) u64 64)⟩,⟨⟨(R u7 Z305 7),Z4218,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u114 Z909 114),(R (R Z5356 u36 36) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u117 Z1914 117),Z7602,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 Z2792 62)⟩,⟨⟨Z470,Z4746,Z470,Z470⟩,⟨(R u7 Z1141 7),Z5534,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2112 121),(R Z3092 u64 64)⟩,⟨⟨Z590,Z4926,Z590,Z590⟩,⟨(R u28 Z1349 28),Z5720,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2271,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,(R (R Z5248 u36 36) u100 100),Z790,Z790⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7049,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z326 71),Z4330,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z969,Z5383,Z969,Z969⟩,⟨(R u110 Z1968 110),Z7830,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2884⟩,⟨⟨Z492,Z4794,Z492,Z492⟩,⟨Z1182,Z5599,Z1182,Z1182⟩,Z2171,Z3322⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨(R u28 Z1398 28),Z5781,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2310,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z808,Z5282,Z808,Z808⟩,⟨(R (R Z1735 u36 36) u50 50),Z7167,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2647⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,Z5438,Z1023,Z1023⟩,(R u71 Z2013 71),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z535,Z4827,Z535,Z535⟩,⟨Z1223,Z5636,Z1223,Z1223⟩,Z2220,Z3388⟩,⟨⟨(R Z675 u46 46),(R (R Z4997 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1472 u61 61),Z6713,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 (R u110 Z2390 110) 126),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R (R Z5196 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6887,Z1553,Z1553⟩,Z2440⟩,⟨⟨Z287,Z4022,Z287,Z287⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5340 u36 36) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R Z1814 u100 100),Z7303,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z5506,Z1105,Z1105⟩,Z2072,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z564,Z4868,Z564,Z564⟩,⟨Z1288,(R (R Z5682 u36 36) u100 100),Z1288,Z1288⟩,Z2245,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z769,Z5224,Z769,Z769⟩,⟨(R Z1605 u127 127),Z6928,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u110 Z2481 110)⟩,⟨⟨(R u7 Z310 7),(R (R Z4265 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z938 u20 20),Z5363,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1927,Z7630,Z1927,Z1927⟩,(R u63 Z2842 63)⟩,⟨⟨Z479,Z4769,Z479,Z479⟩,⟨(R u7 Z1148 7),Z5548,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2121 121),(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R Z596 u92 92),Z4934,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1381,Z5735,Z1381,Z1381⟩,Z2278,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z796,(R (R Z5255 u36 36) u100 100),Z796,Z796⟩,⟨Z1659,Z7064,Z1659,Z1659⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1002 84),Z5390,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z7847,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2894⟩,⟨⟨Z503,(R (R Z4801 u36 36) u100 100),Z503,Z503⟩,⟨(R Z1205 u20 20),Z5606,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2189,Z3337⟩,⟨⟨Z646,(R (R Z4967 u36 36) u100 100),Z646,Z646⟩,⟨(R u28 Z1406 28),Z5797,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u110 Z2325 110),Z3610⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3886,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z814 1),Z5295,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1757 114),Z7198,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2658⟩,⟨⟨(R u71 Z364 71),(R (R Z4485 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u117 Z1053 117),(R (R Z5444 u36 36) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2021 71),(R u57 Z2945 57)⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨Z1228,(R (R Z5655 u36 36) u100 100),Z1228,Z1228⟩,Z2224,Z3425⟩,⟨⟨Z680,Z5004,Z680,Z680⟩,⟨Z1490,Z6744,Z1490,Z1490⟩,(R u110 Z2396 110),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z5203,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1566 63),Z6892,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2451 u127 127)⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,⟨(R u114 Z899 114),Z5345,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1871,Z7441,Z1871,Z1871⟩,(R u84 Z2710 84)⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5522 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2079 u100 100),(R u121 Z3047 121)⟩,⟨⟨Z574,Z4876,Z574,Z574⟩,⟨Z1322,(R (R Z5690 u36 36) u100 100),Z1322,Z1322⟩,Z2252,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z779,Z5233,Z779,Z779⟩,⟨(R u28 Z1612 28),Z6942,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2487⟩,⟨⟨(R u7 Z317 7),Z4278,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z943,Z5371,Z943,Z943⟩,⟨(R Z1945 u46 46),Z7702,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2854 117)⟩,⟨⟨Z483,Z4775,Z483,Z483⟩,⟨(R u71 Z1163 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2131,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z602,Z4939,Z602,Z602⟩,⟨Z1387,Z5754,Z1387,Z1387⟩,Z2287,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,Z5260,Z800,Z800⟩,⟨(R u1 Z1674 1),Z7078,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2620⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨(R u84 Z1009 84),Z5410,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u7 Z1992 7),(R Z2902 u64 64)⟩,⟨⟨Z518,Z4805,Z518,Z518⟩,⟨(R u84 Z1209 84),Z5614,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2200,Z3355⟩,⟨⟨Z651,Z4977,Z651,Z651⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5809,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,Z2336,Z3620⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3982,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u1 Z825 1),Z5316,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,Z7224,Z1779,Z1779⟩,(R Z2662 u113 113)⟩,⟨⟨(R u71 Z368 71),(R (R Z4495 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u117 Z1067 117),(R (R Z5449 u36 36) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2032,(R u121 Z2957 121)⟩,⟨⟨Z547,(R (R Z4839 u36 36) u100 100),Z547,Z547⟩,⟨(R u57 Z1242 57),(R (R Z5661 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2232,Z3441⟩,⟨⟨(R u110 Z691 110),Z5018,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6760,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2405,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R (R Z5210 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z6896,Z1585,Z1585⟩,Z2459⟩,⟨⟨Z297,(R (R Z4074 u36 36) u100 100),Z297,Z297⟩,⟨(R u84 Z904 84),(R (R Z5352 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),Z7483,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z453,Z4736,Z453,Z453⟩,⟨(R u7 Z1132 7),(R (R Z5529 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2086 57),(R u121 Z3060 121)⟩,⟨⟨Z581,Z4922,Z581,Z581⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5705 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2261,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,Z5242,Z783,Z783⟩,⟨(R u28 Z1623 28),Z7027,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u110 Z2495 110)⟩,⟨⟨(R u71 Z321 71),Z4318,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z950 84),Z5377,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1955 110),Z7791,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u117 Z2863 117)⟩,⟨⟨Z488,(R (R Z4787 u36 36) u100 100),Z488,Z488⟩,⟨(R u71 Z1171 71),(R (R Z5593 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2161 u46 46),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z620,Z4947,Z620,Z620⟩,⟨(R Z1391 u92 92),Z5761,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2292 u100 100),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z804,Z5268,Z804,Z804⟩,⟨(R u65 Z1698 65),Z7155,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632⟩,⟨⟨(R u7 Z340 7),Z4434,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5432,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u7 Z1997 7),Z2914⟩,⟨⟨Z523,Z4813,Z523,Z523⟩,⟨(R u84 Z1219 84),Z5620,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2209,Z3382⟩,⟨⟨Z657,(R (R Z4991 u36 36) u100 100),Z657,Z657⟩,⟨Z1459,Z5821,Z1459,Z1459⟩,(R u126 (R u110 Z2382 110) 126),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3997,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z5320,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u36 36),Z7262,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2671⟩,⟨⟨Z387,(R (R Z4506 u36 36) u100 100),Z387,Z387⟩,⟨Z1078,Z5462,Z1078,Z1078⟩,(R Z2053 u36 36),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z553,(R (R Z4846 u36 36) u100 100),Z553,Z553⟩,⟨(R u121 Z1270 121),(R (R Z5669 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,Z3449⟩,⟨⟨Z705,Z5026,Z705,Z705⟩,⟨(R u62 Z1509 62),Z6790,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2411 63),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34887 ok34887)
