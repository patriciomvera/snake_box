import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34260 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 6863008542915004121128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613961) (lf 9150611993433217990732) (lf 1613961) (lf 1613961)) (node (lf 16175112361) (lf 1130525565817438282) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124898341) (lf 8264961094718503436332) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948557) (lf 15301640282) (lf 16174948557) (lf 16174948557)) (node (lf 1007735) (lf 7010456383720266088468) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 1008889885857890328) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228309031) (lf 8486457135990288580660) (lf 4228309031) (lf 4228309031)) (node (lf 12691792317210438565912) (lf 1130496974353940492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105589) (lf 7969930273233320935450) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 516129) (lf 9150548930943806783542) (lf 516129) (lf 516129)) (node (lf 53332287299617) (lf 1130514567882424352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 7305793463174249873470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 126455112851618) (lf 9150503887250951602216) (lf 126455112851618) (lf 126455112851618)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992207350703931434) (lf 7010438362724686807048) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2214731785) (lf 7822176175558769311768) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8265096202707324796972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7674566193072293806102) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233367) (lf 9150620972045170425880) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 1080962874132348980) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272217) (lf 1130493676355878932) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 7674728328156437577760) (lf 3252619) (lf 3252619))) (node (node (lf 1827007) (lf 112160655638556) (lf 1827007) (lf 1827007)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191840) (lf 1130534359360454692) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178801) (lf 7969903274725300846660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 1080956277062582312) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 8855473099850629562452) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 7969930263337716285448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013756563) (lf 7822230218754297856024) (lf 12013756563) (lf 12013756563)) (node (lf 7583703085) (lf 9150611975841031946284) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 136355548954736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 7453367393773962166294) (lf 2007221) (lf 2007221))) (node (node (lf 119307817394325) (lf 92369446043676) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120508441) (lf 9150666023434607001652) (lf 8120508441) (lf 8120508441)) (node (lf 6241869901) (lf 1130494776001740822) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 116560715481146) (lf 13758931077) (lf 13758931077)) (node (lf 8634112179769926238370) (lf 1130522265135022122) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 8781587038866296668234) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 136350717116456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8486529212276024311894) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 7674566187574735667212) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108525703317) (lf 9150422813661565763608) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1130512367248523272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147481) (lf 7969759136447480545306) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404369013426299748362) (lf 7896017197248293535772) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4094124061) (lf 9150503894947532996662) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1130507970409906202) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7969885246033140170794) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 8264916056523206393896) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 8412670172889455689804) (lf 15503777987) (lf 15503777987)) (node (lf 15503777959) (lf 1130517868430622782) (lf 15503777959) (lf 15503777959)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 8412526040113757855876) (lf 8264961092519480180776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1777801) (lf 9150621000632472748108) (lf 1777801) (lf 1777801)) (node (lf 2040049) (lf 1130534362313244752) (lf 2040049) (lf 2040049))) (node (node (lf 112161730035853) (lf 6862891440528599253016) (lf 112161730035853) (lf 112161730035853)) (node (lf 11068316686594672508940) (lf 7527109346167288709164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1728595) (lf 1117021358502264922) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 7010483405318030360596) (lf 1007715) (lf 1007715))) (node (node (lf 12282175639) (lf 1116976278525394968) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 116560312827956) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272279) (lf 1130511268005314572) (lf 15101272279) (lf 15101272279)) (node (lf 2007261) (lf 8781650062872800903194) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489084556) (lf 7896044218846057807900) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441185969645944864) (lf 1035927976699183158) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944727638820388896) (lf 1130534359092019232) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309863) (lf 7969885257028256448574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 128656552321218) (lf 1080980466318393428) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224435015574619766954) (lf 7969687068957837836296) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5436088337) (lf 8486258962213521129496) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 9150639028225121796196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 7010510428015306260502) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (node (lf 450601) (lf 8486511179185817124916) (lf 450601) (lf 450601)) (node (lf 52233044189259) (lf 1130507970007253012) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 8486457122796149047324) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 9150639002936354357302) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8191327254005001420868) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 8855446054063609479208) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849485) (lf 128657088397396) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929839) (lf 7231799293808627335180) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879678120) (lf 9150638997438796218412) (lf 11879678120) (lf 11879678120)) (node (lf 52232775720983) (lf 138001460928574) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 7674755344256643710998) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490711134356) (lf 7527046286976412385308) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115739) (lf 7822257256844736544822) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 1130511268676403222) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 7305766428382346068006) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1116994970223067194) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345245797105700) (lf 1130507971886301232) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3211591) (lf 8781623070961850581072) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 11274616839) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 7822230229749414133804) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 7453250294686092181516) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339626117) (lf 7896161310237346398232) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1130522262853320712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 7969786158045244817434) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8265096208204882935862) (lf 4094074925) (lf 4094074925)) (node (lf 12913153249393756520526) (lf 1130517866014703642) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277083) (lf 7969849220534656024624) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552483) (lf 6715425583125804515368) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027382981) (lf 9150548943038434689100) (lf 14027382981) (lf 14027382981)) (node (lf 16175128805) (lf 1130512371275055172) (lf 16175128805) (lf 16175128805)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 9150404808059149271080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 9150666036628746534988) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117024664420122792) (lf 7231754255613330292744) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 385035) (lf 8264843990133075312664) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 16643981402) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 8781370836397368541204) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 8634085116382599184408) (lf 14429905047) (lf 14429905047)) (node (lf 65425170161687) (lf 8634040095779488186420) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564384921) (lf 972854493581082636) (lf 14564384921) (lf 14564384921)) (node (lf 17249018081) (lf 7969786161343779700768) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319063) (lf 9150422815860589019164) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 12214550582) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 1130500274499485732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260715) (lf 7969930293024530235454) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 3288670247) (lf 116559507521576) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 8486511196778003169364) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 7969741112153366380552) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 6641602569237720039448) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 1008900880974168108) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 136354743648356) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056518695862450) (lf 7674638250666331865110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233353) (lf 6715371533333206204444) (lf 48930482233353) (lf 48930482233353)) (node (lf 434217) (lf 123157382692916) (lf 434217) (lf 434217)) (node (lf 52232909840411) (lf 936830094608564244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 8781587015776552484896) (lf 3383707) (lf 3383707))) (node (node (lf 10805813401) (lf 8412679153700431380508) (lf 10805813401) (lf 10805813401)) (node (lf 13758931139) (lf 136351656640566) (lf 13758931139) (lf 13758931139)) (node (lf 15772459235) (lf 1130525563401519142) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 8781560015069509140550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 125355600674856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117504253868195217548) (lf 1053959967663145046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268774) (lf 7305604284502109274124) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 86321931657363) (lf 7527091320773662916632) (lf 86321931657363) (lf 86321931657363)) (node (lf 131953275011240) (lf 136350985551916) (lf 131953275011240) (lf 131953275011240)) (node (lf 65427317907527) (lf 1130485978969063432) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130791) (lf 8191327228716233981974) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8633913996089433210934) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 1130522263792844822) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 8781505954281794551846) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 9150638988642703196188) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 125356808634426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 972874284790382640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663))) (node (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (node (lf 128654404575394) (lf 8486313016404165951532) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 7674737324360576057356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6641530511650192507012) (lf 8486457120597125791768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557072917) (lf 7896125296833490157620) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603545) (lf 1130485979237498892) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007675) (lf 7674728324857902694426) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 8855392018564662329398) (lf 4228341815) (lf 4228341815)) (node (lf 15034212566) (lf 1130493677161185312) (lf 15034212566) (lf 15034212566)) (node (lf 3490077) (lf 7969885249331675054128) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 810740297943646248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712327) (lf 1035940071327088716) (lf 1712327) (lf 1712327)) (node (lf 16712081639) (lf 1130514570432561222) (lf 16712081639) (lf 16712081639)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 7822338313941447966760) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979607107) (lf 8412679184486756958292) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 5534689829625983565832) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 6346436649659320827928) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 8191291198819703324692) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 8486529178191163850776) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 1008905279020679220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 1130488178797658132) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 7969849211738563002400) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 8486421093999130017820) (lf 1564827) (lf 1564827)) (node (lf 15235326147) (lf 8855446061760190873654) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 1130514568150859812) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391789) (lf 8781623061066245931070) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 9150548923247225389096) (lf 2751766537) (lf 2751766537)) (node (lf 12249052440094493458500) (lf 8855464092651374805076) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175177901) (lf 8781505937789120135176) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 11543461932) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406084) (lf 136354877866086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958517) (lf 7305766419586253045782) (lf 958517) (lf 958517))) (node (node (lf 119307280507029) (lf 756690505345335324) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120606745) (lf 9150620987438333214772) (lf 8120606745) (lf 8120606745)) (node (lf 104576584816600607743361050) (lf 1130534358286712852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 7231979450987862016036) (lf 3260681) (lf 3260681))) (node (node (lf 123156108116120) (lf 1053928081825939484) (lf 123156108116120) (lf 123156108116120)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 8781623065464292442182) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58826892337187) (lf 9150638995239772962856) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898083468) (lf 8634085150467459645526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935654) (lf 6493974566855176880140) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525670547) (lf 8412535036313332006936) (lf 117108525670547) (lf 117108525670547)) (node (lf 92484965266054652776169490) (lf 7896026217641687826484) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 6715425576528734748700) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 918834385582129206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 7969849217236121141290) (lf 3211543) (lf 3211543))) (node (node (lf 55528088969251) (lf 136349911810076) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736550504384708614) (lf 128655343566906) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007335) (lf 1130534360165761072) (lf 15504007335) (lf 15504007335)) (lf 3260747))) (node (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1117015860944044122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445818464107209818288) (lf 8781587004781436207116) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822230220957885309060) (lf 8265105198911463276568) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134152566751380) (lf 112162266251316) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 1130491476795719692) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711434936395464764) (lf 7969885237237047148570) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 85837127663780156267462668) (lf 8264961085922410414108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325111) (lf 8412679167994082541622) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018385) (lf 855771898385514528) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 8781587024572645507120) (lf 3244321) (lf 3244321))) (node (node (lf 99517413499013) (lf 8633886966795087544360) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712325) (lf 13690945612) (lf 1712325) (lf 1712325)) (node (lf 16711999657) (lf 1130534361642156102) (lf 16711999657) (lf 16711999657)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 7527091329569755938856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1777873) (lf 125358016593996) (lf 1777873) (lf 1777873)) (node (lf 2040037) (lf 1130534361910591562) (lf 2040037) (lf 2040037))) (node (node (lf 94568470126724) (lf 6346382606463792283672) (lf 94568470126724) (lf 94568470126724)) (node (lf 24741897609229) (lf 8412535047308448284716) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 1053968763756265562) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 1026904284635807768) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228309015) (lf 8634031088580233429044) (lf 4228309015) (lf 4228309015)) (node (lf 14564384981) (lf 1130500272888872972) (lf 14564384981) (lf 14564384981)) (node (lf 2105581) (lf 8781587012478017601562) (lf 2105581) (lf 2105581))) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228259873) (lf 117659958689846) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738600517712) (lf 1130517866417356832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 7969876249829001691198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106663500726404) (lf 3457381) (lf 106663500726404) (lf 106663500726404)) (node (lf 1035927981128999074) (lf 112161460944936) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129206375243971) (lf 1008922871206723668) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 7969669054559328321544) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 7895963151853741735960) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 136354475212896) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 1677910025) (lf 126454038577176) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 1116991671688183860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930329) (lf 1130494775867523092) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 7969876233336327274528) (lf 3260675) (lf 3260675))) (node (node (lf 999903581619568790) (lf 954848888949997596) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 1130496976098770982) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277107) (lf 7969930296323065118788) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 11275026472) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301387) (lf 9150621005030519259220) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 8781623031379431981064) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 7896017195049270280216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 125355869110316) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 137999850315814) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 6641602571436743295004) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511308763640348606488) (lf 131953475846196) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6241869853) (lf 1130496975025029142) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7010555472807673069606) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 8486511165991677591580) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 8265105217603160948794) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 1130525563669954602) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781623067663315697738) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532267570048622602) (lf 6715425585324827770924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8855464093750886432854) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 7969714092754625363980) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516071190661) (lf 102264782405656) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 8633895980591412068404) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 1130514566271811592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 7010555466210603302938) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12550643867) (lf 810733700873879580) (lf 12550643867) (lf 12550643867)) (node (lf 499765) (lf 112162400469046) (lf 499765) (lf 499765)) (node (lf 53332690034767) (lf 1130511268944838682) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 8781541985277836836906) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 8633850937998068514856) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 8486457149184428113996) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941383) (lf 1130522266477199422) (lf 135805726941383) (lf 135805726941383)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8412535045109425029160) (lf 1368103) (lf 1368103)) (node (lf 972891882010476680) (lf 126457528238156) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712081577) (lf 1130534362850115672) (lf 16712081577) (lf 16712081577))) (node (node (lf 918828892453707908) (lf 7822122132363240767512) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11068316684945203691532) (lf 7822257251347178405932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 15704342618) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 7305631310497920057364) (lf 1007699) (lf 1007699))) (node (node (lf 14429659287) (lf 10201284632) (lf 14429659287) (lf 14429659287)) (node (lf 34638307680279) (lf 8265105214304626065460) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930391) (lf 1130512367516958732) (lf 136904298930391) (lf 136904298930391)) (node (lf 1941725) (lf 6493992592248802672672) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 837755298638151708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1053942375477100598) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1130494776941264932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8412670153098246389800) (lf 26940786663461) (lf 26940786663461)) (node (lf 15705137346) (lf 1117009263874228308) (lf 15705137346) (lf 15705137346)) (node (lf 9224444022773874507946) (lf 7010483398720960593928) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5436219409) (lf 8855193843688383250456) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 128658162139236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7969741119849947774998) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 136349643374616) (lf 2214797333) (lf 2214797333)) (node (lf 450585) (lf 8634085131775761973300) (lf 450585) (lf 450585)) (node (lf 52233044189211) (lf 1130511268542185492) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 8855392004271011168284) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 128655075131446) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3227961) (lf 8781623064364780814404) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653541) (lf 9150593959243499175976) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 9150666041026793046100) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897071) (lf 7453160222693544607756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 131953275011240) (lf 128654404042796) (lf 131953275011240) (lf 131953275011240)) (node (lf 48934106488855) (lf 138002266234954) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7969903249436533407766) (lf 7986798679) (lf 7986798679))) (node (node (lf 972861642219094152) (lf 7822194192156302082076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576050203) (lf 837769592289312822) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1130512368188047382) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7674701309857208188966) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 12482986042) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 1130512369932877872) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 8781650096957661364312) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 11274616843) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 7896017206044386557996) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7305703363693911605260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670533) (lf 954846689926742040) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 837768492777685044) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1130525561388253192) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 7969849208440028119066) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236565) (lf 8633886960198017777692) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 8412670160794827784246) (lf 4094074909) (lf 4094074909)) (node (lf 1576312652513886286) (lf 1130522264061280282) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3375389) (lf 8191210149419573297200) (lf 3375389) (lf 3375389))) (node (node (lf 99517145063587) (lf 7527082322370501181480) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564253893) (lf 117661435084876) (lf 14564253893) (lf 14564253893)) (node (lf 16711999717) (lf 1130517868833275972) (lf 16711999717) (lf 16711999717)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829040083011) (lf 131955086458956) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076801099) (lf 7453115184498247565320) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647179) (lf 8412417942723020161048) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 9150612004428334268512) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 963870386017198226) (lf 8855446045267516456984) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015642841255) (lf 8855401024664405458996) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043033) (lf 1130525561656688652) (lf 136903762043033) (lf 136903762043033)) (node (lf 17248952545) (lf 8191147090228696973344) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 102265050841116) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1130507971080994852) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 8191291221909447508030) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 8265105207707556298792) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 7969786148149640167432) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 6862963498122637312024) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1026915279752085548) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 9150639029324633423974) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 7969786155846221561878) (lf 991349) (lf 991349))) (node (node (lf 5972959257) (lf 6862945485923151052828) (lf 5972959257) (lf 5972959257)) (node (lf 434201) (lf 9150611980239078457396) (lf 434201) (lf 434201)) (node (lf 50033349713947) (lf 1130517865612050452) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 8781623044573571514400) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 8634040082585348653084) (lf 15100813469) (lf 15100813469)) (node (lf 14295802051) (lf 918836584605384762) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 1130534359494672422) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8634112146776456478760) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1117010363385856086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436268774) (lf 7453178237092054122508) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 99516071190675) (lf 7822239225953552613400) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 6863008549512073887796) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130488177992351752) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 8781650060673777647638) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437539397651) (lf 8486276978811053899804) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816351084699) (lf 102266795671606) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 1130525562327777302) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7969930279830390702118) (lf 3326223) (lf 3326223))) (node (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8634112156672061128762) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 999895882152001584) (lf 1892455) (lf 1892455)) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 12080021515) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344107691) (lf 8633886968994110799916) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952529) (lf 8781541968785162420236) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822122132367603810436) (lf 8634031073187070640152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025196665124454420) (lf 918833286070501428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1130488178260787212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 8781532969282489057306) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341807) (lf 9150539923744552026166) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1130494776672829472) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 8191246178216592326704) (lf 3522845) (lf 3522845))) (node (node (lf 95119098552453) (lf 8264952085320225423400) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027382921) (lf 1053954470105006156) (lf 14027382921) (lf 14027382921)) (node (lf 1974503) (lf 1130517868967493702) (lf 1974503) (lf 1974503)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 7896125290236420390952) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8486466160781729382484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992209000575549514) (lf 5903624711100845686792) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 2214731789) (lf 6641584554839210524696) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 112161729380396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 9150639026026098540640) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 6272613643467817746454) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 9150611964845915668504) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 1026919677798596660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 720657312494387220) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 8191210140623480274976) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 8633995046589074866204) (lf 1826971) (lf 1826971)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441441) (lf 1130517866685792292) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440941) (lf 8781650082664010203198) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 117659019165736) (lf 3288670217) (lf 3288670217)) (node (lf 12249052440094493458444) (lf 9150611997831264501844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906676941) (lf 7453367386077380771848) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 9150359763266782461976) (lf 12013707411) (lf 12013707411)) (node (lf 7583703087) (lf 8412724198492798189612) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406036) (lf 9150666053121420951658) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053))) (node (node (lf 88520954929289) (lf 8264898035527627112476) (lf 88520954929289) (lf 88520954929289)) (node (lf 335897) (lf 126455917625396) (lf 335897) (lf 335897)) (node (lf 1810525) (lf 1130488178931875862) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7674701308757696561188) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1080949679992815644) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 954865381624414266) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1130512369530224682) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 8781650087062056714310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 8855446079352376918102) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7010483400919983849484) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 8633895965198249279512) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 819754094268170292) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1130496974085505032) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 7969741122048971030554) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404224881745549475850) (lf 6862999529118679597084) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1126002723126591642) (lf 8265060179407863906358) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 8781505956480817807402) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 6641602578033813061672) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504854511622) (lf 136351925076026) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911047) (lf 1130511271360757822) (lf 16040911047) (lf 16040911047)) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 1008923970718318603) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 6863008545114027376684) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 15033172058) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974965) (lf 8781623033578455236620) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 8486466127796380549144) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 7896161325630509187124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 738667312957390860) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105595) (lf 8781541976481743814682) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 8412535038512355262492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819316918) (lf 8486466144289054965814) (lf 12819316918) (lf 12819316918)) (node (lf 53332690018337) (lf 1130507970812559392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 8191327243009885143088) (lf 3277089) (lf 3277089))) (node (node (lf 125906229502117) (lf 8855247895680004816936) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366537) (lf 8634085144969901506636) (lf 14027366537) (lf 14027366537)) (node (lf 1892521) (lf 1130517869235929162) (lf 1892521) (lf 1892521)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 7822239234749645635624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335753) (lf 8634112166567665778764) (lf 14564335753) (lf 14564335753)) (node (lf 16711983273) (lf 1130522267685158992) (lf 16711983273) (lf 16711983273))) (node (node (lf 112160656171140) (lf 6641530511643681980440) (lf 112160656171140) (lf 112160656171140)) (node (lf 33538393350181) (lf 9150404810258172526636) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 1117019159478976602) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 6125039689778361270292) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 1053925882802683928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691307031) (lf 8855392017465150701620) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 855760903269236748) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105565) (lf 8191327230915257237530) (lf 2105565) (lf 2105565))) (node (node (lf 121506572181645) (lf 7527109337371195686940) (lf 121506572181645) (lf 121506572181645)) (node (lf 499761) (lf 1008906378532306998) (lf 499761) (lf 499761)) (node (lf 12986944728738600517664) (lf 1130522264463933472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227943) (lf 8781532989073698357310) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 126456052383911) (lf 7896161319033439420456) (lf 126456052383911) (lf 126456052383911)) (node (lf 13691871426) (lf 1026937269984641108) (lf 13691871426) (lf 13691871426)) (node (lf 9224444023324234498250) (lf 8191029983444245594120) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957257) (lf 8264898033328603856920) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 8191075027137100775446) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 128653061865496) (lf 48929945346057) (lf 48929945346057)) (node (lf 450613) (lf 12080332852) (lf 450613) (lf 450613)) (node (lf 16711884953) (lf 1130496974890811412) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 8191237162221244547104) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8634112154473037873206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397715736690848) (lf 1130500274633703462) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424565) (lf 8191291225207982391364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 11879653543) (lf 8412724196293774934056) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 126458065109076) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 5903624713299868942348) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 8264952076524132401176) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 9150620983040286703660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721043) (lf 138000118751274) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147495) (lf 7969876227838769135638) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394313) (lf 6715389547731715719196) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 1130500273559961622) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7969786164642314584102) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 117660227125306) (lf 14295801989) (lf 14295801989)) (node (lf 55531981545509) (lf 1071950177655177258) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 8781650089261079969866) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (node (lf 90068884532267569981440010) (lf 6862999537914772619308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 9150611998930776129622) (lf 6375989323) (lf 6375989323)) (node (lf 202317723467824) (lf 8781370831999322030092) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108257235077) (lf 9150503878454858579992) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 8855256909476329340980) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1130517864806744072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018103) (lf 7305703371390492999706) (lf 17249018103) (lf 17249018103))) (node (node (lf 102814874558611) (lf 8264952078723155656732) (lf 102814874558611) (lf 102814874558611)) (node (lf 499757) (lf 7896161326730020814902) (lf 499757) (lf 499757)) (node (lf 53332690001999) (lf 1130512368456482842) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 7969930282029413957674) (lf 3195163) (lf 3195163))) (node (node (lf 55528357404677) (lf 9150359772062875484200) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023044291) (lf 9150539935839179931724) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130525565012131902) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 8486322021404397453352) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 1974441) (lf 1071978764957499486) (lf 1974441) (lf 1974441))) (node (node (lf 139271) (lf 7895909108658213191704) (lf 139271) (lf 139271)) (node (lf 11068316686594672459788) (lf 8412553061706957799468) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107603027) (lf 1117024657037197402) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 7674566191972782178324) (lf 1007667) (lf 1007667))) (node (node (lf 118209782161559) (lf 8412724187497681911832) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 8412679166894570913844) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 1130514566540247052) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058959936815324) (lf 7969741125347505913888) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 990879889489035404) (lf 8412553052910864777244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 1080963973643976758) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1130496975964553252) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 8781541996272953114686) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 8634031081983163662376) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 14227816532) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 7969714090555602108424) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 9150341748868272947224) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 9150548925446248644652) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 9150666049822886068324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 6494019608349008805910) (lf 1859763) (lf 1859763))) (node (node (lf 1677893641) (lf 6346436651858344083484) (lf 1677893641) (lf 1677893641)) (node (lf 991287) (lf 8855446060660679245876) (lf 991287) (lf 991287)) (node (lf 51133398212635) (lf 1130512368053829652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 7674755349754201849888) (lf 3449251) (lf 3449251))) (node (node (lf 6509830169) (lf 9150539909450900865052) (lf 6509830169) (lf 6509830169)) (node (lf 11953868503918561476612) (lf 9150666024534118629430) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3277113) (lf 7674755370644922777670) (lf 3277113) (lf 3277113)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 11342749833) (lf 123156577386536) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323533) (lf 131955623329876) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076833871) (lf 7674521151578461880332) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801187861) (lf 9150395792063801491480) (lf 46732801187861) (lf 46732801187861)) (node (lf 16107577516) (lf 9150666019036560490540) (lf 16107577516) (lf 16107577516)) (node (lf 52232641470535) (lf 138004682154094) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 7969930271034297679894) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490711134344) (lf 7895981168451274506268) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94905178124558541550665770) (lf 8264979114614571089974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 1130514567211335702) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 9150620974244193681436) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 123157785346106) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603345245796859940) (lf 1130514568956166192) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3260743))) (node (node (node (lf 352267) (lf 1116991671687872519) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 810742496966901804) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 9150639020528540401750) (lf 7449862223) (lf 7449862223)) (node (lf 16175177937) (lf 7969849200743446724620) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 8265096191712208519192) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1130534357481406472) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 8191210137324945391642) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 8486457137089800208438) (lf 4094009373) (lf 4094009373)) (node (lf 1576312102422495310) (lf 1130525562596212762) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3391773) (lf 8781505959779352690736) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499043) (lf 7822230227550390878248) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630405) (lf 1008918473160212556) (lf 1630405) (lf 1630405)) (node (lf 1892581) (lf 1130525565414785092) (lf 1892581) (lf 1892581)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8264979106917989695528) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 136353133035596) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801067) (lf 7674476113383164837896) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647215) (lf 9150287705672744402968) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 918828888023990316) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 125359358771296) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8191210134026410508308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 9150548929844295155764) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1130534357749841932) (lf 15101272277) (lf 15101272277)) (node (lf 141303889133792) (lf 8781442900588476366880) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1826977) (lf 7822338307344378200092) (lf 1826977) (lf 1826977)) (node (lf 13624713411) (lf 8486511180285328752694) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1130511269615927332) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326251) (lf 8781587032269226901566) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 2751782921) (lf 8412679160297501147176) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140421) (lf 9150593983432754987092) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 7969849198544423469064) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 7822194189957278826520) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 1053936877918961708) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 128658296356966) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8191147084731138834454) (lf 958565) (lf 958565))) (node (node (lf 5972893705) (lf 7527028272577902870556) (lf 5972893705) (lf 5972893705)) (node (lf 991285) (lf 125356405981236) (lf 991285) (lf 991285)) (node (lf 104576584825608357357961290) (lf 999880489391865876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 1026906483659063324) (lf 15100813465) (lf 15100813465)) (node (lf 15369543875) (lf 8633995063081749282874) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 1130500274902138922) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 8191291226307494019142) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 8855473075661373751336) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132620) (lf 14362034262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16108085482) (lf 7674539165976971395084) (lf 16108085482) (lf 16108085482))) (node (node (lf 117108257235091) (lf 7896026202248525037592) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 1130491476527284232) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130743) (lf 6493974574551758274586) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 9150359765465805717532) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078634) (lf 7822338321638029361206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8781623047872106397734) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 9150666010240467468316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 126456320278586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))) (node (node (node (lf 80999653353768227677749252) (lf 12214255627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 8855247897879028072492) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843418129) (lf 136353804124246) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 7969930265536739541004) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230218758660702340) (lf 9150539907251877609496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 720652914045222924) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 7453376403172240179226) (lf 2056379) (lf 2056379))) (node (node (lf 85837127663781805736280084) (lf 7822239228152575868956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 53332690051161) (lf 1130496975696117792) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178785) (lf 8781541988576371720240) (lf 3178785) (lf 3178785))) (node (node (lf 99517145063557) (lf 8412526037910170271784) (lf 99517145063557) (lf 99517145063557)) (node (lf 1777863) (lf 1080976068271882316) (lf 1777863) (lf 1777863)) (node (lf 16175128745) (lf 972886379418288198) (lf 16175128745) (lf 16175128745)) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 918826689000734760) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 8855401042256591503444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000575549482) (lf 7010429355525432049672) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 3288473613) (lf 6715371531134182948888) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 7896161321232462676012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 128657893703776) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 6493974572352735019030) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 1035926877187555380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762026649) (lf 1130491477332590612) (lf 136903762026649) (lf 136903762026649)) (node (lf 3219847) (lf 8781505950983259668512) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 8855355975473992138780) (lf 1564823) (lf 1564823)) (node (lf 14161600707) (lf 123157516910646) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191888) (lf 1103500666968145956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 7674737355146901635140) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 1008898681950912552) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052438445024641036) (lf 125358553464916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 9150593961442522431532) (lf 3288703017) (lf 3288703017)) (node (lf 9002984002601856041108) (lf 131957099724906) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 119307280507017) (lf 8633832917002489233436) (lf 119307280507017) (lf 119307280507017)) (node (lf 991273) (lf 9150639001836842729524) (lf 991273) (lf 991273)) (node (lf 6510321755) (lf 1130491477466808342) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 7969849213937586257956) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1116978477548650524) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 8486457139288823463994) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 1130514568553513002) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 7969930299621600002122) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 58827831894059) (lf 9150666016837537234984) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 7231844329804901122060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657349) (lf 9150404799263056248856) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550840499) (lf 8264961099116549947444) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1130500272620437512) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028512710705334) (lf 7305676349792728727578) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10404368996933625331722) (lf 7527082315773431414812) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 499771) (lf 8412634131997808754742) (lf 499771) (lf 499771)) (node (lf 1008927826794610844) (lf 1130496975293464602) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277079) (lf 7305793452179133595690) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 6715389554328785485864) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 954875277229064268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1130512370872401982) (lf 16040911015) (lf 16040911015)) (lf 3391821))) (node (node (node (lf 112710479093893) (lf 128649974726663) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350187) (lf 7822239236948668891180) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716473473078771728) (lf 1080989262411497562) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 958563) (lf 5903633724897170210836) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 9150548914451132366872) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566636692) (lf 8265096207105371308084) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426865689) (lf 1130493675819008012) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056429) (lf 7674755346455666966554) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397517) (lf 8486322014807327686684) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228358177) (lf 8634040096878999814198) (lf 4228358177) (lf 4228358177)) (node (lf 53332689952801) (lf 1130511269347491872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 8781623053369664536624) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436549) (lf 9150395800859894513704) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777861) (lf 9150593979034708475980) (lf 1777861) (lf 1777861)) (node (lf 16712081637) (lf 972888578441543754) (lf 16712081637) (lf 16712081637)) (lf 3178841))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 7896026211044618059816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712265) (lf 8855473095452583051340) (lf 1712265) (lf 1712265)) (node (lf 1876137) (lf 1130525566220091472) (lf 1876137) (lf 1876137))) (node (node (lf 112161729912964) (lf 6715317487938654404632) (lf 112161729912964) (lf 112161729912964)) (node (lf 11068316686594672508964) (lf 100067101294636) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430988) (lf 15435874394) (lf 131956429430988) (lf 131956429430988)) (node (lf 974899) (lf 6493974571253223391252) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 1080947480969560088) (lf 100615582834835) (lf 100615582834835)) (node (lf 7986405415) (lf 9150539922645040398388) (lf 7986405415) (lf 7986405415)) (node (lf 119311441764505) (lf 1130507969470382092) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007277) (lf 8781623041275036631066) (lf 2007277) (lf 2007277))) (node (node (lf 990879889489084564) (lf 7822257242551085383708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 401441) (lf 1026920777310224438) (lf 401441) (lf 401441)) (node (lf 12986944728738600452128) (lf 1130525562998865952) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260711) (lf 7674737351848366751806) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (node (lf 126456052375714) (lf 954855486019764264) (lf 126456052375714) (lf 126456052375714)) (node (lf 15705145547) (lf 1035944469373599828) (lf 15705145547) (lf 15705145547)) (node (lf 9224444023324234498218) (lf 7010456377123196321800) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288604689) (lf 8412471985918548705304) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 126459138850916) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 8781370837496880168982) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 9150666008041444212760) (lf 5972893719) (lf 5972893719)) (node (lf 8120623157) (lf 8412724202890844700724) (lf 8120623157) (lf 8120623157)) (node (lf 9150593986187843240088) (lf 1130500273425743892) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293443) (lf 8781532972581023940640) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 8412670146501176623132) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 126456051843126) (lf 1613893) (lf 1613893)) (node (lf 9445746396616225063072) (lf 1130507971215212582) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506485) (lf 8781587035567761784900) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 8634085125178692206632) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 9150639019429028773972) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 7010429357724455305228) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 126455380754476) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721031) (lf 138000521404464) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969714099905612644488) (lf 6862963500321660567580) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638710399003) (lf 7527109351664846848054) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321741) (lf 1130507970141470742) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 7231979452087373643814) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1053944574500356154) (lf 15369543813) (lf 15369543813)) (node (lf 1603345245797105732) (lf 1130534359763107882) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162439) (lf 8191327260602071187536) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92369178402948) (lf 10469212171) (lf 92369178402948) (lf 92369178402948)) (node (lf 102815948431523) (lf 7527082324569524437036) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 125358687682646) (lf 7449731147) (lf 7449731147)) (node (lf 16175194321) (lf 7305676342096147333132) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136316053) (lf 112160387203096) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 9150404814656219037748) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 972852294557827080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 7674638252865355120666) (lf 17249018073) (lf 17249018073))) (node (node (lf 102265051635858) (lf 8412526031313100505116) (lf 102265051635858) (lf 102265051635858)) (node (lf 499741) (lf 954863182601158710) (lf 499741) (lf 499741)) (node (lf 52232909938767) (lf 1130514567479771162) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 7453340386469849055280) (lf 3244315) (lf 3244315))) (node (node (lf 88253503491431971867082756) (lf 94569274638376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200121538) (lf 116561923440716) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870067985174806694) (lf 1130534361105285182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 8855256902879259574312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081294923) (lf 128656551526476) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039977) (lf 1130534363252768862) (lf 2039977) (lf 2039977))) (node (node (lf 385041) (lf 702645110793535512) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 8486340038001930223660) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 16107044954) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8191075026037589147668) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 8486511163792654336024) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170161703) (lf 8486466143189543338036) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885015) (lf 1130517865075179532) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 7305703374689027883040) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319067) (lf 8633913981795782049820) (lf 1319067) (lf 1319067)) (node (lf 5033730115) (lf 1116992771199811638) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 792723702625468452) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 8781560010671462629438) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 9150539916047970631720) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 8412724220483030745172) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726117) (lf 7969732104954111623176) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 131956697071716) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 7453277321781414592534) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 6641584557038233780252) (lf 2214797321) (lf 2214797321)) (node (lf 8120623129) (lf 9150593965840568942644) (lf 8120623129) (lf 8120623129)) (node (lf 52232909905947) (lf 1130514567077117972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 8781559994178788212768) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164750401552) (lf 116558702215196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953940561512599404548) (lf 131953610063926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181492323) (lf 1130517866820010022) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 8191264204709729747014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 11879653513) (lf 9150611973642008690728) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132676) (lf 136353669906516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666798638) (lf 7010456379322219577356) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 83417800140907063963435012) (lf 98966247473176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16107577512) (lf 131952938975276) (lf 16107577512) (lf 16107577512)) (node (lf 52232641470487) (lf 1130480481410842632) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 8191291199919214952470) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490711117960) (lf 774704903854850076) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94905178124558541550665754) (lf 8412553067204515938358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 1130517865746268182) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 8191210143922015158310) (lf 3260687) (lf 3260687))) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9150611983537613340730) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 1130517867491098672) (lf 15906676901) (lf 15906676901)) (lf 3293511))) (node (node (node (lf 614411) (lf 1116991671687872523) (lf 614411) (lf 614411)) (node (lf 102266125508770) (lf 8264952087519248678956) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 128657222615126) (lf 1712209) (lf 1712209)) (node (lf 16175177905) (lf 8191210129628363997196) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283269) (lf 8412670144302153367576) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 7822338320538517733428) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 1130484879725854732) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 7305793443383040573466) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477275) (lf 98966515908636) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564735) (lf 8634031089679745056822) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1130534358689366042) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 7674737344151785357360) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436579) (lf 7896017203845363302440) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335815) (lf 1026932871938129996) (lf 14564335815) (lf 14564335815)) (node (lf 15504023721) (lf 1130534361507938372) (lf 15504023721) (lf 15504023721)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 102265856147496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 8265105231896812109908) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9961593105863934033926) (lf 85772107743256) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 9150621011627589025888) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 8781505944386189901844) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 1130485979774369812) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 7674701306558673305632) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 8265060165114212745244) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 8634085132875273601078) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 1130512369127571492) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 8191327250706466537534) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 8486466136592473571368) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 8191210127429340741640) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1116987273641672748) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 9150666050922397696102) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 8781442895090918227990) (lf 958549) (lf 958549))) (node (node (lf 84122774184073) (lf 7822176177757792567324) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606761) (lf 8855473082258443518004) (lf 8120606761) (lf 8120606761)) (node (lf 104576584825608357357961242) (lf 1130525562193559572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 8191147092427720228900) (lf 3227913) (lf 3227913))) (node (node (lf 123705863938201) (lf 1035913683048022044) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1130507971483648042) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 8781587036667273412678) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 126455112319016) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854107422429315212) (lf 8412724221582542372950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108085478) (lf 8781343810401557757964) (lf 16108085478) (lf 16108085478))) (node (node (lf 99516339626131) (lf 8264961083723387158552) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 7822239241346715402292) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130493675550572552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7010483408616565243930) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 7896125297933001785398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1130491477735243802) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 7305703380186586021930) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 9150639005135377612858) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 1071953476190060592) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363))) (node (node (node (lf 81000833945388945089052676) (lf 1053944574500093959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128655344099490) (lf 9150395803058917769260) (lf 128655344099490) (lf 128655344099490)) (node (lf 62128917192721) (lf 1053965465221333082) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419117745) (lf 8191291194421656813580) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 9150503893848021368884) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426882073) (lf 720652914447876108) (lf 66526426882073) (lf 66526426882073)) (node (lf 761917) (lf 7674737332057157451802) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 819740900128636956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1432179320012849198) (lf 8265105215404137693238) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690051105) (lf 1130500274231050272) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))) (node (node (lf 125906229469349) (lf 8486313014205142695976) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630345) (lf 1117004865827717196) (lf 1630345) (lf 1630345)) (node (lf 2040039) (lf 1130525565549002822) (lf 2040039) (lf 2040039)) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 100066833784994) (lf 8265060171711282511912) (lf 100066833784994) (lf 100066833784994)) (node (lf 99740291233317385855918090) (lf 9150548947436481200212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992209000575352874) (lf 5903633718300100444168) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5435957261) (lf 7527028270378879615000) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 954857685043019820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 963886882651390098) (lf 9150666047623862812768) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 8634112137980363456536) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 1053941275965472820) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711950553) (lf 1103472078591655956) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 7453367399271520305184) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 9150503880653881835548) (lf 1826967) (lf 1826967)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 8302034753247350751392) (lf 1130525563267301412) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 8781541999571487998020) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 1053934678895706152) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493409292) (lf 8634112170965712289876) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15906480301) (lf 7674755336560062316552) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 7527082313574408159256) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 123156845821996) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 136355146301546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 8781505945485701529622) (lf 2007253) (lf 2007253))) (node (node (lf 88520954912905) (lf 9150341751067296202780) (lf 88520954912905) (lf 88520954912905)) (node (lf 991257) (lf 128654940913716) (lf 991257) (lf 991257)) (node (lf 6241869909) (lf 1130493676490096662) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 8781505953182282924068) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 10469720092) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 9150539925943575281722) (lf 15369609413) (lf 15369609413)) (node (lf 15772442787) (lf 1130517867088445482) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 8191291228506517274698) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098951421958) (lf 3473789) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90067113590792198824411146) (lf 131952670539816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 123159664394326) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 7453205258689818394636) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1130507969201946632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 7674611231267590848538) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 7822230220953321111580) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124077) (lf 8486421108292781178934) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7674737340853250474026) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 774711500924616744) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036163) (lf 8265096220299510841420) (lf 14430036163) (lf 14430036163)) (node (lf 16577781927) (lf 1130514569895690302) (lf 16577781927) (lf 16577781927)) (lf 3457357))) (node (node (node (lf 112711552835717) (lf 737291) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 1117018059967332442) (lf 15101206733) (lf 15101206733)) (node (lf 958547) (lf 7010438369321756573716) (lf 958547) (lf 958547))) (node (node (lf 10256632912558071889926) (lf 117657945423896) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 8412670159695316156468) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1130494775330652172) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056413) (lf 8781559990880253329434) (lf 2056413) (lf 2056413))) (node (node (lf 86322065875085) (lf 8633895967397272535068) (lf 86322065875085) (lf 86322065875085)) (node (lf 516145) (lf 8855401025763917086774) (lf 516145) (lf 516145)) (node (lf 53332555800609) (lf 1130512368859136032) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 8781650074967428808752) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564237449) (lf 123158993305676) (lf 14564237449) (lf 14564237449)) (node (lf 1974501) (lf 1130522267282505802) (lf 1974501) (lf 1974501)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p34260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b405380970e9a1c843ad876306f5001e37e82090536045c3798019004206646f781a10326021c041842b085a05a4003819d18ad001e0cc806d055e382c00382371abe37546e680b308da14c430b841f20ee057238ec2af00da1bcc2338617156a09843c6871d0e96025c0538d570a62361a003cd911ab235c46cf8d990166029c003504b846e08e466e4e0b8dfa082414d819900421bcc0d0819d0856382a6f7c6f51bde08641bd4e0b9a8a34fc69d8d4d1aa609ec30b85311569315e62b8d429bdf006437e82090536045c825831513ce382c6f78d43010e10b401086f3085606641048019010605a40d0819318ad382e3798a5a9bdf1bd412d8a1698af35d46da8d5d1b8636f405382a900d602cc003c46d0a62001a104c6f50de6285208bc6fd0dea1bcc83582091a72045c14d8a15839609da08bc6f506f6315c69c81931b1208246d082ff062a3554027811f1c1603fc3ab87190e66045c1218ced0056028402b4117a0d6045c1048da10522371c0df8d3905fe0c546aa804f0326362408f8e0b01fe1d6438e871b00da28547049083210a00d40158def07f633b2842c6f3002a0e2c2148e03071e0e446f783e91bf1420e0df806d089611146f78e03006a0e3c00a4a1585fe34e418a8d55009e064c6c4811f1c1603fc3ad87210e9a315c83581170522371c03686ff0df61bd4379846f0152068470785a320ae15f404b8a4704ba2852839c5d307b9382e05981991add315e3548699041234e417b81931b12368437e86a70d4a1a7411c8ced080e10041fb84091c12163c2e88df91c16160482583151aaa13942658b0b03c2315a69cc6f5033a413a3b4c2ff06f51d8e17f811f01fd08260c98d89022e41ac14b8208822f345483590810326362404d80690dfe1bf43b18dc7053e1da40d0819d0332383c6aa8d6f031205b48398115023a045c69c50738166013c82b86f320e6025c1558db3047a087c17f80ff0eb21c743b2815b04ba274a69ccd3919da011480c47699a2a41ac0c98d89033235bc0b687631b8e1bf414f81c31b660aac0288021013601a437981a1033a10ac7078d551c06415c05985310ed11d8e68a906b2102064c6c4809b00d209e437a86f3051e09dc6d08021005e06646b7816d00ea1cf438c8763034206742158e0f1aaa380c059853102b9420637e86f50de60a7483fc2a120fb071413b506b832641aa83dc8530f8d1f6622e8053012e1d243a687190e421f8c3e584790ac20f523b4c15d012e1d94392c8550e95001e0ae87650ed21c74392874b0fb2025c003841aa0f3101c676506ba0d641a46e3806d1b1206840ce81991c1e35546b79057023e416c0598255013602840548d1519da382401b8087085a11142258e031bde14c41c7815d083641de3b488370fb10956027806d0dea1bcc839809704aa095c5ec50738166013c83950758166025c839c7490e961d3438c871d0e421dd43b2875b035e05742b08100a0e31d74837c8370f0d41b607f80570eae214c399506ba0d62ae2827d04f06f541ae37986a70d3a06840ce81991c1e35546b785311c06405c6fc84e909a62aba834c6f50de609ca833c0a91c1141962228426a0c71ca43c4482d90b620b2830c789012e1ca43a84209870e3762100c2010032082282fc1c1041d1e8604b87a120bb214c3a4505b82d205ac0b68d391a2a416601f8082a0af1bcc234846520ab37e480b8e02a0a7070c10f50518386088241ec6610e5f1cbc41e504f8d521a7418f504d8df61a7434c86e8a0971bd41bd50498de619620e7c6bf077a155c25c41cd839a073c3585047821a0c7a822c15702e9410606f88178d824102396c8170e5a212c37150438a8a12aa820c2db05f1215e42b86f88fdf1fbc396885d90ba1be281fc2c30cc11ee60e480228e631cc43dc503d8082080a81cc6bb092a141481c503b81be40da81cc0ed097540de35d82dd05f140d63f6885b1029402e35f84950a0e156407084ba8f4b1be480587a4a0671afc16e80e705f140c635d86e8a05f1dbc816c84d0fdd40ae3f5880190ca2002423c80110ca211a3fbc8650fed40a637a835706b20ba41385027909a1e92812c01d003e1702811c6cf09ea03f426b50218aae18ec1e4844ea03f0eb400a87c510a61c5a0e3c1c7038a0d6a80ec35b2037071413850198492019a80bc39b08550d6e37a835aa02b1f34809c8370eb9404616e82f6a01f1ad42e6900d8df22084805c84d10b907260e381c90d614026379842aa00f02f424f50058aa61152801c01f072e0e6407b82f50d612036429880ca00302dc0794fff8aa611627fec6f30dea2f627fdc8530fc5139e06981ed0045138627386a109c1163e37d86ff0b4d162e2c7858b0e193fe6671853119d53fde0fe81ef00453fd62ad870c9fe7150437784151fe314d47f7c6f910023fb643288569fd7212440fc85b103d3fa637785411fcf0a1c7f2c6f90f3a20fc42f4fe38aa61c327f0c6af0d42086c18f4fdf8d5e1a840cb8fdd83320c7262dc6ef0a82105429c4c338a7a14da60ecc1d186613bc62d4c1d89e613e460e4649892e126401146478c8e192404b4fdb858219927ecc6f105ae0dc41ae834c9faf3e6c7c585d51e9d3f560e582269fa714f43778561091e14d27e8c54708713f3e196833d141213cc5034a0f865a0cf45074fcd85820a1a371c6b30dc5) (ReplayFast.packedGroup 6 0x43d629085110ae143ce3798b3e8e531ca43f447938f2600544088726a1e31be4424885b10b12ad604b8ab500b104c600b8037031a059a092c1251a7a04c46684125824a048466a4d859aa2361408e8ce898b313242bd8c58a1df19ac32a50ed8dfe063c16482970319200e42d8802a0932dbc37983291755212e426884a999335840cb8d4696df1bcc5b78a5a8fdb216c3f64b6f8fd62dbc6649049031e43968728d7aa1d710ac6ef50e5870e372286ac2771b6d41260cb86a90d3a410e18e87af8f5e3ff2664c7eb1abe2dbc1bf8d60972f014437986f520be083c8498d5c96df1fac0cc90d51abd1fae3f581990fd61bd41bd87eb0d521a740ce831f034235b40ce8d3b0326355c11e8243209208246ac8cd3022e357412a846d055e382a3f5cffd0d521a743f58d6121ca1ebe1b886f317551cc639887ae8fd7065c354869d063a3ff437987eb06e22eaa3f5c6a90d3a0c747fe8d4721d6092c3798b8b19920d7434c86a90d3a1bac37d82f71b262b8c17882ef066a0ccc1a78ba911b61ebc374851d0a4621942758b6f172e1fac2469042a1d70c141228da6a1c7438c6b050e98df61bf42418678a1cf377c2338de6a1cb091418d50e386fe357a86fc6f521bd438637a80270052341c69490df817205fc0b350dd8896021a827d0d5209e279a86dcd5d0c2e359a827c2b7209e001c08b86fb0dfa08c411d8cd9080e19e46d7865d159d436609d80669ff33fe4669504f8de6067432c85dd209d435637a837b21aa1aa434e819d063d435e15182a51b45435615b908d20931bd41bd821b2091431e2348465218d434e86990d519de05ac67950d582e605b468c50d39a3a355c0b88cf8a1a319642f986548e4b025c392878c8f17214c3c550cf8de636f480b8dbaa19b1bcc21390bd085a009c03b50cb908a1cda864c6f308ce11ac863cdad202e36aa862c04f012e424408250c390ca1eba860c39508b142fe1828ba4a17b1bcc80b84271a1611146f950bb814e028c66a50b989923142846c19d211942de6d685d51be11e8642a873e858b1e8416250b58de6356c6b385d5202e35927f6c6950df23fb442050b38082020a845d08b0f0942c60b6809700ee42be3a488530e79412e01b80828f071bfc01b803903151cae233846b1be11ca604b872b0ea51c663c187890e321ca439987cf209542b63a68096a097412c02d50ab812e0f5c3a690a9908a1f2a853c78910221f3a84bc05100a636aa849c1bb04ed41963799064a11b001c827c6f5209d0f761c884d307b942262ea83d68e431bcc233846b1b9a405c6e5471d8c2e0e442988420800f045c390871d000e064c37a837b05fe0c540d08199211a4224681508d855e01b4849908d08da0e1c1239096a147405c6fb4721800e42048348721022d1c76003908120d2045c38e87219a02064c390509d8eb603fa842c0b303323572390cdb5013a01a415486f51aea0dec18a81a10332350c6e190851ab91c7608b800721021bd403682af213a064c1bd82ff062a06840cc90a3212611b404e827f211a013c157806d012e1d34390875b214e03fc38e80b31ad9429e08a811b023e347484c90968e3b013c37980ff0206003c05984d30e3a42966b290171acd428e67c8cf11a2633cc053804f023e11b4850c0b3210d427e02b800101fd427608b80071a06064c84450998072019a844c2af00da1bd46bb837b01360c540d081991a8a37546af9085823e11b40b6905c800f001c10481170dea06840ce819903260dec17f9085047e422469e83871a894226844846d04aa013c84c8d771abe36d466e811f01660abc0509086a137424404b509984aa0aa41c39097809e355c66a80b30146048c843d087012d4256422875aa113424c6ea5085a11208240e18221210a1784353869d09d228ec849909509a6423284ac3871afd424e1c38d86a1231d6c845c8450e99422610481c3008208a411090852112019c20381150bda1024102814901be0214216908b211f0e1c6ab508ba11642361c38d3ca117013c05980ff0eae1c643f183871b0e36146c1846d0af202ac23c508984760e1c66a50878e9e404c07f508584aa35dc6af8db51a8a3754157804f0166047c23680ff0eb61c843a68097014202a466e84071b9d41d62698c50a0d708ec669504b800a0f5a3b1c6171a990956035806d1ab902360c09058800f001c37e82090536045c37f86a90d4e1a9434c81a1033a06640c9876300da0abc835808d0452088417b904b006e019c0438083022a05a40c380d100460ec41f085d1074a111483a908504f609546bb80a91b9d4216561907783c229e212ac27b1aee35146ea846d04a941d611b8d5ea0d7364469f8d591ae2367c053846d147e047c82e4a3f82d205ac041803f1a41023608b82090ec60abc0368193033206740d086fd05361bcc0468d771abe35146ea846d1c16337401b8087010605a408f905d0152373c2228dcd0c2e14c41238a3ea0bb013c83a4e0b809e00ac050811d1bdf015c62bc097156b4174399408d822e08243b181bf032606640ce81a10dfa0a6c13d808d0dea0dec17f8ab4811b1bcc04680a701561c746c190651b012ad6157806d0de60e1c6ab8d3d1b0e02cc027846d0e3a025c6c0874d202e1c846bf875b09a604123b1c193033206740d086f51b6a35746a18dc31aea0aa403580b3009e)) (q (ReplayFast.packedGroup 6 0x882094c57d08f9024637985dd0cb1002e0a88b6f031e066c0cc8197009a1aa434e86f504160c8c048800b1a7a351c6a980a1056244543a291190252025c67887490e961d34013885310aa211439e871b0f0a41b41178d3f1b0a350c0e0841302ce05a403a825b16a541b637986f520be083c8498d428e8b065c0cc800b1a8e063c69e83831a89002e0c7805500161d1462cc0a1217635da3a2c00b0122065c0cc86a90d3a082c191815116de063c0cd804d0e8a08cc1178dd51aee3644860910e8e8b02440c7819b032e013437a911d0562083462c811d1a3a361c86f80b919f2059c0348169042a1e244088744842b1bcc37a905f041e424c6ba420d809a191c4088789041e003c001906c801702440c7819b009a1bcc37a820d223a0ac410a800b1b0e047432388110f12417c10790931b85191e026873b0ebe427a10ac20d223a0ac4048818f009a028404c8cf921be441c68e8d75023202bc82f907101fd002e106911d0562024402686f30c8e20dc3a78787041e085400585d3012e1964845c46d20ad191e106911d056202440cb81990d521a74105832302a22dbc0c7804d0de644848918a1310ea449c1638655175e3624322864721160852893c6f516a641a4543825b1ae94486048819703321aa434e820b06462e4288ec091032e0664354869d04160c8c0c7819b009a43846bd8de50142047402b8739218320dc8918b90841b05445b78199045208bc88e8229059e063c117820d0122065c0cc86a90d3a082c191815116de066c026912100da07048878837172244ac30b90c1224e43ec6cf512b831e066c89491230cd2383a894c6691b114306026818f045208bc106815116de066c048819703321aa434e820b06460b3c890910f106e070403686ff0dfa1bcc30b91271c02109c21586752181449e1588091032e0664354869d04160c8c0c7804d0de611b404b8b910e9a21143c282170baa448c892cd81202e35fa891c77b0eba013437a811d01fe040c056856102ce05a40d751218dfe1bec88f91211b0a448c6e151218dfe1bec6cf86752242366a891c6751b7e44862d1857d1739447e6ba8d851ae108360508099014a35c467c8d83052e19d4165409182a22dbc0cc820d061a02441148233045e372488ecd931b0a36dc37f86fd0de60b3c87d86690cea379c30b8ddf2237109c860842a841b063c0cc81971a7a351c1068383222108360cb819b1aa644540cc8d470562063c69e80a102a22dbc02686f30dea446404b874910a61cf40948cf1004e083462c8d170172059c0b4807700ea10b413c842720d235346a184310c2e353c8778d54841b065c0948cf1004e066c6a991150332351c158818f1a7a02840269119012e1d2c42a871b0e92214c399873d02a22dbc37a805704520834209816702d201d4876c2790591104e0cb818f1a7a1bcc00f80ad017210ac00a8d171a9a104c0b980768253065c0cd8d53222a06646a382b1031e34f4050804d2232025c3a488530e66437c68b80290252015c114822f1a7e43b487b511980da01a46a19117a20e33c288ac6f308ca11a46a690171a9502460c78199009a1bcc37a830d21c235ec050811d00ae1ccc39a885310aa1d243ab873f2226024415282ab1b9236dc834910704ee09e4683801d00ea05a40b351138332063c6bd811d0142066c6f2804d0de6444c69480af0202134c6ee90171bbe01bc2328096a22706640c78d7b0142066c6f2804d0dea437c05c8d0702ce01a40b4809708ca117c23490cd1bbd44466e4830d1a8943b60cb90ed1a7d443e15581c100da1bcc3a78787012e085c2e9864d0cb2415c707510d816601b41a5830d02b6423c84a87668ca719a43294d918de61bd46c8907d1b69442e8858d6e9b0b07146c2510b8696371a3e8c7b70fa1442633482cea20f1bcc37a829104e5432637990c91b6644163348654a15f42bc04b4ffb812e3fec23c5103812e11f47fdcffb0e914406050818f1ae543e66da834b1b91361637986f5051e09d262cc11918b104960928d84a1e70d2c0ad4d27809a02648794cef804e00a46908cef21ee349a879c07500b2432e8658740a11f02cc07f506b8696097a7eec53d091e158429b4d1980da097a3a2c7510e8a025c22f846508d243346c04c59825234f25b7c64f032e4124354869d1fb9193e32790f31a322dbc1148c592132334a327c64f1abe43cc68c8b6f211e04fc835508f8c9e423c6af4c5996de193c11d8d5e8c9f43cc68c904916de08a4354869d0c9e00e40338143026e316418e464f8c9e334a3f4c75d106e1f341ed47d3908a1f2c1eb464f8c9e1f4c3f490f8a1ff1aa434e831a8fd30cec5b747478fd21edc3a347d38c9e013482482ff16de08a437981931aae43fc050819d034234ec6b6811d00b21ccc42987570fa6040c07f84d3001200446b290171ace11942108561124a148464e50f9a1e6346482486a90d3a43e409c831ca1f31bcc492464f8c9e31666b586ff0d3a1bec37986a70326355c0ce81a11a7635b427185a118b1193e6b5864f1ac120d640887448c9f01345b7822921fe43e4327813500b1193e3998853106a2dbc11482cf0cb619d43348d691ade0ad4230864ea1f3029487c82cea1ff009c0158cf321fb356487dc297059143e633a8d68a1e72dbc19890f2a1ef0a5c85950f3818a1aa434c82f921e5) (ReplayFast.packedGroup 6 0x6846d3838321923692109c11d0142002c37f86fd0de6179439082571abe2dbc1098d591b0a3574155820d04520b3c33a86691ade446c86d4213823a0284005804d0de608bc0de820d0c8e0acc4088d6f0f12084a12bc7210bca0474050804d00d6423c3ab875d10a620dc399874f0f0e19346818257004e08bc02b4721823a028411982a504191936026811d211e1d7441b87870eae214c399873d0bca028437987210c9a083402b82b3000600ac3a18213842621ee2e986588c9b02840268229045e0b24167827910f6193415986690e8521ee03586f30dea06ec00182771a021dee0b680748c9b1d3c03580970f0e1bcc37a82170ba619643a1864d19162f640ab89d28e87371c6c28da08e43013408e908f0eba20dc3c887870e9e01ac05086f303820aac04b820d042e08a42e982c90cb209e4130825f221e19341a581a11bcd179608e80a1009a1794035908f0eae1d7442988370e661d3c3c387910e8608a4119822f04ae441c16482cf21f609e46c681c1055619a41308097042e19346d042578de636440e082ab012e085c39085d30cb23762049c1a500161bfc0c480930bca01ac37f81a500160624026811d0bca423c3ab88530e661d7441b87870e8608bc11982290eb621143b380b302d2095c0ae815b0a621d146c88dd504a6068487c4745a20e43ec6cf8d8d034244346c94743823a028402686f3041a015c15282ab0566000c0158d910426441c2e986591b8d179608e80a100160dcc10682a50556357c8838d5c86e7002c1148233045e179212bc169023a0284005804d0de6095c41b875d0ef6423c08181af1ace130c2b990170ae235942698d6c84af0474050873904ae0dca2f2d0fd1abd095e3a786ff034a002c0c480a1009a1bcc37a802d04ae405c2139065088e02046f48deb04e611746dc82ab012d095e0158d990bca08a411982568bcb0474050820d056234e46ef4373809a016212bd0fb1b99024e37f81a5001606240b4811d014203ec02686f31ab601ac059908f0eae1d743ad8853106e2114399874f0ece056c0ae80931b5a109c22390c71b51024e03586a90d3a14c46d881a10646369c3d78373082e025a005c6a90d3a1bcc37a81970332066c0c7800b0e8a024c12b83232202369c6d88d731a462ad46d1906904ee09e400e802102ce10ac0b48dad00de0e0c5c88da52246441c41b8cff0e8601d212bc745031e066c0cb86f3041244bc43d825708ca11b422f846920ae196432a85e51be644646f8487b8dfe1a7437d86f30d4e01b4034806f1aea34046de90cf202e419426984e90b4636fc2be887a84af44bc10480930e8a063c0cd8199032e013412b8db71aea028408e8c59012e1d345e188450002427262cc2091aea1bfc34e86fb0de61a9c15a82a71b8e36d432c86550cd617942d18dbf09d236ec2be84d318bd2f0e3a2818f041235d408e80a1033236dc8978093009a1bd43a4874d10a6211439e87330eb6015c07f8229015a0e0c0b38db502d20b24898827900e9095e3a281231786024c3a28199009a095c00090e101fe0ab484d4257978644bc04987450332013437986f504ae059c00e801f015a10ac07f87570eba214c41b87330e9e1f3402b809704520ab415782211bbe379c2e985e507ba37725e1c18f00aa028485d8099224235da12bc18f00aa095c62c819904ae09740b4912f012605445b7804d012e1d3c89888371a4e1ed413f825b06ee372212ec2ad0546372212bd12f0e8a05445b7818f033606640cb804d0dfe1a7437d86f30dea1a9c12b91212262025c15682af04ba35ec6f386590caa19ac2f285a31bc213a46ee857d09a62f0a898c0930e8a063c0cc8197009a1aa434e874d0e9e211441b875b01fe02bc8989123063a2e42898ccf921be3472890c15116de063c37980a1014a360c67c90652242360212bc16902a22dbc02680991a4e09e412b80970e92214c399805704520b22897c18f033606646f2912d8702361a049c7450336066404983031bc9449e379846308ce37dc707873f8bca19621bace0f0c2e3802049c00b031e066402686f30dea024c8808da71ae641b46918ab51b4641a413b8279003a00840b3842b02d236b4037837510aa1cfc03a8cff220e444e1c18da486eb1d2c1ba8096956b002c691906d0e8a063c6b9811d0332369c880804d00da0ab455a4d23804e00a467f90df1a45431e0168058a0db1bcc86340938e8a063c37986f5041241b4049846508da117c2349057219e196432a85e51be235fc6f9842b217a0474335801f004e372c0b3827f02d2349a836c2090e8a066483687c70f961f344298845106e1cf43a6875d224e36dc88982af0122379a895c2b51b8d449e1818744a243185c8778d88a23b0c0c6ef51198902109a836c2ff0e8a0664026906d060641ca860c04d0de6366480b842b1b2e0e2c26983d4a0e71bcc6ef901708563774010838b09a641cc113509f89a62f12836c2090e8a05445b7819920da185c849c3031b6d41b617f8745033201348369093213e174c1ee90c10bca0c0c6ee50c18606379a84fc6f3044e19640e18da0a12701bc1048745031e0664379909f0cb201bc104804d0ba60f742f28ddd1afe424c6dd509f9bce36246e39093855a382a836c04d045208942e983dd012217846fc4745832e06646a3818f08270e0469e420b8ba6))) (q (q (ReplayFast.packedGroup 6 0x35cc8448d7e861f1c9439081910df61bfc2d186f3033a11b4026806b012e1d3c41b87b50612109c216874910a61f8c39e86f5061e0d2c5ea8bcd035615f486685d51b5d0c3e6f0857d08f10c263798791061220d46ef43098dd61bcc37a834b17960ddc5ec837d0a6214bc29586151b5a332c18783091fd91e4637986f50f2235ea5cbc617178d274e3908191033a1c9400586f30dea02840518099014a355c6bd8d871b1235dc67c8d83220e41946ba87919b020d2c30b8531178d1c8639280250016013437986f51a7635046a9806b0e4244543c88d4304ee00840e28d3f045e274c6aa82b3172e210c0518099222e35125cbc69d0d4e174c2ea8d4b07ce2ad61fa84e293a700940058d3b0e4a354c37986f50f22350c13b8021085635342988d41038a34fc1178273222a1c84035804d0dfe1bec32c86550ba6274c42182b1054a351c6a281930cd60b1c69e8d4f0b4615f451e4843a0c208423c8c0250e4a354c88a8d410e42002c69d806b009a1bcc15587911aaa196432a85d3108608443c488110ea2025c4e9c0a3014a35143358d4e908708cc3bb8d448f2300946a082ab0e4a354c88a800b1a761bcc3c88d4d106b14c43e9c61719151e46390804d0de6405c2158d4b071617541eb87cf10221e2411a82108f0f0e2c3e947778de64412392c025033e06846a3819508251c8637986f50376070413b8d4286e71bcc233846b2249041613b8d74804b00940058373024a04146b081931aad04960ca81a11af50416390823501f600941b984db0e421aa434e812506460c14082458d90b6210c34a41058ef602cc02686f30b1a083c3c488110ebe04142698ddd202e377c2988b908b1b1bfc37e86f30dea0a9415582b31b9236dc6f3827704e6441c32a80211a0e19ac163842b1bc211546ef8431140504960598721004a013437f86fd0de61bd40c9837b05fe16346c08531024a0a9415582b31aee35d46c49069220e195467c866b058e360c22a84311439049602680b30b1a3604232806b01f6015410a878910221d443af8097211e0414052812509a6360c1f78d7e8b1b1bcc37a9017085635fc01084d304ee04146ba875d055641bc82f44db9bca064c6c343738e42009407d800b0d521a7437e86f30dea0dbc158830d06462e443d7837307d2136c0d1858d0e4a3754051820d023234dc5a9834b02ae370c4c1827704e606040e282a08e4b163418686f516a601ac158804d0de61bd41a581571b8609dc1399107037609e4689820f0132009c03a88350f11163603582b1009a08a4119822f1baa367c16482cf1b0a43ec33482790cea370c6898e0f1c0e07041a5809908c21c9412f44db80d60c3415880fb009a01540ca84db024a423c3ae88370f0e1e4410a8229046608bc6bb911f059207041a5856384f2097a26dc195016601ac02684db1afe158c6c1858d0ae2130c082875d106e1e1c10a8229046635dc2b3c675059d158e0ca804d014a117404b90c50e921d342618853108a15c43f187850ae6085423e82290466196c1678d7689b70654035804d0de6405c26d8d810ae2105c20a85730b1a360c0528ffa87d335b40ca8d5686e71ebc1868b9105620dbc07d800b0abe068c2b1800b009a1bf4379887507d2132426985610ace35ac6b28b9d202e1ddc2cc8d67012e10543a68b63108a40143c28373172d0fa643a855f01f6002c02686ff0d3a1bf437986a71706138c27490171ace119420a8b630eee025c862874d001e21143c2820f06e6115c1f484548eef002c05283ef1ad1158e1b780fb0016157c0d18b910d3a1bcc353806b016614c43bb8157130606cc5ce85610ac62e0c86284e309d2029480b83ef1bf51dde37a8b528e43009407d800b0d521a7437986f50d4e356c6b98193032a0c8c6d38db10e2e14c46d69017085636ac274802109a609dc6d1834b17891c5e37a8b9106e22f2a223c27920b1084e026822f0056015a049c0b300d619340ad4025823a028407d800b009a1bd404982ff06f6084c1868d6100d61c843bd87771bc21c5c0128027005600b46838d931bb6021487b84472222377c11982a508b6315c02f471780163584059806b034a03ec0d1811d0142013437f86fb0de6016439988530e2e1d5c00a81010716130c21585711bbe169c1c783911bb60fac6ee477780163584059806b034a03ec0d1811d0142013437989d300b21ccc42987170eae0054080838b098610ac2b88ddf0ae61dda4e9c025004e00b468387451bb51dde0058d6100d6028402680590e661cdc42988450e2e1de400a81af071e1ddc6ed477b8de61bd40dd81c121a91dde0b5816d1a52341c01f874588960212390c11d014205a43a281af0ef2211439b87208e8b069400586f505fe0dec1868d61016603ec0d1811d009a15cc2b884c302021d5c42987330e431bfc0d2800b031205a437a82ff06f60c346b080fb0346157c08e80a1009a016402f802b045208cc3a291108c9b1d9c3b2884510aa1d6c3bb8101057306bc12bc4c30ae615c2109c6f501260bfc1bd83031b4d024e08e80a10016013404982131ab601ac84787570eba214c41b873d0e661d3c12b80970572362c323c02b0472015a15cc0a1009a0ae402b8025004e33fc87b80831b4a0a4c86b42b98016356c03580a104520ae46d290f7059233fc13c85e5804e1dea12bd06d1b62) (ReplayFast.packedGroup 6 0x210e1568835001600941048255009a210c6a48cf11a76316601690b09087002c012820904aa20d402682ad012e1d34422875b0e92214c399811d0bca431c6b148358fb20f4c012820900160134235846908ba0c246b78dc7022e383c70490651bce06540cf8d15069636246aa816d0fd3047404947d9812200923c3c57d2205136e091810089ab049426d4105804a002c02686f3020a357c26a8dc9032606740d080071aee35146ea86590e56047405985d31b9611a426987e9020113560128209020a36d40058d5f06961bcc37a84d51b96405c6e6872b1bb21cfe30b8bd88e571bcc39f4729855a0d2c008801302c2106413244d5801604146af8025041236d41a584d50e4b0e046bb4667823a1796059830301fd13561e9869d0dea1a9c0c881951a8a13a484f8dd4820b009404881048623119c1884105809a002c0128387000e0824082837f0ccd0dce02686f31c02405c2158df707160f5a188c6f306e611b42f2430b86220c2c7f644cf816614c4309816102ba15ac2b683490a9213542678fec8bcb11ac0ca85e48e43405c70046678412095437981251af635846f38db71bca06446a380b3106a0c3e3c380970e9a21143e586f31bbe41cc80b82ff1bba134c8624261804a08246db800b04aa0134379802b037e0054130838b0c2e43aa184c72b1bf2118c701425d9bca067c6a34213a0ca377a02fc04d00bd041612e82a71b6d0096390819d032200946b98da722261c840c880251ae602840058d5b00d60c2402687251b6241b404b874910a61f8c37982130caa196c33581291b5d0096109872103221c9401281051b0e1ddc1c18dd4820b0c2437982130cb2174c39081910016013437a8667020a355c050830f0e5209dc01081bb0856210c0378d668e5309546ae81c110850c3e379846508d24292082c66706121bcc10986590ba619543908191009a01ac18781050bb6210c23284692249176e05180a51aee19ac6c141058de61bd40dd81c102090c3e050802504261ddc2ed8383061d176e379865908d20e0c2ed8dca8ccf1bcc10986550c861c840c882330fb21ddc0508667061e117c6e7430f8016084c4e9806b0e42064432186f30caa1f64184804d0e520c3a4e9c7771abd1f668948d76861f1bcc10986550cb61ddc33381291b9d009618486f3042619642e98721032206743928025009a33246bd877b1bca01ac0508787108608cc18747878de611942348ddf202e3772184c2130e42067418482b1054a0c3e3bb8dc88613084c390819d1b4e0a9c3bb8da484271c840ce8213042b085415982b51b4d08566d982b11bcd084e4e9872103220674392800b009a1bcc37a82151b6635bc6c48de71c1e415c03580970e92214c39983091b8e09dc0e28da1025e084a184c00b1ade01ac0269057012e1d2c42a878d0eca1bcc1a581c104be09e482d815b02be004400085311c06405c2138df9085a42c468a90650fb2382210ac9d30e420674392800b0de608546d88de51ada0c246e1834b061e119c23585e5a1463802187c3091b8607040058d6d00d6013437980970e961d3442a88450f1a1f2c13286171c02405c2158df707164222184c00b1ada01ac02686f30dea09dc01081c50856367c700822f0056119c2f2421593a61c840c8819d009a11b410a83090f0e01ac04b874d108a1f2c1878c591ae6444c6d34c599a4e3164119822f1b21349e0ce81910de61bd40dd81bd0ef609dc6c88cc3870635d262cc46d009a01ac04b874f106e203c3a688450f0a06740c88843041e175417f8cc318b2360429887169987174c23686f30dea377c6ee8db70a6209dc01083e7098615b262cc3830e2e315e2988dcc8f0f1c840ce819100161e1a184c721033a064410a800b06121e1e6b08d570706357a10ac46d13a6002c02686f3042a2dbc6ad8c5704aa357486d80970c2e405c215874d216a1e1c6b24c57801601348838d8519e635640348027045e179604b874910a61ccc02d421588da274c3908191009a1bcc37a806b012e1d243a6874f10a6211441b87330f961e144078309061e17946b98d811aea447c2988277045e084c2b6801d042a045426182ff0225179623689d3009a01ac04b874d108a1f2c184830f0e9e20dc407874910a61ccc39e87210322002c37986f518ae316466185311b7a09cc88382790bca3432661c9d30e4206442b5857b0afa330c6dd8d239b820fbc6df4cc380161bfc8838d85031226fc0d4816d042633f262cc6ff1b5a368c2989107031233fc0b689be98af11b44e9804d00d6025c3a688450f960c24187874f106e203c3a588550faa1c840ce86a50d3a1bac37a83d30bce315c6618da71b5a14c41c88421179615b42b58c870b5e13361a4834709a213342bb8fec98af11b4026806b012e1d3442287850e92214c39e86f30dea17545e1827704e6441c6c281bb04f2084411785e519f92f0e6de8531190d0c3e02686f30dea10342158021071609dc6d19089219d0c2623689d3009a01ac04b874f106e1ed43a688450f961d24429873d0e4206440ce86a50d3a1bcc1849017084e10ac2f3842d07160c3c1ca846f20ca2f0c62c8c571a1605b48664c5980d636a467f802d02da01da62bc04d21112f0e0268bc2861f1bcc390819d032211b4026806b012e1d3c41b87b5061210ac1c590170e9a21143e5830f1787)) (q (ReplayFast.packedGroup 6 0xd2c3338161001e02c412f8d2b04f2010c041441b9aea05ac69241d98232002c012820904aa20d402687d906e6025c3a588550f1a1d940ec834b02c20d26007825f04f228fa0ecc16900ee002c012820904aa20d402687d906e6025c3a488530fc61ccc0828dbf1aea05b468090f7007e02146c6842d005611e40d48058823305a400580250412095441a804d0fb20dcc04b874b10aa1e3408282b702ae076420d8119000600ac6778d8d19fa111c12f411980ee002c012820904aa20d402687d906e6025c3a488530e661bfc37d83490b46067c3a285771a7a347408c80588aef05ac2bb8d168e8b01dc37d86ff0692168c0cf8573004a082400582550fb20dcc41a804d012e1d2c42a878d02ae04140ec841b02d21d2442987e306ea184c2bb8d8319f2021421684788aef002c012820904aa20d402687d906e6025c3a488530e66047402c4349804a082400582550fb20dcc41a804d012e1d2c42a878d02ae04143a6884503b2106c0aa81690eb60d240cf8571098615dc3a28d3d1a3a0464080474582d6134468b45778016009410482550c26134467c8d750aee35c2309cd4319e234fc2bbd0590ac706fc2b144d1809a0474080441b82da35d46b881bf0506097a1a4c1050fb220d40058025041209540268373012e01dc0ab81d902aa05a43a588550f1a1c6c1b786ff0d321bf437986a703460d240b5816d09a202dc1ba841b075e15dc25c83b70856008c22a81bb20b2005413c839104be36f22bbc0b70d321aa417b80f689a31bd46998d370afa2f3220dc6990d5202dc09c837505ee03c21d7c6f3084e021468685311a250dd601282090fb20dcc41a810500160954023803f1a02199c6844349804a08243ec837306de20d4082800b04aa1bcc6c48d751b0e199c3c88d7d068f0e5421541d9804a070c11e8221016b17cc1674077801600941048255106a01343ec8373012e1d3c41b880f0e9a21143ad874b10aa1f543b286eb0dea01dc69c83751b8e33146de8391075a35d442181d90126370c29884210ad62f2c0ae856d0c2615dc1a48347016a13447f641d987221d2c42a87d50e361d2442987c50e6620d4082800b004a082412a804d02d205ac87b8d251b1a00fc0158745010a36e4216841b075e016c0aa81d900290dd63ec80771a72002c012820904aa20d40268373012e1d2c42a878d069635b412f827906e935b63ec800b004a082412a8835009a0dcc04b874910a61ccc08280030ace3166114805a86eb0dd43ec80771a720d2c51fc00b004a082412a8835009a1f641b980970e9621543b2874910a61ccc08282c9045208f402d8001004e00ac0ad8d71147e33f2333c04d012e1d3442287cb0e9621543c6874910a61ccc016838d07ae016c2e98229044206ec876825e86eb1f6403b8d390696002c012820904aa20d40268373012e1d2c42a87d50f1a1d940c8819506ea35146f68d531c1e38041c780b30c2e056c131841d02d209e421680730112344a1bac19503221f6403b8d390696002c012820904aa20d40268373012e1d2c42a876506ea011c0218d45099b354c69b8d13016605c40ad4375832a06443ec80771a720d2c00580250412095441a804d06e6025c3a588550f1a13340dd826506ea0d2c6a244cd832a06443ec80771a720d2c6a287d900ee34e41a5800b004a082412a8835009a0dcc04b874b10aa1d942668023015a056c0b487450e9a21143ad87d50f1a35b47008d1307223642266c7d900ee34e400580250412095441a804d06e6025c3a688450eb61d2c42a87d50f1a1d941e986a50de61bd4353801b07160e94266834b18b235b433381951b51199e1a586f30dea199c0cf8da98e7e3802333c34b0de61bd4333873f1a99199e1a5800b004a082412a804d012e1d34422875b0e9621543ea878d0eca02cc0ad81690e8a199c67c8d811b23185c13180730839199e02686669adb01347078195033e36243338d5498b30d2c62c81911a8b1a9c2af869d07a613a437a8bcb178a14c42698d4c9a730094104800b16df2dbc86d8d6e98b30dbc62c81690e8a34e40b687911b1134e66868d150a62349e30b842098b30d2c37f86f502b6003c12f8279132643740c444cd8d4a0f4c03b86a7074a006c00580250412095441a804d0fb20dcc04b874f106e203c3a688450eb61bac37986f51b8e35746628dbd075a35d4421844b010a05a40498dc30a62322c2b6856b1796184c2664093801600941048d5d009a024a421c025041235d40058d5d009a1bfc680818902da1cf46e18093833e350c08e908f06e2024a39ec531137d0eb60c881951a86370c26985310ad90dce156912a80ef20d43ec800b004a082412a804d0de61034213842b0882419421680771b8e36e415a820b012d01de1c5801b003e008441a800b004a082412a804d055a025c03b820b1ac634241a5802706e642c40c88d7c86e7157c1e9869d0dea1a9c274909f1a91082e3a688450f961d24429873307160084026802d00b60f5c114820a80ef002c012820904aa20d402682ad012e1d3442287cb0e92214c3998077032a37b41b9802d0ba6016c114822080ef002c012820904aa20d402682ad012e1d2442987c50e661cf437f8189108635f467c802d075a01dc02c84a121a604540794843855a20d40058025041209540268843033e35b46f68c591a25) (q (ReplayFast.packedGroup 6 0x162223c2ff0dd633346f3830f0f5e186418543af9a2e33c487b861286eb05a46bf816b02da34b468590f720b2158c6cb41a3801600941048255009a025c3a688450eb635d46a1811d2126423a094c043020a002c012820904aa013437a80b1069204a40d187d9022e0abc04b874d108a1d6c1ba8d5309b6361a1bac375004a082402180b1001604a40d187d9022e0abc082834904aa1bcc2988447202e36041d78d4c888f010c0058025041209546bf8d4b075f047482e4375801600941048255020a010c1a4804d016204a40d187d9022e0abc04b874b10aa1e34379816902ae0ebc1ba8df6875f055c0b4800b004a082412a810500860d2402680b10252068c3ec8117055e025c3a688450eb61f2c3a588550f1a1bcc29883af202e36046a6816b02da34bc68690f720b209e43e243af8a6205540ab86ff0df61bd46bf8d4b1be213440b690bd0ac211bc2d18bcc82530094082804306920824058800b04aa01340ce815306960ab404b81290e9621543b2878d02b60004007825f04f2002c012820904aa013404b874910a61ccc0828c5905910d263798349211637dc893872086931bcc32a872b0cd637dc22f8df2825305a40128209008602c40ce8153055a0d2c0058255009a1bcc04b87490e96214c42a87e30f1a04a41a48df71c1e0dd66c3901702d605b47008d371a26185c82c827904c50d260a986f30a620c3c1c08d7f202e1e42187c6f320a904a60218105004a1bcc32a872b0cb619ac6fb8d7f025237ca0a9c6f31bba379480b85311bbd02c686785311b85010e00580250412095402687d9106a010c6b78d5d06920abc04b40778c2e377a021c30f02a61bd45e5830f02a6111c021804d00ee02c40d081250fd2351a058c30f088e20d43ec800b004a082412a804d0346045c0588097055e15b4105c0b31a8502c603b830f016202cc1054077861e111c41a87d902aa01dc0d0856d06e90c3e22380430fb20f4c01282090d3a1bcc35381a50326065426a8db71bce0c3c6a384e909a6377c30b853118a1054e0a98447008620d43ec800b004a082412a804d0cce1c7404b864707a61a7435384e903460ebc08b471d888e002c012820904aa01343a4874b10a62154399876502ba00040598d3d025e0162333c153088e010c41a87d9001600941048255009a056405880970ada191e0d085779b6e0abc6f3456d804a0824005804d0de6068c08b82af1aea350c6e184d30a6213446de875d085620dc1c587cd07a902c602187490e9a214c42287750eb602c42af81a1024a0ae612e811d05721342058c74d108a1d6c22380430016013437a81a30162082c26dc11d099b1da4847420b888e20d401286f31aa614c46a6842b04160e546a44447808620d43ec800b004a082412a804d01f6067412e8db71bce0abc04b874b10aa1f54187871d1bbd0c3e00580250412095441a804d00861f646f38db7055e025c379842b04160e546ed415380861f641e9800b004a082412a804d0d3a1bcc353815702a6111c0d281910326065426a8d4709d236dc6f384d3055e314430b830e888f01dc0d087d900ee045c0ce83d3004a082434e86a709d20dd41d7c2af075b350c6e184d318a90dd603b819d020a00940b48043106a002c1048255009a025c3a4874d10a62114399875b016205b408c84d109a6344c87b8d9f04c308e47054119809a33c409790f70c8e34fa058c04d09aa34f426984da80ef05a402188350fb204140058025041209540268db71bce35ec157816b02da025c6948d070e9643dc82c88551b2609e438d878d04c1010e41a87d9020a002c012820904aa01341b78373012e1d2c3a6874f10aa211441b87650f1a1f2c4078349023206440ca807700860dd40ad8577001e02c4059825f1a2e09e4223808d1a7e0a0c6784375832a06440128209009a1bcc1a583ad1a86370c6de84d308560e2c1ea40778dea2f2c1a58d431b86134c2b6404382d2002c012820904aa20d402687d906e6025c1a48119032a064403b874f106e1ed43a688450f961d2c42a878d0eca04140ab857706ea0ebc33384cd008609e412f87c5037e34fa021c6ff0dfa1bcc04180890036010c3a2c42b089d1336353869d07a613a437a84cd213e33c2333c20906e608f482982ff06ed0ebe353869d07a613a437a807102e2133484f8d1686eb0094005820904aa041441a87d906e6013404b8349023206440ca85770cce01dc3a688450f961d2c42a878d06de1bfc37e86f3088e1d141ba8613075e1f1413c90591a120d1c22a47c580160094104825504be098c0df8da11b3e185c8604745804a04143ec836f0016082412a8835009a0dcc04b83490232064422386fd00e20a7c12282c88aef1a9c34e83d309d21bd46a1909f1b85111e354869d083708f418e9052869320d43ec802500161bcc69c842b04160e546b1411980ee002c012820904aa20d402687d906e6025c3a78837101e1d34422875b02320d246df8d750836024c6e1857d0ad50d2608c800b004a082412a8835009a1f641b980970e9621543c6876506960d240ad441b823201dc00580250412095441a804d0fb20dcc04b874d108a1d6c3a488530fc61bcc6df8d750126370c298857d1b7a11e40ecc42d084d046600580250412095441a804d0fb20dcc04b874b10aa1e343b2810502d204640ec90d30836) (ReplayFast.packedGroup 6 0x29404c80a3004a0824049810502320d2c0ac811d0a6201646ea415982b2344c8328e0682b31bd484f411d9a8a380202cc0250412001404c80a500860654049819302320d2c0c8810501661f64047800b04aa0e442988e0f1a26185c02c8d9f047a43ea08ccde51bc2341c2988212820b0c3c67890651a9d024e6e18d011b7e14c48328dbc811319ac6818dd520ca315a021c005014a02640508025041201543798d7519f2360c8328d810086362430b80931afe02241b7819d09aa34f42988123120a0fbc0a64089800a028404c8cf9014a360c8328d81004a08246ba80431b12185c37986f51af602241a5838f178e35f4208844b1769024e00280a1013233e40528d8320ca360401282091aea010c6c486170d3a1bcc35383d3072202241b7819d0342135469e84e90a6241d2044c0050142026467c80a51b0641946c08025041235d40218d890c2e028c6bb808f00160954354869d1af61e441a58d87033e34f40598059083635c202cc04d005606fc3c982648087001405086f30bb61952002c02500161bcc02180051aca405c3958d38800b010c082800b004a082412a804d011200140c88193032a0ae41a480970e961d3c42a88370eca1e343ea880f01261cac02c815d0232082a02cc6f30126405c08e8059034602cc0b0834b0fa6377a02ccd5500b2379a08ec6eb0de633146db90cf1a86370c6e380b302c2322c1b084ce8127352c6dd8ddd00b302cc1a58160800b0224021800b004a082412a804d0de61bd402c81a1033e0ae43ec8005081e405c04981190eca21543a58159012d04660ae815f01660d2c6a34093804a010c0d082b90016082412a804d02de024c04b40058fb201640d0808900861bcc37a8119000a047480b815984be439a08ecdf91afe0c24230816d2179001608c87d9004a010c02c81a10572067c04481050016082412a804d0de6025c3a4874b10a6215439987650f1a1f540ad8159202e068c0598161069635ec6ef811d000a349a0d1cd471a9a1ca469341599bba0d2c1ba41198fb20094021805903420ae40cf820902de068a02cc0890086002c012820904aa013437a87d900b20ae40ce8117055e35d46a19085023a04640ae8767108a1d6c2664119804a082402c87d900860ae408b82af1aea06746a1811d020a013437a816902da340487b8d8d005608e402b873310a61d5c26640598fb20094082804306920224005820904aa013437980970e9621543b287d502b2067408b805902ba00440598d4b1a86405c6938d4c80b31bcc20f9017020a0ddc00580250412095402680970e9621543ea874910a61ccc04481191a7a360409180591a4d0466379901702d2002c012820904aa013404b874b10aa1f543a488530e660224082816d0232047402c8d271a1a43dc1308d9880b30134002c00500b1107e0b48043020a002c012820904aa35fc6a5816d1a1643dc1308d9686ef05a40058025041209546ba8d4302da340487b82611b1905663a78837101e1d2c42a87d50f1a1d9412a86f302b2057c0ae801106ee0d2c6ee8de7202e349c6ef43778e9e20dc4078dbb1aea370c2b5857d0af6348a1b9c3ef1b810566379816902b2056c1858ddd1af6405c0b5816d1bbe34a46838617007e107c216808486171bd412fc34b1795056e6c48de720b60d2c13c8161001e097a0accd751b8606ac2b541298ea6025a044c043020a002c012820904aa013437980890322064c0ca8153057202c41a4834b012e1d2c3a78855106e1d943da812902b2405c0ec830f061602cc0ad430b86961bac2a183111c02332c2978ffd06ee18541b3830a86230d2c37986f50e7d0c3e6a985311a9907667078531061d056610480b10696352c18183768253002c012820904aa010c04481930572013408281950692025c3a488530fc61bcc32a872b0cb619ac6fb8df30a6211ec0ec8df08113010c01286f3025206840cf8089057205641b9840f202e1cac873834b09a2111c18844d19aaa119c6a64447809a1fa2207c19f0342010c0058025041209540268d7f1a96103c059811d0c990dce1048dbb0e5605ba15cc2b9055a0abc6ee872b1bcd0ae61048db71b761cac1b94159811204a40cf81a10086002c012820904aa013437980970e9621543b2878d081e405c395809302b2056c00780b304ca1d8c6aa415982520224049874d108a1d6c3a488530eea06842af815906960ae46bd40938e9a21143ad81a1004a08246db80931ae9103e6a58dbb1bba02cc87940898252067c04487d9081e0c461888d88881f0094104804302de02540ab8169020a002c12a804d02d605b4207846108ce42f46a68d2f1a1a047487b90591b3209e401581bf04be1e3c422873700b1103e0b6809502aa055c37986f5061e416c68a845b082e103c13c82971c122ed41318da121061e3c1d7c8450e3d05be86784671b8d022609481a1004a08243ec8089024b0dcc2bb4089825206840cf87d902ae05a40218105001600941048255009a1bcc04b87490e961d344298855108a1ccc3b2878d0faa1d6c0d18375202e05bc6c481251b021ca430b841d04c610b40398279011233e20b7c1550a86055c0b4819f0342010c082800b004a082412a804d0dd605bc0b5816d075e0474268908f091e111c26d86150c2e377c665830a89b7047400580250412095402682650006))))) (q (q (q (ReplayFast.packedGroup 6 0x4620afc6f30dea2d445a5861703b1046600286ff1ff233ac66a830b19b6441c0c4840f199d02c60cf81910eee04741e986ff0dfa43fc058910708aa062408c815e81631c7c058415f8e2e057c0ab898281631bec37f85a31b7e35d40588dc30afa31ea0afc6f30dea2d445a58415168d047603590970eee0c2410a811d1bbe369c0ae8ddd0ef60e442ea815f1a8e02cc0b786171b6e0d246c28d93005e005438d88550e961f2404b83dd013613520b7c15f1a8e1aa434e83231b4e1ddc0ae8ddd0baa1a942f386f3217d057e6d3877702ba37742ea869d0d4a179c37f80fb032209746bd8531099e185c6db8349220e05b40c489b6823b1a743bb86a50bce1aa40af8dad1c0642dc10587771c0642dc34e86a50bce1bfc0c8811d190e0d2c0ab8dbd139e441c0c4415f82be1ddc34e86a50bce425c03586ff0d521bcc37a830f064605bc0ca83730ac6094c6c2910704e609dc0c48279037615b43268dab1a8235cc1ba8d8b072202cc0b6802f013600541d780748c9b0014186840719a115b6002856d080e33622b6c407000a33846678cd50baa05b44be4563880e097a1b9c00520f105be0af877702dd0c3e0af8777033e05be203837282bf1a743bb86a50bce1aa40af8dad1c0642dc0b7820b8646158a0b7cdfb0dfe1bec0c8819f1b02168c700857d1931057e3bb82150d3a1a942f386a90e860c8c0b78195041601c4883830f0ada057c188837482bf0c340af834b1a8515b637986f50ada084e1a5821284bf001466d834b04bd0c3e00286ff0dfa1bcc37a8ced1b663554885830d16a21cfc5a5420b8d3a1a942f38309212e1bfc37e84550312082c1878daf19fe35cc218816d13410c3e37e86ff08aa1da43b3875c84171bd46d98d551c123454105830d08620d2c5a3416f8d521a743a183230eee1a942f390970dfe1bf437986f502de1934883827304ee1154187827903761d0418187628e871ddc10a8309212e01ac354869d0322067c38f864d1b0a0c6c38b85311b3e381c6c391070eea344a326c64d1b85082e0358e0904161d0c6c487758862027c01790b08ea70014676846719b201443a947698dfa1bfc22a830d1a9e33c46a584310baa302a3b1d10704a61d743b383750ec636ba3aec6f30eba2e223b3c5d51be6342c3b1c43116c51d765d2841516bd1d060358d551c12082c3a18df901661d021b9c69d0d4a179c0028cd919da33847fc83728e830e440178431013e01e400a83af875e1d02187c6fd0dfe11541878d4f19e210c45fc4753800a33646728cd7199e0ac40178431013e1cde857807882a7001466f83d302a61cda3a7c30b0a620c3c1868db082bf1bcc37a830d1a9635542bb815e8e7f10545a38401089d097e00286f30dea3364668825f19d905be1a586a90d3a0c8c38b853102de383a39ec0b1172115b6352869d1b76179c2b68ba68e6f0fcc394cde51af61bfc37d86f30b4637842be8c768e4312142d3471f86961bcc37a873f0cd6383a0b7c61702dd1c766fd80a91b011bae6f080a91af519ae298830a8ccf001466a80a919c9194e29884cc8c9b1a9434e8dbb0bce15b45e146478152101c6df4619826e019a26dc4db055a0aac6d344db89b636da08cc2ff0e2e046429883011b611856231872b1bb9184e32e847a8aef15dc6aa45db9b9a36d430b8dd88ad71a7435283d30bce15b42b545778c2e350a2b1c5631a9915b66e385d51b4515ae6d18d430ac70c345d344db8562368a268d07b0e65133e6d3815d0d4a1a7437985e71bba175464144cda1fe1c5a225c3911a4d111e37985dd0ca5107e23786ff0df606942be85a318f5106e155905e88231bcc877440f82da1cf215cc6f305710eb63e4837790aa1f521bacda3220e33fa1b9c5d5190d0d2668391071b6d0ae62e9865284cb025c848810084c314242d3425f861a084e30b8b508417371c8838d14834711f412b83d482df36c470786a50d3a1bcc37a8df70bce057e2ea8bd282bb045c6f3415b804e01e20acc37f1b99047670186a50d3a1bd42f390b717a904661808dac820b025c3a488530fc611ea044c3831b0101662f9865880871bd4379802584ee002e010842a800b1bcc00580050146026405280251abe33cc6b4906521de34e2012c005014a026405180250de61bd40218193032a016485e80890126041408c8de51c02383c1a58b968233022437a8bcb020a009400280a3014a01640498089013242f402181950326064434e86f30d4e0d2c6a38de71bbe185c08c84e32172378a08cc043032600140528059020a0d2c6f083ef1bb904160128005014a01640448043032a06441048dbb1a86370c6df810518aa13241b94105804a001405280590412010c0ca81911b7e36ec34e86a707de138a049c6f30caa1cac6e5866b1be502260028099014a016485e8043032a064c0c8802504121a7437a86a702a602c4082834b0112380404984e31bfe13245e2409380b2001404c80a5217a02246fd83ef1be1022602c8043032a009400280a30132029404481d9041202c40c9815303221aa434e86172085022637986550e5602246f94059808606540c98191000a029404c802504121bd43ec80590126097c03bc6a70d3a0f4c27486f31bca351c6f38de11a0e134c832807718a1024e353869d07a613a41d640598d4e010c0ca869d03220f4c2748193000a) (ReplayFast.packedGroup 6 0x1dc8718077016208242238b6e80ef02c4002809319be091c04980b100ee02446e482091b6e377c354869d0dfa1bcc0c8831d024a057430b80891b260a6c13d823713c502260ae86fb1b92001466f86990d3a1bcc01d81c300ce088c2f98089028a3784374865d141e32ea048c00519be0824354869d0dfa090c048815f053e00dc86c80b5863a02d411240938162024c12381188127033c03b80b104121aa434e8191063a024c354869d063a04962ee82248233033c002837f19b9033e03b80b104120954354869d0dfa054c09280cf0232090c048815f04f20a7c01b90d900ce045418e821f037641ac3c788450eb6068c0ec8d4d223a095e027908e8347355402785e482bf090c1644119800a338c1888cec819f01dc0588209000a1a64354869d0dea336c12180911b1a046401b90d900ce350c08a813f009e02cc849908f05ee0c74692875700660bc44298ad315b61d540ab80ce823302c403b80050412336c04882430dfa04620a9c4470161046614f82c88123090c354869d0076414c86c831c811300142038cde80ef022403b90e4811301dc04480770232101c048411d8386080a048c0b100ee0464123809081270dfc1624091816201dc37d81190412024408e834b0126054c37f86a90d3a019c0af90f50b4e15c40cf83e3063a08920afc2090df604740a986ff0d3a1a9c03390f50b4e15c4272810d058a07641c38d8882a70474335815f1ba9024e37f86fd0de61bd401c80370f0600f486984571316263c20a89848123024405840778162001403b8cdf04ba01dc6ef80b1041236dc049815d0c2e001466f8d7b0dfe1bec37e86f31bc210242008de30b4e113c6ed8581085e2fea03bc0b1000a054c671825d00ee054c12f800519c602c412180931c0608246de812504aa05846fd871d08c2025c12b81a284bf013c0cf8d4c8347090c3a588550f1a097a0a9c0930162054c0d1826304ba0c448338d8884c708243238d74834702c4049815304ba068a12fd0ed20d5097633a8160834702c4104825500ee024c0a9812503460d2c0b0825d07ee1bcc37a8309012e014c43b86171bf10976121874b10aa1e34164827920d6095e0dd85f30441084e1f184e4834708240928dc71b7e119c0d183f71b75068e0298391012e1d243a68853108a1f8c3e581610cb6068a0b0c243059d054e104800519da0c4466d40938162001437984110e56195432c865b0ba6024c66f8ddf1af618546f086eb1bba014c1c883d70f8e214c3f1847d08f616042178de307fe376a049c0b10de601dc32c85d30caa196c3958411041209540498dbd1bf61c746f882ad00a6117404b87490e9a214c42287e30f9611f412b83da812702c437980770cb2174c32a865b0e5610441048255027a090c0a982c904f2084c156825d02c2024c6c18d7f013e0e4467c83d721f61f246b88855037e1e348354093855a09e4208872b02a61bcc32c85d3056e02a404d809304be0e440df906b0f2a1f441eb416186960ab413c81530cb6025c3a4874b10a621543f187650f1a098c835800f000606fc0b084150e6e11ec12fcd9b052e343a12ec72b009e014c0cf8d4a8427054c1048d751b7e36ec054805307220f5c3e388530fc611f423d8581085e37041ff8db88417082c6c1809f19f1082e054809b1a1d054e231845b1be504f60028cdb0cce339467082ad08b6014c1c890aa80ef02c41048255000a1a7437986a70416337c6ef8db71af6379412184650a62084c0ae81250c2e21f4394815308de377422587d510aa1d2c04b809b1a0e01dc01b8067027a378c26f84c718a9084e6f28d7b0822107c6f0420b8416083e1c08d80841702c4104912d0a620c2c0ac416f870236220acc3811ae902c60ac80b121c50566058815902de06540028cdf1b92369c20382311bca0a94028806b1bc209743a688450f0a06446a383050ef6083a0b7c159016243920acc16f032a02c40ac80b1041505be05880890162097c37986f502de157c0cf821304e60c3c1a4837f1aed0d261c186a90d3a0c8c38b85330dea3694663911106fa1ebc7f98b530e2e055c4c1808116c5084e354869d06461bcc37a82c5070635cc6ba8d891a7a0c3410942c58bb61eba115c22b05890c3e37e86f30dea41fc139420b86fe082a044c0891b99097e37990d084bb02ac22f809682df02c4105816f0999082e3298dd482df14c40afc3831b0d0466002811919b904766618db482330e0c66a40b1800a1aa434e86f30dea1a9c0588d611ace334c6ad806f00a20ac408c8b6f1ade3614883827308ce35646798279005e047439b809f013635a41f48d570abe064420283231a7635ac271830d09922e0a08ec00519a610cc2188d6307f635a208cc2b713a502c6058800519be0fdc08e40b1823a001405883f719c502c63bb8215023a1bfc354869d01620c8c08c819502de3614883818902be0fcc03580050de633646688ced19aa335c6678051061a119c017816d013625fc858841512ed057e37a86f302de09cc13c91071b0a1ddc0af811c82df1aa434e80b106461ddc0b7811c83b3185c3d7416f87ee097a08cc6a90d3a02c41918777023a0f4c37986f502323614883827304f2057c1f9800519b233447fc830d1721057e03583f70ea5046608c834b0e9e057a08ccda31a860c3439e40b1823a06440cf80b107e6)) (q (ReplayFast.packedGroup 6 0x12ac1ee88510dc51d0681687b08e7f20542c1473d8db6043428384e28e6f0ffc1a4472ba05a12aa394c3a709751c9e07582428e4b16d42d980228e470dcc42b471f89f212ac25480c5074e063422c81a508de162234bc6970e191a6629f86988e3b03340bc471ba1861daa38cc26b05ed1c5e87886e28df303b410646eb909620ba21dc473087505de0d581768dd316b429b4699891a133a34ac42708560e547ff46778f421f2233ac3d709a2016a339c6c10d7a0812338c5b70429027604e8433006215da336c555031919ae72f84371e3d199e01b80848ca718fc22b45a58a42167e2d287050b3d193e04f8031086e01e205ac5bf01691936326845f08d23eb2326cfbf08ba3eba1cec39f073a1ac2323c553089d18b616d820a8c5718c41564629802e019a313c6770ce21c32312c5570e191886171835a8c3f083c10240f981e603e405d820a8c3b195c32a85b70559186e2818495039d18661c683d48c2b18b415645e58ce619b438645db81ae07ac01145d1871a0f5a2e6c4130691172e318870c817f007405f820f040d0c2e182830b20e2095a1ccc63305390e5e1cc83970d61172609f909886430f4c191431986321a8c19045c7a14e0f5a2bbc0690e6d15b602390028ad7014c38c44e781c6139a0adc06902b5158e86d864e80b7013402d4057809a015a02ec04d00b914e6376861e8a6f1bb431045358dda1872299c6ed0c35136e3778534883b1ad42e5407980d201e21ecc05307b10f5e02983d680eb01a403a43db80de10721eac05307a9085e02983da80a3014410b421180a20842080c04f0201040e027810289ab11cc7e842f38d720bca257c6b7095d12b635b84ac89571adc255442180de10821a6c6f10699133e3778538899b1bbc29b44c18dde30ca1a7c6f1069d12a635b84a8897f0d947e644bd8d6a173225dc6b50b8d12e635a85c888fb2134414444b909a1fe2223c84d10410c4642d8310883f216c3ee441b90b61e6220cc85b0ed9105e42287aa88271f0c3e044118f861eca207c7c30f5110163e1879e87ff1f0c3b943fb903620621f9c81b10110fa640d87fa87bb206c3f943d390361f821d7c81b0ee10e0e41f883086fb20fc3ef4375907e208a186c86506190dce432882a86b320443c042d9906e0b621abc8370ffd0d5641b87ac869721543bf434990c61be2191c8610df10c4642c86f8861f217c37c430d90821a5216cc7a305b1005639180148617014420d40ff809e03fa184c03700cd0bf63778fdc85f7156481c42f98d820bea17bc6f30c4d0b1637a835685731afc25d42ad8de618a2131c6bd0ba1097e35f84c084bb1afc25e42558d7e12e2121c6bf097d08de379862a842b1bcc312420f8d820be2106c6c105f9082e36082f683b31bd41ac41bb8dea0d520d1c6c1202100160028cec82df0014675415f800a33a20aec00519c905660028ce082a7001466e4143800a336a09ec00519b104c60028cd4824b00146674119800a334a067c00519bd02d62de802281631c5438640af907e1e72056c63f089d025e29e8fee81270c14106409187620e92044c7b70fb501de01d9018806700e430c402f8902113a000c077031e0004872800106fe1c92000c07702a20014000803304521fac1218cdf031e00ba019c00100ee065c354869d016900be0008209000a338c66d802f0c2e33b2017c06f04121bcc395841110f604f2000c077031e0002007c6f30dea09da000c077000a000466f8ddf049e001466f80b11af6369c0a88cc9032e1aa434e83230dfe1a6437d86f30dea1a9c033800f220e09dc00e8167033606346f281431bc61ba42d084e3060a3f3c2bd8b9a801f001466f80b100ce045403781511992369c0cb80910d521a74191904909b636dc30b815d08223784375845b012e1d34422875b0f0a0c1400780fe800301dc0a881970d521a7419190490dfe1a6437986f5005e02c4000824905ee00cc8838277003a059c0c680af0dfe1bf422a820f01121c5a019c077032e1aa434e8323005e00040498249045202b401940af80ca1bfc34c86a707f603d420284b8815b0544824819707e6083c057861702dd000603b81970d521a74191802f0162024c10a81512092019c08a80ad20d2441c13c82cf080e196c000820e815b01dc0cb86a90d3a0c8c04981512092065c16780cf090202b2058c0390161033e01781512092065c37f86fd0802113c056c0ad041d02c637f86f5026102be2b58dba815b1c5c2bb841516c60c346d186171b65024e03b81970d521a74191802f049e4422019c077032e1aa434e832309b6083c35286a903aa1c5c0cb809102a2412437f86fd00de105c20c841502b2104c1818b6308aa113c86f8037015e070482f878910221c9c04983b1004602b400a811f1a3a00cc6b840af870235ca049c7510ebe025c07f80af1a3a02a46994089882a104c1818b62800301bc10587170122105c20a8413012e02243a4800110a61cdc3f1847b1a1d024602780511a81022604b87490e9a214c42287e30eb611ec07f830d1b5d003e02886f3001e21ec10b402f82a241240cb800519b2338c66a8cd100a20ac4037830d011233b4233861719b641a46c2910704f2335c667809b005e1cdc20a8b90811301bc02880050de61bd42088ce50cce116c04b874d108a1e1415c82170376070413b8cda80ef) (q (ReplayFast.packedGroup 6 0xd9c3c84d5396660cb456f4d4f866a32c26a6c33114b5352e1b3896e96fb0c945be4d498d661adc5834d47866a326a6a2cb2712ca2cac35a85ad06ce1d726a1c33519251d76376875c9a830c3c1c1887b167534fe0d585969a7b0cd46234d3b9a462cd2375c6eb136d34e66918a2b066e30ea69bc68106211e3e3c784b89a6b0d8c6914d338c1a0812698c36306ce257a57fcaff160634be35a8d228feb03343fa4175819a05d23c8c96d065a25620bac1ab0b121e440ba4d2d819a06ac695ce8706fe3a22571c32d15c534a6572832d1681349e33c85e90cb123a627988e88feb12bc3fa83ff1a4b06ac0ba4d238dda16b43ae4d1b819a05e469a8d310afa346a432c33513910a9e19a89d0845703340d58e8d1d1e39f47438e851d063a2422f804f054e02ac11541798d6e0dac066817880b3016433c47df89d621942bc85810fbe129c747486590ca3e942bd8f209a3b13e42768b1492b70d9c1ae895a9a2f0cb457449f9867a27e229cc6ed0a7134563768b3e90cb129c74c857b1d191c1e2a688648bb707d42ed4093846a024a05fc0b7017d15ae383856a869b141c1a64cd586c23352411c53f104528fe19f8a3e931f1afc4c7422f805608ba3a8c5510ea130ce2ad8c328f3b15143ce415b8132056a021c06b00de359c03680431ab9344e37a8167003e1bcc21581990001343e16e81ba8a171c4428540038baa000a686c68f099d342e30682009a1311cc2c1487f8dde21fa683c363061d340e0f1828a9a0320042674cff85823f941444cf985c60c6a679c1e1097133c6281825499df191443d882d10721982676c51109c133ae0ef879e99d3070c111423d8d5e0c7a108c2dd0589070611e90528007000c108405183820142672c04501ed1ea61ae87a899c70eac3e54ce1866a25ba66fc5510571337636586c7197123ae4758543111530163cf84b90b5a3012124c249059d30261ad828f2039015e62183ab1811009e013805699b7218c3304cd995760eac5504cd7838a080a66ac5432089334e35883970b7716ec0114cd191be233c193892a80eb072c1384057813201d402b40a1825e028402b4ccf8c6216f42118214999b13c427a84f71869332e1b182d51fd92dbe2ea8b6e9993156c0c64cc78aae090a3e1c53f091a12a22cbc7c30b1116462c885970e1933163558242869b1b6c1a64cc39c7e10cc70a48218a7e2082004c7cd2152404c856800902013166355869f09c9315e3608ff498a316ac25d4777892a155c3bb4c338c7e020422c467583c612f2009c5450b09000e00980030ce92fee399907b07a92f4e24584a8978f049c70f4bc3823e38625dace1f0236386a5d2c12f025a048c73e4b97851e0b22409c63d03f61fde3c2820a8ce71fdc40945fd8bfa08122b5c673053d08462b58210971309dc17182c496df0acc1084885912a0cd44424b51872a10925a5c1cd043d2d1e24d8ad387461ac2028c2ab00a128fe19d833313f9283e18783830a65278e1c1880693a7212440f84ba90cb01cc1b68864936f1b14371498f892a261e36d86b092ff14640e7497d8b5a12ea499c5550b45129634784a50839241641c866490fb1b6c26f44d585c2036c17c43218a8e0c8426a487b8c8a16bc29948778c7e020414e486582f640bc2564863888e20ea42cc56110b1218636685af1fd9217e2d586b51fd9216e42d8e4d085e392242dc43108663b0a42cc0fd1d4a04bc71248558f861612429c50f0f05213628f90308a17142c3c1484588fe169a421c3dd0951210620a8fd288ab156c22a483f8a360ae241ec157069d20de070818a906b01940a64831818a062a415c6d7042505e61a483ff02f120a62d684b8904713ec410c48d0955206e013805690330c3c397865e902320f4187480f861e0dd425d4723870614d20e9c7230a6905ce378835f03a505ae0b9816b1d1205c472d417382e63b5a404ceeb1e3205b4736472b8e5621723ffc7ef09511fee35986e310921fe640f83110d1212e20b9ce8102e6393a0b5c16b02da391a3f9c1cb04411fae0e1823d04410d36086849504aa0fb427241d384b6215c861834c83a307440e986b08fd31ac40e9835a8fc73f4c27985610843200c40a8584875b0eb4210422f845e06f40f347e181c608323efc7df0af2160479247df9f5215f479147dd8522021a3edc28f038a09ba3ecc01f0f66192407947d58076019a3e9c3df00451f2e2d6841c8f8f1cbc42747c58c2e0f6a03ad0cb00e91f0e1fd83228f8318c417b47b7889a021c31c848684cb013c13247b58092008a3d9c5b90db21ac23d8c2630c7618f404547af8ab602040c647ab8f561eb61ae836315d91eae36a86a30f32082c1ae836712e20d944a381f1065224ca3d4c367130d1e8e1818eaa8f3f16ac25c479d891613b4255479981be083a3cac6a3041d1e4e2a882548f23106440a478f888e20ba3c6c70f0e191e26187872f0cc91e1635682628f071b4c81847818fda207c25d868f09511dfe0fd82f88ef70b7410747778792090a29cc85706e614e23bac1f705f11dce08687718db613a23b6c2db0e991da636d831c8ecf0f0c3b2c49504b91d8e1e1825e8e431c4c390475f80ca053a3aec30f0eb70e0c29b4757892a0ae23aac2db05f11d4e42486e28ea3145412a474f8792098a3a6c6db021a0c723a5c1fb03451d26135835a8e87) (ReplayFast.packedGroup 6 0x1afc37a870d0e2615da3aec9b10d720d8c3ae49b1966626c43ae496796662bfc4b345778dea155c3c6840d0aee1bd42ab896b8f1a18341a94577965625ac0d5861b0aed35ce00d842a9ae3155c1e587269adf20bc223897c96671acc35a8b329adb155c1de81cf0486146c078405980b2009239fc8030e7d35ae19e89ec9ac30cc45304d5d936e2cea6a6cb3f066a35326abc01b0409353665f860b1a99016669380589aab0ccc4954d53994e17e46a3c33114a134e635c8d389a871a4c2674d278ab602046934d418d761c443864d3d90020d8c42b4d3b8936008a69ac6b91a6a32c269ccd3518fd34ce0a886988fbf094c69c8b3f164a2c242068d330a6e16bc3ef4d278856007c00d81631a4d34e6129840d167e2c9469c8d33161134e629b85ad166934ce040855b081a20cc1f9869902a210ac00f801b1a4d34c61968ad69a5b0cb456d4d27831606240d880f48e3f094c59f8b090ab61c7c24187130eb71d6c619471f8ab61bd43c68081081a2c942468b450ab62cd459885ad0a6e20bc419902d0e3d343635e80810ab60d4263bc55b109221443f6871f87f61c7a4adc36312b5016602c802498331b4c26f45d7845a175a4f1c4ad0cff0f74412467d983219f433f853713c6133a60cc8570eba2004686405980b22e261b18d4a96fb0d9c4b44b4786ce258a3efc5ed167514e61b189b080b314e402c87df16370cd46274b0d893a008a52cc50d09bd1f7e02c85390fbe0cd435c8253081a32fc376885d0eba2764813902d0b521a3c34880cd14b12c0e355869f09bd016620680590a721f7c6a48d15167e2d0c2f68d4094b30bcc25681d7074e098a516cfd320561e724fac32d15b926e62b08854936b0b8c5d449b385c62b8a3efc53904a6103449e8d610fbd26c61b3896c927b356c59f492f89d6137a432cb470855211e347875c8dd71bac43d47e38e6e05ea3d8c3dd09591e462d5880e8e3b16bc3ae453980b21e4429c84450c0610ac00d82670c1e08142b382a08a731c14215839508b2405c32a842b0746103413383a1072a006c03882930f6214e2372c379063914e638886bb0dea094c37386e509be1ac417187e30c1e087c2f385390e391f8e3078b3f193a0d8c3f18a2d019a06ac5be879d205e05ea3c8c0590d761bd438684490c1e1e4229cc6b906c614e23fac331064a284a3f1c33112791e46215801b04ce180c10282cf05411c7638e8b350d6e1e423efcd49166a1e466a58d228ed71274358475b87fa1672384c48d0d3240ac25445fd866a328a115c9f3067a2cba0bacb2512de2c5c3b58b4480b3094c206842b07460e5402c8175051e0b1c131860904561ae438483790bf91c2635c826704a610345c485fd8bfa0d4a115c253081a08aa2fec3631a460c941988a0a88870fcc7e9417588560e541d186f502ea1af4131829306a2110c58d43518bca11620bac2670856006c6998174854f120422c41758dea099c215801b02ea01641d0901704a610341508071088a11243fa82a7034a064c0c882c517121a8c27485fd0d720d441b18d231a861ae469187df184a30ec3f18c1886a334f46a3875b0e110a9e206842b003e006c07b80590dea099c0ba82a1088a11243fa8253054e0de41a886b91ab60d8c6ae4351967e35243c8825316190a9e13382531712211c35c82a706c6348c64a835118790a9e64e82a71891211e6a48b3f1aa6355469147f58dea1c4c2d1870d032635aa3efc6b906c6348c3ad89b513921f8c4d8475b86c603340bd876f205a1e7419a832517011c264dc89d10fc626ca2fecd490aee17f457f89648bfb15dc57f896312da1f8c4b04577963e2cac59e87e316210416055810486a70cc419a8a5886a334b443242a79a5a0a9a115cd4913f208ac6918b33067a27d2115c36712da0cf449741758f1a182c22485fd05410166215839507460e8437a901704a6103413c815106a60d440c7805905220a3c163822b04c6182442384810d72098c129842d08b21c24358857702ea34c469c41758aee1b0c35c801f003603dc12983631a4605d45228337192505d63ef83630cd205d44da89c90eb61a622bbc01f003603dc69e83630cd20a9c6a38175819a1f7c0d581750fea39147458e8f1d223a24741809f006a014c23482b50aed211e00f801b01ee0e541d183a1081a12046a484590e121ac43618b03161a258c4af8965108e25b2581cb03163e2cac59e88478d321f7c3adc8470dc5016602c875a963711643828d268eb71d6c2154b0d86ce34ea57fc3671a462c6c5938b330ed62c323c6c6bb0f191d6e15082670bfe1d6a3b5c1ab0fc51d6e00d8d328e3b34c457f422b89061a5202cc42b003e063c0cb835106a6054400d80f7072a0e8c1d086f504a6103413c80710526111422487b10eb6168c11580590e1e0d8c35c8d23187a1dac38e88648ed71dac4008699066a31fa2d1c7130b4508ae1b180590e021c3c3588c490cb60a9c11585df0c1a1fca115c71d04561dac63b88010d311d6e12980590e1e352459f8d571a620d9c4b189670d3216b43ad88069ad71a6c16249f993f22cf22e6c3630b9a0e22516c331145930666918c188a73348c6578ca70c8a14e26b3c1c504c5359637186c7162d358e23f851f0b3935861b186b91ab9357e1928ba097530c945d44d5d9a46353a6adc335197d355e69d8b3e9aab)))) (q (q (ReplayFast.packedGroup 6 0x150463d49df83c6277a6dbc5570c6e1afc38989b89a1b18dc1e48d0c92c30b8c4c744b5896a258238bc6b30e2d36d61b781d883cb18dc0f24db1a04e111c1798db1083905de03981769b672afc0ee8a4c98171b146054a85864a2a126d8c3a7018a090a6d7cdaf133e151c4e24daf8a9e15245fe4d919b222ffc6cbc54f138d36462a385491341362e6c58af50a9e25926c5c5470a9225725f1cc270a822f8a6b3c6b9187a055455440158c12005258dcc2d0a822f9a34dc69b04e126965b3853d16d1268e4d1853d0a8626924d1cc230a92268a00ac0151636359a6bfc32516d135ee16382a09acf00545844b8b864a2e2a636cc9b18da3f4c6444843908620926a7c48d1a9b122c6294d39834a0e2269ac36706ca250a699c54d1b2d28b64fa8b2e93f314fc2a58bee802b005431b84268fbf14fc2a58af28eb70da40f1900e802b182400a893c8d3716d46b3435386a627e22d1c3ab0ffd096606282f2804b1bd47fa40158c12009400a86bd0e2626e42a98426802b009412c8015084e154c34d85a28e3f14fc2a58bf88d3710ac34a801b0366020a0bac33f119d0056012801502ea14fc3ef4175804a1c4c213855309061d6c0ba40158e260054206896f164a155429f89b90d36109c241871f186616741ad83a709d60544384492f82a2094c1ad40258bfe0092438c48d0ffd0ea61d5878082ab0da46bf4025804a10340aa87df07521bb435b8363066a34d4129885710020c9434c8bb102a218823efc335192105561d486ed0d6e29e459a8b25168a0d946978d1710ae094c171880102a91e961b2832286fb14fc2a28b18868b14fc2a5854517d900961a2837d075205d4012833510ee0b1c6b043a98a7e151463d437d8dda1adc20683351962324460a83630a7e34bc42e8253088e34e46714345802a10344b78b35164a2d14598853f091a13e41a28af90fbe21dc16389fc868b0eac25487f106ea0df41c18ce3087a1ba40eb807104a60a7a16ccc8b195635ec37787a484b3120c2134015802a35320b4c4f9172500562a68169084e05d400a81e59a9e10aa00ac1e50a9a05a42138175002a0dac06686f5081a09646c88cb105b21aec7f142d98dda1adc80b840d1962320464a848d145a10ac42e8c67074240b4369892f095509662a6870f1a6a094c1928b471761079619a8015802a362a0aacd3306b500562a68169068a10346d7842702ea17cc1b38a790a9a1adc69182590dda215c400885d088e01b42d68b2510e22cec24686990d8a0cb47f6815510f225f416c81e5075200526d7c5ff166936b6223879e9b4b1bb46d24dab84a61ba26d4c30f10ba0dd481382f30d2212e2257c4af1049369e0f089e69b4b152c6c04da3866a26026d0c33311ed367e0d685969b371b6418f47ff8d6e1ffa6cbc545138d364e36d810d09c536461b586b70a9a35fc3048ad09b1718245a24cf980ea33e26c4c0410115361619a8b089b030eac35b832310ba348c1e98447087a0a0c6714ad387422b4a6bfc1e310f1353e010801b1a9d203e2d686ed101d35f61d584ba9af72b2c5d581e305aa0bca6bbc1e319c535d67f2828a9a9f0e8c1ca899784c618040ff4995932e353c4ca85471349353e2a4854f17bd265e2a585450a9a265a6a5c041010935164d6854f17c925ae698896b160d34c619a8d309a73075c0f0829b058e2982313c325173508ae11583350c4d349e19a8b3e9a370b8c68b44af87ba12ba5ebc33515c528861988a2093d70cf44f547a78f4e103c1ee83490d1612b23f7c7ef095d292e37a82e30f6527f619e89fe92d70c945b946278662292a2b5c325171d05e64fe832915cd05d62ff802502ea112414e829f058e05e40cc842b038e355a0bcc1bb05d235cc1024175804a05d424186270b4505d637a878d02ea2c6c5844175804a189c21583950ad6007c00d80f707421bd43c69017081a05d44b581790bf9189e0c7819303b115ae00d8021088a189c14e82c70ad505e637a878d06c62d1c22c807102f206640ce835b05a61a8c2748d4f0dda1adc2d6832307e62f5c2468fd31fda15dc63a4bd797220cb4648417986c62d1c0ec815102f21bb435b8d1b06460fcc34c8977065a26f25a3c2e306f206ea4b5c6f512d505d621583a10dea1e340129017081a2d1c0cc819d06b61a8c2748174968f34542158395081a06ec0ec869b02a2189c22c80711662352c35b834906460ffc1f9869902ee258a0bcc3350dda05e44e2417582ea2cc2507c1990375189e37a862690ff075c43c4627888a189c14e48798dda16b4433d00d0971016637685ad141d00960128d2700b221cc43c887f00d601a40bc88668883155c220825515ff125c21549b98dea1c324d8cbd713a2055c64444439ae6155c13384430102258425a8967880630ca4b0c64904aa0ae41ca875d81b2008a25ac395096a008c0b2818a8887099c6b9864908860f243a8875c90670cfc492475d8886155c3ae85ff0d7e1bd4058475d84ce35cc32485570792095435f86f50dce1c322bbc6c91705110e1338d750aee186c1338253081a2bfc4d884eb08860cd422186b90dda1d7469c85ad192627246328363035626e2221cb331a8a259c69186e906ce2d1c419844312c115de13385771aeb14544d845778aee155c35f86f50e1a1c5457fc2671ae619244bf49b19ae619240e745778aae) (ReplayFast.packedGroup 6 0x6b44954605982a0d1c5f545fd8dde215c40085590ac23f4c17e8855082a05440d28187035a038447343a3997e32f4607834708e631bc2b0858285ab1bbc35c85590dea14b41b18c15197e215c20a88011fa631d40e3c49519e1002e19a800b05da156431d8457038e0d8c2fe853d0dde408423782d503921ae4191859707f61b9c2b085590e2a0d1c1d180e1035a23fa0e3c07d039218ec2ac81c7192114a62b0873f1fa507fe02790a0838f14a41d1874f02fe071c30281fe8dcf156431d902108ae11bc2c185fd89d6095412f86ab0d5e05fc80e874e8bd71564070851b04bd11061e18c9d157e0da43768c7b00161ae42ac86f5066a328c2968ca1088236e45ff830f082a0e0c3de44418dea15642968ca1193a1bb431d81c92042115c2f583a308de194464c817f0c8a1102296c6350f1914ae1928b848a53156435585b50b661d741214441903211047e2852b1dfd1106294852d1e110e8e373825e868f12542828254864f0cd431342d58ab21af437a85e52041002e005819b054f0684814400b85da002a0e4c6bd0c760092058c6bd0dea18ec2ad80b08017002c15384268017002c19a8ad0801717f480b83a30dda1ae4005840d06d207241a382a70bd636e467742a78ab21af437a863b07921c34373844104aa097c22c817f1009072600583a30bfa2ea41b486ed0d721034680830f0692215c1c1840f100207247e98cfa8393002c2068d0710f6109c37a863b07920a9c13181d703920b541798327018a1ddc63a41c98d7a2e0c5d384950bde1b5c6b881c89a0f2ebc6608c73065e402c4944d018a7a33ee6488327172130661298db497530da480b86ed0d7210345d483470bd63064677c30f10ae0e0c4008cef10f6321c7e98c6a99df323c7e98c72983317ac206853d191e321c1608cee97530da42ac86bd0dda1ae437a840d0e2a1c3431d84290742292c5d4830f07060cd4660887b197117f61d1800b0bf91a4e5c2854116b507260e481fe8bfb2afc3498cfb0bf91ef643d85eb19311a4e60c8ca1064a17f45ce86ed06d21ae418780af097e094c42b88010692103c20682e30f7a0d6c17981510d26133c63d4c198dea30645d44cfb8c0a36ca67cc2e319f131b61928b9c98330ccc2ac8db9122e0f245f7c51d17dd1ef636a82e306d233e4160840d06de17ac60c83890f7620b43de4c19818a0b042ac81a5031a01c4146879706e61ef643d8c988f370b043cd87bd097e0a341298071037606345f9c36f1a712ea62ac86bd0e2a1c3431d833503c92cce3778c8a90631ae442e830f204e02bc179828b00e220c2595c1a5030d0e8e1b183a3165632746248acb0a8a1ae46558c8b03c61bbc42e84470f3e32d42fb893c90e31bbc4384b2b866a180c65f4b1f85822c46239878895c70b8c36a8cf892130b0433048058d561abc1d0901d085218ec13145e980e633ea1d1c40d202e0cd41d18429074217a464e43a3866a32741d1897f197d0e8e2068c8b092a1ae429e8363074517a62f48c8b0d720d8c3778804868f12541a3480590ae20047e98cbf068e31ba221c44b10090e8e377832307e63f4c63742a7874610aa005c015054e002c59f84430016005419a8c9d0bd2182435c84290746103464486ef06c6215c4008c6d12122ea22f4c5470a7a2fca221c00b002a103431b85e90bfe306458f8b3d16562ccc29e8b1114e6110c5714b118a7a1bbc1b2885710023f4c30d8b109833002c00a85e91ab52fbe070825e95c72d1c571476f8ede0ffc813834913731a3417949618a923492484c6f512c11ca62a3853d17dd17a635f86370aae17a2005c609001517a638789b8896b078c0f089e0868f141460c400b802a002c153cdb7084d002e005842684cf0ccc48441e583ca150429e8bfc83cb31e42a38bf68017002c5a282a703ca020431b80151ae61ae42ab800b0dda0d1c2408c33074e12d4133829f03ae17a43e583751a0d0d1e37a80151a1a32c20f2c2a7002a1ae4005836303ca1ca43578489081a17a41a3892f1a5d33e667c81ba8e53002c2ff8cb0868f1bb442b8d01192107961b186b90aae1bb41a381e5196216b4394885d15fe36c46a1c1e315a12bfe16a8bb08e5315ac29e8626868f0d8c35c85570dda10341718481068e32c42d685e910ba215c697880104a62b441ad81e302a236c46a18c908bd3324429e8ca2868f155c31b83c90d36090c22c817f06b50a9e00a800b054e2bfc6b683630d721bb442b880110ba111c2d683470e52155c2068255048615ac3138fd30856007c00d80f10a0e31d21a3c40d1ada0d8c6de42a7801635b400a8637054e110c57f8b471abe155c1a38243168e095435f8d731ada1bd42f4842b003e0e8c07885070dba1ac4169856b0d721bb41b18c7519722ec424788609adb35b463c8543138935b629e854913790a9e00581e51961002e213800b002a155c31b8dc11ae635b404084b5054d35b600a8d730c9210ac00f8d6c93df0cf44f74dc1802a0cd46e08dc71a2d373e1b28a6e9b9b29e459888cf1b970d946cf4dc9964a14f45984dc78aae18dc17184811b8605946e3864900fa0f2c22c4dc78aae35c4011839508b205fc1214dc384e20d6a6e0c3351a2e103400a83351a6a36dc6dd81e5166a36f66978253168d36ee6dd89650a862c626ddc53d0a92258a6dccdb90a7a151c5fc4db997fe)) (q (ReplayFast.packedGroup 6 0x127c0c348c78666242a42cc6b5038e173c4678dc91a3520be2ad851918b6127e0c990288517156c145901d034625fc1a8444b8c6e1e3216cc5ad0a690a2e2ad8a731b86008400e849f01da122406282c506b6094c00c800b06f2064c0ce85f7031201c414588c706662472145c6b505162cfc1b18b8b0a7a0b62145c6090ae2183c2d68067089614d4417836305162a1c5578ab910b222f2145c1e305162b966f88828905f2b943228b3a889720bc22388290896078c0f083331131112e417844b18451fa637a87e91b8519d6381903086d30da40f18675051637c6202882699ff0d9467f4ded8a8a14f46124777876e1dda463cadf0656231a6f5c8630cc937a623784508e470c3c2d687229bcf363c806479b888e1e6a6f2c3bd0bd50d461a88dc28887110c26b4de186ca2aca6efc021093d37762468d9e9bb7075c0d14dab86ca2152384c41507561f0c38487f102a20e0c6d5835a9a030eac68041c9891e07226ecc6cf1fd937561b18a669b971bd46e1835b003a372a6e6c39d07cd372e010849f03a136ce35a88789ae70eac3e1867f0979316e0c38189007e03d2611cb17119e2ba40e390228f4b1bb43d24bdf8d6e151419183dd0e2e1a146cf4b8d89363fda480c2dd06ca215c4008d5b17bd20465c2832b12011f1e1958a088dd71adc6e6467383ee068a31ac36f04a6343a009c673002507261b28634801717fc0e4800a85ab0b041b288108017002c1a286eb18461b7c16a86b3186e2afc64e82dd16660d9442b88011ab61f1a375c5ff0dd607260e48c230dbe1c52375cc230dbe0b5400583450dd617fc5998c491596303c65e84f908e61acc1968dcb1756410449246eb8bfe002c1a28c230dbe0b5459986eb171a30b455c8bf909f211cc359832d1b9635ca5c6c32d171a0cfc82089068dd7002c1a28c230dbe0b5459986eb17ce2aa462684730d660b041b287888dd713e424682dd0d66316c3758a9b158f0d946d946eb89f21acc20a84730dd637542f689231b962b1a6eac2dd0f31316e2468c13159e0d9442b832310e220041ee83a717be316c2554c239846180c6484dcd89f6372a331c2c10cc620e41b283109847308c3018ca29a0f341c4114c239846072430185ff0e29308e29e8b330016180c16a8ad1189e0b741b286b710ae20046ad8c229b8f288c19d88e69b830afc3304dbd8f32245a6dbc49b0d6136d619e8a289b6721748168d9e9ab705446ad4c5b818a054462d4d9f9a0e12aa6b9cb912082242a6b8c2c11021357e16e8d5ba03a068a6a4c5cf10e134e640084cc9a3706b442a4d07818a083a5eec32517210d4600c801d06a12bfe3228c9890c30cc452647c797fe2f7c63d4439877e113a16ac43905aa2c9238ec7c7136d0b5600584390e3a0b5457b8b2f1a2a35241a28a7706ca0c3c39785ff1682211e2398fda8e3b10e40058b31161213e468d800b05aa10e46a48b091a2a0d142e7832307ba0fcc683443d8196208a21cc2d5066a32441b1800b068a1b9c21c8cbf091a1ae421e8aff108d10f6373832307e6308c0a882e306b6094c60a84150e3a10f2423cbb110c210f62f68cb88873002c6274345868a2f72141c415087210f42bc8283108e136a683c48d1a7221c42558151074e031462dcd07203a370c13180190e16316a69cc69915f2105459f44c1891a130262dc0870315308e34c8c15082a32fa5efc48d18b52f765ef85470a7a2f725efcbdf0a82308a697c6850ffd2cce3768b329a4b0d8c1b28a7693d30cb419e89e89a1b1b243628b6c85ab072438a83bf05a9341e35685b51b851a6e2a2853f18f10d4607a8a7285d30cc445642d58ab618ec35e86f502c60d4403e869b06b61ab417482d49a03122c3ff47098a7e1c2267dc53d1855005600a802e87871b243628ba680170f0c0054a6786ca299a678c36514d529d62ac84eb04be038453a8b2f162a13d44664cef8b5e191429a4bef919a0cac5734ae596262c84465885915c92ea616e899781da083a005c6030015071e5928561162d002e2ac81c70015173e1b28a7881630d944ed400b8bfe173c07680e10162002c4cb4b83867e23124cbcb45132e29d658f8b30932f34545988b45132e1acc6b28849062229d457c84731b9929d61b28a74963f13fc27988c28b9f156412f82430d5e122427580b10bfe002c35e86f50e2a1c3453981510b9d29ce1628193030d173e2e782f916622d144cb8a730bde27f2058c5ff016129ce68a86b31aba2124401831106ca29cc5338c5b14d9265e2a3853d15e505960b28dc2900b20147c985811e3520162bd85791e2d1ef678c8f910afa3e5a3bbc2e905d6008a3aec335064a0ccc46e473f99760b0456446e78dde1bb464446358ac23fca302c5470a7a2d62296c32506622842220c42b08ad0b5631a899680170f0c0058571092a1564678400b88820f0c19a85590dea002c6dc82d517f232441a3852d18aa323c23983a3121613d464586ed0d722ae41b48d9e874715645f742d58d72156416a84eb04aa097c24a80e1074618141b48aaf09ea22f2302c4eb04aa125424486050c0631d2302c56109ea3fcc47343a398de13d449242d58ab20b541d1836915962b445678a9b068e11cc20a8529155d0e8e16a86ef0d72156419183fb07461bbc35c85590bfa18143738347155e2c7c63946e7998231d4239900b0b2e) (q (ReplayFast.packedGroup 6 0x4ec04b82850c120a2a142c2850a7a1ad4599832110ae20041b48acb10822aba1b4c53d0d6a2ccc42b8801069210141b48b3f197a31bc0f182fd064a05445d582e30c160d6c52d8253057a0a1a1b4c53d0d6a10547e98155162d0c861b185ce850b375429e86b516660c3c1ba885710021aec57c832117d6303c54d81e305fa0c943e5815116c60e9c17186d50746372a0e4c6b50ab207241a341d9812e01d41b441c9874e203a04bc13b00ea2ccc0ec81c920760f0404b86091251025e17d82dd050a025c56542858a7a1ad41b2885d205a18241424421882a36021e0cc130c16371a0e4d03b05ba07221a8c53d09ea10847e941c98d6a0c841a88925117a072447f43518a7a1ad40d683510ac213d442a858506ca2054565880310810d466378aaf082a0d946d2899718410c8629e8beb1536239c2b0832083b340ec09d81d8864306b427a8daa83b3323c485833b0c16290a09dc075166604ec1e081d90d6a2ccc24f8a9b159629e420a836306420e9c1d583511551127e29e86b516660b041b2849f1622303a24fc53d0d6a0d940aa86b516662be420a83211b4a0e9c1a88b0883b31ad424f8a9b15962abc0ec8a78893f14f435a82c106ca0d2442b84051002127c2948b3f18de078c17e8fe9064a05441298621175514a6160853d0d6a0d9442b8801082a3f4c1908da5162e0e9c61083a3064a23fc0d685cc893f2be45f581e305fa12fc192815104a618845b143c180ea04ec1b4cdb9157218d459243518ab20d1a0ecc48f0ac20d8c7f9413b8d6a01d41a882fb068a0bec81d82dd0d6a2ccc0ec813b15362b2c45e8097812e2aa209dc36506220d243dd8405027606b44738925120223da0ecd03b1572242c0d681d886a340ec03a8b331b720d441b48a9b15962abc45e8473082a13d4294436985ba196c59983651ab60f021a8cc551572242c5fc8365035a13d412cc4730b2d025e27d870880eb002c37a855b089609646578259001601d4599809706a2402c6f68cab15862cd435c82d50c8a354a1a8c09704b2002c48e83331669025e12c800b00ea2ccc81d82fb1bda025c61e8cab20760b74175c6b7158624743d283dd1a0d025e6f68ab3120630941b281ad0d6e025a12cc6f50ab6112c03a825905171ad46478acf197a14f43d283dd050a05545a1428585ba40ec17d89291a0e313213ec5ad0cc209f4142878f05b1096635a800b00ea2ccc145903b04b22b2c55c8a790b5a14f41b1830f06ea33cc30789e684b3402c289903b0d6a1b4c2ad8b3306ca0b04175853d06220d2442b830f10721014207880106ea0d441b481e3097e0a34192879f04a601c412c815109821a642af843d196a2eac171810d208e1784270443d881a0b041b286b5069210141468071097e0c3c1ba87cb0c2e0e9c6f4866284b30d6c0c582d304b10da635a8b3f10f219840ef864513fe17e459d43519612359c62442eb964a30b42a2863485171ad403a8b33051614f41b482eb117a29e41b1885d205a186c21e8aa885d70da42ad8075051614f435a8b3306ca215c42e8801205a0bac0a8861b06a21a64206849f124a0554467449f8a7a208c27d86eb0196352423783a7089e1c0c42943519b422c22175c6d30ab6127c33a83510d5e0baa33ac6d30ab61aec24a834701d61ddc3f443698ab601d41458b3305f60da445e860f0676279a1b4c2dd0a7a1ad41b283110692215c3dd8405100204ec0d281ad11ee12341b484c102a20d6c0c48253082701c467f43698d6a2174816857b1b3d0a2e35a8b331572242c0d681d906662c920ecc36505f630b42a2809786220d243dd8405027501d603a81510dea156c2258b330016025c6578ac318ce32041b282fd0a7a201c40583f3015e104c19186b9166a40ec09d81ad1239025e145903b0d6a01d40a886f50ab6112c599867506ca0da4647809703b119d65578ab914f214f469e82fc86d340ec1b286750a8a14f46e48c2d1916078c07083a306d216b41d386af0f36107233ac3650d6a2ccc42b88010cea2c9417e8b168ceb1ad431a82fd02aa31ba31ac6b502aa322a145c0750d6a054437a855b08962ccc33a863510b20d8c145853d118d0a2e599885710020c940ec82c1051617362e6836f06662b8c46f4675955e2ae445e84f50a7a0bf42b081ad084118d616e86b50dea156c22583650782151429e899718590f06187831110ae02bc3dd880103b204ec145c1ad12160bf447f413b85820e2431a813a83b3323c17e8c728277376c25f407580ea0a2c005903b0dea156c2258b330d762cd46578ac319021ae4160853d064a2e8c17186d515c6372c1b780e11656173203ac6b5051640ec37a855b08962ccc1e0836300ea0dbc57182c503b21abc16982530276078c41885450a7a30b41b4c0e10a3a0ae209dc6b516662a1c5578ab9091e1b3c29e8ccb0b5a2b2a03ac6f50ab6112c35d867505c61b541ad901d1b96094c03a80e107460b3418f818b030e0e9c09d807104a20da4417c33113cd19d61b18b33064a1ad45c88baf150e14f416081e3061e173405781a5051a01c40c443c19666173c59f8b4314f22c5c6e482c10f4a0c441ee87bb0782062c0c38071034a33fc60c838887830314070879d16110a2e14586af0d460b74175c2eb0ab6127c417855b039e03d400d807d078219d42204859919e2c5c27a8858893f) (ReplayFast.packedGroup 6 0x1d4193827d05c60b7403a802f14590f4e29f8b84805f0f4c19a83d3005e01d44da827c87d3038441f43d3805e09f416e807513662cf2017c02f04fa0b8c16e85ce805f00bc1e9900b04fa0b8c03a875d04fa00bc1e9900b05c60b7403a8bee87a701d41e9827d05c62a1403a83d306c600bc2ac85ad0dda09f417182d30d5e1ad40f18db110ba14f42b543d384fa0b8c16e807507d22c8a13ec3d304f916e636b86b10b7216ea13ec07504fa328a1e9c33507a518d62778c5e880b13dc48b43d384fa18d420283d304fa30dc59884fd1b791016202827d0c6b265c59845fd876e090a202c4050dde09f435a849f186e2cc455f848d158d101613e8c7a87a709f403a8b2f132e00ba141c0c50ce909f6394827c8393123c07d81c884fb101431a85fd09e613fc27c828304fa2cfa141ca6b14d2402c458427d8b5a10142fe84ff09d61bac29e86ef0c6a1ad403a827d0ab21ddc805849504aa1e941b2861b074e0f4c1f9885d050622fa3bbc5ad09e614f437786b5163e29d46788de5074e1e9442e8af107a60fcc141c447050610722fec635167e17f413e900b080a18d40ba45fd8dd618d413e81c70a7a1bbc35a8b17064221542fe81ad1bca233a375c6eb0e530cd420246eb8c6a2c92202c02f080a402c03a86350d9f35545a246638eba2fba202c0750cc618d45a2853d0dde00bc202815100ea2d141b1853d0dde1ad442b880105fa31d233ac3a704bd10161b185590d6a0d6c5688253069210141998d03125601c441b43e98a7a00bc03a86b5167a29dc5738b1506ca1e942b0848f07d23fcc8118af71bca2332331c075192118d64cb827c8bf30d9455b4585874e17aa27ac1eb03ea008a26dc801074e005213ec02f0d6601d4599813b09ea13e42c28321127a0c4442b8849100226dc2e78627091a0cd4438870914f22cec1d38af90db2156c00a8b430bf209f200ac63709020054227855f081a136a313c3351649173e19a8d168b0b13d409d85850b9e410427c8b330d6621748168ddd0c430cfc48545f986de33e22e7d04106ca173619f88bc8b0b13e45998bdf06ca0cb454344f59b0a13061968b7520820cfc47b402f801601d46588075005e328a1a8cb45064a2ec2017c07515a201d40178cbe82ab1b6c823402f80ea13042a2802f0d6a05545a2402f80ea13d464d8abd05ba130435a86e706ca1a6c63c83510f4a0c3c2ad83f306ea068c0eb901d0f9605441d38699081a10f464f8637005d14ae1d584af19c513d6260807515a20b7403a86b509e914a624d87b289eb151465f8c910f4a0f7410780c501be208c49544c180ea313a225c32d066a2b7a221c6b509e9108657284be8827189c597427d8d6a1bbc2a2836506221eec160827d07110a0619a8d2c84fb156c2a286b506ca0c8c1f9885d205a0c4441c848d034a0a0425580c51fb6061c2be827c850306942a287a507e612342bd85810982136c33181510c2e104c0c4427d82a2130213dc6b504fa0c4442b887910720dcc330827b05b109f613e8839103e20b4414828105b10f066b782d887471b8c7f5882886a3326c63c8abd06a22ff21bec4fd09de23e21a8c36507450bee31b802485d70cb419588f4850b0cfc469409783c6025a0e4c443099901d603a800b192a072403a8c9c83930bec1be828500ea002c17583511b7207221a8c2eb0d6a0d141a88a9719b2203a1a8c6b505d61bb41a2830f06ea30dc1a883a302aa2bd21a8cb191aee2fb217dc37d050a01d417d834505ba1ad41a884f487471bb4210437d87820a1403a82eb06fa29bc55883a31542402c19988b8874716b437686b50a7e0c3c1ba8cf30c1e27821bec3c10ab60a1403a837d092a141415c81630ce90df6175849f0a5236ca1a8c365157d0a2e1618cdb10510a1603a83a305d60a1414582e30dda1ad463d8c5f1b722ffc2478857082a20041a8428b80ea0e8c145428580ea0e8c1428b311bca0df20b2c01d02c90df6199891686a3133c4978d2285d70d8c6e7428b973a0c945984285874616b437686b500ea0df414282d305c60bac1a88c6d05150df603a8abe850b01d41d186f50ab6112c35d82850daa372c0a8849f0d6a1e941f98c7b186e1a643768b311942078c21e42858d6a1bd422583650dda0bac1be83510f4a215c1f983730a560a140a88584850b1aec6e5835b0da2094c14282d88a5714ac58c45858d3210f4294c1e316610e8e16e899707820b7481d86b500ea0d141d1836509eb21fc10543a395622a5c1d18aa087830b744cb807509ea0f0455f44f586f22b8a1e0c0752076156c37a844b1abe054427a83c0893f127c63d43c18ab60f0227ac811093f14fc61b43c185ba1bb435a87a507e6328410581d7087a30dc34c8c7a87472aac45c84f10e110df65cc832516590da650f854114790d461be853f0a550bae6bf8afc80fb01f4664428b96322b745858dcf15fa12346ec428595fe32820f0c6090c8107660f089de8277151429e8c2c812f369c53c407580162ccc03a80970e52076409d8c81050a300c655828b0c1232ba145cb350d72215c1b9841510f6354a142cc810e520b7481d82fb19560bac61e41d9801601d404b81d919020a146018cab18ce2cd424785610d723fca142c00b00ea025c640903b180632ac633891d082a15840d6835083b3002c04b813b86ca2b0a04bc1d900ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434288814a907f20c441f49e9820e0c7a4f0c10d1b261abc3b4478f8f1e3da41c38f18864f0c9c4fa49df843207524dac2e302a926ce36d8db68a5b3374296473f84ee0a7a174c2e9066a1cfa420c1fd1081265e0c98210930f288457b493d838605523d9c2db0f650a1e12d828692670d74532427f82a609fc092492f8de21bb45ec49018dde1bc45e548f98776125c121476b8dae1daa471c8e3186a151c5f248e38a8a152c5fe48db8336068416248cd8a8a28c2463c5450b1109fe834904f04fe050a326c39500451196232864c91730e8421248b7848621fe357820e86370c7c0ce831a90cb1af443286bd107e2e3243cc22102a921164228ad090e32f6c1b88bb090cb0b6c4c34859867a0cfc45740938246024a42ac33d065a284a221c4431a9a30aa420cff71066210229ac3730a6921365098371142d127e19a8d6a827704ec24f4845997e096c5ed484181ae083a41fc6db0ed520de06b802290670b7c170802290630b9441844dd833e053226cc4dd09b21ac2418c2e70045204619a89ee9017135417c82df00451a5634a83351ac1201e2ac86490046036415c4455810211523fac10d06311fa606f820c8d9f1b3c0bac33502e91e961e186e28f1f0dfc1c08f108ebf0dc44714757866627fa3a2c90b0ac223fa29bc53706fe0e1c78d45379ed60e0478942e98a6e28fc174473f947e0cf444d471f8e3e0ca419588ac8e3f237419d8a1085d70bac5b94709867e0cb419e889c8e0304443b846eb8aaa350234cc0bb017a1ac234ac9fd1689194e2ad86528cc71fd44ff452d8d8a31aa0bcc6630a5a05e2331c33513d117e638f8b1a8b9b312c49384f118e1136e19688de8983130427784fd116d130654e84f71169051e0cb814681eb0054275800b08fe002c26088070b3d01d65538aad09e222ea00ac0150016155407a80750d5e0b8c26d82b901c217e226fc4e5033e137a0b2c40b0c1a172203ac075066a03d203ac4db01ea01d400a8663167e002c2aa85ad02ca1d5c12f83a713a635920b2c5ad02ca1afc00585550dea03ac2e684950db609541d38cd30d29173634c8d150d6a359442483210b9a0c4234cc18100151a5625d8feb1ab906062aa83bd08fe073c12f849703021c0c3a2466381ea01d468b41818aaa169c0c0842b08a117e603a85ba8b9b2be42a08b248b771b7c19f8cd0899b094c26640f5801603d426d81b300161c4c2aa88070b4115ae6a18b4481eb03d40b182e306f20b12260c1b3001503d600a807509b603d400585550ad613040cb866301c20522260c4c1030d15ae00581b70cc503d600580150e22155437a8d410c821afc0b180f48a6f28fc46644db802a145400544cd881a14da153cac503c62ce207ac00b0aaa1bd415381b301e913060708662889b06dc2d3443d8d4640c20f0c5ad0a6501d65d48015802a01d416e82e303c22f5a17dc53f0a962d620f0c2fb00ea0b8c16e801500160cd453c833503c214fc14041e18dda078217dc01500ea0b741718d3080eb2ccc00a80750016361469382fb066a29e217dc33503c214fc59241e186ca1ad43d2871707ba0cfc19e86850d8e12ac46789ff162e031428681b70ebd01d600a84c103c201d2133c4f50415078629f832d17224104310407580ea0784820883280eb01d41968a87208217320f0c32d067e1e6446d417d865a2dd207ac1e10311005600a80f502f909861d58c1483c31554386844d126505f617182dd06a103d600586a30eb9005607a801503c205f41308ac91912123437387290dd5098607a801503c217e40bec0f503c2313a00ac0f503c21b9c35a800b0aaa313c1308ac919120d9429f848d10ba0c4442b8871205a1eec40083a709560314284847f02fa40742b582f9002a1cfa0bec48d0a7e15540a884cd0d32157c206859f02fa1142130cc4f04c2002c31b871305f61bd462b869504ce34943738555091a14fc35a885709b621c2133cab71646078c00585550a121c846ce817d203909865688c4f04c2099c246843c84cf34940058b23191a0c945c786db08fe0b0459181e30016142413380710fd1099e591800b0aaa1bd42dd81b704cd16ee2d387030e022194802426195a2002c23f86e70d6a002c2aa8365192214fc24687a50ffe0f741f983a70956031417c901d02a21a64206844f08a21c0c0be826083c3142c00540f581ea07842dd45f999221c2460a45bb8dce313c39485bb08861b9c60a87090dd62b222ddc5f90b7503d63c780f4900f058c15348039a72215a07ac0f5197d1fa64148df1051903d600586f515a231d4627848b087a1c4c31b8c57168a078c00587130c6e1bd462b82fb02c603d234ac63709061a5480240f5968a313c0b2800b203a370c6ce80190a4224ac07a80cb1a3d10f656883650dce1ad4005855519820b04648853f0f4a0c441ee83f30f7612ac062856b02a2133c21e81d703c60be45a2479b865623da3c7c00b0e2215546b181950e22147c42247778e22148c818475d8e222132394c7290a7e15045f247299856152c5fb46eb988e30341b285a283c3002c2aa86f503c235022ddcc531a022fda2b5c2c517e6061a221c48d091e307a03ac365088500be0e2903c801715ac03a802f001616ec33ac335166916ee820833f123915ae005802f00ea09f61968ba280eb00bc03a800b196100be017827d05c6) (ReplayFast.packedGroup 6 0x48418f41a782ae0d840d3837119aa1c6c1a7443d887a082a68dc5ab1af9219616d88649a2f2b2431640258c62009265ec0df029d18be3178cbc9a2b128c7f64d09870a2062683c8170c5a038c08e4d0389e60e8a665c4ed1995185605a861490fb032c43e810f0fa5251e1b2835d128d1fbe35b87ee86b3119c1ac4d019c7a10c471d4cff90b63b025fdc019003a03ca555c6f11555016e02d845d17f508ce0268233054a37ba67dc5c30c2133e642e8689097533de05e8d3a8e4b1c940fd863c99eb3cb42198e60882707ec20944b785820af452f44138e1612dc3c282f8842714441094327864e104a398c3711fb21cc41c44cf3804209ba678c4f90e2d338e00e8017040531ee239865e983f18dc3898fe2921718e40f98d7a8dcb042417186e48c430b6c07182f8866f0b6c105876903f2043c011421b8d0a1a042a6872a80c31b1c36286c90d8631ec62a8b91190e18845928c1f1216043428683371486086c7f084e502aa0c641f2883100c2064c0a64c1f8c420ce45924621983e1b1464386c917221b1c62a86c30c423366086850d199a086c10e862d19b2126c1f284e499b3336466ec0450076052a66cc02301a629ca60fc6c5190e17bc60f4ccd85b6055260fc33d14852fbe2a68bee982f0b6c5164bef81921caa5e5cacd157a11cc54c48ed999a23b427e84ff182d243e4878bee91db33344768c5c91fb11fc7ff48ed999a13ec60f48e98ac231ca1bec37d122a23d427688fc86fb23a41be88ec91d313e44744b2b8d421abc18e47e399ea33dc3f149439656250a405c495179512de1dd83cf096e202a669c36d00e6153c6ba4cd18d821c32599c3bd166518f631e82629537190c54d4ccb89160eac2a584a899930d9451f4cc58c6609ac15649c583f203bc17c47c5938a15342a48c348e771a6c67d8c3488af1c14381808308ad115631f84548a6b19142d7853486b30e3c3e242658c661c320e6c3590e7504860e68220801b117409084cb198a00341324cc58242132c00445d188ba174265ec5b104c50f5617f8452856b118415a90ac801300241ea4cb589960992657c7610fa2085a655d01502053276269821685970a3c16541058cba04123c3c45f0f0d1ed61cb87b4992b070c11f822080b7029402d400381560acc11980029123222c44884f91129322e105881718f30114079495786ca0d9c4ab4919867e246245fc8bf06660cfc57b4c6f89fa13fc6174c6d8c720b1c55d48358a2220d25e3cbd506e22e9a534cba306e22f423afc75f11bd15e675085791d49250e4a18e2d02463a8a4a1c135178d22d6507816689c70444065c6db09c5031e45a80c71296032c4a140c7818e032453448b5916a220c06688b098b7156c22748bf91ca0cd445f4c138d7a1b040e1820495c7015c65247e5807e03da1edc42f15c6185c3f2837707b52b8e2178ae297830d9c609426584ca002400883d4941f283c1ad4bb5836a167a5d2cb7506e22f0258dcba516362ed262bc1ab19a909662a3825898a711cc2c44c49891613bc2554797891a032425542e98dbe0ba202cc6b500b114d6143825b0a6a1e5a611ce87183339640b88ed49827152469f41af82da06ba607c1f10fd12ffe2ab83c9198a1d3a4e2c9ad0a8a27124d3c5490a8a269a593c085053d2aee0f8829a94df068c3bd8045157d29161d5897c85230a44825415ba196056a25ac9f3164e077c53741dd896a2aec0ee8a4497e736b442e44d189a20172113c22704a12fbe61884ff11e1243e27c84fd121d1d163a28916969718cc2db82f6957f09ac136820290f7191455f887a8bcf179c5a583130d61108612d842097db0e84215435f8d32008a143c35f050d2f7e3c0875297b300fc0454bd785be082a5e5c5570792095241fc83f00452f0e6f584bc973b1c2c0c44b8f892a2e3636d810d09c92ac62ac8ab0971700dc043473d892a1cf2323c5590485120e241864696df22541968886967b31a449084f11885000e23580029667155c12f45c78d6e153418841bd88d606f41c685c69657047c09781331c4507460e8826e8233344c08c4b238722118c1eb4b1f8a2a337a1a7c2d7069d2c6e09581a5174a2f0a588c46108d639c2181c3050605201638885a68f7b20143de4affa1ee0a440ea41cb8396087a446c39b07cd06b60d681ab1119225e44b89c7034e245a44bc1ad0356225a54dc62f15352bd605b811295ab0cb419a8ad495cf04340a64ae581ce0832571c45b08f52b2e419802301a6083a564c2db127b24f443c4ac78d6a1fec341868110cd1306076881680eb130403a47b38d821eca55fc42f0cbd2ae62ab84589563192412a4aad83ee18b2555c36106211c8e35a87228cc7198c198832915d1184e0558612954308fc8294a9d88c60e441ea46238c46195254dc5b105ed2a5e23581bd0b8d2a162a38d0885fb055c17e43e98ab20fa253bc0a50b110c0e1818f48861b0b4c1864a758f3e3fac4db47198c661c62539c817040925861b3896088cb157c23246538102194a4d1cd33134529ae1b18d348e9f18ec3a74a658daa1dda3ecc0210fb1114e02790868013013c004445188a61c2c22845c78baa171c5b74a3f8d6a0c423fcc6b50ff128f62a0885c93eb069c4fa4a2d83e2082a510c51719bd287e1b282c1071127f60f881a293eb150c24680c9095640bc66a49ef80ca)) (q (ReplayFast.packedGroup 6 0xa542bc8dc3042a0de450a40ff8e8e3e7204ecef11dce395404e8efc8113174c3218b4b116a02247808edf1dee3bc46b484cb08d61ac410b8bed0f92316477e4089809e01ac0598caf1ebe3e747948df30d622fb47d6846706b21f5c0449095025203fc05382ff03823dba657c46b0202132c7028fa31eca1ac41c68bed07ae3ef43e48c5986ee0d62080ccaf02012b3e7728d451da929ce15e8ace8e8f013c7b78e711f5a0aa4233809c8c3f08fc30f8ce90076070c5398603102e1a522bbc6db09ca316435386af107d11e615e82c31599116e35a86b7187501e63638576806300c422d843108f21d1c03c4d8180da01a40378e689aa3027c0548e629a0714542a8825e9703192412149b398e60b0c51d48ed871a014a41fc9b3107d0df6476837c96cb364c78a461f847e070c01d85ed040a187c16d8aa089932d942658c1d09923dcc7da865d1f752d960278b8109a63f1c7828fcb16ca3dea5c0cfb31df23ee47b88b6580d60412503ca07065a0ca451c4a07940e0cf45c04a47867a28122c0c4cb16c915f63228a5a80a7014c23590aa8af31b642bc4299847e070c14c82208af7350c12e457985b60c7214cccff08120fdc2038401047e00ec0e185d30bee17b41028da5154229cc2e480e70532157c67685a50af215ec7668d511d8e3b1422f8dc30ba23b2c854842f0fce11e40548ea28af7328c2bd833d146515ee2778db48af3157c2be857b0af115f62be8ecc85332a846d2823f038600ec2f6820519fe177c16d831d14e6039c2e4811d0bba17dc2f98409080e36ac14c8297052634c4586800716961ecc2c046178d8e340a2c0c6171b023ac474e8eb30b02291a6c0c3871d423a8c6c08ea68c2f369c6de8617070e3a9a30bc6171d9636047644dbd870e3a6a6d3cead1d6e185c7574299838608fc01d8cff080e10242ef85f30bee17b42ee811d040a36945508a730b9236ac6de829905b60c740738b0d0342369a6decaa1047e070c01d85ed040a101c67f84011b7a114422c86ff1b871ecc6984dbd838608fc01d8cff080e177c2f682051b4a2a8453985c91b562a846d28db119fd36de50a829c9b63177411f81c3007617b4102904114e6039c2ef82db063a17dc2f98c1304921c540038dad8aba1c326d5c2db063a06842d2457d8afa3a8a586c21309362c326d3ced11d9e3ad46c08ed29b4b08fc0e1803b0bda33fc09b8a73043d368e6d18ba1067a282a6d1c32d0652293a6d0cda106520cf44c04da192620cb449f4cff847e1f523d9c3a10f65216e42d8cff1c9610dc7644d9f8c7e23f2390c72101fd06be7b88f0f1dca39ac2c081ae9b3b13bc27c8a3288bb1174230845b1f61364e0068f748c3f070c30f4881867a220252eca5d058227926c0c65d18391e0e2358cae8e43132c65740a1847202822d3c70f0f0516762d381950b390596390848502c935fe37785410f2135ee40f879e9a930cd46a44d778de22f6a60ecc1d193e31c42768c4a9aeb3f5412845bf8c6616fc13482f69a8b00347744d418246046c70e4d2b9cfe04b47104c1983e208325b9c38106de0dfc60c8d2a96cb350433bc6770c9d25964b28992942316f42df8d428a6710bc29946258d7e18921afc03906bd025e04b89ff03be41da4b0cd450a9a152c4cf48dd962e13bc584476f8ede258446e84ef11a9258627884fd17011dbe4698b6509ee2dca082c4610209186662784fb194513465048a1109f22812226c70b0e061132016c619005a134235cc6b90ede05ea39bc9610a921cda257c54b075612bc6be4d6f810218fc22049df84d216fc4ef4d6b84d20752078c49901e1359e28d8b329ac711cc1c386649ac309a42df81d49abf13ac0a44aeb8dde1bc45754aab8d6a2aaa407c6b5101d03de239866481771444086814915ce03dc032801d093a02ec1098878906b043441a44e38ade138a6aec3e3171d03de086814915ce00e407b4d5b87da2e3a6aacee90cba3c1a6a9cda312b1206e0f481f30045026604c881a93f70cfc460496586e2260a465c54512c9221644288cb067e25b2465c333110922ae46588ab066627ea465c3310676232a4f5c33513d53536303817881e301fc0784ab587e21382274cab509d1352619f88ca818303040b34d4381aa039401147978a7e1e5a109c6d7042532762348c9c801b02a4006461388c2184a07ac5c301e900562e18014830314540c04d3d8a3634f26a0c45d0c3134fe2b98060805f0a4c01745fd8aae17f213fd08104fd120e31b8482971f141c5c747678a061d9a296c6df0a5919f6377867c8e7f18e439f427b8dda09ea3d3c6b70f4d05de1b281768a57152c295409785da025a05fc017017d1c7e384871e8877151c21d47b9808a1ee20d7c09b035d08f6350823c8873154c31d847f08712f7e203840118651d8e2a383ab09f22f7a330c5451a5e33c2325c55901c2146c3b142bb8576192c3304c538a8e314a665c2b708de199233fc5ab199619fc6be49d38e2e1b8c34489d29a7b03941e2825c9a771adc3954d398766095269ac0e1029d200e2a1815710050ea62a583a897df1adc5f74d2981921d0a383c3ab091603243834a47948e0cf464d4bad9a520c9419a8bac86a3173c1a84d33997233043228cbe9a632b2c07188169a5b0db4039854f1fca0a32691cc2109fa23fa68fc65704291c6e2ab82548243) (q (ReplayFast.packedGroup 6 0x2d432041af8ab2062a082c85b02460414661842f086e384a0c5c1af03150e466658c32871f06c40a7438d859e0a6a1bbcbfb05f10d6631f8cd0869f02d438c431783ae36ca189c2d305f10aa637b83ab05520a8a181c0df0f5d0b2e2a583ab0ec60aa63418685108612ea151c3a90ea50a660eb80c50ea90a5e27e8bee847f055c3cb8741069d085e0578375097e12e412985a905ed07fe31f8081053d077600e8dde83a30d7403741cb8dda1bbc1c88b2308c60eb20e1c0b50d6107060698266835f063c0c6419b8dde3fc20b0c64902530edc38d411781d220da082cd011c21040e340868b0e8504062458d3a81f703ec17c40ff891a2fba07dc6af19bd02ae32289088153190c48440a78dde28f204ec0810c7e0a8204ac0ed10fe191a047c3031d710226322865e80df1ad43c8406983a20ab2029c6450a66197a027c2e70e99010e00f88170bb618b2018c50d176900460ee84b4801b001c0004009847e00ec0e18401053203ec30f840919fe045420383f70012025464a8aa10ba6177c2f685f30bb2177417f811d040a037c2bc80110332003414b82930cce139c003842d07161ecc0188043099632ac1eb404380863dd41578f5680870a8c1548f6280630254047803100863dc41518f6080631f3485490130fce095c6aa847a801b00ec0e1823f0c3e33fc1fb8009192a2a842ef85d90bba17b4102829901f615e40cc8409022a101c2f98011023a09e417f85d3012a1724200800d0062013c7dc8fab1cf619dc021404f809e02cc12b87210eb23e7c73987a10c9d013e77d8ef30b02395a018c095055e0aa4027805300d2132c01840699dca0b2c76e40538166095c3908759212a1e843bc81af0596399c3278f5c809f013c12b8761212a1f443bc8043035e0b2c7b0404f9dd20b2c77040438ba22c8c7d040318f06040a008c2ff0ba6025460980110bce3f7c02782af0552010c1658f6f1eee00c4773404f9e063f240188fb680873d9476f8f5f006302cc39040118412045c1578dbe801b33fc64a8aa1047e070c01d85ed040a101c2008dc30dfa1bfc22c838c801308fc0e182210be605840218cff0c3e08fc0e1803b006208842f6820501be039c08e85dd0bb217cc2fb85d320a60bfc1898317080e1724006855f0b4a0fdc14c80fb19da045420484011826001c2f3819b1fbe139c1c5804f0cce10b426481030eb21d841bb87d1193a00447d680091f3a0d647af404f838617b410280e70bba17642f985f70ba60bfc2af85a501f633b408a8c131b02013c10b8011020a014c23a8c1d1aa1013e23285ed023a09e42e98115009e002404e80ff0166134c08040438c3e08fc0e1803b006208842f6811d0bba17642f9905306260c5c6098209005e0b2c14a819b06f20702018c23f053203ec01d81c3192a17b41028579043d004600880ab0395004622f804f03fe3bec5678ed91dba19740368786801b08fc0e18221001a00c421683f7080e187c67f8115081208fc2e4829901f6100401d8c130386174c2ef85ed0bb2081406f82f50cce022423080a701520e3402186b100223f7c8294011806210b4006823f0076304c20082990c3e17242048cff022a101c1fb85d30bbe17640e185ed040a037c17a86670112118407d80a7071a02a400882ff043d004602781ff00d204a422987d100220f5c77a84311ca101a6034806f1ca507fe03581fe8087082468985630086414c05983d4871b187c11f81c3007617b410282f50bb2177c609819b06bf1bcc21340a7814e19ac586819b0b1e15c46c3419b8d620e841af40a7886210bc72e4089885a02246c18f210d6222e467a4089811239c45888e771cea132c08080b303363952044c069013602247d18f9d08d632d2044c069085a10cc4768df31f5a22e4358400d806210b41fb840719fe102411f861f0b920a64200803b1826070c64a85df0bda17642ee820501be0bd4333800d1c123e9c73c86b1086622e47e0400d8112029c0068fab086e39ea053cf9f086e39ca044cf27086e3992018c3f7080e187c67f8409047e172414c8401038600ec018808915420e3c1108009822a070c2f685dd040a38247e48fb71e623de47d38dc30996029c1c68fc108c600221c7c03101120fdc30f8cff081208fc2e482990076070c110821785fe045407d8c130386174c2ef85ed0bb2177410282f50af2001c3588dc31fbe11741c780ab042e3f0c7d8800d1e5d0e3e5b28f7c842f01bc027812908a61f440598b231df5070610a8db681131fac2f9824880630fdc30f8cff081208fc2e48299080200ec0e18c950bbe17b42f985d9040a0224018816105ea304c0e1821f020b11842e98643022a03ec17f8579000e1ac46e18fdf0382041410b8b230ba2132c7d04105820a3bd4777838f08c22b3c76e8ef51dde197405583da820b1184027806b0166041422981cb81523c3a018c4610c3e08fc0e1803b0bda081467f811d04f217642f985df0ba60fdc20381150812172414c80fb009e100460982090596072c14a802f06be0bfc2bc8dc308a20e2c0cc8db10ae607041eb803100d602cc0828453013e39aa018cacf1dea3bbc72880ab006107063e690a920261f9c12b8613159d022630f823f038600ec64a85ed040a0bd467f80df01a604742ec85df0c860fdc20381150812172414c80fb0802304c04482090396) (ReplayFast.packedGroup 6 0x6dc0c6818701f6051e5c5814695c318ec29085ed077e10e423f88fd111a412c205495d92ba15044b143c795c22bec2798afc876b07ec409820b076a0f1c41948b58d8218e460c81f1058e307c071808505410c4e3f686b3091631242c680c50625120e24186370a42121447e904b163d1dfe446840a89ab0f242da85fd116a331a209c41303f613543bf88f9079e20ca58fc40b0be6223207dcd03163e07b407d4c2f83ae0e4260ec32d067e237a441c36706ca220a5ffc2951a1d1d0e3478742908320cc105409d859e0272326c0950776210222acc330c9a11521c8c391013925661b3836312b12db65b88cef16d91d363a680f295130d741b28a8896ff191463d4a7f8d4624d41ef883292e32dfc5bd80ab14fd25161b3836512951d3e40e8973014e25da392c36706ba25c231ec36706ca25122dac74f0b6a2ffa26ac4d50e4a18f435689c491df23bc53541c185ba0702264c51709910b2e27c82ca806315bc01840a18056028222dc6b308b517f624b85fc801f1bf4007829e9837344c01bc6ff006e00e40c54c138a8a31da401c6f11005074e37681d28cc313e43304bf58dae33625f7c6b519f119ee0268dee8467028c119421b8cf6086a5f6c54519e12cf616d8c8a8e471bb4391473186ba1cc23a0c741167921e616d887882ef15240bb4841908224ca266c1ff099a194a579c54315e522ce02380f88c270d7430944fd951613f41b2835d11652a2e1b2835d15152f861b28aa291130d9c1ae88888d931a1436484ab12e92ed61b2836712912e661b3835d13092e061d888fc96fb09dc0ff4b658d5228b2489cb1f0ea1241e483853d1225272e4e5854319012d665ac8b5f8a9a14fc4bb4b5996ce150c4ba4b4b93120edc04a4b2992f6150c5c349a588f613d410643d3934a15141e945c796d6171c4bd4b23865e1dba14bc7170d0a1b2446f8b75052e260a46ac8d50e2d234e38b86850d922c8a00ec83300392346196876e8e570cb446940c98d662174223831110921b8c34186850d922ca41428d7d0e562344064897296531b243428b6b11b20a5c4bd4b238416083c0eb80c5158e34ec5b54b1f878a0ecc23d8649163d235636386c9067e2352058c363016123be00588ee96270d8c5894adf86c62b7a4c6c35d06ce26324a3c521036e251a133cb290a8a2c0200ecacb003a099a588c4950a061b5c1f184de838307043bd48d793e613e44f648d391ae13e427f88d2961b2e6427c8b7095df2db42778b7a95af2b7427c8ad693872bbc2a2854d13852bbe61885491351257e577895f0a962572577c54d0a9e2bba570c4f909de2c2a567cb6b09de2de2550cc3909de318a547c36316f92a360a780b7029929ee23d820e947b146c15c851b1a72350a3b0c8211892315231ac76109f218d22d2c1b50b49042e08588db19d928a61b2835d151d28061968a0093f327e45f085411849286634286c90d8a34345af85a3173d230e36288c291af235c27e8b68923b30f427e891c942b311427e892293f7311427c8c98925b0d9c1b2892c93d30cb419a8ae092a70d9c1b2895293832e5427c8b6c934f0cb45ca472198de1c824d0c0ed012a083c2ddc3c5076620ca1c7c5bb00ca038428d838e933b2e942a58b6306e22ee24c4c93303ea07ac47f495192d61514193494780ca32f249ac6af09bd24ce105820d01d220ca486c1a1033a138247fc833022e083a478c36506ba29ea477c36306ca24ca465c8cb135e152c4d048cb8a9a153c5f34887867e0cb4469854d110d06ee16e81a30376066480e41bb85ba068c80d81ba86ef0b7c1bb47d18fa22d542a789748fa315342a589728f9b1f442a687cc88cb269c2328c2e91871b1c3648b7a91730cb45af4755865a283214dc755053522d624c8ff690b7216c4ce85411375216e2a7854317e920de0fb87e887af1afc1eb481d8a9e150c5ac480b96ce15045aa47eb8d1612a23f3c33515b11f8e1ae836515191f6619a8d8a8faf2e2c0c646998d3203ca265c4cb12be152457e47878c921e1a3e8ca190a9e24da3e6c54b126904de09b823c8f93195c17b45b58b6616d423d47af85823fa22efcd9d0bbd1e8619a89fa8f0f350c51047838a86153c5f8477986ce25023b1c10f02410de6084837906311d8661b84f318411d6644684508eab352c14e47538a0e202a3a6d0250d311d1e1b2836712a11d063a08c1b09ee23c23a0c4fd09de23ea393c53d0a8a309a390c90d09f223ba33bc3b3100d19ae19f89228cbf0cfc478464f866a2c3a310c3351675080e010801b04050ce659d83391245187e0ec89f08c270d9c4c445df944a13cc51445db80361f6223dc0ef08f517462ab83cb057209541db8d428797155c24b86491a860f2c12f458186ce251a2bcc117102d158e0da814c8a6714cc46084f715f514ce27784fd1185139e69184ef09ee23da269c19d029910162028c5f09fe23fa202c4f30809132e2a688ca899306dc69a41678172059a25ac5590d5e20c41e2872688f7036c011447589162fba173c2e713d111ae06c8b8088cf07d43104465934e15344e0446385b6205c273820a88bf126c2dc445d817203ca22bc42308ad10de27e8d288863154c1ac442f8aaa06dc0c38197029106f67cc8f831e9a3cf40de8f8887b701cc3f142d9903a0dcc16c43d7892a16e21eac70b05410eb607387548743)))) (q (q (ReplayFast.packedGroup 6 0x60407d414785f6202a029c32d1746173c15786ed065a16b4029880f1b66075c5ba820b05a601fc1e185fb10a901fe3598d150e2d014e0bb8c1d00a6173c196830302ee0cb460e8317028e18f2029c5cf055e1bb41968c1d0dbe1acc03c805316f2368c5b58acf091617ec3718b9f109216bc2c6831305a607c43cc863d0b8d014e02985cf00f20abc0bb86ed065a307436f86b30b5a0c3438b8311061e203c6d9883907060e9c0eb87e9034601fc241833d071e13bc50385fb12e101fe23f83a709d6154c359863f1b3e082c227807f05a620cc1cd8fed0816128c0328a46861b05dc1968c1d06070c0c18640538b9e01e415786ed065a30740298acf0e2e0d9418b8a8280a70cb42e78079055e05dc3768c1d0d6616b4193871706220c3c407883907060cf41e48b55140a17ec57780530c1a2dc21e4c4ef07562d5a1c7c32d14fa28145a4825b071d0c9e0c3830d862e18f20c3c1b70aaa037c3f4818703ae065c6af83a286070c0c07a88f0855f05dc60e85cf0513039c43f8a20850f102c31f85fb111a113a0bbc28702ee0cb460e828918b20f4a144c28702ee0cb460e86df12a20c9c2a48de51aa50a1e1968289055e0a1c27c8607067a2822143c2af183a05dc1438289065a104c376833d0e2e0c343628a090bf62e52186c33d0c761bb43308717074e1a143628d3b018a0c342f68a0c861b07dc3c28774855f30740bb828705120cb420984d50dda0f3c19e864b0e2d0a2619686ed0dbe1acc157830d05120c4441c844b067a0f2426884f90bf62a044e080ab0c1a2c321e4c6ed050e0abc186832d05121acc18888490d920f24225c287055e0cb4376830d05121acc18888490d922174223882903ae068c187838314fa2d2419e825b140a0e3e2fd860d16d90c361578287065a1bb460e86b3062e0e3c2258b93067a16b440783c91412215c25186e1061a28b2225cc1d065a0a1c1578317071e1b7c27c83c91b461b2460c8c0f13fa2124062897b169e106462b8b8687931bb46d9871703ae1a1410680c51a750e3e37686b316d20cf450283231832303c4fe83af018a25d45a48c5716cd0c5e36f836706ba0cf418b872513fa368218bc0df181e0e3a157c28718be05da144c2af0c790a1e5b282890dda1b7c193817912d6180436f8289163e05e40bb832d050e21244db85ee851305dc19686ed183a1b7c1448753062e0c9c3f383bb8d8e13cc38b43178792155c18b88ef01c2194c47c842a851305dc19686df064e0eec27982888777112c0bb832d0dda30741dd880f0e2e0e9c363866d0fcd0eee0bb832d050e212437186c70513186c3f34287905a207c56f88ef0b5a25f441483a703ae13344ac4177865a0a1c0bb832d07760a241e7c6df067a181c2684289865a05dc1dd83cf0c0a1bb432687170d8a0cf41448a030bf622e2144c6ed065a1c5c342833d0c9634ec062877b0d8a1a1c359830f015e19f43038a0113ba24c412d817300e60dfc144464b865a192a33ecc1d106e17b43aa464d865a05dc1dd83cf0c0a1bb40fd8813041a0e9c062864d0fde2da2326c813074e1bb419e832d0e2e1984325ca050bf63432302c6ed0dbe0c9c0bc896b0c032fb436285ef8bf627a21e7c177065a30741e78413882618f43a5872488272bec15743cf877605dc19686df079e104c0bc8ad50bde180438e89e888270d8c56b43cf86c62b721ddc177065a30743028b650826193481983bb079e25e45ad8a81170a2d3420a815704b619f21e7c0e709e61d9c36f8607140d0eee60e81770c0a2d9407386ed0e2e01e4283876507760f3c419820e8c031b7c0bc86010bde2eb45bf89e88c0b05dc1968c1d0c960c5e31e841312b105de1968177050f181434941e194321c5a0bbc1e10d661bb41968c1d050e1ba442e884b02ee0c5c364c32d0dbe368c0b485fb136e2e7a18bc1e1065a05dc19e86ed0d66307414386e9061e1cbc1c186df0b5a36cc40781d7041a082c06282d3062e1b842688fed0bf6183425189c1161a014c5aa43178d660c8c1ee832d0e2e1b2450c821b0bf628120bbc6b30dda0cb460e81e1050e1ba419183af0dbe40cc18b877d12f62e4c5ae8a83169e05dc0ab8b868efb36cc0eb8ae4862f039c60c8ae5062e368a374c6e920661c92374c36712f225cc4bd82cb12e90a1e0f0832d0dda307435980df0dd20c3c057833d0f321fa43bd82d303ae36cc5a78a0b18322a0c0b9837f050d1ba660e832d03c2037c1ae82af181e0cf41c7c77b14010abe00588f082d305a45b541e198c61bb419686b3071e256419183af183a1b7c0f08d53066a0c9c0bc8ad50356298c039817b0a3601940628281829e06440a541e18dda0cb4359838f12b20c3c1c1832307e60ebc60e86df04f2354c19a833d064e2b5422581ab1b66203c01a83a70a360a0420a86e903c23f4c15781bf15b2079c3b2877d018a1e2c66a8d18871f0e3c631c6df064e2b5422582cb12d50e3e36f838f02f1135607384d498bf307462cc0e71acd2fbe424884b103e2fba61bc4bb0d1e12b2617c48b18252e2e1d38c2e8cdb141c24a871a8c0318040bc41478a1a06dc2aa80df0cda051c0c34b658dbe353258fc6df064e13e44b54afb83f61fa2557caa909de2aba181c1b7060525361b38365128a13bc4a6441381ce104a45acc3d09de319a0c6cb65116903ee2a8851701ce) (ReplayFast.packedGroup 6 0x245a17dc90f12410326062845706f61d7c25885810e2a1b0427580c9047e14ec17d87c4847f219c14b85ab124103264ca80c911ca24841c788f482ef0dec0dc81771636065c041823f07ab05ac469423f83722dcc4b2417783720bd41e98176824b03ec07c820d007e082c1bb83d51216018c35485fb0c1e08fc092892b03460dec3af84b111121c5402983c30c66334429d872b0e2d049610681a306f6082c0dc894315ea067c3308103024a1ef4395832b173508fe30780fb01f2083401f820b06ee0f5448587150bf61aa40d1823f0ebe2224495837b096213ac02983c30c66334429d8716896306e444b8d78847f03ec0d185fb0c1e13ac08189a3120208fc1e18717065e1c921eac0630bf6183411343a1837205dc13dc4db125505de1bd88d902070cfc43840fd820605da07dc0fb03d607d407e816d8c92244a07ec60d01f904662d5886681fb03ec12680fd01f607d40f881eb0d82046410780db02da1bd423d864902520ecc0dd8487016a1dac35883df07c2183c36e416d81b606e41bd847b0c9205b4089857112861d7c3a288971e3505b61d982550e1604a458883df09be1a7c13783a50f16109a08cc2f50b76180207ec40901fa083c25880db0a32140c07d81190dea07d40f886c10bf61b7435880b50375046628180fd041e12cc25880db0a3203ec0f88715037207d40fb86c10bf61b7408c85cb00a632fc6998cc11ada2b4413d8cb08233362408c870d07421ac207ec5bb01f607c416e850305c2044c17a8519037222dc29d89010b0213ac2048b1b11d903ee10586af05be244c106820b034603bc47f8a7f15ea03ec35781cf0c1e03f43338401049e0f5412a40fd83720dec4a1875f0ae21d144618f1b080a2dbc0d5891481f7082c16f86af1226082c47f820d0c1a05b435786a30c1e06e40e781a30b020dec1fb8407049e137c57a857101f61ef43c784050ae2317433680fd1d7903ee3af887101f613dc19784ff16ed05b60dc86af039e03bc04586a30c1e068c1bd82df08f629fc47581670ae21d143af8eed1e3639bc0b68b6e91ff082c10685150a32140c2598af511fe18340dc81a306f61aa438a8cd10c66014c4388409124f236449548ff8812183446ac20b05be0dc62fd822685f7172c02940fb920221c446a82fb06e203ea47cc2a91731172e37985ca834f04140d3899e91df23bc75d81231c6923be09381351c4123b646a892a824b38d40978f1882330dec0678119026204940b68964834f2edc5b081a717ed23ae4a18af509be0f9411348d991b204bc08f8e2091b33a7c0918e2a90270b744198cf31025219e35a886688af246c19688d8876f1bcc1db84570c4923a60cb819d0589234e19f832b1301230e2b887451f2d089e1668226916720a43cf8cb2911f353c69d4837897a1e7c1d58c06905b19046d64707959a1c1c493482391a62b1c40ec6ef02063092409c6ad0eca20ca3becc751946313c276877c86db202c566836d13a9202e65d8db319591fde6d9900f180a1e7c1d58c3e8fcf0eac6bf47c985ba0b143d1c197031e05323a1cc91182a1d0c4ec478b8b7a1f223b3c26f0f9108fe6488bb1047e313a000c76700011c1e6088c4b13aa32b43838c70847f276411f8bda8f0b23ac2a6853f111d1e0e2848a7e8efb32fc60a8c4f0a5632c23bacc91182a32c46b98c4e8ed7093420547678de61944125908c8ecb108c31542378b7a08da3a9c42319821d5460a8c53102a207c3f687528eab30d45fe8c93071e325a3a9c6d70ea61e7c48d47538dae1e7c63f8c93104630ea3a7c34512021e940f08849103e0f6c3f1474b83522b423a1c6ef19a51cfe4908c4309f6325a30cc619125503fe64889d91256313c37780fe8e3b30e44108c7c8dd327344908c43190a03fe1b680fe8dc330446568cb7071e312a1edc79f09721d0c62241a993b206a460a836d07b51b5e642882118851b261d1879f123d1a4e14b867d8de22f42336cca31922158463a46618d46100c1f889348c9b0e74272464b926607b40fc88fe851b0db4039828c88bf1bcc2db876b08be008a31ecb511a3d011e02383950c0b20cc53d460190fe09722f7c4230039173e66b82f6839b073411742f7816a0bda11dc23b046208d4719423b9c6208ec7a245c78b8e0c141808eba8b8f1e8c7a6458d8baa23b2159c2ab05660ac47ad44d591861c5a268c01f003603ca07cc0f90419133631d83b90fed0126147901a808f011c024820c8827104c65044af8d5a0e920d4c92b194606a44ec40fd922a03f45cd448384b62a9a225c54d0a7e26f2209c8e9191d0f4e105820f008a40021e7c3e30dae24d4272820b041e127463c423f86c208fa1e4c8b304190e3e2d584ae870730a42a189aa864f1e0c4cc43178a8e365a189c9af0a8630b2143c06508fe0a1a186c95d0a9e2bca181c3030a9e15044a743039292150c54a42fb85f6153c2a0898a85f72ecc2a18984855f25bc2a68b08843724e429f8936830f320429f8c3c83031b144fd417784361c5a029c053065a2eaa029c0530c0e2152042c0850e7d03ee40e89730a8225da029c1770b9e014c60e8181065a03ec5ac850d01be10ba0c0c32d00a606045af85cf183a0cb40bb805301f62dd20c0c32d1746173c0bb8c1d00f2061a07dc53b0dee1acc28b80e704be0e9c07d8b2912fa111c6b3874e81f7)) (q (ReplayFast.packedGroup 6 0x63404581f104f20dec01f811505da08a4032802d00a621c4015402d807e0174032808b03e22b9460c8a2d0d5a1a8c16986a90d5e032436082290c662c9c00e8167010a17ec7ea8251056e232c03f802d0c7a1484205846f19821994658883913b22aac5ed402d80fe18f4016407f8736347a016cfd5071614842b9837b022a102c1d2846f0b16188c52c81bd005a3e0479c8f47152e3e12016c37b034e240422d80c11fae00b42368789154216ac03f41a78f5213bc309407f878624041bd82b900fe0aa2016ce391f1a131c234802c81830cb4577408592020b4c4b28a69133a17ec1b3816880bb183401f80c90116021431f801d145a0b7c35481f104f20dec08a82ed04521c541ac80650762069c02980c110e217ec6998f3f1f0a38e401a805c834f0ec435686af0bde0e941f08d1e818318fc13b829f08921872042c03f011607c451682df04f20dec064811505da08a40608053010a21c4032802b8bf634cc3288f3f1c7200ac02ec05d0e6a0d2c0f3822f037e3d447ea8f5a8183022c0f8863301820b1c63682a10bea199c6ba40c1807e022c31981f115ca28b435487150aba3342045c60d007e032404580c103ee133400e40c1807e03040458069051217ec307892f00a6160422d8d3303c22b446b88cc080d303242f78069003a07ac2de81a683c3112c61585431359022e303860f011609f4658408b807e030414488cb0115049649780530d6a21742238cbf189e291460a408b8bf600fc064808b01820a242c0837b0c1e04940eb81e1052e0ae635a885d088e403c433879f0d061a4402b8717057205f20f0c871178e16ac43386f1065a2d4a092c0c10c1e00fc2fd86b505121604106820b018a0b4c480885d088e40b40f08125186e0ae625183ab0572217c45c80568573302c02b86cd16c10496307812516e90aa635a85c5006a3fb426285010ffa0d5c406873900ba389c297856883c307846278821192105a635a885d088e21c45e38ba5078616ac03f8c50824b0cb462740c18c1e0302064c1f50fc101a6379820d0416038c35786a30d5a01a2060c0c10b0204940eb81f708b605a402986e70f8a21c4064885d088e20a465f416982d200fc09281f503d617bc0d385bd159503265e78ba119520b5c0644169824a03040fb81d702d216042fd8d7708b632c44ca885d088e403c3cf805682d3030409281f706f6362415482970b020ae42fd832f065a05a2197c99503c10ae6060812503ee0dec6c482a9052e26540eb8581057217ec22d885d088e1e7c4d384f918890ae64ca8ac6855303044ca812503ee075c2c08a6905521bc45d28bb905962f32154ca6908b6217422385fb0f3e2f1a14bc6f11a0a264c5dc80731525069e137862a824b18340924173908a3d6a092c03f00ca2352064cbcf02e62b02034c6c10bde18c403440c186f600fc0738ae5041e07ac35786a305c2032407d8871134a17f46c480c1024a141c1d98600824b19b42b88eed1d2a39bc0b889d881f7147415c87052061032601f80e715ca07ac029851b041e1ab435186a90d5e1b0415c86010e16011c034403f81f60324307803f05ba068c3bd8a2d03ea117480e82c506b6236c0c981250f0a220c495860f034607dc3bd80c503ae0b7447481a70b3e2ad44688822834f13ac411412585ba28b40d1877b04a6064c82c81f7067e049423f816b07fa167a092c60f03ae116c07fc74315a103e63a38bb50552251205fc7fb103900fe307827b019203ec30780bf03e20f2460c80f9007e367c03184d1018a28b41bd80ff10e2049457a88ef11b2166421281a6824b14244778191033e19842cf40ff819203ec30780bf03e20f2460c80f9007e367c03184d1018a28b430683b506f6014c31980ff15ea0a5c4778a69133a139c09242978192183c05f8c19145a183407d81f10792134407c8063007e367c029863301fe2bd4354837b05f623644ce829685f7166c2c98cd0852f032430780bf00a618cc51684eb1832183407d81f10792134407c803f1b3e03fc1da80c514d204964b285fb024a2f1c3d4838f173103fe35686a30a1224d41f184251a3d02fe306827b017e03ec1958b58817f03ec05f858101fe014c11f86e702ed08fe195876e82ef31d4627847513b103fe07d80c906f605dc05f81d703ee07d411f845b0b02093407f81a50322020c47784eb07fa05ac14b8d7715a21c1c18887bb143d0a5e03c87fb0d2508fe2c0896514d221c42738ac70a86153461640bf81f605dc0fb81f503ae0dec0648509017e0f3c11f824d11dd0a1602986511a663e640938ebe847f116c2c0896514d221c45e386c50f3e0dd41978887061e0a14345843682ef03ec1bb80f900c60dc2092c5fb024905ae23f86311ffd04964388079024a1a2c21b8ba4824b2c8c26a40c98c1e183406440ff91b2065c1e982f501060f5205fc3d3017e29fc08940c9824a07d40fb81f103ae03ec2fd824d0482092c06482dd0ef623a406280f311b602f40b588df01fe0cb430c40ff89b603fa0b5c1b9128613ac29384e90d8603fc3d28849103e05ac2328747103a0a5a0b5c79f1386254c3fd40ff81fe2b42064c1d703720dec2c081770ebe12c422b82fb122e03241d08197010605ac11f8545111503260eb858102ee1d7c1bd84b108ae0bec46f82f507a603242e342fb91220bec2d588670a92) (q (ReplayFast.packedGroup 6 0x24ac142813303223c72047cd411a55021675f81231c7101e6307802b00f2083c2fd808513121e6436e80ed041607dc22d80c503ae28b437986c1072e2b4c14f890102061ca4568836506460c3c1ee83751962023c3cf8740811f1e7c36b40858056262401580030a120f7c11b802b000601e4516820b03ea155404380850ade1382042c1970322062203cc0030056251c01589890006155400d818b0c1e181c356802b0bf62624042863300fe000c11b86f9041a03140f8837b045201e42048401049e091c1178abb0c46023c43881bd047e24aa047c37b0786234406481bc80f300ac2fd8989010a18cc3798003046e1be410680c505c207c4089837b00f221c449588ef05f6236203cc8d10f4a21242fc80790fda31243cd8b74810b00ac00185fb131208dc37c845b05c207c4089837b04522404042810310e21ca40a3840908020fdc1278247037a1d043b780750b9a023c1b282c11ae217547a1414780561be400185fb131208dc0f8810310e20b84089837b028e13ac477892a828f17ec015800303e21be44c48237020600ac37c8003131208dc3948901041a03141758d4f1a7606ec478410391a22404081832d028d07c601580031312006c3c1418b85ea07c40c58813010d08de1d88631084611fc62d4227992214fc62740c98dc6032442441bb865605a61ae88e08217312c29f8c8c80071834001400b8b7a08540cc8b9c8007183c00181a3049a00ac16e8a2d001626240858ccf0f322ea437a86c10bf605a429386dd072e0e740c2c487081505a600181a303ee0b740158ba90ef62624516800b0216333c2fd81d702d105ce46d84e082d31b0416e86f5001616f424d86b10d860d141ef88e9018a236c27084eb0eea1e9405f8849103e1fb41ed813597c220846f040038056000c4c440c186ba2a42001c60d0005017e4078cb28007017c001802b0042042c667805b19e617ec029837b0c1e34cc0b94095988e120c5df405f8216000c66780530c1e21c202dc1f116f9000e0158003072602541cf82ad02160dec1f083df0c1e0fd41f8805b00a621c46998f851f2a3e6406084a706fa037c74b405b804205a2001c05b0056000c029810b06f608a44d0860f0bf621c46998f8d1f1e061420083fd07f238e47cc8f95014a04d4060805f0e6641ec54e84ed194506160298d3310e200841bd8185145a05f20c2c6af095d016e30783950056042c001805310e202541c5802106f608a42fd8d331f1a3e140c28a2d03e2303c3518f3f006a016c7cc893506f9016e20484030a4e38e47ca84c300b5061602988711a660dec0bec27502e5000e010810b0b7a000c0b4c215046e18cc13740038c1e00ac1ca82b9021617ec38a80950de60e2c1bd8229000607c460c8633037603146688fd5030a0a841278487081613ac0b488710dc21d5460a84731f0e3d2c79d8a971f2905a60be87a510921fb41e1882117f20a8c64040c98fda29a45d283a910422fe2001c02b072a0ae408585fb012a0d14480837b090e03243cc87e900ca0b4c12582410ed613ac28881690ae2040c3368f8b1e9e3dac7cd8e3700063e4a081c3c30f4a1c5c42487e315160ea454440c98056042c2fd8487072a0ae404a83451202006c1bd822901921dac205820b048e0b4c53f837d02d206f2064c02b072a0ae42fd8227072a025429384eb0b7a1bcc360820b041e032426c81d7018a1b0c3a78103034a1d4a113c02b0bf6102400d82c70e16089c17a82df810e062a113c021044d0b1e2de80210ecd0ae60fb862e855b0e6c4c442a9861e1fbc3ff837509490a7e3298297931216f413eccf30ec901e6480807906ba2f12117c6af0d5a0e944c441cb9bfa072c6fa410b8bf6042a0b4ca6910e22e940b483c305462a220ddc29f030a3342085c60d0cad040e27581d706f61024081874f124d040e081875e81930d7c56940858bf6195a03ccbeb18aa3084633848d0b4500fe23f8450805700ac01f81c1021627f403c8ccf037501e601f802b13fa08bc08581c100f20e4c36082dd0ef61bd41ce85e320b21144240865680f3042c015803f0382068c03c8085012311fc1d8876a810b01e4290803e80f300ac01f8085005600fc064822f021607044fe81bb0b7a01e4350809080f300ac01f81c113fa06ec2de810b0c6208bc156825320660b744d1877b20b213ac06281a303ae19cc37a86c1072e1ac4228848908de183c24080790cda313c25587f10fda02bc40a8583193e12fc55e4079934601e44ab80be83cf2b1c61e40c9845e042c01581a303ae00fc0e0801f00421dec339903313fa0b7437a80c90d8233dc2dc80650c1e0ec4288845b08160e94306846f0b7a014c37387c51a66079a117c10b005600fc4fe80c90bde06ea085c03f0056042c290808580ca02120f3c36d12ae206205fc0bf0e2d06fe1b2836712a9069e1608d2c82171834085418d8dde2e42085c60f0bf600fc015867313fa068c0e0824d0e2a1dec06281a303ae40cc16e86f50d8220b42de865702161b740428ad30d6208dc244825309d6116c4ca818d09560f7442887a50ee906364a2808a82170f7c08540c1986a312c2398be481172aa46268be70f5e30b2042c7c900bb064c269402b81160ed4307808b007e032402e802b0aa60074032852108fe0ec420583df050d00b678e83871ed900ae02e808b007e) (ReplayFast.packedGroup 6 0x1a416d81810416075c06580ab00f21c82055c003002a01a406082db0416075c055407980f22622055ca150f3e0cfc40f8925117a24a441c80aa819713f449780cb13f206ca065c5f9019506060348015018202fc0eb891d0b0224bc0de8db310ce16ac19f891e8197046450a40c180d2000c16d80c1034607ac09640c18006119c0348651002a13ac16d86c101821b6c3b68ccd021a022c16682190aee008c846839c8183000c00a8069208222d431a858109d602fc0eb80c108ce4104065808308fe0ec43ac876a818324bc35980c1201a1fda065c4670039029e0f5862c81170b6c06980a705f101a600a84eb00060b6c36086f300d2068c3bd81eb03ea022c273883f19ee02d408781870195022e360800305b600543798069034607ac0fa81d7208207042de883f168e094c04586310bde347a045c94d0d6622d404584ef18d62fac3f38c5480d31bcc00a800305b61b0403484e7017e07ac0fa883f0b7a26243608003002a01a427382db0de602fc0f581f5107e1aac275858109c606020d9ca150d662174223833f123a239c68d88f6802f005c05e810f10fa061e0d08768830324040c0833f11ee2fb448b40698de6000c16d86c108ce02fc0f5813501a601a4083c0b5107d01a609a80d3017e07ac0eb800308ce410400a84eb0c6a01a40c387030e160304083846f0b39061e05a8766826b205c00141078b02240445a86b310ba111c3cf8107106e3102083c6b3062220e47ed8aae814f041c1738009029500562fd8003002a130416d81350dea068c3bd81d703d607d406d812d168e02d40c58253131e14b43718849103e106c11f80a710b612fc18140a78dc6212c35987fb014d04d600a8003017e07ac0fa81b303ae04d412584c1045e061a0d9c1d709820b6c3798123102e036c12581b3048f02d44c741b38a5a1b8c427872f1092207c4e584bd023e1e7c2d4847b04fa216c18181b3064d079e28a859c837716ac08f4187867e240c2a18892823f047c25c413580060054091c0e7102d047e1ba884f03761b8a05fc62d000502a618d80618432192200ac5fb00060b6c05f820b03d6075c40b80e9018a035c36080610af202a400a826f10921fb409a818703cd02a637a80b5107e14b43718849109e1fb4397811f0e3a04d40f389f9049e02a4667411f903e12e43cf86890d1e047c12384230c62347a08fc7ed0956048a030c00305b602fc10581d7102e0314820811f049a0a5c030818684df26dc653422f845e1b8c424881f067e1b2208fc11f0fc6079a127caa30a7e2aca030c24f0d8a1c9c030853f0cbd093e37183a31092207c3cf8c830a7e30fa126c24b048e29d44fc424b823e1f8c33e87170d8a246208fc11f0d061a043628a2910cd047e37187fb1092207c08f424797c614fc2a58bf083771b14363833f11f5047e3f1879f145102fe2fd81bb0496068c3bd81d7018a06f405f86810d8a254c12340bf8dc6047c05f424b8376160448081bd048f1acc42e8717205a1b146438923188a1e5c4e7422f8d8a19aa0dec33f0f0906ee2fd800308ce06f43bd80c5034607ac0eb81c10dea0b6c3608b47025a094c2de883f0a5a1b8c424881f083608fc05f81bb097e08ba0f3c0bf03ce1a043428d3a847f1d1c3cf8952837b17ec06089010b02000c35983490e2e10440de86870a5a1b1469f876d17aa273c1b7883c837b160400189a305b61acc0de8849136e1b8c34186810d0a1b1c42e8349088e40b41ff8237018a0be40eb84b913de318211bc9a3095626a46138bbd18ae30c20dec81f0fda0c4434486f10cfa12e414c81bc81830c4c2a680c0845f0e0c2a6853f137506ee0dd854d0a862a7a0f8c77f089d06f6377868b09562eea0ddc94b0a7e253a0d9c4351fb5062e077847b0c620eda029c9d100a61cdc64d41898dde32420becdaf0e9505de31b8481077a2ae20a3c8950a922452096c271141d049e1c883a718a103261d589e31af900960648024814f300c6408ac306ca029a092c8e711ee0b2c48b412399922a9208fc8490e8e35ec4a9411b8e7e1ba4562410398ea24ac62784f10205041604083b11b3d040e49589d906ce05da076d01b141d032611b8714818314fc4df409185821732043c3b308f5021648d8c3b18fe2f3c4fa89c880b71ea447c898c80a70d9c4e8403f86ca0302015c02b1c3a04bc744402b825a04ac715401f803e04ac08f8e7e803f3a2408d8e9e801704cc0938e9e80071834001802b0d8217ec00f86f505ba068c3bd8989145a183c02d86dd15a60e5c005901d02fe00fc015801f0ef60b7451681a3001640740bf85fb0f3207dc001860f00a624ac37a86c11312016c36e839715a623a40d98641049a1bd44a184eb0b2200540828c008017007c37a82dd0d8200ac4c480030c1e17ec02d86dd15a6068c0d981f5145a08dc00581630589002e32b80870015016e00f81a30056000c16e879911d206cc284805a80f30f7c284809080b70934307894304f5007e0158989000600ac4a3807900b6014c307887106f617ec3288d331d2e007c064892b0226046c75f405b805601e4029860f10e22684010837b0bf6037c0648af501da0ed402d8085123605a447288f50a960492042c0531a6619441428409010903b6029860f10e20dec699865102f9032603c80530006183c438837b0bf6194469985091f32))))) (q (q (q (ReplayFast.packedGroup 6 0x443c403780022b2200dc5bd0ec9006624b8128801f019c01b83090076006400786a900720be437f86a7007a090c69080c70de61bd413a8d8d1b2a006c37e84410852366467e8433183635640b8899b04b62612139c6b51afd09c61b586b884df13c423a421586c2200a0e8c6f103a103664f5898680e318cc07b854718f611cc15b8643054216fc038807b087610fc324840d074e085432380d9016909ae2128cc484c72cb41658b0482431afc24a86db021a2e3c69e8121049f0f7c418424d946229341658a2284970cd45c1421b9712086a123c335061908fe24a85070af508de10c8d6a83671acc0d988490dc61a0469741b38fda06ca117c3350a65088e09a817484371c5c3768d2683ef1b1c362864e83eb0cd44af41eb867a177a0f3c607026a070e36f86948383101c26e41bd8de2285a0adc15b013106ce3f5831083171fcc1c6417d800228c42778a3a826b18b409a41638002216209ac00110a9046e1948bb0822f0cf43e6410f8de6070a085c0d705b61b040f681170f6a1ecc3294103867a229a07fc0011a2d03d623c8a5c80ef0c2403b829c81e7000453740db81a6038c01140cb85b220a2060c2cf053502fe16e8a0e8087010c1b440b78dde0212053c0a7137a15044cf40a78a9e150c5fb409583be219a048c001044633a45eb40878926407a042c3ab0f2101d64e2820b03da1812034c01b07cd018603084ff09e6228a030ca3309ee2292021c53d0a8e287201fc21b0a861534513402599c6173a00ac3671359000e2ad8d6e800317ec307806100021b0400a86f505ba000c60b8aad0c5a07ac0fa8025107e00fc02180b501ea32c201fc015000618b40fa81eb0d820b7437a8025107e205c67b86db155a018401f85c1073a030430d84d0807f000c3168069004b183400a8003102e03145568c1705ba018400086c1007e1e642608989004a1b9c07a8ac118ca246c61d8c7f06ca13c429f8100807f0054001862d03d6305c16e812d002a000c0008aad182e18b40fa81eb03ae205c16e80610c62062c01f81c10bde16f468f403f88b606fc062845d06b6094c0c481e115a2058c0488fe6803b09ac50740178c8a074a00ac60d0002005c00a80030c5a075c60b8aad003a116c01f8d7700ea042c29f808480eb21744058447116601d200ac0150006305c14b806080eb2f3c6528ac100ea32a2042cc8517922adc6448075858214d200ec0ff177d005e0308b4b002b18340018c170b0200046bb80150ca234cc139801d012a02fc0eb81f703c2005a00ec0cb000200540018c170b0201d405f81d703ee116c0f0801c80eb04d405f81eb03ae018403a80ef0aae000400a8d330ca2000c60b80850e06021c23f81e6810f34cc32885811ada15c43368e0d00390216000816d0e2a15c43368e0f0c4901d60fb85b4803b35dc00bc85d088e22cc658401580060b6c60b806100021bcc318801d002a1b6c03a8135010e06cc0de86ab017e075c0fa80850aa62fec36d863101e6005c05b831d0342020c38083eb07de116200ec0610006305c0008135014e036c06980e3016a09f400e40db9aee040a053c0610006305c06d80ef014e011a07fcaa71876312c2108c46810b116c2c08d7703c202145f9811a810b246c08780848197186c030407583ee16d436082b90b620ee41e6869905f218ec3568833079a098a030c60f00c203fc0d181f503d60b7451689890dea1b040018075107e16f4096407580c203fc5d481a303ee000416e8a2d0ef603140eb879903121ca422d80cb00ea1d041b2830f06ea1e7c65840cb8e52058c1b280ca82c7116c0b140ff8c1e01840018817018a0004260862d03ae2ab460b80fe82c70c3c447837518861e7c61d40ff807e2404394816280c3183c0008061034607dc0be845b05ba28b4507825303ae03fa0bec00100c20b7451681a30ef607ac0628d8903ea40cc0be41b380060b6c1e9831e812b1adc04a8dc482c3067c43e40618c1e000c60b8581120208bc05f81f7000225840308cb103ae06cc4b08160845f00040018c17026a2f6406280e701de08ba0b0c581120232c435a816080c3183c09a80c500c2000c60b8607120216040008961017e075c0b1c45b061e0dd46588163030d01860008003182e1b0416d813501ce03bc06d80b500c21b545ec80c5045f02fc0f5817d82da06e40be40618de60c6c03086b0837b08643b341b382322b8a0c3c323061e0f741ba841d0d1e16ac2568c42830331a462184ed192d058e3cf8ae282c3403420e87cb0b5632ca087cc3b09f6324a083c36706ba2642065ca99158a2a9c1c78ac0818716ac06440018002305c00140018c0e0002060c511171902ae077816108f501e635983230e2e0ebc1ee86850d8a08da034c24103ea07ac37982db0d821b6c41f831f0b7a043c27a401585b61db4086801501a612740cc80c2808f02d413e8022802b119c37982db0d82333410c8106800318342fd800300d201e400a862d102e07ac06d86db05b61b0423d80ab008e00043da40ab892a1b6c27582db0d82095437f898f0c9a0e740cf8b02810f036c07782db0de6091a03cc0bf03d6000c0348817010e01a405f81f503d6192400a84eb00f21e4c20240798006048c034c5fb002a000c16d86c100d2030427386db00f21bd40d1877b203a07d40b1874c80f3000c00a80c109ce) (ReplayFast.packedGroup 6 0x184436c84c106361774004857100c218fc2ab83bd08f602ac2ed8403000a05bc0ae84590826197487b815280c3075c260826304f60c5c19e806106ce2b1a06cc05b00060ba202dc0030b861b7c308805b07c614440868b8d01832434595405b80b618b4040c0030385016e00185c30dbe184402d86d90182020482081d70dca268c0f5827d158d02060f5863f0dbe075c408822b093e1b1c24585450dc603640408c1281b32b1c372895a8183000c2e186df0c22016c28d8d67039e039c07286af040a02a610e80ea80b71b7c0eb80a901b2410438a899501820a540f58b470b86016c56340c1a0820b6c360855d0e1a03ac10480c081d704246cd40d98dbe036411582cb093d02a609186df03ae170c06c8297102208ac363861709e6151c56383530dc616dc424881f04d612f42c2895a80fb0cd46b2404b821205240c983188007000c02580010dbe1b3c031c1b11069000e02580030bf6183400080630dbe07dc3d08d49067208bc15186e30b56047c45f8849109e075c40f872f024d018e032804b000617ec3068001015204a431f8081053603ac0db847f020a4014546807d00c503ae0fb80190dc62124427881f0e5e0cd413380eb0f3e31442a281d7074e0e4459641298152000400180f1866a1f7c58440a980ca012c0788521036e2a340a780dd015203c42908065009606dc0a780c500020cd42fd81f70006237437188490fda2c241518c4915e103c6000860d066a17ec0fb8065022a012c001822904f21ad400c86e31092213c425881f0e5e04a4216863f01020a6c0758781074e03c442e815b162630bc596415b986611bc1c2866481e334440ad8ce681d72c14580879f17163142054c63f010211fc082900500c7115440d883113be10aa025c0630096000c00086df0d9e013e31f8001017627bc054824504820a843f28193009d02a600080bb0113064c3fa406380021b7c36780010bf6000c02580630aa607dc2908287074e01ec3718849103e314454789d3066a0aba03dc33511b9018e00085fb000600640fb80710436000403882ad00c501c619a84ca80c7256c00c8717066a2baa025c003016e090405b80010dbe018c02586ce80c700040fa8b8903660cd4142404b8db600044f782e719c9006619a83c6800703c4025829b077a00640ff8002809703c405485fb0c1a06bc00086df1a920ce445f85ab0d8a092c239804b09d6140c371811f1092213c0eb841f0e5e01c40448d268097012c2ac8001046e0b9410c81e91ac2349c322824f0d421a7c12a81d5074e094c1e0404b80f607cc03183c501d6012a127c2e504320c6a11bc677156106be03285eb0a360fa41e283b30d561abc24c8807103608640ea82510fba06ba0ddc649147903c600080f10dbe1b3c0aac63f0aae0ef4032851b1ace095400c80d50d561abc1e5881b043208dc1288aff088103c600080b7048207cc36f80f10d9e2e3c127815481e3000405b81d70bf603c412e84eb03760ce212ec51b01e302a42fd800101e22e2416280b703ae1f646d9900f1a4e0e9c12e80c504d20ab6171801c84d31ad4480886710ba1a442d5902705e62cea078c499092e09a2054c5150bf6183400080f1055a352419c80a9074e10041e283b3096a201c10c81e904a2358415b8d270c8a336c62840a98ea2340c35086af01510ab603284c881e30ab428a85510002186c1de81cf1666367c14380f0855b0ab42a885fb000202dc12382d917120ae216cc6df069a1b3a15cc1d700020ae4163c3a7201e0b1637786268573145435f87510ed61a8435386af1b990ab61fc847f0ea2340c35086af0932125c13480a981d602a2134c81b016d06be07081ae83ff00642ad83bd039e2ccc15680eb03fe09a432442ad83d207cc235881a853f194c211864a80ff0f8403f429b87fa259a14cc69d0d2d09b666787c104da008a03ec0dd00f90a5e0108d5682e305c442f427d86ce0d744c9427586ce273a139c367138d079e3778a42816f09cc0f380b70ce9040e19f810284e702dc00081e70dbe18b46d141358432055205bc25b0c5a2e2409a80b684c70cfc19e889e816f02dc0d9c33515f105c61778866816f02dc0b887d90a8e153c000833d127505c612d862d016e0cd40b881b30447088c2798b1684470cd459841b3816e0cd40b8833d044606cc40883bb0dde27c20d9c33504c61bbc3068963164206ac0d942638e2e17ec0fb422396161b1c38b86ef163105c619e8335044602dc12d851102e2098c46b84951ab6357412a86ff0241098e12d8223106a09cc05b8335025105c611183350dbe05c434a80b704b620d41318273832a1cf2131c835034a2bf40d9860d04c502de12d80b70a9e152c1398ce1075a26ba139c6df02c6221205bc25b016e09f419a83ad0dbe1acc34a85fb075a145c59d860d16862c9437782730622215c1d3883906e609d443d8b3e816f096c05b862d038502de19a80b6850b2c2446e8170816f00042fd86b316122c9405b8b3a84fb1b7c0b186ce84f70cfc44042758c1a01942a882551a061aac35784971a86086411b8271859a094212dc25b10a901ce039827084b71b7c000835084b316ac223847d0bae1e7a121c1e30bd106ce359825918a61a043964171875606ca094cb3116120b2c57c40fd97de2c241d58af8818f03f44b7403d9136232467588b08077)) (q (ReplayFast.packedGroup 6 0x2ec05e80d518a2207c41c8363070a2cbc07b8af681ab0d8c59c40d186c62c1a05ec363168102ee307803f0bf6000c471807f014f0624037407f800632e203dcb2f1a3a2c1a039cc7509da313a02fcc150756313a01fc60d007d01660848562807f00fc02c8de502a9016602c8a65000600fc00085fb017a14e403980e501760b9407e86e700be03e43a8405f8d6a0e9c053805e80e7145c2a88a2104be125c1e280f90f0d00fe02c803f0a2e174403e80d0807f000c02c807301ca031403d8a65000234942fd80650176086416680a7031200fa039cd6714ca062428b855104be0e9c03d80011a4a029c2fd80dc807f000401f825080b3183406c807302aa183c001813501ca03540a58daf000214e42fd80c500fe34cc02c8b4704a61c8c65f40599b5e1ad43738857100234cc02980f100b1052e03e87d3171d03c60ae80f080ff146c03286331422052c1d9807f0309057620a8c90829703540728d43103620c44ef40539aee26c402941358a360194084814a80bf1e4402f40fd83d2277a039c07301b2000453580030a3601946b381cf0c1a183c06280e50bf606246b680fd007f075c01f40fd8c92086413840f197d22ff45db899f05fa2fda039c60f0c1a000c06c800114d636bc09a80c50bf62f6403986b506460fec187872f01ba0e9c01f80f100fa2e3c1ef823e81e319b407e80f0807f1ad418783750f3e00fc59c40fd83c62d12039cdaf01fa27646518b4515a230540eb81ab00e504d6032851b050103f64ec8b4515a2090c60a40dd8d6a03743c88ac481b302f46f280d881e32af454c854717962b346b1858681bb1ad43ad87911671036600180d90c1e2b4206cc0e10ab2000400186b501ba13ac12f83a701b2182c69281e5031203c43c885fb16710366001860f000234940f28189147e036441c8b41165e211c57b40dd8002000c06e860b03ca06245a280f18002182c69280d881bb183c80580011a4a19b40f28189147e205406c8b41165e2a1457b40d98ab2146c06040d180ca17ec1de804a818f23042a288c48183078c3ad8283007f1ad46d44019919a2932001c00302c605d4001c0190006170c01f80b7999a02a60008d06807f070c00c803f00e306d441a403f8152000c00c803f14d627bc062833500e22c2405b84f9166102de0638d848153018c00c4083821a1b6c4f7851101a203740118cf707be139203ec2e5026900fe30d900b018202da00cc019015204a401f40698c86085a01fc00300320004820833d125a03640348019067a02a48208001007d01a638b8ac70de2075c0d18a16803300640e1404b88fe14842a981f108161134446845100d2020a00cc3350bf60194054804b0032237423f85210aa60cd40fb807d1092207c3f68d8501e22cfc4be83a703e21134157821a81e311fc29085530c6207c41d38c510f862c7200cc0a900061ad400c807d10920b14190813b062102a6025800301e202a46b3905902ed02a636f85c301fa1844025851b0ba20b9405440fd8096146c2e881cf01f30864084823c81e33794025407b81c2145c217404b8006012c03d90410002045c09480b703ae170c07c8ac680f7012c00180f100f601f44248335161203f41d48a6681e303c4025c04b0512012c00185c302c202dc100860d0096170c0018161016e29ac0af815d018a02dc0eb8a6b0d6a091c16281b310ba219c81386910b560bcc5388969034e2cda0b0c551036e03843eb84c882bb02dc0eb8d03048e0b1a025c1230006170c0258d0b00060572025c04b0006170c0ae815f8bf60802025c00302ba075c025415d816e03842ac85eb078a0b7a025c5c30dbe184428d82410096000c06280e114d61f6456386210b561e7c43388270d1a103c179822281b3000406c401b8c7e006c1498b80826f1c6c09b825e817715440dd40898a2202ec02d818b0111056e0ca819313c1030639e8507034206543fa800915cd02f66f281ae81031bcc13240078db20b6c3608b3d07a602f46cd831d0bba17842ec85e7059e001a018c6f30c661ecc33840038102000c0b140058c5a2fd401b400382b6001400185c300621434086821307c60302018c6df0c221214018415b82b617cc002808102b6000c31681ed04420574084831882bb12140d085a482b7001400185c30dbe14843088081102e118c1f0815b0c7e154c23f83b10816113c2e4858f0f65056e04080030c5a205c0eb80e7208204a44658ac7067a1de2094c33d02f9049e36d82db024b082c1e9811fa0a20c7a082c503092a0b6c10580450d82181443e83df033e15da055c0d708a90016040816301020b6c1058005015617cc01b40ab800a17cc05540d98d8e0cf451d40ab8102205c0739041018a000c29689a303d6018637188490fda1d8419e8a3080b7043414b8cdd106224f2002c0030b861b7c308805b000a036440b862d03f207b403086c107c633dc0558105053605842bb41058c7e18b40f681f9102e33dc16d86c108be0f8c36c84d107a60cdc4158d9b0caa0ff420185d90bce402437f844e815702ac030c3e30db2140c24a811109c90016002862d01b1001602d80030b861b7c30886d901b20b6c40b800506fa149c030831b0012057c08580ab824a0d04126406185b61b0436c83d3167a366c05e85d90012057c358400581b2205c0f682db0dbe1b0402d80030b86) (q (ReplayFast.packedGroup 6 0x1ad4433885d0d1e16ac8168c43030212aa01dc73f1a76310a01ac011007e1a52010cbdb042a324200cc40d0335004636a875d0c1200ec01a8021002241044d14011807600d4008862d03da075c40b8045004200fc4d18345015611bc00c833b120e0b0c3328bc310720e9c40f829f1052018a01dc021006a004440b862d008a07b432484c112fe364201ac035007e016a01ac0210a8a00d403780210a8a00fc5184035807e008403e8035007603846b38db8807700841988dba806b152429e893901c2359c021402180221b5435d803f00d200d416d88172082118c091862d0076008429290310df615b41ce85f70c5a075c40b904100e600cc205846f149a328413982c300bd00ee36a870f0be240c409c8072804301a401a801108c6008440b80c50246410416d86d50d76020c04290310df60e7456985f70076311413a8c6b091613b40e58d3a810b149403440838c5a075c2318021102e0314091904105b61b5435d803f0ba600ec0398139006640c437d856d073a102c237808313ae31cc62681ab09da1e7481a88c681071e7c412881f07f620e43328387058626cc2c4807f89da28c2039c2db023d00d601f803500b7218459840358daa01a429290310e0617dc3048011006a01cc02d83311675016e03984a1007e170c04180850112016c0c5809d136a2be43d6807f15d902165a1803f162e122c27686cb0cfe2be404380850f5a2e245ef80970ca22cfc322828b0472390a04bc2e3162e1d2404e905102a2071c59281c9063d021e3778b24810b16ac01f86b510ce3fb40eb82d303160c6a041c33100e700fc52b84a1007e170c4ff836300e628ec044805b031602744da8a23142e01fe378804e80e7122c36581e700e500d62fb803506622cec0088069006a0cc4304803f00de2d0c161808300fe1eb2041c6d50c12149481886fb0bee04843828703010601fc5764083968616ac35a86f103a2219c3c483a703ae11bc239818b15f204dc0f84035807e27fc36a80690a4a40c437d85f7007e00d40908a30806b17dc01f8a57007e01a451d8609007e21ac4348a5f006a01fc50b403586c61b2c2d586f1006a074203fc6d50dc901be1988b0880d300fc03e80110daa18b40f682db0bee019201ec33b11ed004601e80690022410409189a2802300f4304852500d201fc01f80110b8608041688083057a0cc479a806f1661020e04182c11e6a01bc5264083949214f4520406f8afe15d478581951e6d00462e180110a7a01ba034c6d5007a149481886fb0e0617dc30486bb007e170c0418087010a01a2045d0070f7101a616885c30402025c1908069096e363a034c7f9107236cc35a830f10ce16ac0458331167e01a459b408b94a601a452a408781061b5401e852520621bec01f86bb0b8601fc042c0b7011618b440b820301b607743dc407f807e01fa041c6d5007a149481887050c1200fc16885f70b86048c1008083012e0c840428331057a363c43385ab167502160428d8f0582297a042c867018216ac4fb4083807e048c03fc82f14f101a6034890880df187c0ec81df14d900f603780830bee1b54304803d007e170c16d8071024901ee828831a80e30b6c316881701d201fa01ec5f7007e01c445585c305a2080435a808500f60cec19882c306ca031c6f3803c810b22ac2e182d1040202c4043833313da27dc04289da810f228444c88a9010b151416085ab1b1e219a041c6d5007e170c03e82db102e18b4077807f823a0c6a03ec07d06760cc4467407d807e1d5c457407b86760cc4458407180e20cec19888c480e3229419989f280df075c01f862d012d0196110831a80c723cc2a28910807f183c01f404f8d6a152c0424035817a11cc01a403f800200fc367404b922a151447a403f8006000401f804f14ca018a01fc07b000200fc02780650bf601c40258a650a42000c037807d0aa60a1c1d380a7197101f665c86b5182a0624042407b807e013c53280d880972994001806f0a4201ec02583a70312037203dcc4f1972098407280c5168a053c06681b713b101be5328226809f1834001804f0002183c031c3631689013e307804e80bf1fe4482404f809e20d4288815a809f00fc02f804f0bf60004001806301b201bc5978c9718ba122c365873b031201ce2d5817080df02ec08a800300fe06242d58545074e000411480030d6a0bfc18788670e5e075c1c8806f10de0d0c436807b12da105c15d8bc108e211dc856406f8a8a1ad419183dd0b56219c00182f10f3a31d201ac5ab0d96219c01a81db05de217c248808680c7000c6518003000200fc2fd8c4f0a8a062435a885d088e32e42b5879e809f183c01f80010006013c29c85fb01aa314441283dd00c6034437b836300f62f4c58a404f8006328c01f805f000617ec62780fd00e601bc03e8083009d01be0018cb918a201bc412868b07ba12a42768c7480e7000401f8003189e03f403989ef018a03c40728b3881e327bc06287a700021ad407b82a701e101ce00180f918a201bc412868b07ba01cc25440f98d6a0a9c0c080f881fb000c34d40f985521a243458843083903de4f780c501c903c64dc818681cb16ac35a84bb0f22209434587b08177000c660405f807e183c05d800300bd03660018c4e817b1ad419188670f120fec17783870b0e3fb426285968177000c30785fb0002) (ReplayFast.packedGroup 6 0xde5cb80be806b3d541168f4104923d541188f7c806300c4829817917ae087a018c5f70449008622880ad2095005e2d78016803f039c43f80fa8037006c08a801d80061c7a00dc1a5022a000c099812b00ce00e400f8e930a1e005631481128023000c12d400f838a081c0008cd6801b236c2cf8009831e265a003c7110861001635a86b71455000e00282db0006002400386a7041e003c2f6800c801f1db4666821d0342036c1f28772800f00242f68003000a0b6c36080090a52001c006c005001a0026001800501fe001400d8817007e0004004862d008a019c2ff82d102a60dfc1c380cf0262023413f4009800a006c001803d102e000402281ef002a2192003c463016d000e00385ed000a000400180090069003600180010bee0072004c5f7000f002400280072082058a004c0050002001c820862d05b601ec36a8020800f0014018800f000e002429680c50252000408b806080130014003803101ce058a003c01b0bfe001400d803f0076003c01e8d89006207f40f7800d12c2000401f80f505a206fc0f782db00121944699812d1bae001a004c03f0002075c0c4896101ea06fc6278ad10d6e00247f3825315360b52006c001018a039c0b6800d037236bc0d4400f8062001401e801b03fa07bc062803f0002010c007816301a62b840f5804104420de2007c043003600c4002803d03fa07bc0eb803b007e00040c4800f01a62b842ff87c505a206fc07a8ad1006e15c43368b471ba6004201bc0470ca234cc2b8866d1efd003e1df803f031218ec06280010bfe0b440df80f5001e00dc025843911fa11fc4468309081613ac0f0888e8097149c1be87c50372328c08081ad1e21010e00d863b000a00f40fe81ef00760b6c000816d0aae01942ff8715053101062c08047125e268c03c403f83f618b201dc60300370014000801b007500f631680048077000c01aca51067a32c2018c8170009006e002801b00021b5401e862c80370004001801b003b040c527833b1235006e16d80010daa01ec31640158d7a1aac35285b30db620c43b1802280132b344ea8d2d1821001600280090d2900461298fe68013181c00480030ce900263038008800f32fc42280071971002600280031961001e2d781d2800b180c30780031a8e2cd2001c0350b86001c0188005006a001c01880030c5a0b6c29080eb00120162001c035006241040038011007e000c03181d70086205c06280e70036016c0f08443003a00ec02085ad002a032460a40418dce010200ec6390e26154c14c803c8037205c073846303ae410416d801b003a35dc08380408087018c01a8031000e0044360803f0b86080c03480e301ce010c32c85c30c22012c60f82c921d1012e38985c307a21214025870b059219e2025c3e70a420592021c5c319ae338c10186f319f6307c21286148083258480788670b56015a01ec10900e500ee6238cb301863032007c8ad001e24fa01bc33b11e9003e51c826f145d001e01a8051102e18b40fc81ed000e33dc0188463021a1db401b83e503421dc2003c00f0be6001a007c03500a218b40eb8817018a004416d8003001e410407387c50076007465f8db306ce276201dc7c503ae010a007c03500a218b40f681f903ae205c062800705b6004401f80030b86019434e869f001e0df4530804b00be014c01d8041007a35cc2958c8880831c643a480f30cd205fc1cc403b808235dc01d833b02d1017e360855b0bca02aa025c003007e004401a8817018a29841be85270c5a0b6c0fc81d708ba012c3a4835b18121fcc033823a8097000c008803f14c20104021cd77020e010a007c03f006a18b4008800309820624007804b06760d9c44a404b86ce24fa007ca61001e075c025405386762392006c00d13c9014600385f3002200d40189041000600fc03181230b86080c0eb80511a62071405f4051837e1f146bb88670b5632e2025c8670b560cec490403b90ce1a3c2d5803a80830cec0254031802200fc001802194c20cec495400f8676051a006c33b1175001e01a82db002200fc2e18021001e001c3168817008a00c416d86c1102e035c31680450db6192c24d810f071607b426182ff19f6174c29483e514961bf413b8077028605641ec87cf20c6014409e85dd001a0b3c0a9400d856e21dc213800c8063170c08e86db02220c7a007c10d016e118c316849b042600da003c021006a00fc00788170c5a07b40188105000d00c631681ed102e0414093400f804200d416d8011007e000c2e180f505a201a467d806303ae338c0228b3d07ae003c0a94021806a0b6c008803f0006170c01084c10c5a205c0eb80c50082192c30886d900be00242b8866d02de177408580310ef9010603886d90c21008600880350006205c02d86d90082039c37284430cda1ad401089d88083016c01a8041102e0b6c00886c1007e000c02f80530dea176c03a800680a7041c31681ed03ae205c06286b5000e177423d80311ada36cc0294041802200d416d86c1007e000c2e180f505a2018c1018ce300b61b64020806901ce02a46cd803302a6022a034c8170069010636c803f0b860044001803505b606e418d8009023a01040228069062a066458d8915112a06ac6114069806a0b6c36c81b90022000c18e819f0cda14da031c62d0069017e36c831a80b700fc0088cfa8087)))) (q (q (ReplayFast.packedGroup 6 0x8c00786eb09a2003420387a28017000400180530013015400880090016101c20083f70c0618243bb86a30f321b4434f869d0d42148c00f806703ae142c00086ef000e00140368021006a083c09f859f0056157c3d5801b00920e942478018806b000403680050dde24b41878065015e25045118035051900860088711000210c42a98021040642cc0b5842a8017001c00880090c0601a402a86ef081a1ddc35187990da2148c00f850b00020014036800b0aa6011c0a6805f0f560124191848f07e6133c4a08157142d002e008800900d21ddc34e8711001610c4028842680170044388806700121ddc00580590002182402d801f0c06001402a86ef0d461e6403683110f7600e40d28a1f00c901a6008800b0012180c3bb86a30f321b4400f80670e22001c034805900aa0004036806a80b3004435187990d3a00043d5892d17fe0162036c53f0a8624da035c6ef0002075c528811914ad01a60088001000e0024304805b003e180c00287770da21a7c291870b0a760154377804709ba05342d2805f1a3e11bc3d5804b80622062023c0110d46083c06280550dde14ec000801f000a1e6429181a50b2a00343d5834907fe250466a8a16806300040188a5680170024008800306f61ddc3518523001a101c02e40098022000c0338001001606741bd87d50a3e0024023402b8022147c16e800c8017000c00880670a160004025800b002b01a400a81910055002e57a800a80d31f54047400b8a3e000400b88ef0b92002a033c0110e22147c21e40658002279a031c11315ea0b8417c4061800228ec00085611499017e16e88e8809b183c00840479286012a021c0110a0a1b4c02683ed008d004600380110002010a00bc001002d016e0008a5e809f3d9c77185311ed500460088a608093012451a8a1b009e2892028c05101010166028870c80af001c3e388ae80a7001c42640518d761b04021404b800e22ba024c04b00020124587404b800e28da024c003064a2dea01fc053046500ee029867a806b00d416082c313cd009e0dc89428037006c42081ed1595006e0fc87e0800f0ca4003833d004d001e00380030c122eba003c0030036237c29286031746413401f800300b2006c46f85f7174e007c5ba86b700b600ec5b18049207e2a1c41c883b000e096409d8d36807f000c02c865b0036237c2fb8ba7003e2dd402d803b16c6190c01f8ccf0c062e8c2d586b700b2000c02b818d0a7e02545f98a8703ae16fc06d820c8077000c025800300b2180c216801f0bee00ec02f8061018a40dc5ba8ba7174601445a9406180062dd45d38ba30756039202fc0590006016a01dc0030a7604ec3e881b70075016e1ae836716a640ec4c140598662000c574401f803e039c3ca40578652000c198805715b5015602b80551649015e001800114860ca45c8405580062f72007c295001d014e029805510e60004194886a80ab0c94029c00310e901461d581d0809b125426f404b8036237a024cceb10c63702023c3470e0a214a021c00306a10106001866280771c4401cc523100a07042d0403594e6297a018c57d14bd009e0018bb0803b000c19d8a048037000c199833b15d200045094017806a005c0188039109a378c7a6801b1c6a00740c8804711de3da40218026803b00d401c884d002e006c71a80311e3204bc01380df01ae007444e878f0082171a00dc0350072213400b80310b9200cc78c85c70036227406f8027802e00c401a8039109a3d340138e350b9200cc01d85c71d7624c40b38eeb10120c2c1488f58804f005c0188035007221347a680271ed2011c3c74027806a00e442680c5002e00c415b8027034a06440c785c71d763bac3928931113a095c1c480e720261eec50287390832153404c817a804f015400b8031006a00e44268f4d05da3c6402480270dbe1c246d0814d032e2022013c039006a213400b82ed00623d3478c80491cda026439c8355004e171c1a14027909a005c7368197101243b40134049a1ee416479e8279039a0282023c0a3054a06440498eba8077005c01d404381be060c00e82cf0cde1e32020c1130b4e0b3a01cc0170062010401a80170062010c2e4803900ce037c0238f4d1e3208b479e87db21ee0fdc20091091eb239b47c48f831f320acc036809b0b19011e19e803110e20e042fb8f0d178e0fdc8848f2b0baa3cca021c33b006a005c018804307021d7c023819101be0e04023818f0ace012c11682351c5e38a487b91090092385a025c32906763d4c7188edb1d560294026806b04ae425488482b51ea90126035832906760ac411a8e431c46390423080b3013e114a023cf0d046a38b2021cf4d046a38d201ac0171a1e068c3bd8045006a01241478abf0bfe0b4201ac017006200d47b48f450602284c00b80310ef6010611d803b8b921e3a01ac01700620dfc3c78f4d032208c42e38a12802f00ec1bd86630ef600c40d18037002e034c16e8799206601140eb8855023617dc304823b06f600d432b80b5069e09b41948a87175e2dd44c18b63057e1adc6e88d2c806b195401a8329007f2ebc5d386451755005e331837b00760b743cc903310aa25043bc8a3114c21adc2a6803f14be02fc12985f714ae005c01e8a5a807f21543048a60807b180c079403b86f6198c0d180370ef601140188067001206744a1823b115d) (ReplayFast.packedGroup 4 0x38c004848709ba001c00680051082333c018805500c23e6a00dc191002500160088015003e001c0008603000a11bc00486090a4a016c010813b0026065c10881bd001a2a340a784dd059e121c06f80e30cae008c00d86310c7e00c449688188037004400f800700020014004813b037a006c49680250095006e00d829d199e41f2011c657090e0004167846f000e08440de802f088a1edc17b8055009e00c468440218bee004200ac013000e003400088af15ea005403140138022004c2fb8090802700440008007003222bc00680210052004c0d28001000e00644578009004500a62928eba80270044000800d0032001c457801f001204ec0108ea9005600d43bd8e7f1d3e001c4578a13142e28ec518830709da122c75d81451c4200a401c801309ad00e61ae8565007e0e2439887bf05560fec53b803a806b00440158021001a3a7c0008007003222bc00f8141002e01fc51d402b8002001c0048a4c804713ac0a480df149a00040d58940804300040038a1300120034003830500aa15c40308f4e8033001c000832b1425003e01e8010801b000c00080530022180c008860906de068c68781d704a603cc2fb8007000200c4005ca510196296a004c0110e22019c004836f0a3e180c818869d0d46002c1088d0f0ef602e40e2804502da)) (q (ReplayFast.packedGroup 3 0x40028019115e144c0058009008604ec00b820d03ae180c2fb800d800206f450b8a5114ae0d7408c400b802200140218007001200043bd850f002e002c81d88af00ae13ec195801c80170044002850f05ba1dec00380090002002c00688af11d2009a006c0110bee182400081a3000e003401b80130422343c0c7800f0ca200c4016401380221dec002800b0a1e0172005c0110a1e0b74000803307ee05ca002c0110c12004400285f706f6001c00081a303ae0b745078253001e03b401883b5001500160088007001a00240008013002a1494002819f03221ef45264005880e004400a86090042149400d8657029e) (q (ReplayFast.packedGroup 1 0x4ec30185f7001a037c5098a171462294452b827d0d9a0b5c42f84a303a100360088005000e17dc301800b0012010c09d820d03ae0032007c011000e) (ReplayFast.packedGroup 0 0x4d0082000c008800f000e00040028019115e002c0de80090086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34260 : (runProg 6 (evenMask 217) (s34260,get4 s34260 0) p34260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h79 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34260 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z912,Z5088,Z912,Z912⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5741,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2705 116),Z6664,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z293,Z4733,Z293,Z293⟩,⟨Z1081,Z5215,Z1081,Z1081⟩,⟨(R u100 Z2068 100),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2938 57),Z7059,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4876 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1346 28),Z5377,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2264 u36 36),Z6056,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3200 126),Z7388,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5479,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2472,Z6328,Z2472,Z2472⟩,⟨Z3495,Z7769,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u87 87),Z5146,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1897,(R (R Z5760 u63 63) u127 127),Z1897,Z1897⟩,⟨(R Z2744 u54 54),Z6755,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4758,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5270,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R (R Z5851 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z7197,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z553,Z4896,Z553,Z553⟩,⟨(R Z1392 u92 92),(R Z5394 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2286 100),Z6116,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3322,Z7463,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5011 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2503,Z6400,Z2503,Z2503⟩,⟨Z3545,Z7804,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1000 116),(R Z5169 u109 109),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1951,Z5780,Z1951,Z1951⟩,⟨Z2821,Z6874,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z430 65),Z4789,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1197 32),Z5301,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2188,(R (R Z5872 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7266,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z585,(R (R Z4920 u63 63) u127 127),Z585,Z585⟩,⟨(R u28 Z1414 28),Z5415,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2356 62),Z6184,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z7563,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2556,Z6480,Z2556,Z2556⟩,⟨Z3619,Z7836,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,⟨Z1046,(R (R Z5192 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6941,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z479,Z4824,Z479,Z479⟩,⟨(R u121 Z1271 121),Z5322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6004,Z2237,Z2237⟩,⟨(R u28 Z3081 28),Z7339,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z625 u15 15),Z4943,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u62 Z1510 62),Z5462,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z6260,Z2402,Z2402⟩,⟨Z3430,Z7669,Z3430,Z3430⟩⟩,⟨⟨Z879,Z5066,Z879,Z879⟩,⟨(R u100 Z1794 100),Z5711,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2649 116),Z6584,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,Z5095,Z916,Z916⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5745,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6688,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4737,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1100 u54 54),Z5224,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2083,(R Z5833 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2942 57),Z7073,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4881 u109 109),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1352,(R (R Z5381 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u100 Z2273 100),Z6072,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3205 126),Z7396,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4970,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5483 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2480 u64 64),Z6348,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3505,Z7778,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5150,Z970,Z970⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5765 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2770,Z6775,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z343 7),Z4763,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z5858,Z2157,Z2157⟩,⟨(R u121 Z2960 121),Z7218,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z557,(R (R Z4902 u63 63) u127 127),Z557,Z557⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5398,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2297,Z6136,Z2297,Z2297⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩,⟨⟨Z771,Z5016,Z771,Z771⟩,⟨Z1720,Z5504,Z1720,Z1720⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,⟨Z3570,Z7812,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,Z5175,Z1008,Z1008⟩,⟨Z1959,(R (R Z5785 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2829,Z6909,Z2829,Z2829⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5308,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2196,Z5918,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z7278,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4926,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1459,Z5421,Z1459,Z1459⟩,⟨(R u62 Z2364 62),Z6204,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7598,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5564 u109 109),Z1755,Z1755⟩,⟨(R (R Z2582 u52 52) u54 54),Z6500,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3644,Z7845,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4185 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5198,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2911 116),Z6976,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨(R u121 Z1279 121),(R (R Z5326 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R Z3120 u92 92),Z7349,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z652,Z4947,Z652,Z652⟩,⟨(R u62 Z1518 62),Z5466,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2423 u15 15),Z6276,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3446,Z7701,Z3446,Z3446⟩⟩,⟨⟨Z891,Z5073,Z891,Z891⟩,⟨(R u100 Z1845 100),Z5723,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2693 116),Z6604,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z5100,Z940,Z940⟩,⟨Z1876,Z5750,Z1876,Z1876⟩,⟨(R u116 Z2714 116),Z6723,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4744,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2946 57),Z7081,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4885,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1360,Z5386,Z1360,Z1360⟩,⟨(R u100 Z2277 100),Z6087,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3302 126),Z7440,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4977,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,Z6360,Z2491,Z2491⟩,⟨Z3522,Z7787,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z975 28),(R (R Z5156 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,Z5769,Z1928,Z1928⟩,⟨(R u126 Z2806 126),Z6814,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4768,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5285 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R (R Z5862 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z2964 121),Z7243,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z564,Z4906,Z564,Z564⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5402 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2310,Z6151,Z2310,Z2310⟩,⟨Z3341,Z7482,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z785 79),Z5023,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1739 100),(R (R Z5508 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2538 121),Z6440,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7822,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5182 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1972,(R Z5792 u109 109),Z1972,Z1972⟩,⟨(R (R Z2872 u103 103) u127 127),Z6925,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z467,Z4802,Z467,Z467⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z5312 u63 63) u127 127),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2206,Z5964,Z2206,Z2206⟩,⟨(R u121 Z3046 121),Z7287,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨Z1487,Z5427,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z7604,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),Z5052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R (R Z5576 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2611,Z6519,Z2611,Z2611⟩,Z3651⟩⟩,⟨⟨⟨Z247,(R (R Z4309 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1072 u69 69) u87 87),Z5203,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2038,Z5814,Z2038,Z2038⟩,⟨Z2920,Z7017,Z2920,Z2920⟩⟩,⟨⟨Z487,Z4863,Z487,Z487⟩,⟨(R u28 Z1302 28),Z5364,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7372,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,Z4952,Z657,Z657⟩,⟨(R u32 Z1554 32),Z5470,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6296,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3456,Z7714,Z3456,Z3456⟩⟩,⟨⟨Z901,(R Z5080 u109 109),Z901,Z901⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5727 u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2697 116),Z6632,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z5138,Z945,Z945⟩,⟨Z1888,Z5755,Z1888,Z1888⟩,⟨Z2738,Z6731,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),Z4751,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,Z5266,Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2950 121),Z7164,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z548,Z4889,Z548,Z548⟩,⟨(R Z1388 u92 92),(R Z5390 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2282 100),Z6108,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3318,Z7457,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5007,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1695 65),Z5491,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z6380,Z2498,Z2498⟩,⟨Z3528,Z7793,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z5163,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1945 u54 54),Z5776,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u126 Z2813 126),Z6855,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4777,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2183,(R (R Z5868 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7258,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z576,(R Z4913 u109 109),Z576,Z576⟩,⟨(R u28 Z1410 28),Z5410,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2320,Z6168,Z2320,Z2320⟩,⟨Z3355,Z7531,Z3355,Z3355⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5032 u109 109),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1744,(R (R Z5541 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7829,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1030,Z5188,Z1030,Z1030⟩,⟨Z1976,Z5798,Z1976,Z1976⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6935,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z473,Z4807,Z473,Z473⟩,⟨Z1256,Z5318,Z1256,Z1256⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,Z4937,Z618,Z618⟩,⟨(R Z1497 u94 94),(R Z5456 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7656,Z3424,Z3424⟩⟩,⟨⟨Z868,(R (R Z5056 u63 63) u127 127),Z868,Z868⟩,⟨(R Z1789 u36 36),(R (R Z5583 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2643 116),Z6532,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3666⟩⟩,⟨⟨⟨Z270,(R (R Z4587 u63 63) u127 127),Z270,Z270⟩,⟨Z1076,(R (R Z5207 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z2052 u36 36),(R Z5821 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2928,Z7030,Z2928,Z2928⟩⟩,⟨⟨Z492,Z4869,Z492,Z492⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5372 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7379,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨Z677,Z4959,Z677,Z677⟩,⟨(R u79 Z1591 79),Z5475,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2459,Z6315,Z2459,Z2459⟩,⟨Z3471,Z7726,Z3471,Z3471⟩⟩,⟨⟨Z907,Z5084,Z907,Z907⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2701 116),Z6652,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z5091,Z913,Z913⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5742 u63 63) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6672,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4734,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1082,Z5216,Z1082,Z1082⟩,⟨Z2070,(R Z5828 u109 109),Z2070,Z2070⟩,⟨(R u57 Z2939 57),Z7068,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4877 u109 109),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 Z1347 28),Z5378,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2270 100),Z6060,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3201 126),Z7391,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z691,(R (R Z4965 u63 63) u127 127),Z691,Z691⟩,⟨(R u32 Z1614 32),(R (R Z5480 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2475 u64 64),Z6332,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3780,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z967 u67 67),(R (R Z5147 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1903,(R Z5761 u109 109),Z1903,Z1903⟩,⟨Z2761,Z6760,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),Z4759,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,(R (R Z5852 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u121 Z2957 121),Z7198,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4897 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1393,(R Z5395 u109 109),Z1393,Z1393⟩,⟨Z2287,Z6120,Z2287,Z2287⟩,⟨Z3323,Z7464,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z754 79),(R Z5013 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1704 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z6404,Z2504,Z2504⟩,⟨Z3559,Z7808,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1002,Z1002⟩,⟨Z1952,Z5781,Z1952,Z1952⟩,⟨Z2825,Z6880,Z2825,Z2825⟩⟩,⟨⟨Z436,Z4790,Z436,Z436⟩,⟨(R u32 Z1200 32),(R (R Z5302 u63 63) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,Z5902,Z2189,Z2189⟩,⟨Z3018,Z7267,Z3018,Z3018⟩⟩,⟨⟨Z587,Z4921,Z587,Z587⟩,⟨(R u28 Z1418 28),(R (R Z5416 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 Z2358 62),Z6188,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3376,Z7579,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),Z5552,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2560,Z6484,Z2560,Z2560⟩,⟨Z3620,Z7839,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3879,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1047,Z5193,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6942,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4825 u63 63) u127 127),Z480,Z480⟩,⟨(R u121 Z1274 121),Z5323,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R (R Z3092 u52 52) u64 64),Z7344,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z628 79),(R Z4944 u109 109),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5463 u63 63) u127 127),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2403,Z6264,Z2403,Z2403⟩,⟨Z3441,Z7672,Z3441,Z3441⟩⟩,⟨⟨Z882,Z5069,Z882,Z882⟩,⟨(R u100 Z1799 100),Z5712,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2656,Z6588,Z2656,Z2656⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5096,Z917,Z917⟩,⟨(R u100 Z1866 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2710 116),Z6700,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4741,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1101 u54 54),Z5225,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2086 57),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),Z7075,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1353,Z5383,Z1353,Z1353⟩,⟨Z2274,Z6076,Z2274,Z2274⟩,⟨(R u126 Z3207 126),Z7400,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4971 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R Z5484 u109 109),Z1659,Z1659⟩,⟨Z2482,Z6352,Z2482,Z2482⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5151,Z971,Z971⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5766 u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨Z2771,Z6784,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z344 7),Z4765,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5278,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R (R Z5859 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z7223,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4903 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5399,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2299,Z6140,Z2299,Z2299⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩,⟨⟨(R u32 Z774 32),Z5018,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1729,(R (R Z5505 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3583,Z7814,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨(R u116 Z1009 116),Z5176,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1963,Z5786,Z1963,Z1963⟩,⟨Z2832,Z6911,Z2832,Z2832⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5309 u63 63) u127 127),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2198,Z5930,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7279,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4927,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1461,(R Z5423 u109 109),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6208,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7600,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5046 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1756,Z1756⟩,⟨(R Z2585 u54 54),Z6508,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3645,Z7850,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4187 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5199,Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z6985,Z2914,Z2914⟩⟩,⟨⟨Z484,(R Z4860 u109 109),Z484,Z484⟩,⟨(R u121 Z1280 121),(R Z5332 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨Z3124,Z7366,Z3124,Z3124⟩⟩,⟨⟨Z653,Z4948,Z653,Z653⟩,⟨(R u62 Z1519 62),Z5467,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6280,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3451,Z7702,Z3451,Z3451⟩⟩,⟨⟨Z892,Z5077,Z892,Z892⟩,⟨(R u100 Z1846 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2694 116),Z6612,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5101 u63 63) u127 127),Z941,Z941⟩,⟨Z1877,(R (R Z5751 u63 63) u127 127),Z1877,Z1877⟩,⟨Z2731,Z6725,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z310 7),Z4745,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z5234 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z5841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z7141,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4886,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1378,Z5387,Z1378,Z1378⟩,⟨Z2278,Z6092,Z2278,Z2278⟩,⟨(R u126 Z3304 126),Z7441,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4978 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6368,Z2493,Z2493⟩,⟨Z3524,Z7788,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,Z5158,Z976,Z976⟩,⟨Z1931,Z5771,Z1931,Z1931⟩,⟨(R u126 Z2807 126),Z6835,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4770,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5286 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z5864,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),Z4907,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5406,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2313,Z6152,Z2313,Z2313⟩,⟨Z3351,Z7485,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),Z5025,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1740 100),(R Z5534 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z6448,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨Z1973,(R Z5794 u109 109),Z1973,Z1973⟩,⟨(R (R Z2873 u87 87) u127 127),Z6926,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z469,Z4803,Z469,Z469⟩,⟨Z1235,Z5313,Z1235,Z1235⟩,⟨Z2207,Z5968,Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z7291,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z605,Z4932,Z605,Z605⟩,⟨Z1490,(R (R Z5430 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u126 Z2388 126),Z6224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7623,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5053 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5577,Z1765,Z1765⟩,⟨Z2613,Z6521,Z2613,Z2613⟩,Z3661⟩⟩,⟨⟨⟨Z267,(R (R Z4311 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1073 u69 69) u87 87),Z5204,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2044,(R (R Z5815 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u116 Z2921 116),Z7021,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z488,Z4864,Z488,Z488⟩,⟨Z1313,(R Z5365 u109 109),Z1313,Z1313⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7376,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨(R u32 Z1555 32),Z5471,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2454,Z6300,Z2454,Z2454⟩,⟨Z3458,Z7715,Z3458,Z3458⟩⟩,⟨⟨Z902,Z5081,Z902,Z902⟩,⟨(R u100 Z1851 100),(R Z5728 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6636,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z5139,Z952,Z952⟩,⟨Z1893,Z5756,Z1893,Z1893⟩,⟨(R Z2740 u54 54),Z6733,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4752,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R (R Z5267 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),Z5848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z7190,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4892,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R Z5391 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2283 100),Z6111,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3319,Z7458,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5008,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2499,Z6384,Z2499,Z2499⟩,⟨Z3530,Z7795,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),(R (R Z5164 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1948 u54 54),Z5777,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u126 Z2815 126),Z6857,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1191 32),Z5292,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2185,Z5869,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z577,Z4914,Z577,Z577⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5411 u63 63) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨Z3357,Z7534,Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z5033 u109 109),Z811,Z811⟩,⟨Z1746,(R Z5543 u109 109),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6468,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7831,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,(R (R Z5189 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6937,Z2878,Z2878⟩⟩,⟨⟨Z476,Z4809,Z476,Z476⟩,⟨(R u121 Z1265 121),(R Z5319 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z5984,Z2220,Z2220⟩,⟨(R u121 Z3060 121),Z7328,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4938,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1498 u94 94),Z5457,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7659,Z3425,Z3425⟩⟩,⟨⟨Z873,Z5057,Z873,Z873⟩,⟨(R Z1790 u36 36),(R (R Z5586 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2645 116),Z6572,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3670⟩⟩,⟨⟨⟨Z290,Z4595,Z290,Z290⟩,⟨Z1077,Z5208,Z1077,Z1077⟩,⟨(R Z2053 u36 36),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2933 57),Z7033,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,Z4871,Z493,Z493⟩,⟨(R Z1339 u94 94),Z5373,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,Z6047,Z2255,Z2255⟩,⟨(R u126 Z3195 126),Z7382,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z678,Z4960,Z678,Z678⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5476,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2461,Z6316,Z2461,Z2461⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩,⟨⟨Z908,Z5085,Z908,Z908⟩,⟨(R u100 Z1857 100),Z5734,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2702 100) 116),Z6656,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,Z5092,Z914,Z914⟩,⟨(R u100 Z1862 100),Z5743,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2707 116),Z6676,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4735,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1087,Z5220,Z1087,Z1087⟩,⟨(R u100 Z2073 100),(R Z5830 u109 109),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2940 57),Z7069,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4879 u109 109),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1349 28),Z5379,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,Z6067,Z2271,Z2271⟩,⟨(R u126 Z3202 126),Z7392,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z696,Z4968,Z696,Z696⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5481 u109 109),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2477 u64 64),Z6336,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3501,Z7775,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R (R Z968 u67 67) u87 87),Z5148,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5762 u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2766,Z6761,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z341 7),Z4761,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R u121 Z2958 121),Z7199,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,(R (R Z4900 u63 63) u127 127),Z555,Z555⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2288 100),Z6124,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3324,Z7465,Z3324,Z3324⟩⟩,⟨⟨Z758,Z5014,Z758,Z758⟩,⟨Z1706,Z5499,Z1706,Z1706⟩,⟨Z2505,Z6408,Z2505,Z2505⟩,⟨Z3566,Z7809,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1003 116),Z5172,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1954,(R (R Z5782 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2826,Z6886,Z2826,Z2826⟩⟩,⟨⟨Z440,Z4792,Z440,Z440⟩,⟨Z1205,Z5305,Z1205,Z1205⟩,⟨Z2190,Z5906,Z2190,Z2190⟩,⟨(R u57 Z3020 57),Z7268,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z590,Z4922,Z590,Z590⟩,⟨Z1447,(R (R Z5417 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z6192,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z7584,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2570,Z6489,Z2570,Z2570⟩,⟨Z3632,Z7841,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3881,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1049,Z5194,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6945,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z481,Z4857,Z481,Z481⟩,⟨(R u121 Z1276 121),Z5324,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6012,Z2239,Z2239⟩,⟨(R u116 Z3102 116),Z7346,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z631,Z4945,Z631,Z631⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5464,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2406,Z6268,Z2406,Z2406⟩,⟨Z3443,Z7678,Z3443,Z3443⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨Z1805,Z5715,Z1805,Z1805⟩,⟨Z2658,Z6592,Z2658,Z2658⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,Z5097,Z919,Z919⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6705,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4742,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1102 u54 54),Z5229,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2089 57),(R Z5835 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2944 57),Z7077,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z529,Z4883,Z529,Z529⟩,⟨Z1358,Z5384,Z1358,Z1358⟩,⟨Z2275,Z6080,Z2275,Z2275⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7419,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4973,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5485 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6356,Z2485,Z2485⟩,⟨Z3519,Z7781,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),Z5153,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2800 126),Z6789,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,Z4766,Z387,Z387⟩,⟨(R u7 Z1143 7),Z5283,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5860,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7227,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4904,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5400,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2304,Z6144,Z2304,Z2304⟩,⟨Z3333,Z7474,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z777 32),Z5019,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1734 u36 36),Z5506,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3585,Z7818,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1012 116),(R (R Z5177 u63 63) u127 127),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1966,(R (R Z5787 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2837,Z6912,Z2837,Z2837⟩⟩,⟨⟨Z459,Z4797,Z459,Z459⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5310,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2200,Z5950,Z2200,Z2200⟩,⟨(R u57 Z3033 57),Z7283,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4928,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1469,Z5424,Z1469,Z1469⟩,⟨(R u62 Z2367 62),Z6212,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),Z5049,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R (R Z5571 u63 63) u127 127),Z1757,Z1757⟩,⟨(R (R Z2586 u52 52) u54 54),Z6512,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4305,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5200 u109 109),Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z5812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2916 116),Z7005,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z485,Z4861,Z485,Z485⟩,⟨Z1288,(R (R Z5339 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2243,Z6028,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7367,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨(R u62 Z1520 62),Z5468,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6284,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3452,Z7704,Z3452,Z3452⟩⟩,⟨⟨Z895,Z5078,Z895,Z895⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5725 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6620,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5108,Z942,Z942⟩,⟨Z1879,(R (R Z5752 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2732,Z6726,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z316 7),Z4749,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R Z5260 u109 109),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2948 57),Z7142,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨Z1384,Z5388,Z1384,Z1384⟩,⟨(R u100 Z2279 100),Z6100,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7443,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5002,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1692 65),Z5489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6372,Z2495,Z2495⟩,⟨Z3525,Z7790,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z978 28),Z5159,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1935,Z5772,Z1935,Z1935⟩,⟨(R u126 Z2809 126),Z6852,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4774,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),(R Z5288 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,(R (R Z5865 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4910,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5407 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2316,Z6159,Z2316,Z2316⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z791 79),(R Z5030 u109 109),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1741 100),Z5538,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),Z6452,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z7824,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1025,Z5184,Z1025,Z1025⟩,⟨Z1974,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6927,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z470,Z4804,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,Z5972,Z2208,Z2208⟩,⟨(R u121 Z3048 121),Z7296,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,Z4935,Z606,Z606⟩,⟨(R Z1495 u94 94),Z5454,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z6232,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7629,Z3412,Z3412⟩⟩,⟨⟨Z859,Z5054,Z859,Z859⟩,⟨(R Z1787 u36 36),(R (R Z5580 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,Z3663⟩⟩,⟨⟨⟨Z268,(R (R Z4367 u63 63) u127 127),Z268,Z268⟩,⟨(R Z1074 u69 69),Z5205,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2046,(R (R Z5816 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u116 Z2923 116),Z7027,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z490,Z4866,Z490,Z490⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨Z2249,Z6041,Z2249,Z2249⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7377,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z675,Z4956,Z675,Z675⟩,⟨(R u32 Z1558 32),(R (R Z5472 u63 63) u127 127),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2455,Z6304,Z2455,Z2455⟩,⟨Z3469,Z7717,Z3469,Z3469⟩⟩,⟨⟨Z904,Z5082,Z904,Z904⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5729 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2699 116),Z6639,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5140 u109 109),Z958,Z958⟩,⟨Z1894,Z5758,Z1894,Z1894⟩,⟨(R Z2741 u54 54),Z6739,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4753,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5268,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5849 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),Z7191,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z551,(R (R Z4893 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1390 u92 92),(R Z5392 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2284,Z6112,Z2284,Z2284⟩,⟨Z3320,Z7460,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5009,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1700 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2501,Z6386,Z2501,Z2501⟩,⟨Z3531,Z7798,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z5165 u109 109),Z997,Z997⟩,⟨(R Z1949 u54 54),(R (R Z5778 u63 63) u127 127),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u126 Z2816 126),Z6858,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4783 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),Z5296,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2186,(R (R Z5870 u63 63) u127 127),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z581,Z4917,Z581,Z581⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5413,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 Z2351 62),Z6176,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z5034 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z5546,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2550 121),Z6472,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,Z7833,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3876,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1038,Z5190,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6938,Z2888,Z2888⟩⟩,⟨⟨Z477,Z4811,Z477,Z477⟩,⟨(R u121 Z1268 121),Z5320,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨(R Z3069 u127 127),Z7336,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z621 u15 15),Z4941,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5458,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2396 u109 109),Z6248,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3427,Z7660,Z3427,Z3427⟩⟩,⟨⟨Z875,Z5058,Z875,Z875⟩,⟨Z1791,(R Z5709 u109 109),Z1791,Z1791⟩,⟨(R u116 Z2646 116),Z6576,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3672⟩⟩,⟨⟨⟨Z291,(R Z4633 u109 109),Z291,Z291⟩,⟨Z1078,Z5212,Z1078,Z1078⟩,⟨(R Z2055 u36 36),(R Z5825 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2935 57),Z7038,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z503,Z4874,Z503,Z503⟩,⟨(R (R Z1340 u92 92) u94 94),Z5375,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2258,Z6048,Z2258,Z2258⟩,⟨(R u126 Z3197 126),Z7383,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z680,Z4961,Z680,Z680⟩,⟨(R u32 Z1609 32),Z5477,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2463,Z6320,Z2463,Z2463⟩,⟨Z3488,Z7729,Z3488,Z3488⟩⟩,⟨⟨Z910,Z5086,Z910,Z910⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5736,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2703 116),Z6659,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,Z5093,Z915,Z915⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5744,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6680,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4736,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1098 u54 54),(R (R Z5221 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u57 Z2941 57),Z7071,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,(R Z4880 u109 109),Z522,Z522⟩,⟨(R u28 Z1350 28),Z5380,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2272,Z6068,Z2272,Z2272⟩,⟨(R u126 Z3204 126),Z7394,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4969,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5482 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2478 u64 64),Z6340,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3503,Z7777,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5149 u109 109),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5763 u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2767,Z6770,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z342 7),Z4762,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R (R Z5856 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2959 121),Z7201,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4901,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1398 28),Z5397,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2291,Z6128,Z2291,Z2291⟩,⟨Z3325,Z7467,Z3325,Z3325⟩⟩,⟨⟨(R u32 Z770 32),Z5015,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,(R (R Z5502 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2506,Z6416,Z2506,Z2506⟩,⟨Z3569,Z7811,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1006 116),Z5174,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1957,Z5784,Z1957,Z1957⟩,⟨Z2828,Z6892,Z2828,Z2828⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨Z1221,(R (R Z5306 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2194,Z5910,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z594,Z4923,Z594,Z594⟩,⟨Z1450,Z5420,Z1450,Z1450⟩,⟨(R u62 Z2362 62),Z6200,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7597,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5041 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),(R Z5562 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6492,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3642,Z7843,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R (R Z4119 u63 63) u127 127),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1054,Z5197,Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2910 116),Z6975,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z482,(R (R Z4858 u63 63) u127 127),Z482,Z482⟩,⟨(R u121 Z1277 121),Z5325,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z6015,Z2240,Z2240⟩,⟨(R u116 Z3114 116),Z7348,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4946,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5465 u109 109),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2412,Z6272,Z2412,Z2412⟩,⟨Z3445,Z7699,Z3445,Z3445⟩⟩,⟨⟨Z885,(R (R Z5072 u63 63) u127 127),Z885,Z885⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5716 u63 63) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z5099,Z938,Z938⟩,⟨Z1873,(R (R Z5749 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6708,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4743 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5230,Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7079,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4884,Z535,Z535⟩,⟨Z1359,Z5385,Z1359,Z1359⟩,⟨(R u100 Z2276 100),Z6084,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3301 126),Z7437,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4975,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5486 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6359,Z2488,Z2488⟩,⟨Z3521,Z7786,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z5155,Z973,Z973⟩,⟨Z1925,Z5768,Z1925,Z1925⟩,⟨(R u126 Z2803 126),Z6802,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4767 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,(R (R Z5861 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u121 Z2963 121),Z7242,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4905,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1404 28),Z5401,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2308,Z6148,Z2308,Z2308⟩,⟨Z3335,Z7478,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5020 u63 63) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1735 u36 36),(R (R Z5507 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2518 57),Z6432,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7820,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1015 116),Z5181,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1971,(R (R Z5788 u63 63) u127 127),Z1971,Z1971⟩,⟨(R Z2849 u63 63),Z6923,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z461,(R (R Z4798 u63 63) u127 127),Z461,Z461⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R Z5311 u63 63) u127 127),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2202,Z5956,Z2202,Z2202⟩,⟨(R u57 Z3034 57),Z7284,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4929 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1470,Z5425,Z1470,Z1470⟩,⟨(R u62 Z2368 62),Z6216,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,Z7602,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5050 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5575,Z1758,Z1758⟩,⟨(R u116 Z2599 116),Z6516,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5201,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2030,(R (R Z5813 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u116 Z2917 116),Z7006,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z486,Z4862,Z486,Z486⟩,⟨(R u28 Z1290 28),Z5363,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6032,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7370,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z655,(R (R Z4951 u63 63) u127 127),Z655,Z655⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u79 Z2434 79),Z6292,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3454,Z7713,Z3454,Z3454⟩⟩,⟨⟨Z899,Z5079,Z899,Z899⟩,⟨(R u100 Z1849 100),(R Z5726 u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2696 116),Z6628,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5114 u63 63) u127 127),Z943,Z943⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨Z2735,Z6727,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4750 u63 63) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z5845,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z7144,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,(R (R Z4888 u63 63) u127 127),Z547,Z547⟩,⟨Z1385,(R (R Z5389 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2281,Z6104,Z2281,Z2281⟩,⟨Z3317,Z7456,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5005,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1694 65),Z5490,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,Z6376,Z2497,Z2497⟩,⟨Z3527,Z7791,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z981 28),Z5160,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,(R (R Z5773 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2812 126),Z6853,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4775,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5290 u109 109),Z1182,Z1182⟩,⟨Z2180,Z5866,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7247,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z574,Z4911,Z574,Z574⟩,⟨(R u28 Z1409 28),Z5409,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨Z3353,Z7519,Z3353,Z3353⟩⟩,⟨⟨Z797,(R Z5031 u109 109),Z797,Z797⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6460,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,Z7826,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨Z1027,(R (R Z5186 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6931,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z472,Z4806,Z472,Z472⟩,⟨(R u57 Z1248 57),Z5317,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5976,Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z7298,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R (R Z4936 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1496 u94 94),Z5455,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z6236,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z7636,Z3422,Z3422⟩⟩,⟨⟨Z864,(R (R Z5055 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1788 u36 36),Z5582,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2635 u52 52),Z6529,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨Z269,Z4405,Z269,Z269⟩,⟨(R (R Z1075 u69 69) u87 87),Z5206,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2050,(R Z5819 u109 109),Z2050,Z2050⟩,⟨Z2924,Z7028,Z2924,Z2924⟩⟩,⟨⟨Z491,(R (R Z4867 u63 63) u127 127),Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),Z5371,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2252,Z6043,Z2252,Z2252⟩,⟨(R u62 Z3193 62),Z7378,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,(R Z4958 u109 109),Z676,Z676⟩,⟨(R (R Z1579 u15 15) u63 63),Z5474,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2458,Z6308,Z2458,Z2458⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩,⟨⟨Z905,Z5083,Z905,Z905⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5730 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6644,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u87 87),Z5141,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1895,Z5759,Z1895,Z1895⟩,⟨(R Z2743 u54 54),Z6749,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4757,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),(R Z5269 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u109 109),Z5850,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4894,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),(R Z5393 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2285 100),Z6114,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5010,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2502,Z6392,Z2502,Z2502⟩,⟨Z3534,Z7802,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5168 u109 109),Z999,Z999⟩,⟨(R Z1950 u54 54),Z5779,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u126 Z2818 126),Z6869,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4788,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R Z5297 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2187,(R (R Z5871 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z583,Z4919,Z583,Z583⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5414 u63 63) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u62 Z2354 62),Z6180,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,Z7538,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z5549,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2551 121),Z6476,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,Z7834,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3877,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1044,(R (R Z5191 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6940,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4812 u63 63) u127 127),Z478,Z478⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨(R Z623 u15 15),Z4942,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u62 Z1509 62),Z5459,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3428,Z7668,Z3428,Z3428⟩⟩,⟨⟨Z877,(R Z5065 u109 109),Z877,Z877⟩,⟨(R u100 Z1793 100),Z5710,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2648 116),Z6580,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3675⟩⟩,⟨⟨⟨Z292,(R (R (R Z4647 u63 63) u109 109) u127 127),Z292,Z292⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z5826 u109 109),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2936 57),Z7044,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4875 u63 63) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨Z2261,Z6052,Z2261,Z2261⟩,⟨(R u126 Z3198 126),Z7387,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5478,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2467,Z6324,Z2467,Z2467⟩,⟨Z3489,Z7731,Z3489,Z3489⟩⟩,⟨⟨Z911,(R (R Z5087 u63 63) u127 127),Z911,Z911⟩,⟨(R u100 Z1859 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6660,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34260 ok34260)
