import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 792723700276658212) (lf 90117)) (node (lf 11476983971) (lf 8855274910680699322396) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 15301853284) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 1103512761730449446) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000834017453136196747268) (lf 3375461) (lf 891817185730150462) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 7822320301741961707564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 1117004866230616140) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 138001997561926) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626131) (lf 1080962874132037643) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 918833288486420532) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079625) (lf 1103469878763061256) (lf 16175079625) (lf 16175079625)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 119859250954395) (lf 117657945423896) (lf 119859250954395) (lf 119859250954395)) (node (lf 101717107974297) (lf 954865384040333370) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 1130493676758532122) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 693635712381304852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3178821) (lf 7305739406784581795878) (lf 1597603)) (node (lf 125906229436579) (lf 8412616103305648078876) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 954873079279550536) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339044) (lf 1130534359763107882) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253963) (lf 3539307) (lf 1071967769371279434) (lf 253963)) (node (lf 97318390292645) (lf 8486466138791496826924) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593516738) (lf 1026937271729553492) (lf 119860593516738) (lf 119860593516738)) (node (lf 110620845065368920025317422) (lf 16845176920) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 16643981319) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 1035926877456089140) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 1103492968507588616) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7453178237092054122508) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186389) (lf 7896161310237346398232) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 116561655005256) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439179) (lf 1103478676466827296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 7231979442191768993812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 8191264189316566958122) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1008892086894460956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855464086054305038408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526567) (lf 1103489673193881656) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 1080958476085968940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738445) (lf 9150593986731289870426) (lf 14832738445) (lf 14832738445)) (node (lf 16175194349) (lf 7231844327605877866504) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945329673) (lf 126452293746699) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 126456051843126) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 747674509863337996) (lf 2056381) (lf 2056381))) (node (node (lf 4228128799) (lf 8412724187497681911832) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 136353133035596) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130534359092019232) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 720660608680460314) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205143287027277830) (lf 3178841) (lf 855785091249979448) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 8486340038001930223660) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 963882478899740748) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 1103503967247908926) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 9150666049822886068324) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 855758701897170952) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 12416639143) (lf 119859250413626) (lf 12416639143) (lf 12416639143)) (node (lf 1108007568553951430) (lf 1103469879568367636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991345) (lf 882782498684698636) (lf 991345) (lf 991345))) (node (node (lf 123705863938201) (lf 8412490002516081475612) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 1130534359360454692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 765699903489130528) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3309881) (lf 7305793448880598712356) (lf 155655)) (node (lf 15235113123) (lf 112160655638556) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 15436071014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 1130504672948715562) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 3506533) (lf 104460584681534) (lf 112711552835717)) (node (lf 837765199746654370) (lf 9150485875051465343020) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979607107) (lf 963886875604074580) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 138001997692998) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339658901) (lf 12482723851) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833297) (lf 954862084163272756) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069697327304) (lf 1130494775062216712) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 126454038577176) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297241) (lf 981886980462428218) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 1130504671874973722) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 7453205263087864905748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 828753597881057318) (lf 1409359877)) (node (lf 12148056197) (lf 8265096193911231774748) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 8265105225299742343240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260036) (lf 1130511270421233712) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 981879285223211052) (lf 95119232770189) (lf 95119232770189)) (node (lf 182524098199564) (lf 9150666041026793046100) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192058063) (lf 138003608305758) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429659283) (lf 1026932871938015243) (lf 14429659283) (lf 14429659283)) (node (lf 6863008549520194945170) (lf 9150666023434607001652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1103503963624030216) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 8781343810401557757964) (lf 8120901689) (lf 8120901689))) (node (node (lf 121506840682645) (lf 8486457120597125791768) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911276699) (lf 125357748158536) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1130507970812559392) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 8191237155624174780436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 828759094365454384) (lf 11074183301)) (node (lf 15503581351) (lf 8855473069064303984668) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 8855473093253559795784) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 134702523154488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 3219847) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1080983764853407834) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 6789149491433807593480) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48932092911641) (lf 6862891440528599253016) (lf 48932092911641) (lf 48932092911641)) (node (lf 9002857885867424759972) (lf 12214845494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941725) (lf 8191120057635816423436) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 8486529178191163850776) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 123159530176596) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832738461) (lf 1103478676735262756) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 765696604954247194) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490135177) (lf 3359067) (lf 891813888269008952) (lf 13490135177)) (node (lf 101166882275492) (lf 112161729380396) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745221) (lf 9150593979034708475980) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1103490773510832196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 963864884028997643) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 12080627764) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 8264952076524132401176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292327) (lf 12483117114) (lf 12819292327) (lf 12819292327)) (node (lf 48934106603545) (lf 1130496974890811412) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 891789699013197836) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837687255184) (lf 7822230220953321111580) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 1130504672680280102) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506477) (lf 855771896036704288) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 999889283538681892) (lf 548883)) (node (lf 55528894341157) (lf 123155772080156) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 136355548954736) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1103490771766001706) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3228009) (lf 107759119564868) (lf 918828891648401540)) (node (lf 102266259726498) (lf 9150503889449974857772) (lf 102266259726498) (lf 102266259726498)) (node (lf 99740291233317385788735498) (lf 981901275455766612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 138002265997386) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136316053) (lf 13690830859) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069697294480) (lf 1130500272620437512) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 7896107267041817853976) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622809) (lf 9150611983537613340730) (lf 16711622809) (lf 16711622809)) (node (lf 103972048106303450790821912) (lf 1130512368456482842) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293453) (lf 738671708655091732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 7453313361573549899818) (lf 2483134469)) (node (lf 125906229502117) (lf 8265105201110486532124) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 963880279876485192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820014244) (lf 138000521166896) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 1008900882987483180) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 9150566962934502342742) (lf 14832738507) (lf 14832738507)) (node (lf 1080995317645164718) (lf 5460866824533992112136) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14362542226) (lf 116555346771979) (lf 14362542226) (lf 14362542226)) (node (lf 31339638464533) (lf 9150422830154240180278) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1103512759717183496) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 720652912099065868) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572181645) (lf 8265105198911463276568) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 13422805064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1103492970118201376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 999880487445659668) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3391829) (lf 891809489148756016) (lf 73735)) (node (lf 1035927981531652258) (lf 1116978477951549468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 963883583378350274) (lf 109959619362888) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1071983720075411622) (lf 138001058168888) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 774702701744422923) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 9150422829054728552500) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7305739390291907379208) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 9150287705672744402968) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 963870384271835190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735135) (lf 828739303156154380) (lf 8523735135) (lf 8523735135))) (node (node (lf 18143888220177) (lf 1035911485635477528) (lf 18143888220177) (lf 18143888220177)) (node (lf 96114251522628260181950494) (lf 131955623329876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 1103490771363348516) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 828746999737548826) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3490139) (lf 999900278654959672) (lf 352267)) (node (lf 101166882259080) (lf 123156845821996) (lf 101166882259080) (lf 101166882259080)) (node (lf 12101532535098123534404) (lf 8855464088253328293964) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860044872) (lf 138001863344196) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 29139004497941) (lf 1116987273641295883) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 8412616116499787612212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101190345) (lf 1117019159881777254) (lf 15101190345) (lf 15101190345)) (node (lf 1859795) (lf 909801897425715208) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 100065759117336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 8043681238323460374586) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1130504671472320532) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 9150395794262824747036) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (node (lf 123160269340878) (lf 1130512369261789222) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 891800693055733792) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 6789194543922755797030) (lf 1335429)) (node (lf 12148056227) (lf 136349911810076) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 9150503904843137646664) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 138000118513706) (lf 1876069) (lf 1876069))) (node (node (lf 139271) (lf 3391851) (lf 108858631192646) (lf 139271)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300482) (lf 1008922873220038740) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283269) (lf 15435874315) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1008905281033994292) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 6272586616372495335436) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 9150485864056349065240) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629418) (lf 102263037968442) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 137999044902938) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 855777393594843178) (lf 4630814725)) (node (lf 1368103) (lf 981870487788011548) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9150593976835685220424) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 138000521297968) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 1035922479409578028) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 666607517547266056) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 1080983764853276683) (lf 1253401) (lf 1253401)) (node (lf 1387139475112755220) (lf 117659958689846) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 1130488178260787212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 738667310608580620) (lf 2056411) (lf 2056411))) (node (node (lf 8117414157133615939724) (lf 8265123213309972791320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 123158993305676) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1103503965234642976) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 1071953475720118320) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 810742499382820908) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575865442498) (lf 8486457149184428113996) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243941) (lf 1130512370872401982) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 1080949679992307723) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 8855473108646722584676) (lf 1695943) (lf 1695943)) (node (lf 2023669) (lf 828737105206640648) (lf 2023669) (lf 2023669))) (node (node (lf 88520954912905) (lf 8264916047727113371672) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544570728498) (lf 1116992771602710582) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14430134471) (lf 134699570495500) (lf 14430134471) (lf 14430134471)) (node (lf 14093884494345342271550) (lf 855760900920426508) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 87046200935750735069642768) (lf 1116976278928293912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819316910) (lf 123159664394326) (lf 12819316910) (lf 12819316910)) (node (lf 69825364451359) (lf 137999715860516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162411) (lf 909811793030365210) (lf 3162411) (lf 3162411)))) (node (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 1071957873766760504) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 131952938975276) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512009) (lf 9150621000632472748108) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098538) (lf 138001863475268) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 954862082686615563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155862660497452) (lf 8265060178308352278580) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16174915785) (lf 1103458883646619656) (lf 16174915785) (lf 16174915785)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 837753102030815256) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119897) (lf 8486421110491804434490) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769429) (lf 134700107366420) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 6125012668180596998164) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 7527109337371195686940) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 15033417824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 1103503965637296166) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 87967910264864) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 828752497295687716) (lf 155653)) (node (lf 12013854883) (lf 9150422815860589019164) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 15435907174) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095008) (lf 1130534359494672422) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112710479126669) (lf 3391845) (lf 891817186803892286) (lf 112710479126669)) (node (lf 102816082665643) (lf 7896107278036934131756) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 8043744303011894837332) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 1103503967784779846) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 98964502642699) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 8043735278220454035508) (lf 16174686383) (lf 16174686383)) (node (lf 15101141137) (lf 1130491476527284232) (lf 15101141137) (lf 15101141137)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983818403986) (lf 119856968712216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614297269) (lf 963872583295090746) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 1130494776270176282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106663500726404) (lf 3195205) (lf 7453313359374526644262) (lf 106663500726404)) (node (lf 12148121765) (lf 9150503880653881835548) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 1103483075587145776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 3162479) (lf 1071978764487606360) (lf 385035)) (node (lf 103915728511147) (lf 8412697176895033917484) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 134706147213400) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957683957892) (lf 16643981323) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 8121147481) (lf 693631314334793740) (lf 8121147481) (lf 8121147481))) (node (node (lf 103914386186381) (lf 8043735262827291246616) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648923) (lf 117661166649416) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 1130500274231050272) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 855765298966937620) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 999892582073565226) (lf 10000375941)) (node (lf 12282290339) (lf 9150611967044938924060) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 1103490772705525816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 1116987273641803820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 1035947768177016922) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 7305631303900850290696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48932092846101) (lf 131948912394247) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916265447573) (lf 12214681654) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1103475376589717516) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 7305676342096147333132) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 8486511163792654336024) (lf 6375612447) (lf 6375612447)) (node (lf 851282596235411612) (lf 13691240524) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101304989) (lf 1130494776941264932) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 738675007189975066) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10268778629) (lf 3211609) (lf 882806687940509752) (lf 10268778629)) (node (lf 12416491657) (lf 837764095804915756) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 981896877409255500) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269907) (lf 900814488306286603) (lf 1269907) (lf 1269907)) (node (lf 16040468655) (lf 12080463924) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1080989263351119972) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 855758702970912776) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 7379508360984463310872) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577405111) (lf 123157785346106) (lf 16577405111) (lf 16577405111)) (node (lf 53332287348821) (lf 1130491477332590612) (lf 53332287348821) (lf 53332287348821)) (node (lf 991329) (lf 8191237151226128269324) (lf 991329) (lf 991329))) (node (node (lf 123705863938193) (lf 8486276978811053899804) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 14362329174) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 1130496976098770982) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375405) (lf 792721501253402656) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 8191237164420267802660) (lf 286731)) (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 16107044970) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3539301) (lf 1071961172301512766) (lf 112711552966797)) (node (lf 95669055742114) (lf 8265060173910305767468) (lf 95669055742114) (lf 95669055742114)) (node (lf 99739700883462732043010058) (lf 9150548947436481200212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 1103512763877933126) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108525703317) (lf 900822184887795723) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686353) (lf 8855392017465150701620) (lf 16174686353) (lf 16174686353)) (node (lf 1008919579920498832) (lf 1103475376321282056) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 136349643374616) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9150566947541339553850) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584173128) (lf 1130507970409906202) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3195149) (lf 720657310145576980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 8781478932684030279718) (lf 2483101701)) (node (lf 15369412773) (lf 8855392004271011168284) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 963880278534307912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260004) (lf 1130512369932877872) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 8412724198492798189612) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495237412451287052) (lf 1080980467258097748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 1130534363252768862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429905049) (lf 112157300195339) (lf 14429905049) (lf 14429905049)) (node (lf 1482805) (lf 1080962875072053300) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 6125039685380314759180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638221) (lf 9150539907251877609496) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 126457259802696) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1103489671583268896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 882786897804951572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 828759095439196208) (lf 13221666949)) (node (lf 15503646887) (lf 9150620974244193681436) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 9150620998433449492552) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 1103503966845255736) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 119855224012890) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7453250292487068925960) (lf 974947) (lf 974947))) (node (node (lf 48932092846089) (lf 85772107743256) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857885867424759956) (lf 8265060179407863906358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1130507969470382092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941693) (lf 8781415867995595816972) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 8855464059666025971736) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 792718202718519322) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803498022609028) (lf 3391835) (lf 8781541992974418231352) (lf 900803498022609028)) (node (lf 96768164659336) (lf 116559775957036) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 1008918475173527628) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 1130512371275055172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 981879282806915083) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 7527172400960118521908) (lf 12819226791) (lf 12819226791)) (node (lf 13893214409) (lf 126452293779558) (lf 13893214409) (lf 13893214409)) (node (lf 2056419) (lf 8781532959386884407304) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 8855247886883911794712) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454263) (lf 131953878499386) (lf 16577454263) (lf 16577454263)) (node (lf 53332287348809) (lf 1103478675661520916) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 909804096448970764) (lf 3195139) (lf 3195139))) (node (node (lf 123156108116120) (lf 8043591149838238384156) (lf 123156108116120) (lf 123156108116120)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 1130507971215212582) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522861) (lf 7305793446681575456800) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 90166933520420) (lf 548899)) (node (lf 10773132750418740527108) (lf 125354795368476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 16107159664) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453732493) (lf 3309929) (lf 1071964470836396100) (lf 918828892453732493)) (node (lf 1417261) (lf 918828890439909420) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8412724220483030745172) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 1103503968053215306) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 14227767307) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 981883683269722164) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069563076752) (lf 1103483072902791176) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16712130791) (lf 666609717644263436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 8265042148516679974936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1116994424628740248) (lf 1035930175990972474) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 103972048137830297584074776) (lf 1130514567479771162) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326221) (lf 8191093040436098662420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 828755795830571050) (lf 4630618117)) (node (lf 125905692565637) (lf 9150548916650155622428) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103503966308384816) (lf 1892455) (lf 1892455))) (node (node (lf 13825851536) (lf 3391859) (lf 13825851536) (lf 13825851536)) (node (lf 103915728511117) (lf 8486529189186280128556) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480331) (lf 981902374967394390) (lf 15906480331) (lf 15906480331)) (node (lf 131957436039342) (lf 7453115184498247565320) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117659959230610) (lf 1080980466318344203) (lf 117659959230610) (lf 117659959230610)) (node (lf 1387139475112869924) (lf 109963377180726) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 7010501415318493364236) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6936696433977169445004) (lf 8412679151501408124952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224218816401005428890) (lf 116561923440716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1130514567882424352) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 81370840498196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3424597) (lf 909823887658270768) (lf 319495)) (node (lf 11879637157) (lf 98967589650476) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177416278210) (lf 9150666034429723279432) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1108012517094375590) (lf 1130534360702631992) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1319057) (lf 10200743947) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 109963242962996) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1026943867457142880) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7453313342881852227592) (lf 811059) (lf 811059))) (node (node (lf 10805780617) (lf 702645113209454616) (lf 10805780617) (lf 10805780617)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1130514566540247052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735103) (lf 828739304229896204) (lf 8523735103) (lf 8523735103))) (node (node (lf 53328528777241) (lf 1116976278525526040) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 136353669906516) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 1130512369127571492) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 828747000811290650) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3539291) (lf 101162049798200) (lf 614411)) (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 9150611993433217990732) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282196226605860028488) (lf 1103503967650562116) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46731190542357) (lf 94566456066059) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 9150485879449511854132) (lf 1450033) (lf 1450033)) (node (lf 16174932169) (lf 1117024657037197418) (lf 16174932169) (lf 16174932169)) (node (lf 1859763) (lf 909801898499457032) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 8412535036313332006936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772813337) (lf 8265042167208377647162) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 1103489670777962516) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 999876089399148556) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 810733703289798684) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 15033253984) (lf 15235342531) (lf 15235342531)) (node (lf 122610177982670) (lf 1130514568285077542) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260721) (lf 891800694129475616) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 8781442903887011250214) (lf 1597573)) (node (lf 15369281699) (lf 10470015004) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 7896161336625625464904) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 1130525563669954602) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 253969) (lf 3441003) (lf 1071965570348023878) (lf 253969)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 113263389532354) (lf 8486529211176512684116) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030076833871) (lf 134705073340504) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6641530511650192507012) (lf 868363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1130511267736879112) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 6789095450437302304780) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 900803496814116888) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629402) (lf 1080966173606936634) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 1130534358689366042) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 792714904183635988) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 882798991359115306) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 9150566931048665137180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 1008916276150272072) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 8855473077860397006892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738501) (lf 1035945570495938646) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913457) (lf 6789095448238279049224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619751945) (lf 125351439925259) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973740197) (lf 119858981978166) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 1130491476795719692) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 8191093036038052151308) (lf 2056379) (lf 2056379))) (node (node (lf 8117414155484147122316) (lf 8486484142194890063896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 125358016593996) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1130525562998865952) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 6789122479731647971354) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 7231979461982978293816) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 100067101294636) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1130514569895690302) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220755) (lf 810742494416699403) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 9150621013826612281444) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 8781478916191355863048) (lf 2056437) (lf 2056437))) (node (node (lf 101715094446217) (lf 9150359763266782461976) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639155) (lf 109963645616186) (lf 12416639155) (lf 12416639155)) (node (lf 14967038151) (lf 137998105378828) (lf 14967038151) (lf 14967038151)) (node (lf 1040505) (lf 855760901994168332) (lf 1040505) (lf 1040505))) (node (node (lf 10625756950164884652048) (lf 6862963500321660567580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819284142) (lf 125358687682646) (lf 12819284142) (lf 12819284142)) (node (lf 105784551419033653416149022) (lf 1130525563267301412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 738678305724858400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 81000833945388945089052676) (lf 3293535) (lf 7305793463174249873470) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 136350985551916) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490495625) (lf 1117004865827848268) (lf 13490495625) (lf 13490495625)) (node (lf 1630361895557480490) (lf 1130534361507938372) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 86321931657363) (lf 981883680853491723) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 8412634130898297126964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13758963857) (lf 1130480481410842632) (lf 13758963857) (lf 13758963857)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868947) (lf 109961363914776) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750364184) (lf 8043735281518988918842) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332287332377) (lf 137998642249748) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 6789095454835348815892) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 7822257242551085383708) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 15301689444) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 1130525563401519142) (lf 6510288929) (lf 6510288929)) (node (lf 3424565) (lf 1071944679627096096) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 828752498369429540) (lf 286725)) (node (lf 15235080355) (lf 837755301054070812) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 131956831289446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1103478677137915946) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 3424613) (lf 909831584239665214) (lf 95118293049477)) (node (lf 102815948431523) (lf 8412616112101741101100) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 8265105231896812109908) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1130525565549002822) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 12214255627) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 8265096207105371308084) (lf 11879686289) (lf 11879686289)) (node (lf 16174882961) (lf 1103472077786349576) (lf 16174882961) (lf 16174882961)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946194) (lf 123155503644696) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416639129) (lf 8412697184591615311930) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 1130496975293464602) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 6789122476433113088020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3227973) (lf 828753596807315494) (lf 1089541)) (node (lf 11611185285) (lf 7896161312436369653788) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 954873080621727816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727093284) (lf 1130507971886301232) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385055) (lf 3244399) (lf 130849266532440) (lf 385055)) (node (lf 97318390292621) (lf 8486484153190006341676) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9150621005030519259220) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 138004682096728) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957885309060) (lf 1032203) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 1116991671688314932) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 134699301928968) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 8191048000041778364428) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223348365) (lf 8265096191712208519192) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399583387) (lf 119860189937736) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 1103483074513403936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 855765300040679444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 93465468403754) (lf 11074117765)) (node (lf 15503515811) (lf 1026906485403975708) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1026930674659786824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1130512370469748792) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 94566456573996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 8855473103149164445786) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194289) (lf 720650713075810312) (lf 16175194289) (lf 16175194289))) (node (node (lf 31338296188937) (lf 131948912394251) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 1130496974353940492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 4228112411) (lf 9150593950447406153752) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103475378200330276) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 6789149501329412243482) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13490004101) (lf 3227993) (lf 8781532985775163473976) (lf 13490004101)) (node (lf 12416589961) (lf 837764097147093036) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 8412724216084984234060) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 138001460822078) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1466515) (lf 918828887084204043) (lf 1466515) (lf 1466515)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1117018060370149476) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7305793433487435923464) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 7822230218754297856024) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292339) (lf 125356808634426) (lf 12819292339) (lf 12819292339)) (node (lf 48934106603593) (lf 1103472078591655956) (lf 48934106603593) (lf 48934106603593)) (node (lf 925793) (lf 8781532961585907662860) (lf 925793) (lf 925793))) (node (node (lf 123705863905425) (lf 98966515908636) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 1130500274633703462) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 828750298272432160) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 891802892078989348) (lf 548875)) (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 16643981418) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1103489672254357546) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 3408231) (lf 891820484265033796) (lf 774704907479523460)) (node (lf 102266259734699) (lf 8412634126500250615852) (lf 102266259734699) (lf 102266259734699)) (node (lf 99740291179273090748661770) (lf 963886876946251860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 963872580610506763) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080961229026328720) (lf 9150539922645040398388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080977173958426768) (lf 1130496974085505032) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 10201579544) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 981886981804605498) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1103489671180615706) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 7010501419716539875348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 999890383050309670) (lf 4630585349)) (node (lf 15369281669) (lf 9150539909450900865052) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 8855401035659521736776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099004218327990436) (lf 1130514568956166192) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 8486511174787770613804) (lf 130303739125901) (lf 130303739125901)) (node (lf 182524098150412) (lf 1117009264277127252) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436235982) (lf 134706147213416) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14429905043) (lf 1080976068271767563) (lf 14429905043) (lf 14429905043)) (node (lf 31339638579237) (lf 1116991672091082804) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 134699302060040) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543862660726840) (lf 6789122472035066576908) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506840682637) (lf 954846692342661144) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029098) (lf 131954818023496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1130511269347491872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 891794095985967124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3539277) (lf 855780692129726512) (lf 13221798021)) (node (lf 127005875298467) (lf 1116978477548781596) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1035937873914544200) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 1130525564609478712) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1080983765792981082) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 765686709349597192) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 7379400274593406222360) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 918834387998048310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1103489670241091596) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1810621) (lf 7453277316283856453644) (lf 1810621) (lf 1810621))) (node (node (lf 18144022470681) (lf 9150611964845915668504) (lf 18144022470681) (lf 18144022470681)) (node (lf 11732696719070832476190) (lf 126458065109076) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034775) (lf 1130507971080994852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7305739400187512029210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3440987) (lf 909828285704781880) (lf 106507)) (node (lf 101166211170440) (lf 117659287601196) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 8486529206778466173004) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130514570298343492) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 94565113888779) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 7822320306140008218676) (lf 16040452263) (lf 16040452263)) (node (lf 15101190349) (lf 9150666050922397696102) (lf 15101190349) (lf 15101190349)) (node (lf 2056403) (lf 891787498916200456) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 9150395792063801491480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16577388711) (lf 136351925076026) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769431) (lf 1130500273425743892) (lf 66526963769431) (lf 66526963769431)) (node (lf 3219847) (lf 8191264172823892541452) (lf 3219847) (lf 3219847))) (node (node (lf 123156108116112) (lf 8412526031313100505116) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 14630764634) (lf 15235326147) (lf 15235326147)) (node (lf 123160269373654) (lf 1130511269750145062) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178801) (lf 882793493800976416) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 1071946878650351652) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 10469851164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 16644030584) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707908) (lf 3342697) (lf 1071964470836527172) (lf 918828892453707908)) (node (lf 26941055131685) (lf 7896161321232462676012) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 1130525565817438282) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670533) (lf 15033171979) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 8412724202890844700724) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1130504670667014152) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 8486403077401597247512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 8855473085556978401338) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 137999044771866) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 6789149498030877360148) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 828755796904312874) (lf 2483200005)) (node (lf 125906229436549) (lf 963856090620674076) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 8486484168583169130568) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 1130525564072607792) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980237) (lf 9150593984532266614870) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317645164718) (lf 630578720528236552) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14362787992) (lf 119853881704455) (lf 14362787992) (lf 14362787992)) (node (lf 1387139475112869908) (lf 112162400469046) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 7305649320498383061004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8117288054694580748428) (lf 9150548914451132366872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 117661435084876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 134700912541728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 1071938082557329428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3473749) (lf 999895880608448560) (lf 581639)) (node (lf 12416508069) (lf 7822230229749414133804) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 1080973870188331080) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365720617126) (lf 1103489673596534846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1450129) (lf 10469212167) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 112162266251316) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 828737104132898824) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 7379472332187444281368) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930791) (lf 1026920779055136822) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856315822162) (lf 134699570364428) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8523604031) (lf 7231979437793722482700) (lf 8523604031) (lf 8523604031))) (node (node (lf 53328528777233) (lf 83571340296216) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844192430) (lf 14228111444) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 1130514568150859812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 855768597501820954) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3162463) (lf 1071957873766629432) (lf 1155085)) (node (lf 32438747504683) (lf 126455380754476) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 1026932873683042380) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1130525565414785092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801155093) (lf 12080021515) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 900818889976905780) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079631) (lf 136347898544234) (lf 16175079631) (lf 16175079631)) (node (lf 1728691) (lf 999873890375893000) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 102264782405656) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 8486403096093294919738) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882073) (lf 1130514567077117972) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 76972793987084) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 134701315194918) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 909815091565248544) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 7010591501604692099110) (lf 1335443)) (node (lf 99517413499043) (lf 7822320292945868685340) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 134701583761450) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3457387) (lf 999910174259609674) (lf 385041)) (node (lf 1351104630041640972) (lf 954857687458938924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860593524939) (lf 8855464092651374805076) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826438324303) (lf 138003608223832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822122132367603810436) (lf 16107044871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1026919678201331764) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1103490769484300296) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 7010456379322219577356) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638235) (lf 7822338305145354944536) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414162721943142426) (lf 1116994970625966138) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 1130494776672829472) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 828743701202665492) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 891806190613872682) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 981870489130188828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1103486374658949176) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731785) (lf 3408249) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 9150620983040286703660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 1117010363788755030) (lf 15906480325) (lf 15906480325)) (node (lf 7584210993) (lf 7453178234893030866952) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233365) (lf 1080989262411497483) (lf 48930482233365) (lf 48930482233365)) (node (lf 103915996995749) (lf 123157516910646) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522401300) (lf 1103472078054785036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 6789149493632830849036) (lf 2056429) (lf 2056429))) (node (node (lf 8117414157133615890572) (lf 9150566928849641881624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 13691076684) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 134700912672800) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 7453340390867895566392) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 102266124582956) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 954875279644983372) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 134702925807678) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 1117018059967381604) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 7231979435594699227144) (lf 2007267) (lf 2007267))) (node (node (lf 101715631349897) (lf 774702707247513624) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716439) (lf 1130534357749841932) (lf 16577716439) (lf 16577716439)) (node (lf 1040497) (lf 7305793435686459179020) (lf 1040497) (lf 1040497))) (node (node (lf 10625756950164884619280) (lf 94568469331996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015844192430) (lf 14362165334) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658228184424664121374) (lf 134701181108260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 6789149504627947126816) (lf 3244331) (lf 3244331)))) (node (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 882809986475393086) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 11543756844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514207752328) (lf 112158642618444) (lf 110514207752328) (lf 110514207752328)) (node (lf 13355938164155175485482) (lf 1130514570432561222) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516071190675) (lf 1026919677798285323) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155862660497424) (lf 8486421107193269551156) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16175079629) (lf 1103463281693196296) (lf 16175079629) (lf 16175079629)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 102265051635858) (lf 112160387203096) (lf 102265051635858) (lf 102265051635858)) (node (lf 1405189058262908952) (lf 8412670162993851039802) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 66526426865737) (lf 1130534358286712852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 131956697071716) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 134701315325990) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 6789149506826970382372) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 7231979450987862016036) (lf 548869)) (node (lf 12013887651) (lf 109961632350236) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 136354877866086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1130500274902138922) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 3457381) (lf 999903577189843006) (lf 112710479093893)) (node (lf 102816082649251) (lf 8486403088396713525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979639883) (lf 8412679184486756958292) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 134703462809670) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657349) (lf 12482723847) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686381) (lf 8412670159695316156468) (lf 16174686381) (lf 16174686381)) (node (lf 16175079569) (lf 1103473177297993736) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 8486484160886587736122) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 1130500273828397082) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3260741) (lf 8191183122324250886182) (lf 872488965)) (node (lf 15369347237) (lf 8043735265026314502172) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 8043744296414825070664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 1103489672657010736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 3260783) (lf 647199) (lf 647199)) (node (lf 103915460059301) (lf 9150566939844758159404) (lf 103915460059301) (lf 103915460059301)) (node (lf 182524098199620) (lf 1117009263874359380) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361574202983892762670) (lf 134705073422430) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12282175635) (lf 954873077803057159) (lf 12282175635) (lf 12282175635)) (node (lf 12550824083) (lf 98964503085108) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 137997836812296) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 693631315408535564) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914654638229) (lf 8412670144302153367576) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911276715) (lf 123158724870216) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1103486373048336416) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 882786896731209748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 1071950177185234986) (lf 13221601413)) (node (lf 12282355879) (lf 1035913683316555804) (lf 12282355879) (lf 12282355879)) (node (lf 127007083520195) (lf 1035937872572366920) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 1130514569493037112) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1116987274044571692) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1035947769519194202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177905) (lf 720650714149552136) (lf 16175177905) (lf 16175177905))) (node (node (lf 48930482233353) (lf 131949851967499) (lf 48930482233353) (lf 48930482233353)) (node (lf 103915996881045) (lf 136351656640566) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1103478675124649996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007229) (lf 765688908372852748) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 1008889887871205400) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 119860995244116) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832803997) (lf 1130496975964553252) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 7453250302382673575962) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10268844169) (lf 3277145) (lf 891813887195267128) (lf 10268844169)) (node (lf 828759099600830600) (lf 109962706092076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 1008918473831350348) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 1130534361105285182) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1728659) (lf 954857684640038923) (lf 1728659) (lf 1728659)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1080990361923174502) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 882780299661443080) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 8043591147639215128600) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282388647) (lf 126456320278586) (lf 12282388647) (lf 12282388647)) (node (lf 66526426882133) (lf 1130494775867523092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 891789697939456012) (lf 3162371) (lf 3162371))) (node (node (lf 88521156264080) (lf 7379508363183486566428) (lf 88521156264080) (lf 88521156264080)) (node (lf 13356277955) (lf 14630600794) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 1103483074916057126) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 828750299346173984) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 909817290588504100) (lf 286739)) (node (lf 55528894275619) (lf 119857237147676) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1032298) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 3178857) (lf 891820485338775620) (lf 918820095555379332)) (node (lf 102266125508770) (lf 8486421102795223040044) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385855918090) (lf 8265123246295321624660) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 134703731114058) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235077) (lf 1080966172666970123) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 954862085505450036) (lf 1466419) (lf 1466419)) (node (lf 1080987069697327248) (lf 1103478674856214536) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986798679) (lf 666609716570521612) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 7822320290746845429784) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280857) (lf 1008908579568877626) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297584173080) (lf 1130511268944838682) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3260685) (lf 7305649324896429572116) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 792726998811541546) (lf 1409392645)) (node (lf 99517413499013) (lf 954848891365916700) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 9150548940839411433544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 134701986283568) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 9150593961442522431532) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 8486484176279750525014) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 138004682096744) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12215058578) (lf 112158642372619) (lf 12215058578) (lf 12215058578)) (node (lf 31339638579221) (lf 102266795671606) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 137997836943368) (lf 14698569923) (lf 14698569923)) (node (lf 16712122612) (lf 7010483400919983849484) (lf 16712122612) (lf 16712122612))) (node (node (lf 103914386137229) (lf 8043744270026546003992) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 136352864600136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1130512368859136032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 909808494495481876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 882802289893998640) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 1080949680932519964) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 1080973869248757832) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 134702523285560) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 7822257255745224917044) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1117012562812010586) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 792708307113869320) (lf 974899) (lf 974899))) (node (node (lf 10268876937) (lf 7822122132363240767512) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 9150548930943806783542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1103490769752735756) (lf 1761367) (lf 1761367)) (node (lf 1126034063100707004) (lf 792710506137124876) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 53328528793629) (lf 8855473066865280729112) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719070564040734) (lf 14227947604) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 7453313352777456877594) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3473755) (lf 909828286778523704) (lf 221195)) (node (lf 101166882275464) (lf 119858310889516) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745161) (lf 1026932872340865100) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 134703328460868) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 15944596496403) (lf 1080958476085461003) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040583343) (lf 8265042163909842763828) (lf 16040583343) (lf 16040583343)) (node (lf 16174932173) (lf 1080990362862747750) (lf 16174932173) (lf 16174932173)) (node (lf 2056371) (lf 891787499989942280) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 810731504266543128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 12483280954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 1103483073708097556) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 909804097522712588) (lf 3252619) (lf 3252619))) (node (node (lf 123156108083344) (lf 8855247889082935050268) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (node (lf 123160269373646) (lf 1103490771497566246) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211569) (lf 882793494874718240) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 6789167522324991524902) (lf 1204357)) (node (lf 11611185315) (lf 131951865233436) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 8486421118188385828936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 134701583630378) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 139275) (lf 3359083) (lf 909835982286176326) (lf 139275)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 9150593983432754987092) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574799) (lf 138002266128458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 15301640203) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 9150593965840568942644) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 6125012663782550487052) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305586188) (lf 8855337958876459368472) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 1035930177333149754) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130525562596212762) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 7231979454286396899370) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 8486484144393913319452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 981894678385999944) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616103) (lf 134701986414640) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140957193) (lf 3506547) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 1026915281496997932) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 7453151213295266594824) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14362787986) (lf 119853881704459) (lf 14362787986) (lf 14362787986)) (node (lf 1387137825643986964) (lf 116560447045686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 1130484879725854732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712106168) (lf 7453223273088327909388) (lf 16712106168) (lf 16712106168))) (node (node (lf 8117414157133615939732) (lf 963853891597418520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107381) (lf 119860458373196) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 137999447425056) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 1071938082557460500) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3490133) (lf 96764003287088) (lf 1122313)) (node (lf 11208532105) (lf 9150395803058917769260) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575865450695) (lf 1117002667207360584) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9076870067985174806694) (lf 1130511271360757822) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 10469212171) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 1695947) (lf 1117015861346893920) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 8191183105831576469512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393353) (lf 7822194189957278826520) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123407855654) (lf 1035927978309894198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038163) (lf 1130525561656688652) (lf 14967038163) (lf 14967038163)) (node (lf 69826438225983) (lf 7453340366678639755276) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10625473221738958618640) (lf 1080947481909264408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819316918) (lf 119861129461846) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451407) (lf 134701180977188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 891797394520850458) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3211615) (lf 999900279326097464) (lf 42334217805837)) (node (lf 58827831877675) (lf 11543593004) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 8855473095452583051340) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545429098570) (lf 134703328591940) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801187861) (lf 918833285130780683) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842879504) (lf 7822338320538517733428) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101173961) (lf 1117024657439916144) (lf 15101173961) (lf 15101173961)) (node (lf 9224480056518695862450) (lf 74773770731528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 7822257240352062128152) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136281) (lf 900822188511789114) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332425) (lf 134700107235348) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 1071933684510818316) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 137999850078246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 909815092638990368) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 7231952430489609371686) (lf 1597587)) (node (lf 125905692565667) (lf 8043681221830785957916) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 8412670170690432434248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339076) (lf 138000118644778) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647185) (lf 3506539) (lf 111057654448202) (lf 647185)) (node (lf 1351106279510409228) (lf 8412679162496524402732) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119860459299010) (lf 9150611997831264501844) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438291535) (lf 16442523736) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957885309074) (lf 16107044875) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 1026919679543509044) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 1130512367248523272) (lf 6107586579) (lf 6107586579)) (node (lf 1117028512710705334) (lf 7305604284502109274124) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86322065875085) (lf 9150503878454858579992) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559979) (lf 112163608428616) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558295504352788506) (lf 1130496975696117792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 828743702276407316) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 909820589123387434) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 9150593952646429409308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1026930673317609544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1130507972423172152) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 1035922480751755308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758931085) (lf 8486511200076538052698) (lf 13758931085) (lf 13758931085)) (node (lf 7584161841) (lf 693629115311538184) (lf 7584161841) (lf 7584161841))) (node (node (lf 31337759285257) (lf 125352782102539) (lf 31337759285257) (lf 31337759285257)) (node (lf 103915996995733) (lf 125356540198966) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330785941) (lf 1130493675819008012) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 7453232280287582666764) (lf 2056413) (lf 2056413))) (node (node (lf 2214846491) (lf 981868290106933272) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 131955086458956) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 137999447556128) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7453205266386399789082) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 855785090176237624) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 8043618180232095678508) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 8265105227498765598796) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 138001460691006) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 11543085063) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 125352782151780) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305766411889671651336) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635262088) (lf 6862999526919656341528) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819308727) (lf 116560715481146) (lf 12819308727) (lf 12819308727)) (node (lf 16577650887) (lf 1130488178797658132) (lf 16577650887) (lf 16577650887)) (node (lf 1040481) (lf 7453367388276404027404) (lf 1040481) (lf 1040481))) (node (node (lf 88521223381137) (lf 7379472334386467536924) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 137999715991588) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260715) (lf 7453250305681208459296) (lf 3260715) (lf 3260715)))) (node (node (node (lf 81000834017453136398098442) (lf 3514795) (lf 882809987549134910) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 134703462678598) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235091) (lf 98963160465419) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 9150503893848021368884) (lf 11879702701) (lf 11879702701)) (node (lf 16174915729) (lf 1130488177992351752) (lf 16174915729) (lf 16174915729)) (node (lf 2007221) (lf 6124985642184786214924) (lf 2007221) (lf 2007221))) (node (node (lf 119857237680274) (lf 116558433779736) (lf 119857237680274) (lf 119857237680274)) (node (lf 12416639157) (lf 9150539925943575281722) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 1130491477735243802) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 837755299711893532) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321377) (lf 137999850209318) (lf 15101321377) (lf 15101321377)) (node (lf 3506485) (lf 765702102512386084) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p40686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f68668da2a377441474251b99b2244146c951b78f1646d646487eea367135c05951b19826302c34c8c04a35f22e43cc47f58ee61fd28d6c007087d46ae03780711b0946a61759178a34f06948a551a5907a12328cfc059229f02ac8a7877ca3331aec70f47af91521eba8cbc73b04020a428c4c4750855460e8ca87bc98e30b9c1ec483fa31231c441f87410e7a0bcc15e917585ce45e28adc5610261450e16580530e7602ac3cc876f07ae1f441a9823aa1d74574729c35307ad31c639d917f1c06394c8cc883f056238ec8758d33017e0aa47108e0303ee31c416491830e76456c1eb8e0300a60d4c11d914322cf45d43e6515b830e079a875cc71030e460c8758e031ca7467c6e04c71a33245ec1a98c711a66014441f82b11c760aa471082c91ca61da43e6915d06d2380a729ce53233220fc1588e3b18e234cc05f91a51b821df48a14e53a2f60d4c8cc883f056238ec6388d3300a246946e082a91c420b248c1873b07b20bac701915d0f9a1da48ad835f1ca5456e05f80510efa079c0d28d7d005204fc02c514380a204e40a68059005235f2638c73b07ae466441f82b11c7646946e0826304ae380c1548e2103ee014c164807105261cf439c86e30db60d4c8b1823b1b361f3c113876d1d5e1cc436491430f561f6c13f916721da06940458d7d093a31c406c8e99090a05bc8ad9196a2cf1cec8b351a5a2f20bac8cf8e02a3471f348d0c7690fda0bda8cfd199107e0aa471081f700a60ac471d80c105920a4c8bd835305ee440411d519d918e1f328cdc8c90f55466641f918d229b1d0439e873b05820b14173914ca2d70b148a6c1fb052120fe8b08e2122d645348c68e3b052e357406291611c4245348c68e3b22d60a5c6ae82951bc20114046819b1b36061c8b591611c4245348c68e3b052e357414a8de1008a02340488739107e12d474c8597232f43347555195918e20aa41fce3b052e357441f84b51d31464e05591918f56463e4648796907f38ec14b8d5d034a35f406c807109461ce486684bf1d5639ec8a481c7107d463639d918b85c20f6241fc3e302de122c3d788a9107d45663de81d8a29b370439d918b22b2061c8be8d9b07b202b48a6518ba2be370472981491d49460e39d9144a2b31cec8a291611c4245ec1b48e0305a207dc1a98dc122b2460c8c35189a2f20b8471d518780a608ec0eb87cd118e1ef28c2c0ab229e1ef28c1cdc10e821cfc05c80bd018235746998e3b00760b840599163011a02440db84eb2303053c035517f85d60f628bec73b0e7206028bdc73b07ad45e639d83d8a2ef036c0975175918e1df28b9c8c90f4545c623c8560a2d745ac53e516f919e22c28b0c73b22c145b625a849ca2d71cec1eb83d906a60da416382e105ce380c71d8e2100a607dc11d87cd0ed21fb43ae82f884270cc401a8212a2d31dcc3ea516781620f6244cc8cb113145963ea80ab0ee61e728b1c73b0e72455a8b0c2e70519457e39d835f07ad456639d8739037e45628aec1f70475456e39d8739038e45666cd915781c606128aac2f722a702ac8a8c7ed229f231c3ca514d830e06240c58d7d1aba452e021808ca2931ce426884cd228f3a348828e98a28b02b41ec51438dd61b8c125864ea2831cec39c8184a27f1cec89ec2ef07b144ee37e84150b8a1512896d12d1015081637e87328407080c10286f68ef31de4461513982d206423fcc8cb0ff144d637f9134a26f1c3c21c8552a26b0c5c1a55133a1e6008a898c6f90a4244c21c7c3bb02120e3a898c1170a8d200e4678802871f1be418c838f069544be37e85210b8e042c2a3512d919e1fda895c6fd063204441a548b5916a1b5a894c7b510a722fc42948698df21cc23bdc77b10d21662893c59b07364496438887f1021448e4279121919e21a288fc6f90e5d1dde2a9848510ba16643bb886c90b7233c42d511d8e760ebc1d8832505151fee45f87faa237007400f8616a233172404181e30371445e388856f0aa944561738288a2270b9414545138dca1b7439745098a1202bc28951118aca443e28b8536a21b005c00f8428a2170ebc1d981fb22130b9c14542a783f60a9c14451078682037c08d50db87de436a882c4df07de128263fc0db023531c66388c7798ee19643328c7898ef31fc32d8c7698e331cc638865f18d9440e17d91018f9a43fe46387ec87671cec1d950fd815e17ba87dc4e50ab617aa40ac8c7102943e6229871908a143de065815900d543d61db8319069143ce0fe81ff0ded43c626f8450a1df138425050ed819643ae0a981e6a1d313a405950e789b617aa39ac7130e694396065815303d1438e2ca90cd21a921d64638874a1c3036c08e50df94fa0ee45b750dd94f60ee45b647378df21cda86dc4df09314366300874ea1af17f43a750d59a46165c69550d38dfe08ac31850c587d24312868c4d908ea433e1f38452a17f136485f50cd8bfe432e26d85eea193136423c8452a18f033c23d806aa18b12bc861c4d70931430626c847908a142fe23c8510844308d41108022a17b1a2437686df0b920f043a750bb8b921d3a85cc2e9051942de1008288a16b22f4441c8cb110542ce2e0874ea16312142cf450389e2140c05948cd919e2332857c6e70dbe0e2439950ad81d605fa855c5250a4e008a854c20105ca0942853c5cd0a361662238c43908e1) (ReplayFast.packedGroup 6 0x1dbc41e87d1237e37c46f98dc307ca123402291d893c71cec8e88ce68133073c65c8071235239148b1883f22e20b3c04c8d8303ee46fc3e7876d0fb609fc33a879f1b2509ee3488cc6813332e40e780992352391437186eb0cae458c41f9171059e03243cf89e314c22a84524916104f52a8635d8e9694c319d435e8ce693c71cf4364427b9be6348c8df80bf2205073e65c80712352391437186eb0cae458c41f9171059e1d0439f873b0e72453455081b9157e3a7414b80bb154a298455c917913c609ec05881691576360c6bf8aad039e450a74ec0711a8234e469d91bf018206fc8b24abb8e761ce45528a6115722aec4f1867509fa05a424e8d92957f1ce426484d509a61dd46a88e85093a0a5c2f784fd15752a8604c9171107e1ce455f8aa109aa134c8668e84957f1ce437686e3016a02fc05d8cfb219a054c035801722b52a868a68cb9013246a437186eb0cae45c441f915f1c8a458c16787390dda1b8c36d90cd23320a5c5528abf150e1ccc2b08abd154217542b88e9ca33301c46a08d391aae47d48df4cb9a352391441f9171059e46648f78de31c26343426980bf23ee35148fc8cb8a3ff06fc0c580ab00f647ee3ca88c70f1147de8fd9199235247bc6868e1323ee118470791fd819212fc0238090a3f746648d491ef1a1a384c8a691f723f3119470c51ef8e760b9c14691ef2299466639d8c71013246a437186eb0cae458c41f91710e7a3614067916123321b2452451d781760a6c17d51cb807602328e1c73b172e1a445c94a498e761ce46628b9502d229228b0c7410e7e1dcc0358153029e06da3b9c7410e7e00ec01e81ba813346a472286e30dd6195c41f9171059e116c04c914d22c21dcc6a28de31c2602ec2698cb91a1a01a439f873d0dda1b8c36d847b0d92387c3978e190a8a1aec65189cf0b0233b265cc0271bb2017411e877d00261da4415843e8ee7458c04c914d22c246ac22d91a90dc61bac32b883f22e20b3c39c8cb923861dcc26b849d09f2472c14b8abb95722afc3488abaa39739146a08d5119f646fc2698dd8a38701a48e14cb98e72030405f80bb1a7633ec8668cb88133116c8d486e30dd6195c8b19171107e02648f791ab23ee1dcc3cfc4d723ad1dce16787390eea1dcc06080bf1a0633fc69190e30cea330a3bac4cf09a639f23b9ce450e761ce43b98df11b2239f48df86750fa22e4c661876f02d647c23b9c775237e1f546ec87731a4620cc8e547758e761ce46c18df30cea0f945c98cc3087e05ac41a80ab0eea1e7a6ecc7cd0faa1da43b9877d106637628fbd1a923de391441f9171059e378c7098d0d09a602fc06491f70162475c70a83e5087e20ac41987690ee61df43ea805d000a08f28fbd1631b0a46ac39d83dd01660d4c26d823f1c3647d63e881c723e71dbc8f8c799015547be39d82e7051a0f74154835f04cd46b605587950f321da43b7877d105e37668d6805c813346a437186eb0cae20fc8b880690132470c6ec51ed815610fc3cc91eb917220ba8f4c2a90519479e70f8e190e5638226ecc06922e246a441f873d0e7611ec3648dd90d76387c173828d07ba0aa4738c35f04d1376637186db0e5e1cfc37685450e7a1bac314873b139e33646518ced0b0238647508e7105ce0a3430e82a91bb1470e22d8e450dc61bac32b82cf0e7e1cf437686db08f61b242a2872f23ce1aec4e791c3194633b43f685810ed237dc3e691bea3cf39147448e791bfe134c1f091bf087e476e3ea887d1065470e39d8ce7172a09dc17d4e4580a601546f84099818646a437186eb0cae20fc8b880c10132391439e873909b6433436491d71b7e36cc35d867519cd391639c84db219a02cc1738d9e813302641678cb9238639148ed51e5847a478e0f88290a3b701a401d87410e7a1bbc37686eb0dc61b6c23d86290ac204d4098835306be007406d823f04d20d2c6f182a9046d470e39d8e1b05ce0a348af82a904d132e604c845b059e32e46fd91bf22be1f347268e9d1d521da439586bb111e19c265cc099059e1bb437186db1c8a46fc6f8915f1bfe1cc46fb85611bd21cac2a88cb8a37f07dc11e4e45813e026422d87cd0faa1da43b9888f106646fc8af8e451d023a2439586bb0ce146fe22d843f08860f842a8847b1ce145c68d4883f1bca45c48df8097016a45d470391c323b5472e1f2843ea38700ec0fb91631b0e0b648e587cf0faa1db43b991c3106638d48f0c4db238e014c39c91d71c5a477e2f991d30a9e38ac8eec63b07ca11128e5c2d900a6472a8edd15f04dd470e8e387db107a470c8eb8e2d0cea165c13f848f052647662518090a3af1ce48b651d5834a079a8e8c277172946fe8d48de5107e47448ba8e0703ee0b6402991bf2395474e39c91cca37f458c6c391c705b2014c39c87d10ede1e648df80aaa3a31cec03780711b0e381c8a082e7239f007414851718e7645c41eb51cd8ab617ca8e5c23d239318dc71c51c18dd61b8c3275171a35220fc6f2914d22c2381c0fb82d900a60d4c11d87d10ede1e646a4806d238e470405580b922e2368a8e3c739099e134c8e2ce2d220a38aa8b8cd4900da1ce48668e3509aa02ac05b8d1102a61ce486691630e821cfc37686e321da06ec06d803d21ee45c409851c389aa135c26c8e2d1c5619d41f285970921470639c91631b0e46fe0e381bf1c6a)) (q (ReplayFast.packedGroup 6 0x2d0e39d8b4316d11a7e39d8b690d3e35fc8bc8d8321d6361c6c582750dde1b8c5a1836f070a48cc05a80bf03ce07bc67f850322c148ce5a18353059a014c39d82f70fe222e43e8915d0476478c6c2469fa2f2360c02990eb1b0e362c16682750e721cec0e080c116d2246c5f38c0f05ee45541e387f10992175c45c8d970fa2278c11f92110d3e366a910c7d1047543ae13a9179245e458c6c58a7716860bfc18386ef0dc643ac125836f24663662875c6af21d6366a5a1d221168548ce37586db04be1cf431582590dc629dc5fd830705fe302c32c8c030c9e194c27386b2a46322e43e8915c84eb09d4917c73b16d148b614087dd0fb622e446487d10fde48ae8df92298c66489e17e86b90d5909d68bc8274a4470c4c199427584ea486a90fce5b099e399a58ec73b163909d69108274963b0a3c420c01d228109d613a916305261cec6c2884103e20a3a420c2930e721cec6c2828f051a006401081fb040202b405882c705ba0ba42508d811b06361c6cd8d930536014c11d8073099e34e43ea809110fa128c420848d07c612fc6c74275878a0a4c13a916324422c74911921f04aa097c67f8d831b32361c02880bf22ba0a5c3ea8d3910fa01143c280c9012212fc6c7922588da00b402e52239b121b6c37187311b3230343958d949643196c6064b1d8e821b6c37786eb0dc61cf46c0922506922d0c1b7824b0e6236643159223163a2c8432d8b24a44b1b6c375873d0c562d0c1bf8ae3244708445fd5221878e303a90fc26504c6361c90ec2951b01486e8b18d8aa2f345e490cc2ef05c2026290bc315078e0e6a8d3c0c5234d1e8e3d188c90efd48566c286751b25435686a8cfea4271ce486652118dd61b8c907c6530d6d483626e80b2a41739146f18e13047e18e470f520985e609ba903d13f0131481639d835f07b9480e06191ca9ac7358c9018d37031234e2901c18f0316357a6b1cd631afe063469d5201a27e0bcc04c51f786be04ba8fac0cb03cd469646387d899cf46946738d44a3df1ce470a91051c25476639c849d22a6128c013807aa3a3014c8ae823f0c76384a8d7c8b90fa1469614d82971b8d46663e0917191721e02452c053114945be33a8df2a2bf1ce426784d31be644146f8480b919e202a8adc4651d21454e39c9105093a12d46a8514d818202fc6815143981a43de3ad8c0ea1d7300c8d88695181d3a760f9823c9ce313dc0f74e538fb646d417d4ce7852a34fa55cc03d21ed22960148058813346a439d88a50131073e6f9863b1cf9026604c91a9039e2ae46738df29bff46dc03e478b91921e2a675d15305f5339e8d4883f0e7244143b64abf8f3e350255cc83f0132073c39c86371572441474b4ab9907e1dbe31d86371d111da639c8d831b2618ec8828d90839f458c04c91a9107e073c6c186371b31073e41f81cf013246a43b486750e721dbc6fd89e30edb37c431a8dfe8ed320fc0e78675099e11fc8b191ab013245c4167805303ee18dc31d8ab90eda2afc6738ceb0ed21fb435e82fc99d71e543ec80ab02d60a02673c73d0e72332c34a8ce6957f0a4c8b1873d0e7202d406080bf01760bd465c8abf19cf1b246644abf957e472c8b084791d1132e66a889e31aad2afe8718d028edb07dc0298675059e1cec13f87db0eda1f3c8754abb8dae45bc4404ab9907e073c33a87390edf165c2ecc7511995073e8b191ab013220fc8b882cf23521cec39c8de31b0a014c31d8e13220a278c2ec8e151c36133c0e3859701561e5c3cc876d0ede1eac41e87d1039e2ae4729823a95730a4c39c863b1c26441470a84cf001e004c0f9816f0916371c0c380771a8a2ab60648935808a02320e7c053099e0b3c05587970eda20f43ca87690fda450c17d80130d1e124204cd163107e45c416791a90e72026488289e3039e24d46f18e1b1b0a385426a80730bb2014c4f18e1b0e76071c05587990ede0f5c3e88353047d176605a80c1017e02ec6cf8d0d0bb23512550c47922c124d639d88a585ce0a3414883dd042e39c20e7c09913c6458c41f9171059e46a40e788a50cea2a846c189351bf52a86038805303ee46fc524c27f0f9e250e46487da926b20fc8d491710132229433a87390dd61b8c2cb864f1985229603889e30e7244148b18d931be63a540e381f709aa450c05a80c1017e02ec6d98d231aa617660a9803b08f201aa0e7c07113c61ce48829163059e0a4c14a8297039e1aec17a85d91b2637cc74a81c700a646fc26a91648d4f46bc3e845d98e72133c33a89430bb2014c52489348bb3133c33a894300e217643b787d1237e37fa2ecc7390f32229405586a70bb22f9a4a1c0711aae376c6fd804500a6032404891bf094612fc3e78e750eda0f8c8d241cf93c6458c16781cf099e19d435088a50ede1f444a18dfb14c3014c8df49438e7a1b2439c8943199246fc524c5971b05073e14b8295052601c44f18739220a0b3c6a98df31baa3a5402991bf008a13543e787d10eda1dbc3d58799114a1a8413b81ce93c713948e941cf8e7244148b18d93059e032426c808d23a6061c74a84d5038e02ac0b680c101b236cc8d38d748133458c41f917123521cf437586e30cae32e40e7809914921b244f14a49852a0a4c0388e45059e1ce435d91c305ea09dc6758cc30d2e03243cf8a49015605ac6cc4a4980e239143cb87990eda) (q (ReplayFast.packedGroup 6 0x481416382e305da38d46fd829703ee09f402e91710fb948162719101a5ce1aca744c78123f601bc0288e9509ba3a2416382e305da0bbc1748e351bf6398c70d80bf03ee07148808e85240a121c916520580a202ac8b287950c66231c868877d1cea489475451018996459431c8ea89d1313743c08e9523f601bc02b873b0d661b1471a92db1d52386c74481c51cc648141ee836904dd3a2616480bf0d6e18cc0288b771d0a49ac6fd81f7237e45943e8848711721f741404b77817e132c9534b7385fa44048ae478180de071c5bb82c705c60bb41778781257a38946f592f91cc91e065bb82e905da0b8c16380b10b2e071c8fd806f0e721e04882849d0f3e12bc25083df25ea4bf497b84fd09f22dcc73c8e6b08da3a2273cc46708c239e297bc0510d5a18cc97f92f71be14bfe02884d123e64bea97ec0bf016e352297dc051105e1f4421f8461237e37b297ac597038e01bc028926f23de383c05b802709a24bd23c0c2e905da0b8c16380b100a238547168df3017e4bdc35c86ab1d2e4be473e90d11cda00b4236805d0f0222e43f882fca5f302fc2688639254d4bde0fb86ad0c6608f48b287d10bae22e440b83cca5eb118495a52f188c246b2972c6b905f92dde2cb873b25e2137435992e725c92dce39d8b770b9e2dca979d18d1c594bc62cb84dd0d664b9c977c4dd0d661b1496d80b325db38b470a87410e7a1cec06492eb9aa60b04974c29725414b9e39c92e8a5b71d0439e873b051a0a4405981fb25b54b7621e805b23ff153c09c8130a3f747ec8ff82ef25ba398a8ffc73b25ba0f6473151fb82d205ac037805123fe4b9c16382e305de0ba49518e0b2536389405b8027052e47ec03c52e789ba1ce435992e725d34b7c24e52e7a3fe165c39d92e587b2396a96ec7410e7a1cec1cb8e1b05d20a3414881fb09ba4b72971c4dd0dd61b8c39d82ef07ba1adc970c3690ca54b7e27f80b2a3ff165c3a0873d0e760e5c8ff92bb05d20a3414881fb25b239f426c92dd8d6602cc36292db81920b1296cc73b05d20a44010873909c6128296bc63322c947fe1cb859702d205ac03780510e7210cc26891ff01a6137496a8e1524de127405b80270166128c03d82c723f547fe26884330b2e01bc028873909ba4b5470a8d9f24de127405e8027094647fc16382cd25961aca96ac4dd0dd61b8c91c92d385d2483a968c6b324d61b1471552cf8f3e355a966c79f1ab94a8e7318d4b0b2e4a8a937ce1b1a8a165c93752cb8d8a381a964c5d91cb54b1e6d787750316454a962c489255d4b0e3cd88a910f2382c6cf8e1b1c421d5c2ee85f71c314b063ab9268a5530e5c39d92a8a57f3aac2cb9146a573499495c51478e72451a95ec7391cb2398c88285971cb54aee8f785971c354ae670582d51ccd4ade3ab83d0a56b02ac3ca88c70efa017293cc4a30939377e233805104a609646ef8e5124f236fa959c275242a366a958cd531aba165c957c675092128f639c87570b2e28f2932c2d324c94ab63ca88c70efa0144955c02d08c20172954c6750ea62e62244c2d3072e0044009817309120a02953c467235b01448d64697a20a3a52349c6930d2e303a93cc14524f11dd63ba8e8d09963a62952c79501554a8e3cf8e5aa5430e5c52e529fa4da0b34705529da35636140fb9164a3731ce426684d123714546055915105f94a6e39c84cd09a2396c94cd1051cb14a5e183828ca52b4a5416c82db1bd54a5670182d71ccd46ee8dd8e94a5271ce47058e150eae165c663529180de37b46a0802d031601ea947c63b237d498631d9260a51b1d5c1cb83cca51719d45c45165a2ca08f22ecc6750bb14a2643e87d50479497e39c84cf09a6497a943c68d013122ce46588b30dad48de03c92370fa9488645c9220a50b1ce439d8b3b17da0f1c5b0528380a249e2940c397079549fe8b887f0a4fb453c030527b80a2018293cc02b00b149de31986b6a4eb38849258de0a4e701c4036807324e33514937c79f1c2949b616982c91c4949ae32486b6a4d319d474a526780a200b4236805aa4cb0b6c7105263a4721cf435c86c90c92384c7158e5905a602fc17e526188c210fa8a4c4d522911a9e353823ea4bf36cc8828daea4bb22a440c518f802a02ac8c7876aa4b71e7413e87e190fa1f8292cd2591b35492e0fd924aa4b30e5c71048259172209292bc2dd1bc520d640e8834a4ab1cec152828ca4a721f43d851fba3f602aa928c797015546461cb80ab232205b2927ce07072e3892926c40d0441492e39d82a1051d49268cc81d6a48f014405b807900b649168b8878ca4870e5c13e524180e209f28d0d1a1015548f635486eb0dc648f291fd14101ba06f291ec4d90c9948ee16e8290a4731cec919523790fa1e4291ac75d181d24d606382b1126948ce10082e5052146168c281daa34322a43cd50eb8d8a1aca3bcc77910ad21ae465886a96871e740554b2189b617ca428c8cb10a1292618983348fb30c4c1cd4275a2c645e46c5827516851a7e8d087d884eb1a7c8758d8722f2362c166827506a6091c6c1805314920ba46cd8b211afe0704060891b181e45543ab84d31b2e465e4f18d909643366c39c8c0f0eae43346cb4a4980a636148d581f71492457234fd17921d609d434f91972466092c53b87410db61b8c39e82bd04aa089c3988d9917f62c8460152339b16) (ReplayFast.packedGroup 6 0x1cec74a86bd016a02fc05b8e351aae46347318abf1c3619d41cb87dd05be02cc26c8e850c9a3aa431a8b928fbb02fc71a80b71aae2afc70d809d1d5637ec0fb82810fba22e43e8923d0c6e3aa291ec09d00a246fa8f9cdfb1d561bac371873b1d0a195c6bac63b17252afe16e92548d7b01fc74a86bd1cc61e044bcd18d01311af63c0807f1d561af491c92a91c351af63c0807f1d56133c03781c500a20b6c055879711921f6c6fd86bd1c3619d41cb81f705011af603f87811d56133c03781c500a20b6c05589791c6a1af416d915092f31e5c464876b0f2a231c3c4807f00de014439d82dd24aa0a341488d57052607c401384839cda01e4241879d82ce005203fc78112f201fc55f879d1aea02dc8d492a29aeb01fc3c08979157e1e7441f82d52292071c03780510e7202ac3ca88c70f1247cc8d48e251aea4a8a5cdc297173547ce4bc8abf23a30b7c8bf479d838e01bc1cb91f305be1e748f982df05a6452402880ab23a21e6c3ab923ca3e74a34169914900a202ac3cd88a9103245fc98091d1a2920b4c02880ab0f2a231c3c48e3b0e724b346bac29709ae2e6e93c8e6c957f01fc4bc878123a22afc5cd80b725460b843ce4b9b8f0225e403f91d1157e20fc39c80b109420fa41ef82c7220a45240e3806f00a202ac3ca8799118e22e43be882f17360b8495d92ff0c764aac6f64b9b8f0220fc02892bd1bd6498472b4abf8e7202c425083e907be0b1c37191050dd6195c1399149038e01bc028873b078a0e5c1788b9b015602dc8a992cd0eae2e5c31d8abe97371b8c37586570e7635d43ab8b9717321a3c1818b9a9aeb1e6445c882f0dc61bac32b914900a2380c7468e7b1aea11842ea843ca3a325e48e891f3016e4a8c8c6879ca3e701fc3c091d1107e0b5439c8979220a45240e3806f00a202ac3ca8799118e22e43c491f325761e7c86284d7093a128425183df01664bec069863b2522367295dc0991cb147ce8bf8978a3a31e044bc807f038e01bc1cb91d10eae1cec5cc86e30e7244143758657172e1a3c5cd84d725cd47468e880b72599474670181f705a61ce4882914900a202ac3ca8797118e23243be87db04fa45fc71d92ad052e0fa46ae84b7093d45fe26b8e6781aa02ca6bac73b172e2e0e31c8eae80ff1cec03f8b83247245fc7054b838f0201fc41f89792292071c0378739170635d405882c705ce0b7425092bd1bd638941f4863b017e4bc472b4d75970635d44bc4e4787b24a526bac7390e7648b25c7c6910d2a470c0b48a46907f20fc7334b8380fe1ce44bc91050f0245240e3806f00a238846f18e0b05b22e3c94691f317052e3e3c08e211bc60b644bc8739016212841f492f497071f4416c873b07ba0d4c8e8407f92f21e048a481c700de014439c8d7501620b1c25083e900fe48e416f92bb1c1e381c0168461017e4ad203fc9790e7235d405884a100420b1c39d8e4705ba0a3c03f879d8f3e4bf203fc2930f021b8c39c8979220a1bac32b84a107d212748a481c700de014439d86ed01561e54463877d255a1d5c3cf807f17322e5c3478b9b09fa2e3c2e68561170501fe037805101561e5446387890e721274251816900fe47646a08d490c761e72956c0511d1a4aac73d4e478f02388472380b724dd35d64bc87812292071c03780510e724a346ba92392576499405590c5255a383a946c0b5236535d63c083c5252a1ce44bc9149038e01bc028873b01561e5446387891aea391c916c2910042488626b84a09cdb009c03e4e478eae1e048a4806f038e0f1494a805101561e5446387890dc61ce44bc91050dd6195c39d92bb1bc618ec5cb816924de135c013927900f535d603787390e7638841468291052600840fd849f1bc2128c25a802b00fa35724bcc597245a4c142cb8e6d1c2a48b416387811d3245240e3806f00a20e5c3ab897905be38b405f928d015525e63c085971d321d5c7368e15072e48b41639149038e01bc028873b1be607dc97980ab017a36cc910835306aa391c0aa8979025e036c74881411ae9488602883d12442205a979c757072e071c946c79b247b22a440c83cc9cdb1e048a4806f038e48b416380510b2e0b7471680bf01561e54463877d24723a641738e5b0eae1e7431981cf21a239b4016805d08d63a423cec0ab0f3a21f445586bd0d4948b63c085971d3245240e3806f00a248b470a82d5247a4bb472d92f301561e643cd88b911521f4440c91a925194bce05f92f2a5db02cc06a92eca47b1e042cb8e99245a385416a9149038e01bc02884d925ee02ac05f8e2d231a396c1cb8757260e136473e873b247a3a5c31a8b96a5ef1e042cb8e99245a385416a873b0f3222e43e8930b1cb60f741a992f7235237ca985c79d10fa22ac74c82d522920e5c3ab84d91cfa3a6498386b90d4a4c2631a8e96a60f1cec5cc86eb0dc62e6c347864d172d4c0e74c86eb0dc61cec981522d8b2e48b405f80b71c5a49546a95305a432396a981c657039e2e5a946c2d50e7637cc9468e5b07ba0d4c97b528d85aa071c94653018eae0f3297bc05122b948b63c085971d3245240e3806f00a21cec91c82911be600740f881fb05b23754055802b0f2a1e6446388b90efa1f4402c823b23f704e4744c353025d1e0603780510e7247ec3c08e89220a138c96c84a11d0a386c1f48e75005a11843cf8d57016e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc37586e30e76451c32b915300ea433427e92c7037228045c78a04a59701fc6f691d909054a461769204a3b31ce427084a107d217bc24e83970e7613dc73c8b5a82cf1ce403f8ded09c217cc2a784a107d20f7c24e84a3220a120c16981c500de014405587950f32231c45c8789105e4a44735802d02ce4b6c8e88e2b22a60a5c03e41679bda1ce403f84e109420fa488283df0be6153c24182d300de071402880ab0f2a231c3cc88b9105e4a44735802d0f2e23243b5878903ee00540b391d8a523014473c843c9bdb01fc6f6926325224a8a935c2ed24d54a462418ded072e121c917526585da13f43594d3f8dd61b8c17186b71a7e194a931c739099217bc2fa81c500a2132c8ad90cd1b663a440a38061233207726f6c48300fe37b493192a92545498e6f6848305a601bc0e2805101561e5446387ed078a01fc932927524c64a44951c9e31cf9498e17686b30d6e498c16f82f325a14a4639c807f24ca17bc24182d300de071402880ab0f2e23243ed83970e764b6c0fb8281090a49d493b86ad09fa2d7293bc05125ad499627284e91d1937b624182d300de071402880ab0f3222e4417807f0e7237b495491750be6153c8ad9309088545d626d807e9d4301446ffc00700b937b67508ded1d320bb49774ded89060b4c03781c500a202ac3cc88b9105e1e5c46487db0f5601fc39c84891bda02c41768dff0be53a868ba848305a601bc0e2805101561e6445c87d10f2a231c3f6807f1d423a646f98e2d09d248aa750c48305a601bc0e2805101561e6445c882f0f2e23243ed87ab00fe1ce424484db0be6153c21e846708ca3a828bad17505be37b49778e989bdb120c169806f038a01440558799117220bc3cb88c90fb61eac03f84891bd945d6219807f0dd61b8c8ba8e9909d24796171920ea2eb120c169806f038a01440558799117220bc3cb88c90fb61eac03f87390912136c6f685f305c637fe2a791e9087937b6028873909b617cc2a7843d088a119431986b71d49120e0e2807f00de1ce439d848308fe4414270849d0942128c01083e91bda37c496c8291051e0b741499175228e38ac735802d22a637fc95151758e7244142698e7b259a4ab4016924500f937c639c84e109420fa42f7849d08fe05843a0873f23de383c230879f219a13dc6a281b91b3e062c5034ded8e7213842f9854f09420fa41ef8021220a0f14028873b22ea48e496c8291252a0b7405587950f32231c45c877d105e4ab46f692cb1be137b6028843d088a118431d8deca2eb1ce427084a107be11fc02891ef22ea20bc45c879901560b1c9029264890701fc73a927723ca0b6c0e2807f00de01440558799117220bc24192391c2a4a4491c83e509b645d602887390be6153c8fc843c8907479416d81c500fe4a34241917500fe071403792cf25b7278c6f852cf85b6014405589e325971e6445c87d10f2a231c3f6877d05b6014439d8e2b25460a4c147801d03e207ec11d8dd306a64a0c955c139025d4a8e16d82f6a2eb0b6c03781c500a202ac3cc88b90fa220bc3ca88c70efa10cc9518df3039e08f411f8013000a0d4c22280590a9e45d2951c06f00a202ac3cc88b9105e1ce41f292a3257602c42f9854f255610f295dc795118e1df4028873b052207ec6e1802b00ba4aae2328df6a5470f9402880ab0f3222e441787390e7618ec222854f0be602c4148879d83e24592241c06f00a202ac03f873b05ba492c55f828d05220a4c0f8879d1a7e120c73e4d3f89ca399a241c79711921dac3ca88c70f1201bc0288dd31aa200ac241479d80de0144055879711921dac3ca88c70f1234fc015923d1be635041f2879ca47b014491e4d3f8f2e23243b58795118e1e2403780511baa34fc1f280270f3b1e7403c528d85b601bc0e2805101561e6445c882f1c2a378c946929193c6384a946c0510e720f9431d84450a9e2c828f2c07f1cea3a648f2927793c61dd28f2ce2124720f1494a81c500de014405587950f32231c45c877d105e479493ac9e31d1947961f291e523d3119475251e580a21ce439d843d00ba153c013802b0be635746f080b123d13a263cc88b90fa21e54463877d1c4248e470183c5252a014439d927505ba07cc9418291047604e400e8e889ceb0714037805109d2479491c82ed24d61acc70992771cea20bc45c879901560b3496551e58f0249848f2927993c649de4bc92d51c2525e621984cb12f1498616682d71bc9479627481c500de01440558799117220bc3e88e7513c6384c8f282e924ed495617492daa3cb014439d8df11c260ba48f24e758e7213a42f9854f00a239d41f28445087a18cc23286b705d2386273ac43312f34b5470a478189d21af617190ea80ff1e0403f86bd1cea1f744bc8e62a47b18ec8b247dda47a01bc0e287dca47b02dc96747dd9d560b5439c91051d0a134c02880ab0f2a231c3c487dd1c6a1e7c26b8b9b1aad1f7639c91050fba3aac74284d305aa01440558795118e1df43cc88b9105e1f448e88eab05aa3a1426980511bf607dc31d8241087e110c1a980070a9e016c8bac139026939d63c0807f1d561ce435e91051d0a134c0378e1b247237ec16c863b247a45d473181c51ce948f603f8e1b0d7a02fc94682dd1c6939d63ee8739220a46b474247dd8e7244147428461218a39d235ec78100fe3aac03786eb0dc6) (q (ReplayFast.packedGroup 6 0x374e7128e891c75122624482df1ba613247334dd389120b7c6e981c524ca463490986a69ba7122416f873b07b2374c24482df247201fc73391d189b613747358e8122ea3a24552517589b23962744c7390e760e5c3ab8b8c9d03137426c8e8c9cd713647094dd3a31a122416f8e67091248e403780511ba6137495c80ab1cd6136c7314e6b8f2e232441e84dd091248e426d87dc9ba7122416f923900fe01bc02884dd257202ac3cb88c9107a374c705883f22fe1e0472d4dd380de0144055807f0e721cec965807f0e723a245b8c75717d92a9639c873b1d0a386c7559105072e4a2c74a47dd80fe01bc7558e1b0fba3a543c0c3e5255d1a9e0e281c71cc5122639d918b0911177635380aa8bb30b448ae448980fe1ce424480d50bb2132435e921f0d2e4a622ecc48901aa01fc2ec8e6309b61af434b8dde8bb3122406a807f0e72071c2ee86bd107e1a5c72c91051cb602cc16e85d88d2f20fc6f587390dd61b8c39d84330c76195c6618b87198e02cc34882dd198a382c1808277154917762448deb00de014426b84d909ba396c72c9295107e0f9431d80ab0f3222e4417843f08ce3992244c07f091217743c08697126b278c39c84c90bde01fc0b087410e7e1dd424e879f218a433427b81b91cd64b1c740846b143d1a5e39c84c90bde01fc0b0873b0866134c3ba849d22fe431427b82dd1cf249645b845dd89921ce42ee91491d56134c267869723a1177626486bc8913122426d81c500de01443c0929501561e6445c882f039e46f43ca88c70f7a1df439c85ef0bea43344f18daf1d02051c0ec9283030e062c6e989351aa1073e39c85f30a9e014493a91e9039d122603f87390e76478c35e84891bf6380c3ab80d5171a02cc1cb925689130714037805123c61af494a80ab0f3622a443c807f0e721cec8ba8433220a12242ee839717124b045c645dd8bba4b4670d92cf81aa483a2eec1c500fe1d5c2f085dd01aa02cc16e807f0e721b8c70c911f0ada333a966c18b147912260e2806f00a202ac3cb88c9107a1f6c3d5807f1d12451c06a839703ee1224245817104fa128c03b81870526024c6ae517580fe1ce437586e30e76195c8e892cd0c76330c5c38cc7072e1d5c3488e1b22ea33128f1c4dd252a478c26c915aa3c70714037805101561e6c454887900fe1bac37184330cae478c6fd8e03171f2e3c2f051e3838a01bc02880ab0f3222e43e880b100fe1ce439d92cf0c762e1c6638397078e1d5c70d91e304814b3e0e2806f00a202ac966c07f0e721cec7558e8925970e5c94bc75517194a1e416922f919220f2907c2dd0165479606880b2a3a31ce437586e30e763a1474686570eae331c5c68ccb0d1e0e5c6668e1322eb0b748ba51a980a202ac3ca88c70efa01740029164a2eb1cec1468309861202ca2ecc5d91c1517863ab85e0a2b702c403f87390dd61b8c39d8e851d1a195c3ab8b8d1996331c1cb868f1c264a5c6664dff9bc62afc6a041cf886610f422183df07ca470c0e78e989bef352c55f8e0a971f15446fb4167815e07ba03fc73b00fe059c5c780bd017e391c8c58a04971f37fc5c79287231a2e3a6ffc167171e44fc41f4b8f971e01fc0b38ddf93c639625c7c07f0e7245d42f9854f02ce01bc0288ddf171e37fc41f91a909a6389472f8e47059e11940df8147220302ac3ca8799118e22e43be882f00b6001c21e4dff886601fc0b3806f05da1adc91786332426481493292e31c4a49b47328b771cb52e3e6ef917502ce01fc03780511bfe20fc26991bd171e20bc45c8799015606fc04c8e478e72391a6ffc43322ea059c8758dff09964744232915b1cbe0bbc88051d1a2ea10cc6ef90eb1bfe132c03f87390bde059c0b087410e7e1cf48e882ef05d2389472d8e0b0f3e433424e8d4b058206e46d484f703160a5c4ef51d18866484287fd0ff105543ae37586e3058e483a6ffc43322ea059c37586e31bfe119472f82ef241d37fe219807f0e7245d42f9854f00de014487580ab0f2a1e6446388b90efa20bc6ff843ca1d7059c03f8739037e48441778e47a19a36a26efc4330e7201fc8ba85f302ce01bc028873b1c8e474416f921321d620fc3ba922f05aa49940558ddf23ca396a932c73b037e47946d44ddf87ca153c02887950f32231c45c877d105e377c21e522fa4721cec70591e586d20f72875c2df21d5391e219917502ce01fc0378051090620fc2698e47237a20bc45c8799015606fc909918d1b5146f626984330e7217cc2a78051237a0f7c1f291c3039e456c22151c38e721282723c73b058e391a8dec4d30e7217cc2a78051087a1114232863b1bed34fe35c873b17321a545cac73b23862e525c7c2cf05b237920b3c07f0e72059c05e8b8f219a278c6d74b8f80fe059c05e80b71a7e02fc5028a01072e02d48ba8ded0f3e2e3a6f6c2df016534fe39c90cd1a752e3e21987390dd61b8c39d84830cae43346d98dc11b3a19d46ba4a058e7246f2500c739219a367c55f8d3a93b7388455f8d5c89071bac37191e482cf01fc3a087390e7a1cec2418273072e37b423f910509c212742f781672596276c8e88e2b22a649949178075052e451c34e82c114c9276e39c807f09c244142f7827302c21d0439f873d0e76280469f8e2b22a601d414b90cd058236bc0dc818b13b5280639c84e1093a441423f81610e82) (ReplayFast.packedGroup 6 0x24d60288b728fbb0e5c5b041cf839e132439c89350fba4a6c73191cd1cb11f763ee83970e7601fc39c8b6082e321f40f387b1030e05c249ac9350fba073c264807f02c21d0439f8739099613446a88e631cb617bc72390cd0f3e431424e84f70372352c73c818b143d35460e784d10996122403f83971aa247649314d5184e61d0439c873d0e763a543cf82c11aae2e3e14b8a5e926b122471287dd039e24d471591c5099a278c71a4935839e122426584d11c5a476471a47dd839e01fc3ee9149171e134c267893519931ce48dd4b8f8e721bbc371883f1c423aac91c90cd1b823a940a39285130625e61c2836e907b471c71d47dd839e12242478e0b0fba47bc23f84cd1cea386a3eec4d112f237c470d448f8992495213dd2551c0d073e24481cf013244fc0e7d1d3091201fc03780510e7247e40e79239253e02ac3cb88c90f561f6c41e8b8f19921f7413d883f1cb2441472d8675255e123c0088013094605bc13f818705260a5c6a58b9b8192024a13dd1d1253e47e403787390e760e5c5c4817302e2003c06c818704fa0a4c14b829522a609ec744867525462a923eeccc9171e47e4037805123a612240e79239253e02ac3cb88c9107a1e54463878900fe1ce43ee883f0f02396c3cf84d71736352a3eeccc9171e47e4037805123a612240e79239253e02ac3cc88b9105e1e5c464883d0fb61eac03f87390e760e5c5c48b8d02e605c4008800f01b2061c13e8293052e0a546a8827b1d121a643ee84450a9e17ca13dcd7d1aba3784024827a9aa31cec39c807f072e2e3403780af09b6135c3ee92b10eae02346be80491bc133265c791f900de01448e98489039e48e494f80ab0f2a231c3f6807f19923882666c6bb1999332694f873917ce2fb434882fc971f47e4037805123a612240e79239253e02ac3cb88c90fb61eac1768b8f1992137435b926b0c6639649538e6499930bb403f806f072e05cc007827d052e137490286b701664bbc31980c91ab649ac5bb8d50971f0bb491c84dd0d6e49ac3198e13254e387a0e7d1f923a601fc03780510e72332494a80ab0f2a1e5c3cc88c7119222e43be87ab0fb620f43e881cf171e370c72c8deb107e441472d91bf255e18cc1f190d11cad370e03f827323a24a548fc806f0e721cec1cb8b8902e6003c13e829722a6370c8b78e029b8747e4037807f072e05cc00180d700a245748fd8058971f073c8fc806f00a2332494a80ab0f2a231c3be8b8f1cb247049124b8f839e3324244807f0e7a2e3c70192db24ca37ea5c7c1cf23f201bc0288cc9252a02ac3ca88c70fda474c244807f0e721cf46e18b8f0c6639ec8758ccb0d1e1b2466650eb8d2a0bf273dd1d300de01440558795118e1df48a38e8d24ae434402e8e7b08d63a926e1c1cf199201fc39c8e2123de11fc9468b7115492e3e0558795118e1fb439d916503e20a3c14982f6839f47e4037805119924a54055879911721f443cb88c90fb61eac3ca88c70efa474c21981cf171e0e5c6f5928f107d2e3e37186eb0cae01fc03787390e762e245c6817302e22e1c00780d9030e1a6413e8d7d255a0a4c14b804b1aba09ee064808c839f1b8c66486eb0866195c94a91f923a601fc03780510e721cec0e78deb1c1620fc31d8cc322ca331c0f88691051e0a4c67541cf80fe33248fc806f00a24a54055879b115221e43cc88b9105e073c7018de304f646f45c78dfa84f702c495d41cf999247e40378051252a02ac3ca88c70fda474c6e192e50dc61bac219865700fe1ce40e7863b04f633120e7c06f00a202ac3cc88b9105e474c0e78eab25f23aba6e1ccc90dc61bac219865723f201bc028929501561e5c464883d23a61cec05884db09ae370c8f1828c9b8738843ee863b252533268fc848900de01448758cc924da02ac3ca88c70efa370c72c8deb03ee49dc912d0d11cae48947324dc380de0144055879711921f6c3d584dd23a601fc1cb817302e2003c0c3827d05260a5c14a8dc300a2489e0558795118e1fb493b9226999313742448cc924aa382a664d1f909ba474c24482cd24aa332470f846f1c3147e60e281bf1c8e1a9a875d0eb091249b48e9807f00de0144055879711921eac3ed91f91bd60e5c0b98171001e061c13e8293052e0a546e1cd41155a370a8fcc79911721f443ca88c70fda1374028922aa1d710cc8e984dd25aa43ac70581c523f233228f1c2932451474e24491d3013244fc8e9c48900fe01bc0288e25038a493c71d82db01561e5c46487ab0fb620f48f18e2b238a474c91c92c51c0d474e26c8e251c7601fc39e91d31c6a49963ab86c90e72332c37586e324b33334347921f8c9e331a8f1c4891c4a07140378051249e38ec16d80ab0f3222e4417807f243e48e48f1521f9c76487c26d91bca49f122426e8e2500fe1ce439d92591c5649548e9924f252e38d292cc4891c4a071421992d523c7381c8f184651c61471639c91c4a4af01bc02880ab0f2e232441e87ab00fe00940038003004e122c0b792291aba128c0c38293012948a6037805122a909ee13d8cc2a43f10cc37186eb0cae1ce47128de51c7638d48f4c7570c76331a8f1c06f00a2122493680ab0f3222e4417879711921eac3ca88c70efa09cc03f924f02e6035c008800325b93326037805101561e5446387ed1bc648a48d44cc58e72333466486991989))) (q (ReplayFast.packedGroup 6 0x20cc43e82610faa3a746e3482b80c234346c28e151c16386c2cb86ef0dc620aa500c739219a386c26c8e210dd61b8c709865717064a4a452ce1504f638842678de300a6018468680cd1b0a1f348d587390dd61b8c6cf88a5140202ac05c8d45007602cc50284790c9e1dbc9498e1b0bde2a9627b82ff01212816066916105fe472a500ce21099e378c02987390f3222e44178a0113c617cc709854f07ca2e0c2224a019c42133c70d85972585229671086eb0dc639ac26d84d91706386c32b9292905709944ed47cd8f9a0b4c1688dea8f9b2dcc70547a784fa003c0fb81731be6165c6fd448391521e9a03fc4e90905018603092190e760f64030c07f00c2486a3b4c051233d073e26484cb24d63962030c1cf00fe1ce403087692472250494887cd038205c427085ef22c617fc6bf47cd8e72441403f873b10561f346c8482b80fe01448b18d872356366c05f84d301561e543cc88c711721df441784d72386007c1ef83e91b1e00b423092dc8ed31ce4030910500fe01443b4809b014e05c427085f32386153c1ef83e922c6363c6c88e79005a280402e47698e720184882807f0ed2458c6c84769839e018439c873b0ed21f360c2801f24411da693087cd08fe01fc0288d9b1b0e360c3b484d3017e135c8e183e91b1e11848d48dd9001608f23e6c739220a01fc02884e325b2470c00f83e92282363c6c38d911b0636140168461017e01743be88c70f9a2a948df406180c228144158061039e4a548b1807f1b362e346c38d931b22360c03984cf114a278c0b848a5817e014405587950f321e6c46388b911521df43e88879017e01fc4f18d970eae2afc06d8d5f114a05046ca4abf80fe014455f928300b23604012802d03f6008c1f38d8e957f01fc4f18d9700a204e4097813106a6153c11d85df1b2a00142c2805c905701844158a05a472458c5c6482b80c2073c94a916308661dd403f87391b36364c6c1882b0c7601cc03f8d87017e4a9c6cc406180fe1ce439d84dd00c22afc176926b1b2245f40c280b301ba281255fc06109ba073c8b18abe940b1d0439f8a04957f498403f87391b2636446c191cd00fe49546c281f700e6361c05f805102e2365c8dc9226940b034c06481bc80c3458c26e81cf00fe1ce46c38d93059a01cc03082ed0d6e18cc6cc8b77105707040b890cd1afd01861f284cb039e01fc6c380bf140a365439c85f30a9e01fc0288465087a20ac463877d219a01840a38d7e940b01fc6c18073059a05c46cb92f91b312506936929f1c0d073e03f82750e721cec13d89411b1620fc0c2801f039e19d49108e5a839f25040e782dd1c15250613d8abf128248e416f8a051715250655f807f0e721cec4a08cc3220a12846c8801f03090c1618280b2928309ec94a8abf00fe014439c873b128217cc2a78d5108fe1284010801f07be45046cd8d830ed2134c222883310fa1f5491d807f00a246fc6c24d51957e1ce44a085f30a9e09ec94a916308661dd403f80511b36360c6c98b8d0c760f9492584451b0220cc0f9928892831b8c13d86eb0866195c94a8abf00fe014439c8171198611fc250801f07be0fa48a08d8f1b36365c3b4846109a61d5c21f8941105e22e43cc80ab016e1e7c69c4cc384f62afc8b192cf171928163a0873f0e721cec5024b8d80fe4aca55fcabf016209ec91c9163171701fc13a8d9b22fe485255fc07f09b602c413a87390e762afc7408b8b030a00741488e6b0cea45fc26c8e7c971713646c84abf816245fc03f817104f64a548b184c9016201fc13a873b1b36360c6c9921500e62afc1488d3903e202dc91e4b839c4218ec6f14b7385ae378a552c6391b3128168be818501ba02cc06380d10379280621e86bda32a1df213dc4dd0d79073e03f87390e76362c70591cf030905c60e491631b2d01fe03f9207231a01fe0e780bf017a01fc0b8827b140228146e98e34940309ec03f81710e721bac3718a0105be45fc552883f1cce396c26c91750cea3994326863519852a9603f81cf14020b7c8bf827b016a1ce439d8397171237b426d8aa51d1249a2552c07f039e05c405a8a010e761ce46f684d90db61bac371873d04a609643158eaf0c9a1cc45c28b870cb62e2a500c27b00fe073c05b8171017a1ce45008e471a9620fc731879f2591287e6f5883f0e721bac37186571cb218ec6614a0184f609cc03f81cf02e202f439c873b072e2e245008433220a287c7448675154a43346d94a1f8e72073c39d807f04f60e5c05e8171171a370486687551d55280639d873900fe09ec1cb8171171a2e2437586e30cae2e1c34c8e0317063a324edc36f250912265c18e0284f701fc0e780bf02e202f439c827b140a389471d8e071c6a48e43ab8de5091247246634489839e02fc13d81711c0e48e48e0427b80fe073c05b8171017a1bac37189db140237dc13d923905be386c8bf8e6709b2474470f864d0c6a4a4a13dc1cf016e37fc05e8a0102e2276c03f80b50e721bac371827b25a21d5c66580b30606496213dc07f02e21ce437586e309b2195c8ad863b198e09ec3ab84671d5109ee39c8cc3198e30d434884f3198905c60e780bf00fe137435e8e25250a137435e81cf017e09ec712839700fe02d405982ed1bca02f46d1809b013a01bc02886ef0dc60d4c1b7915d02aa05c43ea41cf8912073c04c913f039d) (q (ReplayFast.packedGroup 6 0x4ba46a049db8e821cf416080611a1a2a8468848dd9bf622962cb8a4684fb1e9c6f1400380fe49840e2806f000637cc70a805303ee0e5c452827d00c2348c01d81530f2f1374065806b0f5607ba13ece151c5a1d0439c873d0e760b046a982970176297c13e8a650fb623243cb80ab0bae433474a48a59c2a0e5c0308d231c5a49840e287390e7636cc0608b6f03d2030c01d848909d217bc2fa87ab00d604e40ee87c311521fcc3ae82fc8f571bac37184790a022802244c7390e762d845b7873f1d2a173c3018b6283d3385471687410e7a1cec975400380fe1d0439c86eb0dc61cf426e8489219a034c00187ab11ba229401d89db105605740f449db80760e5c069873b16d212145ae81531ce201aa452c739219a01844528d2a91bb0e5c03f9261038a01bc3a087390e7a1cec1608a3913b60a5c05d8a5f11ba298c2cb84871bf602ac0fb925a9473018439c873b21aa2e3c67d47ab872e034c39c90cd00c21d0439e873b0dda344471a85971056057413182bd1b96297c14c8d49007602448d3806b218e44ec6b68e291c6214d45bd400381a61ce486684dd24c2071403087410dd61b8c39e8d0d1c0e378c70d8053099a165c415815d000600ec0f4c06b04c611e415e8653012213e4356400380c234340ae8739219a386c069806f1a8a02ec05587950f2e1e6c46388c911521e243d58879000607a42fa85db1c32153c2a88e130262007c8604003817601bc0c3816f04c6000c67380788913137403f9261038a01bc03087390e7612246848de31bca367406783970182241c5b48b61090a121c2cb8b5d015637ec3ca85ef118e17d427b87bd03b607740c4818b0272359c6a0804300d5122603f84dd24c20714037873900a61e9c2f785f30bea27dc51c839703ee2dcc5ba848916ee36dc39d8b69090a2d7425f84f71b5a2d6c2348dbe96ef014c26e873b01822da4242848716ba13f496b86ac96eb018439c873b1a4e2da45b0848516ba12fc27b8d1b16b6278c22e8d1e96e701fc02987a724c2137439c85f30bde17d44fb8a39072e01846888e3109121cec5b4848516ba12fc27b8e2916b611a471c4aa5a2c2472a51cc73909ba17bc2fa85f324c2018439d8d0d1c0e367c70c80c1091228e45b4848516ba278c25f84f71c26383c22e8b5a891300ec37786eb0dda20ac942812d0256278c86383f904c6122251cc1c500de05a40ed87c311521e6c93c80aa93ef014c3a0873f0e7a0b040dc8a1f14722a841cb8a470e821cfc0dc873d0e764a845b489f719ce12146b1803f16ba131c0a790c69543018439d92e919f528e61cb873b1b4635240c589f6943f071403787391c0e35146cf818b0176283e0ed8a15141e1f0c24391a090331e6c05547a780a601fc93081c500de1cec3ee8a1f14720e5c5508a470b2e36ec0608b69090e02ac3cb879b119222a43d587db10321e9c940829506aa376c1318e4c954300ec36d87390dd61cf439d8e350b2e20ac0ab90c704c638a43178dcb1c7218745c24a39807601d40679261038a01bc7038d9f1c3649bc0609285099a20ac05583530f32055c45c806b0fa211e49054a1f8e821cfc39e873b058206e450f83971472291c2cb92e91aad291e39c873b16c128e639c873b1b46352471a818b0b2e27f250fc7391a8a367c70d8a058316165c50747dd80c21ce439d8d0d21aa1f72500c6530d59276e3a0873d05821ce439d8d491aae165c52f8ce704c620ae37786e313b51226105802282d74b3467d407f80fe0b743e6848900c2345c03f873b05ba0a44353816a891301fc16e84890f9b03543b7c4d90165122603f82dd09121a9e06a869789b602ca244c27b0e7601fc16e829102d61b8c375865700c21ce46848d331a3e43548f48d2a82d7007437786e30dda09941b78561026d01fe37586e30e76122403f92b3038a1a9c72d8deb1c1620fc4f186750cae396450f863b02d62e4a03fc6971b1601fc0b846978d4e01fe4f1807e891320ac13d92b316e62ddc06684890d2e2a848764697905609ec9598b770912278c2198b73019a1f3439c86971cb636a495e883f0cea02cc23c9161140a28e40c58d4a8d2f278c21992b323561a5c9548df31b663324029914925e64bb423c80ab140a02e46a94697872e278c21980cd0e721cec6e092bf016611e48b08a0513fa062c6ae448996e61ce437186ed09122804866856089131b8c375865716e603343a0873f0e721cec2448e5b1bd6396441f86970c7619d42cb8b931cc602cc0b485ef148e1dcc8b08aa50371122637186eb0cae03341cb84891be639f474c863b172a1db618180b289130e5c37186eb0cae1ce439d84890bde2dd433a8b930ede1db25bac6e30dd6195c39c873b1c063a347528eaf08c618e45c38b9316ea121427b8b7889130e5c39d84890cea2e643ab91f289131b8c37586571d1a3aac2cb848896ef09ec41584db09b22ddc72d8e951d320e5c3ab930296ef2ddc7318eab072e19d48f94b778dc61bac32b859723a2122450f8675107d122639c873b072e3a242448b8696e7018439c86eb0dc61cec6848d171a4634cc1cb8675171243544f186571aea347a55fd231102d28060a986ef0dc604d4132836e914b165c03087390e764b2c68b482b8f9a018439c8d0d1c2a36146f1805304f6388426788a5140220ac4f185f31c26153c1f28b83088a) (ReplayFast.packedGroup 6 0xbd639f87390e7a1cec01e803b0ee601046b184c713fa27fc24289f884fb0bb426e80cf016509d691c80610e721cec68687dd13b60e5c3d382ed09d201fc5b48b610d66347c2428b5d1a5e13e425f8b5b08be346a0b8c00300c205ac0adc00300c2056c13d800304b648e43d3416b84b6345a0adc25b1a4501fe273926a80071ce413a90cd04ea000c6c18d9300e601fc6c586ef0dc6365c0ad8d9b0eae05c41b7816b1b1105c66cd8d8700c233fc36d86eb0e7a057413186931b021b246cc862b1b1e1aec30e8ce282b7365c0308cff0196360c6c586ef0dc613740ad836f1b1220ac1aa8b490b9e2cf43d5916121d9056e6c18d8709ba365c8dc817100c233fc93086db0dd61cf40ae82630d2636046cc862b1b1e18740ad827d017634e401d879684fb07cc029916519d618cc14a827d0d6d056e6c384dd0e821cf435c815b0d660bd417482bd14e509f61748d8484eb000c6c180531b2601cc03f8d8b24c2361c13a873b1afe0704060848f04fa4acc6cd84cf01561e5446387ed22aa0bf4149868f0f3a0a3a13ecd8b1b0609f4265919684fb03040e0807304fa1ae40ad427d8182070413e448f80fe000c6c58d8324c2361c6bf80c11b2601cc0e080531b2e46e40558795118e1fb417e86b902b6366c35d8d9882b7014c26e86b30d5a0ba4319929c800701fc39c80031cb6056c866848f0e72433473185970d3a38fc37185970db61ce472f87331cca1cac5f5469d80c2345c06586db0dd61cf439d815d04c61a4c72b862f0d3a0ba496a829108f21d4e00c806a8d3b373471287410e721cf470582bd052a2a8c30e8e648d270104863415b800601fc72d815b107e389437586e30e7a1b2432786931cc9123e7318597107e389437586e30e7a1b243278e650d7633120adce251b5203040df8deb0596014c037869d1cc6056c24780aa82b713a406082cb0f2a231c3f682fd0d72056c35982e91c151a7603787390e7613342cb915516c22f9c14982772172382a247c4cb1bbd0bc617486b684fb014c8a8415b8f3222e43e884e90596014c35c86ad0c6646fa001c73902b64334001416b86aa2d22001c00300fe05ac74c8e950eae3a647168df30dd61b8c39e82f082d7056c001807f091e05ac13e86eb0dc61cf4364864f1d521a4e35d91b084fb1bac371873d04f9123e93081c500de01846998e031d56032c02991490b2e20ac942815d04c60d4c6f090ed03e607bc0c3823b0bea1f5443e87b110f605bc2ed80d70a9e04c2178c6c90c9e3a5c35d863719dd09f6364864f0e72165c3ab8cc519961a3c663416b9c7638d42cb87571c76379439c86eb0dc6472490f415b80fe000c93081c500de018439c815b1a4637cc7168e991b66014c060816b04fa3a54178869d0bde123c3e188a90f361fcc055869305f91a762648a0085e338b46d980c100de1d0439f87391aa606e44fb818b0162286c50a85ef0d3a17d48c2427d9b663a640e2806f0e721cec8a4875701562fb45b7879502d2231c3de81db0bee3a420b5c0611a460bc470a81e9072e030c34b848882b701fc001827d107a056c0b5882f13c637046ce86eb0dc6195c3a98dae905f49840e2806f00c21ce4060882f1c0634248af84db0bde123c3e188a90f3602ac4f18e44905f03040e2806f0e72014c46a84cf01561e5446387bd105e280424785ee9403014c39d80b1051a0a4c8aa482f838a01bc0608053099e02ac3cc88b9105e018439c84db0be6153c4f191dd1a3d235602980c1038a01bc03087391a66136c2f7848f0f8622a43cd80ab099649d2247c5f5018600ec0ed81dd030e04e404784f700d505ae2e59261038a01bc3a0873f0e7206e44fb80b10bde17cc2fa854f02d636746e0925f1a76014c05d80ab0f3222e44f1882f23ba36ba0b5c1c500de03042478d41031623540b5448f838a01bc029816b0316357426780ab0f3232e445c83e50c7620bc222416b8e72283a0adc07f0006056c0b58a051402380c2478dfa940b1ce439e8dc11b76165c3ab86c9199a36fa500c0c3007628040e2806f0182014c93084cf01561e5446387ed0f7a123c502847900d604e40ee82fd0bea1ae485f4a058dd61b8c32b8e850ea718ec3a98c08940303040299261038a01bc75591490b2e02ac41592850f320d4c45c87d104c608ec0f98de082d7018439c8d3321aa2dc4695415b8e821cfc0dc8a010e821cfc0dc816b1b8236ec2cb8a3d10564a146b1803d02b6036c1bf811a940328042478d5703161d4c50d4a018e723aac5028d5c82d701846998d0302d634aa41ed2611bca368c41e8e3b091e38d45008a1f13c638ac31d91e123b608f250fc73b03e207cc14782a91b9508f6029823c9403014c0e2806f0e72352405c80ab0f3222e441789f70162477a4fbc7410e7a1cec8b5828c891f1ce42cb8b7084fb01fc00182f104fa1e9c24780c30d2d123e03f80030e82123c39f873d0e760b040dc8a1f140209f403f92610e72136c2f785f513ed287e9308de31b3e3514029818b143e23763af8a1a8f4f018439d8d331a1a19d41cb8b6884fb09f41cb87a711b9123e70392a91c75000e03f87410e7a1cec00182e9051a0a440fd82c5091e0314906448f80fe000c39e874105d21cec146829103f60b14149848f24c207140378a4714720184684914d00a64552523c0611a2228e6061920c9403))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0643f9158842b187410a4abf820208640114aa58a6a03e2551c08d012206bc0d887b095430f9c22c4a658b8a1d3a531d0f3046d297e37f86f9072529763b887f6948f136422c4a3d8986024251cc4db08b1287e17782bf89ce02ca15dc2bf0e960aea507c2c91ca609fa502c045018a0adc0d5808c94030bbc059485f90be1b5a4ffc39507a927e60df818900521e6a4f1c3e70855276e1f3842c8d3f01c414a81f50d3d25060d581ad0e9d24d60d6808f0b8207b248ec3ed07d61bda3d5c2b90f55241e069850a919f233c09848d58bfe07ba467c71d06dd232e8ed843e91931cac1be417180a605c2463c0c1230d1a7e164869e82d701b40b548bf80a645922eec0530bb922e61658934916f01546ec427d80a609f245ac071248522c616682fc915f01cc957478180e61e022f0c4d50bc122b6036924691571cec88548a980da39b202ec05100b90166028805880bf014402f405b80a2016a0b6c06f02d908ee029823a80fb01b403e408180da020213fc07104fd05be037816e82e701bc0b9444180aa110221fc055087d01e60368078891b01cc246443d80aa10f2222c0550889110e02a84428483014c120423f80a608fa245c073091501ee036807a850301c4140449180e61242397c6f90e5d07a60aa81e8914722fc45a485d917e2172402c8bf1009221645f8884908b232c422489191722242432c8b910c91f2e45c87ca8f4b22e43d2487f918e4a923b3c8c70ecd20ee46388a2903f231c41d4813903e204a400c81f10011fae40f87ea8f77207c3dd487190fe21c242fc87f10bd215e43f8856909721fc425483990fe20e23dcc87f0f712276457889c909322bc4244837915e20da443c8af110d1dc64678770912f233c44b481d903a22b244ac81d112920a640e882890fb21f4455489390fa224a404c87d101121e6454887890cf22a443348079152201a3e1c8a90f851dae464876a9047232441147c991921f2236bc8b70dad1dc645886d6802b1dc400a476b8ed600523b3c76700291e6e05e80510f3522961cb81c505a60f2a2ecc0530bb11e5e0df879690f7171c89842058e2a081241fc3b722551cd637c8734907b0124883462b8df618aa1a6c6ff06990d3e37f834e875f1cec1d745478dfa151a2d7c7390b5d16c639c85b08b671ce42d945ad8e7216b2314c6fb0c5118c637d86308c5b1bec316462f8df618ba2a6c6fd0a99152637e85488a8b1bf42a2454b8dfa152a1a5c6ff06950d4637f835086931bfc1a443b58e760ed21d8c73b07610eb639d83ac8b6b1ce42da482f88fe09d2415c713223d206e37f90f4902f0fbc87847e780c2348a3eec0611a291f6e0308d108fab018468147d180c234ba3d8c4c30e9d1eae15b874e8f530bbc906469f8d3e09fa3d3c14703b11e760aa812e8f37492402c4799829a45da3cbc06f01b206240b64795915e1f9a3bac4c321b106d60a9812e836706d43a681b28e5f1c543974773859a1cc2399c157025d1cc606082f68d3b46d43ed448f8bfe439a244c5f50d721442243c5ef0be214a42d943d190fa206a198c2d700a6071455f928085eb494c3ea427d85ae07141cb915d07a21f4445c881684eb463400141cf918e1ea2001d163000505c68ae8277234505ae16580bb22ba0a5c91b415b85da4832055c01f085d01fe00f801708f610b2001c0610e821cf400192390156362c6c98cff1b0a4acc03f8d910996056c6c3816b04ae484c6c082bd1b2e0a543aa8a7c82d7361c03f8d9100aa362c91c8d8505a6018467f91ab1afe07040608257243a45520adc0ab0006018412d8cfe8157000c91c80610e821ce439e80ab02b6345c72d8e0b02d6389412b8dcd057a0a5453785972426398a0b5c06102d5056e055800324721d0439c873d02b605c41cb81cf04ae0af413e90cd04e909f639d8e2d04fa375213ac39704ea229439d8ddb04fb0a5452e4275914a38d20e7c171072e02ac39c873b039e2d820f4c361025d073e03090e282e3000c91c815b1282071405591ab00c21d0436d86ef0dc61cf46868e071c2a097412b87311c120af46e3834902e2469c6b4833123ce2b9a0b8c7391a8a339c05d8a7714de237c24391548157000c91c91ab02e202ac72d8e0b039e20fc33a883f2472382c71280611a2e1d0439e82570d9239946e682bd0d760a5456041cf9c4a36a406081bf24722504176807f039e396402a84dd0d661ae48a840ab82e2000c91c80610e7a1cec0558d231c2a07a41cb8b6f16d2122413a8e990d221b245b54275807648e43a0873d05da13a4359848f04ae0af2055c74102e2000c91c873d04ea09f40678733015611e412b82bd154a48e495487728157000c0b8874104ea09f4399839705ea033c91c89410e7e1b6c377873d0dda1dd4055825d04ae0d2415e8091239612fc0db869d00d2151406d81208d3b1d0400181712472250413a827d0e661dd405580cf0e7a095c15e8aa481570e5c0e2923923561bac37182570c9a1a7405587738e821cf4160873b1c76339c9504733838a48e44a091ab0e7a381c7108d9f099e03043648e1f0d7624748a840ab815619d469f427d800605c413e8274815702ac3998da3017634ea399c0c101723522247c0cf012213e4247469d8e76241a247c0cf154902ae0558795118e1e242478da31b9635240c58031053201e2247cce719d5) (q (ReplayFast.packedGroup 6 0x5f419483bf0b7a06f292ac3e108ba10f2929c1f3249f0b6411e524b8242046c2e38544a49300ec061806aa48f006c01090ab0a91490e2738452a47b02bc05686b6a46f0fa424c523181b206340b745a78b4e061285dc3bb217548ae2cb8172a453072416d92b6a44f14ac912c3f70ded487e0a68130a43b16a486d424185a2090290dc2df054a0804145521981ce156409b5215878206e46cb921381ba0612905c89d10dd186e3fb88010ee2231430d872ca40f13f4215419780ee065a902c52123f31c7437b51f38a4a10aa8f7c717070e21a28f4c401230f182430f46cd8d9a1b3c8c351e787023a128f1c3ff0cd2187a8f0c4011c55477e3a58749037206dc0218090a3bb183431451db8cba181c30f91d9894e475642588889c7318ac314804d1c71474e38e85609c8b18247228676a3a3225c33b51cf87821a2404582c0881b103420e8022832f065c894853a8157005c05551cd808e02528e5d017204619d481551c98c121884718ce311115471e1fd854890b734bc02e4555909e216c2aa51c58cba187a8e0c3e5231d46fe20191bd8dae46ee42b8536a373215c36b4f858cfe1d3a7bdcf851ef6062c78251b58c4246c644387fca3570c440788334a34f0c4419a51a38b7e386a8d0c6090c41465e13b867886b31c441ac51918a2e15a429c518d890a19ea8c3c53922fb0cd44008858a2eb0e448b54fbd913a203a6d6c4cb1b593cbe7978fbc9f0f3e8c0c68f589e5f45d47c3818d1e5d3ef68be8fbc901320243c25185804e016c92288a8a2ff07840dc517d9efa063c78e51758312062c783516f831a3cc28b5c71510d145967ce8fd1031a3d42103c20704121bda8b1c6f704120eca8b0c07105922d0a8afce3b0782023a248c4cb07ca11149438490a2bb133c1f2863b0889456e31d8442a2b3126c25085bb1cc5455616b81c923e1454e0868350a2a315641f88458a29b031c1528090a293139c22b51479ea600bc7cf5131807e01aa895c4012121442e3ad8c08a20f19a43328c489883197c331865b1881440e3b0875b18a943d68788c150eba3042878c7610eb6304a875cc250eb6308a874c5291c05372e2e185211b95439e3048622a1c7214c44d4d8b9b1610f286ac597091543360248120a18f192412850bf8cea123285cd24500f12a9601b8aa4a1430b9c0594eaf817e0162755c5350b191e8e235853500b61e8c07c4ea989860244341850e9d4b0f8c3b5877e9d3b01340114e998c261c6c37b4e9785920bdc34e92409d2b0b240fa829504fd3a462698635087d3a368db82fa9d13038c09b4e4d89be3932742c317077e0d2a740c3ab2229370e38b838310d112b603b84ad1b86065215ac2b51cfb031c0484e7b8b92022c0de4e798c0e188273ac5170ac614e2738c5c30c0539b6084834a9cd716fc3a74e678b7e1512732c71710d1398e29485ae824b03740be411f824a005c08f4e5f8de218a272dc2e707b539662f2849a9ca7148c2a24e4d87de114a723c7fb1491391630f88851135381e1c68736843f184410f862a8863381c2554427884e006c2184e3b8192024271cc3e9085138d688f86e50c5538c640083329c5b16e429185469c572144441861f0da214da118c231069d38a6115834c9c4b1064710c5210a91387e378862b0c5201341f584289c3714842a34e19862e0d3270ac8970fc5384e20f862e9c1f44b45244e0b90a62032704c5bd1c05381e44b88429c0705e42d74dff8c22008a6fdc1150a9537de308860f004537ce29185ac86130c041844df187721d3a0f1c1e3016537ae08b834e9bcb042c2a34de381ee06526f0c7eb05391ece40587b2873b0c4c1ce4ddf85d2376e0fd828a9bb301cc0388dcc9bab136c6e9c50701653736304867a9b97045c2a34dc78a32167a6e1c8490f6d3706029883323d645a48f88dbf801608f26ddc073099e21fa6dbc5bb0b652e4e0eb8b9300f136ce023808e9b5f1e2c4164dad87ca119c6d4c43f0d7a01726d1c0d30d2d367e0c780789b3b0b341e54d99805a02fc236805c9b2f170c0de4d8f805a118421f8d8b8d7a016a6c4c03b011d361e07181b49b03038c0be4d7f8d12131a6bec079172607626bac151025d35b637b90f30046183c11b4d6983821e6a6b3c385026d358e29485b70bc616b26afc15f025d357606e819902f9356e1f38b838ab62e0a6abc17d030203ac2d64a0f852a07d45074d518c7e191437b4d4b85260c326a4c6170ded35062e3874e9a7f0fcc1f886f69a7701c416991909a730efc1a44d33a1b207aa697d167047934ae48e84289a4f13642294d238a42151251ec2b51479347e4518d1b90da166268bc3170691345602d8d11a48a01ea686c04901b60d140a8811a99930f641ed83bb199134260a691d49a070d541984cff8d8a0c3267dc6c70e9d33be05b8ce7804e0162671c2d523e13336058850a99970e5c0e2816c99930c7c1d94cc785c21a9a662c5212275330e06d8136997304ac1eb4b998262007c2284b9583b201ec5c9c78b0f7d2e3e1a9823e971b0dac1b286f697170b2c31b86bb0d412e2617790e8970f13942ad8456970b1e943c64b8389ca11425bdd0a109aa42725bcc31307312dde2e2854696eb13642284b7389b2142a5b8c1af0e9d06c606481b10982023a5b4c3e708512d8e010842a96c31be43a74b5d859618dc35d91030479) (ReplayFast.packedGroup 6 0x37643a8893e9223006400d88fd851602c424d48e591b6234447582010fd21f9425188fd01620ba424d83ef11c923f610087e509460a2c010849b09c6137c472c67f00e601c432a891911fa22843f588e491fb182c33d48e18c7622da04bc8db11a2028c48880c90fd223843f284a30122010c01d8093030e025c00080a100de01cc03888fd20823f1c7658f9703363f7c09d80590bf31e0c3e185f903b123f62518091008a00ec00c820111f9245e0bc85b09223236c46880c90fca128c47580911207006c47fc4d7093523ee3a5874911db05e42d786f5076523ae3f488e18fca01cc03686870d061f8e49e8dd90fc6227a3f4c7e500e601b4038894511d619fc49d8211053a1fa43f1c84b09511b0e03780710739194605680af0516008424d40a391a2236c3f2874900de01cc03680710b96028c4a288eb0cfe24ec108829d0fc61fa4890884b0b3a12ac49b83fb0806394c49840a391b6234447d80a30fca172c476807300e201b47a280c900e201cc0368f4500de3f1c3f284a3000202840498091030e066c0cf803b1fbe3e5c765813b0f35028e47d88db11a2247c3f285cb11da080405180ad051607ec185867f00e601b432888e11e6d1946061826a8147236c3f288d10b9623b410088fb123e19fc00580a300e601b447f8f3f0ca23d3448181fb046e0a2c7b7803f009a0ba47598f5f1ee2366431b8d2e8ca301b403982011e7e1b0c16e8f6f1ee20a2c31b82091232483c2728650920701b40398f370cfe2382480c4e911d30ba405948e191d2238247fc2010fca128c04880190076011447ec28b05ba09aa47dc8db11a21f942e588ed09461d2c037806d00e2138424d849d0042006c1fb83ef0b5223ec71d8f1891f701bc0368201051e0a2c05682e705d202441d78f291e3e3c5c37488f18c76195c48c479580e601b403887951092227414e84ab0cf608341fd86050c5923b63a4806f00e601b43438683127a376444f884b10e212ac2ce83fb080624e4729893291d7251434188ec91cb01b403888e111ca245a474c211122d2396108829c91c705e496248d18eba24923f2c7e50d0a24423f2c7e512521a0449e875d127d1f9603680710fca23444718681128a23bc6ec82111bc22282471c8d100da01c4472821112560a7470a8dd891a31a0c344892c8fcb23443f2868912212346038806d04220a743f188971bb2246a3f2c7e511c623944768dd91136227c429887111a21d8447848e7863e0dba468c8eb11ce1cbc47488f324d22342479c0f5232123ae037807322761454291859f11d51f963f2875d11e61a2449747e58cce01bc039806d00e2084414e87e50fc61fec4429121112e18843128dd90da21b4c200859f066e03b44988e2d126d23e61fd8e6691b7236c481890091ef474c3cc48db91fe19fc47e8dd9113e212c039806d0d0223dc255868311b601c445087eb11f2187414e48f98cfe23f447f8dd911362214304868111ee187c44f88710e9201bc03983fb080623e447d8544a5b71b9c88f49038eba240a47dc5150a46167c47d5101876e0eb26c5d101000200346c552d78de6194a6b4c13b005235a296ac3e108814b4609a8cc302bd36a614a87728d63138c17486b0916f36a445b424183ee0902966c04902454b2e20190e69f0f3e1c7ea52b3929e25342be8950a2df4acc8b78fc0a59316fc2a3466b8e1e1c143858cf08cc3199c330866b19b5313685c8c4d0d1e314285cc6950d22311a625cad306f225ea620c6590cce19946254c3d9886310461e45a7804e42e2075c0eb0b4d36260618d88a58f00f406d814f02394b1629185aea5871bdc48e92c18c2a008a889c3e716e908061009112a57f0b5c1aa85dca17302dc85c80589a13031468452bd89c216a42f752978b860f0494b4eaf80523aba925c01b07d2489c18b924a9aeb036c1ad8d748d5f07e412846ad8d5a02c435747c984261f2417b52bb8ad215bc2ba8c96a49f18ec92752a7831e4a9a95cc5c50a954ade0cd817ea2c3146429b439f8b5205fa153c39f054d1f8692087e122c12e4e05c8b929e7f01b40398f3ea567063c0c48f22a56312d404752af99f609ba956c4af218a4aa67168428a54f0a6c03c52a584be18aa951c46d1cd14a8629980f8a53f00bc0c680f8a53b1e943d64b85805e02e45c248c38de2152a239c72d118611ca84cc77d00b101f614d807ca11f216440083389dcb118c2348ee4a11b4264846846f211d4266235846d21314a6e8488e7f08d639a2848c46108ce1194848529983ee22fa777c211067246c43124a6185a229823e4c7c90fdd3ba6777845d1dd14a5e341874e9dcf3bb4773845f1ded4a5669284631a3920be41787e686870d0c3a752939c5a17ca3bcc7790e594a46306862a918720e4461528f8ff20ce232ac6550dca1942946c5c51c35467e013919e970b063c5c2528b83e6497a944c3e509154a1e1088624970b01ec5c280f8a50b1a0424d4da9802600146d4485f8c16217a940c67f0c5149e6016805b080e49de411877ea4eb181c30f526f8e2e0e244344d8f87c2363a936ce311cf149ae93f82faa4d30e4439b4e7b878239ea932c3b70e9d498e2de874ea4c300b423088aca26f1834329485f8e1e217c89b4d9d8382367292fc2cb117d22de45b823ca4b71bc437a820aa4b30c7c92bc3b9075d0ea61d48365030a))) (q (ReplayFast.packedGroup 6 0x7c47f52f38c1a18ac314823325e30fa401152ef8b6e37c2976c53102f616ba975c6c909ae0bc27a4c0f71e914ba6201910ea5cf1c643264f4d8e760c7c74c4f1f87de137c24d44b98b7a05e47a6430986120ee425c83b91e3d12e625c92e69b8f0ee439d85bb1b8d429e5f690a717c528c62b38a30a5cf0c1c16052e58ebe24926f8c73b1be14b8e85585450a8e0fa496ec10300454b4e2ea8598a477221487351db87d215126fdc5c5084237ea33ecd5d0c050c26184867d0b920f0404592d3254e06140dd81b9247607848ed8c12a5a70f042e4873b0e9e1be487a85c907823c7e39d8dc78e9e1be4655c4fd22752dae5f6875b17d519f66558f3f195619f4139847f1e3e2dac3ae8bed1436371c5b74b6b96d62fa46e38a169957476c33ec67d25a532a6655875d0eb632a2655ccab0ec232b2969c3b90e762de42e08b611cd919f61dc873b0cfa43d437c874f0b82304a3b2c76517eb1d8c3b08bf48ecb30443b28bf68cfb0ee413992d309fa3d2c33e913ba2764b663b1875b17f144ee60a875f17ed19f623f872f211a145c89d8bf917ca17542cc886f113a20ac33e8bf0a2771d7c50d8bed01ee44ea969c73b1bc217045b08abe96332b9c3b18b18a477433409082c5003248ea953c01d003e0a4405884a0a53f15f457a5239803e006c090523589f602ca916c52b004548ae0ef81209b8f05a46e391250739476e8ed86c905ba48b2911c8571111476e27182e923b548561fb83e90c51481616e8dd8a3cf08240fd862aa3b70a4401084a0a3731bc43728560a323105c8ee515f87f618a28adc0e302fd455645e87f910a20cd436a8538a277429c8918e74a25b489c2505107844e18c2880c7150ac143a6389864ca18f1be439d86f724ae1c5c1ed50bd8ff60ce2624c6910d323122641c5cf0ba2320a4a9c0f701ea254a4c8c57b132142e62b68583183542de0118327212314b437b4f978a32371c89185369eaf1d6c50d485f81ee03d44a543098e7216ec42f83c106121d3c6c2c6f921e90c2618485bb1ead0c2624a84931f2e022c1e0817706120a4401182dd1b09423e600875f17dd41061ce912d24450c260fd830905893e5e2dd81791eaf42f42d7485f90be360c79fcbd50eba2f426c1c4fd16f32f243af8bd490bf360c7ab92330b7616bc29886f10dce1b7c28a8e630926125439c827308fe3e5c820908f1a76424479f802303f618bc1fd841708a2195c149874f216e1d745d68b6b17be2de4602856506261d5442f50b797c62ec460490df06264444305870f237119f630586990cf9424613982930e9e42443ae8b6b17be2ff4189870b0c1219ee451889b0cf5424660090df17c61824189867b0c9e226c604870f1145304e609875f0eba2fd2609cc130eca2fe2847c7390b7648cc24984950e9e0a8c27c845125a61b22846cbe30ebe2f62820cf1f1c1713f46f0cde115b92de65b58bad16f2382c8884fdf90a614ea7e3c40122213e5e7a584fd1ee1313e85c8c4e9ee348d46054f4b9e962fca7b6c37110d13d5e2dd8f4d8b5e1b7c39c8df09e971d7c6074f499002469a79fc423046618ba723c3711c8d3cde451889a9e3f2b943ae8ae896571d6c3b08b2a96532cb43ae8b289b3f367c3ae876116593b2e2bb857918853ace20090e69d53423c29e4e6d97aa38563ad8bd29b07360c6c04e038eb630026f0c75f15d1376617486c89b3f2cac3ad8b289b3703740914d938aee15e42b18c2e932315dc2b189909b2315b44d04d83896a124c24a83b902f60a146c1802301aa361611282c494831d6c5204b198eb62c626c1c283016535f637d874e9a770ba43594d2f8aee15e45794abf95ce28f63ad8ae893f315e42bd896c928f170c90a4945817235f249fc229157d24f60e28d3a82d7014c0b5493b81824a9a49cc3ff23b524de02991548f4f02f43d3493589b617c245cc0bf117124ce06881ee9263036494f407d806201f2497d091211924b60e3922a92571bf4902492981923aa248fc1e11ce1246e269915a922f196c883491185c24792487c02f1b3d23c609d89f8916b0b4c45a48b1818222c2457c4cf115d1e0626587808bc307242f048ad804e22b2477c5bd122d238e2dc88e291d70efc73648e585da431a46dc0c922bd23662de90e891a3032451e48a9818a24d23f4c0b711511b8e037873900e6364c8828d9100e2361491c8d8325b2366c37586e311e11f9618c9100854f0b9c15347e38212479a0d8c04303611ede17290b68f2b1a0c34080a30f2a02bc049809111f6006c24f47958d061a04051849d093623ec00d8094814719444888090812f234446d87e5094601bc039806d00e2028c3f480970f6e3db47a28f2111b21f8c477868b0f2a203c361890f07563d5c3aa89468fc701b403987e50d0e1f8a46cc0970f6e01b4039867f01463db446d88d10fd21f9436084a912363dc23dbc09711b6234405187e90fca128c3a4806f00e623ac47288ef0d161e543db880f10de1b0c487892911b2247c47d8939093e371c1f483f50a8a24ca494c06f00da065407b80ed1266135c24e849b0a460fa42a5491f80de01b4100891f0162138c26f828b051a0084104849f02f216bc78b8f291e3e1b9c478491f893a126c01083f51c060a3a472c67f012e236c46880a30fd21f94039806d00e223947a486c109523d2c48dc843112e) (q (ReplayFast.packedGroup 6 0x279420180770956378442388430a02221444b8af5262a2b82575c9ed0d022c0457e93151136221457c850116a62baa4f6c6810cfe2bec58f8b1b13da4c5403b889f10962bc258ac68115a9294e141868314a523ee3a488fd11f52bc62558b1507fa140457844a98c6218ac2118dfe85070a0c6c184a897f70c441994a11a3620ce2141c4a905062fec63a8a1101070eec2dd92ed092605e447685af0de21bd445583af0c5e108c04190a099031bcc4554c75895213f439d84a90b764bb45fd84f90df6125423f8de122763d2c3a780f719021d7c63a85290e2a398c43483a306e21bdc308860d00462fc421193150c62226c10690bc98eb1d7c5d3913b211a47bc28b870b0aca2cf429c8311109e21643b8880118e9320689d8de101ee1cbc5fc913b211a47bc28b8e751692216442b83110e22200436b8c75866e1814106862a97f712a42dd8bfb188a284627e88dd91ba2842633ca4125e5253607a894c988b1cec1dd8179261d020e04181b9245606ea5fdc4a917f613f47a54bfb850612a470585bb16462fec6228c67042213f407b8cab18be0cdc1888b490ebe2cf2633c4fd0e760e542d08b611f52437a62fc7fd110e439c2008c5f0ebe13e45d34c659eda0ce262fcbf90ffe215c73a872f211931168f78caa97f713f48474b238e4232aa57acb2315ea2d4e32e91e8969b0c2c3b64b4b8cd247a2528c4ab23aa188a51ac40300ee21323aac4ab23aa461a254d20511da12a4505931709522b5c3aa8a34948b011404a4755a40a23b4141873b1cda2de453584d717662f2c2db849b00ee08445b0802100360fd404a82370b5e3cec1d087551e6528d62548283240a277456b88ed18ba32b454e8ca100ee084478f84d70936008400d83f5012a08dc8808f3b1e6a32342a88f3893bb1c8473644a9a40a23b42548a15262e0a0c90288ed095227945a589dd08fe282451a8a130c12084420184d72596126c440802100360fa444b823720161d4433b4a3594123c7c5288a4509ae0844201849b2596008400d83f507d2222411b91012012402c42b8a350a2e154429b4b4b91da3d5a539c3751c624b2a534c75b13e123b62de83bb11d912a698b828309522b8c07b818708fe43dc5348a7700ee3d2c5fd85b708062132534c28318ce29a46378c7d0b6e2d322d1c3f5244912a698b84a88b432b1c3af8aae89534c4c07b92051e3e0a0c23f931d14e612a43af8c450e9a16dc2d085a307620ecc1e2830f0dd21bcc18f8b4b00ee431c66a8b530e1a3db419a87fd0fee2274401931506ae334411c865296971d7c6348c6516964c2c304870d0fee1dc428b910118bd31161419313095229cc23f931d01ee061c6228077218e318642683fd211e14045d44c4597762d3610892ed05061cec5e084d716c2126c010801b07ea048c11b85af1f260e843aa8f8c895329cc23f8283240a4c4c98e80f71e3e31143a685b70b42168c1d9830f0dd20c7c5a68077218e318419a87fd109212a2630c37126312d366408c7518d62d343ff88571cea44046304c4594e611fc1419313263a03dc0c392ed1bc601dc863884d07fa3114280908e9bc73c7c6408c750422135c24d802100360fd48808123046e31847c78f930aa23e42539c47f05064814989931d01ee29a4539874d0b6e168c1d9830f0dd2378c7d4c75f14e1378e5638ab708063db419a87fd1092129a539c283262611fc98e8a6901ee061c6f18a7308064bb4141873b14f6135c5b0849b00360fd41f481230b5e3ea41d087551f41378e1418a7c909b03dc2558847109a214c3dd853b1bc614540b085aea63b1d6c98d8bc300ee3004863c2110806431a98dc75b14f94c664348ce4a6274c4c98bd21511fd4c5630586990ced4c4e14181871e3e11fc55f8de115be182456a840314a601dc25588471086221444b861f0cee1a3426b8b9b0a02126c21383f71eba3d8c87486350ea22c8a988c077095523f647e80a3077605e446c81b9243e06ea987c5af0dbe1d3a633cc670ebe31f2986c801066d4c2e5a6875f16964c2c5454b4d95262d34985c21106220cda984c4e301654c0e672875f19a93196632875f18e92be6580875f15f12c5658f875f16294bbe0f08120a40b0a0c26b849b0042371e902828a91fb007400f88fc89730114047428387721cec6e384b905064bbc5b085a307620ecc18f930307b54bbe7368dc70506450c25c92ee94831d8c5205305a3620cda977c3b922762afc97786fb260a03dc983cf5714314c169838bc1260a2ffa983c75b17863004982c403260a4b2c980c8891116200442b9301066d4c16106830705794c0e05680b10602126c160801b011d4c0636a853aa5fb032404752fb90ae14f2975c70517c5431e96591d509550a0e1418e6d0df24bbc5bc4283850a371c25c83b90e764bec37c8b6125de16842d192eb1e9609cc23f8de1211e373444f884b25fa284441580f708fe09cc8478dcd113622143fd828525fe0a0c8548b3d1772469c9658371041a0c1c134428385060c7c86352ff87ee185a97ec75f1786100c25352fba5f61bec977913aa5f7450c1398dc7097211fc97d8bc117fe3734201889f1096129a97dc75b157e2f0c50d8c01080603dc3048dcd11362214429861f0e4a14f2979ca510ebe28fa975d2f325d60a8497cc62b25ef0fdc47f52f584e2362416252f3a5e6) (ReplayFast.packedGroup 6 0x2fb45e1853719022ec2051cd83014515ae2b58c1b0ade263a582ce3b1b4606e2328d30f185215a44c940a387760c640bc88ab069e04241d98c650b7a1bec39d874f0146332472d81ef25da02bc2f840a38b7a16c405186512011020e89d83bb02f216f479a8083160a396c37a86e9064e16cc270849b00364774090815110d116162c28c22a17719fc8e24c8187760c6411a90bb0cfe3204940924d0c554c7e270849ca49b05d4926531da2e620b298cc8ab06914c4e890859aa61f15942bf89b08ad715ac2c289a0846b044c11a834ea61704848ee52fb90a6458297bd1dd008e06ea88ec39110d1431e37488689cb70ecc72d83ae960b0eec0bc90c70b7a44ec79a831f15ee4474632853107122c1288ece6522752c1600c8b0499930eec39d81b923be02b4057911d1992028c24352f387b64472976c5290e3a3cea969c4e1093544461fe9110810705e42de80830b6149b62948e52990319fc8e28c81064a0c9c20652058e324812915c60d0c59489633f9290a44319fc31852058896194a29bc519090a15dc1fe8537094e479e4248854802b1ebc00a51dd836e06ec0628090a3b7146485851d98032008421451d5a3ce0a2a8e8c04104d5471686388ab0c5546ee1168630987330e487451918af215f42c08992a2fb184410d862ea21344142b04c398af615fc61c4c999932161c4d650bb8c22183c85d50c78de618446324d2fa2122f22582c121218d2bbe5778af3162e15dc5864aef95de34bc2c18aec95df2bbc2be8b04a213160c5d04c4b98962eba874c9c5133215dc4d550df9f26258285cc4e10be139d673a8bf69b2743a46c990b921bd43a68be910921d145f66428c970ae23072884c5670afa30a2880c4510ca93e4e7c78f92a1d330e42b28cb4a1bf322c2b58c2296af1c04383870316ad431e1dd8fa8a17b402c1d750bb8776402c01190b582ea3192805c325064e008a804c1ef03713e4e7c98b469f5306dc0dd80c503dd3e4e1b9898a9f1f0dd41bc89709f1b0b741454f858df63e127b1c3e909353cee37d873b064a184437b4f358b8e0eec37d873b0e9e19fc6094e0b8b8e382a799c67f16c132063148c810c6139d61ba8b3c9ca7194c32784e708a138c634291909b071bec3428a8e99bf146c9694c7d8e2e0c7c1dd83ad075e08040ba8d8291db337c2018c7c810716f447688fd0d0a020a715c3e9093d382e085854c9bff1a0c6f84b078e762c1a141c2831bfe23ec2e284d709420fd48ed4dff8506148c2dc8dff23b623fa6ffc283095e378e2dc8e5297e34c545f84d8391ce0e240984cd3883e1512668c71b0c2a1bda650c043018e023263ac5d50b9e32d2637c201075931961d99109075d318689090a6960f0c7c4954b018ff6221419b8b010c452286450889f0f76212c5834c5fa16a1cb261fc5b90a4615147168bef87d2012c2154b538c22086c3154b1f8cfe477258dcbc300ee29f258ac3fb0a892c2638c86f6942328448734b0780ee12ac0ca8b0187f603b42a54afd8e364b0a57dc5b90a462be602680490a950c2633f921485070c241418a3516f12bde37c873b063e1c5c37b4af58cfe485424f4af1863e0ed2575c30705892ade18891be95572a4c8c34a9f8a2e10048f48a93a376222253fc5190a2e32c24f6c67f13d927a63b1856717b123763b18bee86130a0c184868111f521f643e883286130a0c51a8a7f0df20c244f488dd151f1cec85d4a6994d227ca545cc570ebe30e253fc283146a44ea53bc04d085929c62018e2a86130c241418f4b146b135c27e849c94130634255430985060c244f6d21524410c264f4830913da03dc504875f09fa423c89d8a710422317c19b8c6506221c5c59e4a0993d20c244f684fd09f2423c53e821114fe10045d8430985060c2447d49ed9c1627a24b7c0f312dd27a614188fb89ae1272426c6d90dba19323caca6b17962f3459b82110cb60c441ba926c850721345e782830d061a0447d884d14161e54141884d08fe27a430489ed0422282403b8a5107fe28d252ac3710e6d28d65bc8a158a022e82504c681176527b63418a6a93d319fc5e5479585061a0c34088fb109a19fc3ca847f14aa2bdc58489e9161e2c1c03b86090ebe2c14280842715da0ffc2558f6310861d448e849e184e63732426c2830d021a0c23f88fb13c22854340874915c627b44268a3517792136340867f0e9231bc66f80770ebe213466983fd0a0230fa4f6c68314ed278623f89ed13c228245458211080647649654a8b85061a0c34088fb0cfe2a2c5094a8da2fa14f2545ca0913da2784141867f0e9211fc03b8c60950b224c4194a0985061a0c34088fb141227b44f082830d0219fc5428bbb042229fc200875f0d022e7c2808bb8950b1a045e14a7f81ee4c048734a53a5f622224f0c2830d061a0447d89ed13c2294c3ad8683105629ea529ca7f050527863408f1f08fe2784529840308fe29fc3af86090d0629d453893150a02226c5338885238929fe3418a7c94a71a043418a8f15264c5444d875f110a2a2c2808b5314fd2786340867f0d062a3455b89e1156603dc98a889b10a61d6c3af8ab51556140454283fd222214ec54f8515220127b614186830d0223ec4f2847f05061a0c33f868111f6294c4f68adf162a100c30480770956210c44b86770d1a1a0478f8abf25ee43a24f6caeb13da)))) (q (q (ReplayFast.packedGroup 6 0x21ec1938a9314de14645628a5b166a08445ec4a6f94de2cec5db821114e52a4e56d8ac915aa146438391be864f1cec04185c30dc20eec3a7887b064d2156104872122862aa41048aab10aa020c1dd84fd0e421d6c5498b6a95572774104485595562152562c6090c352ade18892ec955343c41044a7980d2057a4f0cd1b069123b63b08a7890df1d845e842098412306c476886e923f100c60c48ed8e76020c2e186e107761d3c43d8319064e2f4c55f8c0d16d629ec108866711b3100c5e0486f8412306c87a4327863e0c6419386f50106170c1dd81791c1216cc2f292f3093602b400d91df25de4772104c2090e5e450c48f820911da1cbc04188d9077621ba4eac68b0e9d21be4378b6a923f082447ec72f1cd923662f188d891db08243978c048ccf31848b04387870e45aa104c66704120eec736885516d6450c437c9e1178121561dd80830b8605e46328019075e0ecc1738b0511f90e0e1ff8de08413020c104816102f20e0c7038be7179e21545ee85190baa166c436885322c2100c5de48558a3223b45628b2722c2084442a884f10b2221c89088010c46166c36985cb066e247c07a89d4870708240bc80830776170c39d8b610d16381c4378383178a27845da43838c1208240b083bb0a360e0c2ea8aa913c2166c43691ef166a4cd456a4aa9a3de146c58a8ad68707146c104816101060eec1c18a9393c22f0a437cbd70c1221bc5e391ef0a2e1c2c5db8b3b156e2b6a437cc631552324458984030a2e08445494383953a317463e90b110da221487383ff0a023092104c0830776170c4558c6507664c3c1048af7215e21bc1c183488ccf199c6024aab8d022aac0414b4f8e161c345a74c0581062fa627e90f49557170c1dd8179188a0ebc1d991190bca4282477c3bb02f24c841d783d311dd1c4e48f84ed89da17ca333c73b0776020c2e193291ee22fa439d83bb0106170c99493270a32447c38984f70cce2eb498c8c048ccf1d745d884010cce2aaa993c73b0776020c2e193291e7d31f61068211161e0e341a44be98e760eec04185c326524c9c63e83d311de2fa2993c0830776170c39d932126522fa65f6875d17d123be1dd808302f2446405984930bca23ba60cc40118312c565d98bcf166e2f14858860916294c66200865d15554c4e28c851b19152cf60898b3ca6171bd498553058b8e151a965c587134d1c5638a8332a583084498290e6a41719dc905859ca38b113432651638de2445e2928e52a16b1c6437b90a78c264b0230dc7070c35423e30a82450ca5423666880229e9742ac207854a9e6722143fd8339066603b4369932b0a9537868738485110244842ce4d1b843208a40114c1386221c344514083810644ea5f2c52b1d312f6620192cb244645825dcc81f0f112cf6114834e8fc30b243f0461b86220dd43b891bd0c3622ec199861d0e592c5699a886c91d70e2c4754b018b02159c4d8487b8d022a3a243cf3321cd0e3e98987f6810f145458a40838106423c397838f22c621ec0438f4b17722f9424291ef17ca121c28d8bd88e2b46c487344878c1237845f28bf917b22cf42ea8d1a871f1c5418c83bb182621ec1c7916317e60c641dd8b01090d318691190e69827045c8e24b0182f242d243dc75f18c2171c609808717da2f0c7a58a7d090a21ec5748211160208141b8932e96031d7c53e8ae904223d2c304908d214e21b458091ef169121ee5f6887b222d304e63085c707761cec6094c618ebe458c5bc9319264e2fb45e18ae91e9629f420184850c120844311872f18c222023bdc77b11014c9e98c91630ebe0eec18c838f26612a4e54992caa633021c8b1c3bb0e761724609d329182542d618c838d2631021e043932698df206443c85da91cf0c7c63788e68e2b1c549964d1ba66a346a2f4c3bb003a42d2243cbc917b2121c2b48984890f2f944f08bb8810f23641dd86f90a5205e438a9163064e0c7c2f485bd0e76121c97980ad025e23642f483bb0df214a40bc871522c616f4043849b00364774048814d0371021e2de817907761254043900a96030c4499a851516014cd618887111145445e1c7831907762f0c5f18c0f131a4cc4242851b0b9a045c853834b10da0e0c42e911716914cce2e38d22a6632f0c5f68c0f131a2f542bd89e0a65f348c70d83fb01da2842996c38d10d14cae1fd8622935f173c2e889aea6531a045b053278b7a05e41dd93270dea14c463283b30032477447e85f1015e024490f81b8a2c71cec8b18c6491fb16f40bc88fd0b614c9e2de81791c1242e685c85b2a64b1fac4455323892a402a043c107010e06ea990c179261f0eec72d530b9bf6103c80552ed8422472291ac4eb246949369058676a38b0e341a550bb8a76488c8c34e798cba39e2804c485094d3e5e1088bfa93c3121420191611f2e21540b0889d13c20eca79ac5c7022e15341a7804d123a10aa799d1211101360e69f84589993488c3124bf188062aaa041c083227521be00c801d2615020e7a580830e760eec6098f330b7a2f946c18bb91e6a2de466481610a321214858886f113a20ac5f88bf8999342ec60dc6e9223d028e021812081073cd45bc80a31b06020c60d913a990303d47544c1b8ebe3d2c6098bed178627b4242872f211a17b42b185cd213914de38785172379028e79a8b7901461d7c6c18f4b1826) (q (ReplayFast.packedGroup 6 0x35f61e0867f0b9235f298cc0ad03dd3306025812098eb0c8c0c24c2b98ea30ac660530f8dd61d3a985c1e1227d4bce24e8002a17b008c0ba90bc952b19ac54a52ef85860b141808290a5c7042c0f08603036603ac2a352db975e15945f05197980e29ec5b686990c16465a936c3171d3148fe02581a108520fac2d952018bc647e40ce860289db13b42b3857d174547e62f18e62a3c72afc7548e6ca3bf1d6c4c647dba4021f6a8e1c73b07762a0a8dfc4391979446640088c50e59424638c9090a0af19fc31549eda066412414b8f50861327b418492d3208b19fc70f8ac32027135c88c4fffa0ae3dd414d8297202642bc8224f399e7240bc7a7829920013ce679c829505363d1a79ccf39052e3ffa8dec6e724d9440629491f890f721ec880513f9ee21d3a88cc309093543a613b8398987330e491e86c8a1bf013431450af83f60a3a820c319069540b6071812ea00709dc8204f71a47e06e27a5c2e7052109fe33a827e9e6b470c0014e5987ea1262703c75b17822fac5d78ae716da301c5e983fd06261c2428c91bc9bf72dac2ea8be09bc313f471d4b9d85de1ada563cb9d158d35fe18b91f891733bd48219055117240b20bbc5bd0a6205dc6bf8d8ba5a616ca6bfc5bd0b5e05dc0114c0b8e760eec6054d2f8e362a2437b4cbb96de09dc6074cb181ce1bda5ceccf504ee2e72648c62b0de60d22647c62b0de6183c308834f191304040114c8186360c740114a89864232022bbca89155e15dc54d4c838a522b0a640c323004531f626d850a98c72a0c630c6c918bb44fc0014c45988a263c2c38c1c988b16042bc89929873142c26e86c8985b2db41e38b469857174465849af990626ba2c2cc3921d2161464b4c1b87b20dba4cbc11706a125564cb89548a5b1c7429683230ded30662e390ab0046040c2a34c0b8e9e170c89d4be797622f0c1fe8bd497bb2e748208b2c97af04241a84bcfa3a61c745dec6f506dd26e64c68c1506f22ba24d8c9b1175e2f4c2bb8bf6936334bc2be8579174d26be64285d5191d26464d789b90baa26c22b5c9910ad526fe4df85cd136d2ed602a8d8a96c3012c2148121062e24725afcb5f078e2cda5a7c5c316c1037e06f80e10ded2c963808b4e962326346408bd4960b0c8c1b741df83be02ca57fc5c91afd2bde0c281b2958716f42d64a958e0632ea541c5c30e9d2a065418a810afe15944db4a83991a26b42b98c2492ab25545e94997932e159c4cb858113012a06618856913350c9604184fd0649296e5d8857117c50c9619289d5a3de43d24cbcbc50aea25fa4aacbe10ad2262a192c08309fa0c92477cb3706ea2b5a471c8e30afa16044aa48e3950216244ab485590aa15f42b38a8290ab2a542b88a808e271c4c2be856718551c4e6108571191113b65d0857117890c9619290f4890f12cc3a74325864a1cbc04183bb0b861cec5b084870dea12f42a2448781060eec2e1873b16c2121c276930e890f020c2e1885526410c96397820918360c9404188ef0e26121a43dc7190c9d121e79f848710f615944c0487b932e1d744cd44878afe15a4616875d18610c9627b80828413082404185c3064a121c37a831f0a8e042c57f8b110412121c04185c30dea151498583bb0e76140437e85c313a9215637a8dfb02f22c12243c3250e42296c10486fd01060eec471887b10aa2bfc3ad914316d629f45e18b250422121480788ab090e44bc57b8393158641b2243c1610dfa020c43d8bc30b862ef45f181990a36153485883fb090d2c9698f828296231c847c7875b22862d2453e8bb1062219a49764aff864a1c8452d8abe95ef1bf4041887b0b861cec8d185210e3a045457b8544959318248f14ac38b863e3c8978aa782160784548ce89036d17a63b08c0a87071c8486f837715910c9652d82090dfa020c2e188e310f60e0c37a830f0dd20c9418f85470a8a03b4085811507f6447c11b83931552400c54892e320da17a45538ac304222c92553c48516224b0455345e982f216ca1c1c2090dfa020c471887b0b861cec1c191a30a4204542a285e90e3a2bde48e8bd68bd308241c1912f0bd204ba1c1c2090dfa020c471887b10aa296c5de8bcf22862bfc5da8bdd15ee0584280838297bb020c1dd8199075e2f661e98aaa976b020c37e887b10aa2ef40f085c3176a0e4c55492c90a9a400c292804d17af14042154bcf8106238c1048b150dfa21ec42a8bbd23de2ed25dec0830b862ede3018b2789ea17ca471cb2721e9215604183bb0a4605e4632802111c513b62768854976b0eec0cc8e5a964f306c5934b3d8b6617ca593d1ef01060eec2e1873b16c21a2c1048b27097a348a593c08304120eec2e1873b16c21a2c987885502f213b258ad2db25912c4e24390b087070e0c5b548e38b86238c72c85b2960b1bd499185b295ff2b9c1088a7a95ef020c2e183bb18ca00648ee48558b8621540cc860295232a441088afe958b0f9c22a4aab89ea374a554cf9315cd2a4e304867694e709bc898826894df19746764a5b841229bc52d438397c22f0460a8baf0baa0e0a537c6fd010621ec1dd8319022e1cec96486e70a023cd252dc2090776020c37e85c30e761d3c34583190776045c1a785e90106170c59e82191e96346a42ac4bd0a990c9e45e872c84130824390914310aa0c7c18c86e1061e08243048aab21e2) (ReplayFast.packedGroup 6 0x4ca59acb3506ea2b529a2c0f7234d49ae05f926b00b94d0e28280b2a683013411b533987164ce299fc3b7069d4cf6115860d06921d2c315533b8c26113432953398cfe08ac5a990d30c560d341f6804b01fa008a99bc1171d092a5e37885af0b660fdc9694959952e25642bc8956955f2a6c557857b12b52a5e2c38581152d49b637f926ca66b176c0b7919b10ed4cc68558544a65f1d342a35109a1de4422892d1250b354cb66d184d90ac14ad602892b4950300a406c8189017a05bc540805aa657134492a4697819e1a5a993c2e501654c2e26583e508794b9e23a8d5aa5bb03640df816e9a2b11ac2528d14a58b17dc0e187a6a53f038c1cf47a380521e8a925c3e108ba14d4202523f8192135c25a808f0036126291ec5b925891dae05f805c841f083c3b548cb89a607cc465521f88324a028fcc3130ee1465e2dc85ac927700bc49d4aff81162bfa5ebc3bf17ad37962e38de4846b0efc11a517d8d0e441a709c6851c2501f605d807c921f02e448751298b6e47e210fc687043d41061db904087eb036c90f427987ea492a0b8c27902e1231e16588c6919718ec465924ea0bf00fc8995045a386020a819c04b221a0472801c03d00d53ffe1de822306913f463148b5308193e4e07b8a489e6f0ef43a74ee7809610a273ac31d0695381e069920c9bf714640798539225244e2184c67f06120efc115862b0de608d4647430999560c226f0c92f1dcd35b617786c898372d241ba8ae896772cec56d4be7889e1aa49734b3b86ea2cea211c67f084646ea184c67f16a61bec18483c1044e0c1c318862b058a1bac37986e50c1e011c60c8d2a861319fc5a9830915ea0ce460c4b938e36092c72940c38186024219cc60f082618a2184c3390cfe0c2458f8b6922762e4c3648bdd8d522c463558dd28cd72f9c55f43098cfe0ce41b886fb162244ec2e18bdd061219ac39c8a8324021ca496d4af7997a315c2b28cac8cd71bec33f91c3265a2bda184d13b0cfe1bec60d91c3162230e41848e3b1ac635b45f08c15181a2f4c6038ae716da378433585170c160c4c79b4de1a32e30326b6c75b1762302453e86631ffd30e618583032655306e5ee86fb0cfe44ec8e18b1106720dc499b8af79c761b2491e84f50d6e091c1378a73024e054c0a78af698171d6c4dc4bdd8df619fc89d85c323862c4419c8371155207845ee8e3b0d9213d435b82ed04de302c30185f3029e06cc0948184981719fc18485c31c3e358c74485b297cf1d6c1ba8b4897bb44ec19c8b939c0e2aa256ece7515b92e06318862b0c1e10a2554caa91f260e0a588c67f06720dc411691bb00824cdc138433986722bd42e3867f16a62c4431486f10c1e4b742a54b118672104c57a867f16a6306257ac67f084a46ea45ccc090c16303a389d1a302690ce6605867f0d721bec70f833922fa46ec58f86310c520a3c10686eb0de61b94307871315ea0d4c5c086c9247a13d435b8b9d048e35b44bc8177025a01ac2f989d111722afc5f38b10970319fc19c8b1f0e2630e257ac6eb0dca1bcc89d86c9247a13d46f086b705da35b442a81e101f6038c0d94855872629ca389c67f067218a437286f30c62302c181825304be306c42a867f067218a470f8b1f0c1e44ec38983030dca4cc44e88d270bfe158242ac67f067218a437586fb181645f48dd8b1f0c62183c89d8a830e260c2c048825f04a609841478855024205dc57a8d27264d21561eb818710aa06748318ed520e640cc7a8905f1f3a3f4405b802708da01741cb80d9038a05b4540d19b0efd215681681b28e270c0c89d85c303c24cba19cc67f0df6443489d85c3266e0c2436484f506722da45ce800315061c4c0258121034e48fc301812b0be51c4e89d867f18164cdc27a86c906722da45ce86b7048e0bc486891fd221a387c3898855150217fc8e989d09503170c0d98603030a178c4e8d3391501215699b8339181644ec33f84f50d922da435b824723fa0bc45ce86fb0612000c54187130d2609ac10685c307f6387c42a819d0b66274245cc75b1bf622e242ad3370672302c89d867f09ea1b245b486b7048e47f41788b9d0e2644340d98185208a178c0984713830e04e41c281e1025609a40d9820d02c22e4c99c929f0e262b1c5ee47138e2621548f190031701478e2be856718612e4e7a8905f1fca3e744f6802f03822e4a19cd13b0cfe4cdc27a86c918160c248868e1f0df60ce434983d70726000c137827103f20bb431383290d6e191e32386f6867344ec33f91fd18160c242e1910d07f6387c37d930b03c21d048f18603266a03b4025923f0852008430783290c561bdc10683390aba4ce219cd29f06721ffc42b8b6b1cda146429d529f961e4a7c59653398eb64b6e96d8e6ca66b07842e18603221a06cc99a8184a3c719fc1fd933901da012c214860f0c5608348f15339a27647f460581e1221a06cc0c29045266b178c09b532d86064cd2703c30326592746703933922862afc73691e30c1603d44e85339a2861d6c3058c069c0f381c5888abea66f0c0c89d9335a66213d40f153318b864cbe3538602a65b170c0f08dd59baa180a995c4f501652da633f92910c1a092c991822d16d14c9e839906720663d4476a906d204a132c2338639016e0b4445b53238e36194a605c6fb0cfe302a990c5230a4e061298fc6ab0521))) (q (ReplayFast.packedGroup 6 0xfbc26f86bb0c6e1a348508f0114c246743be8f1f095e3c246cc85df1d614fe60e481c51e2216a477c485b8002002c42d53cf8bfe17c2750c8330f0a3a8474853c79e1e118c789528d82ae3ac4453c4651e1d1a869278f0a8bbf3c54067847921821364864854f0ab618cc7888f0f09aa1a8478382db0eae072435288a710f2177c2fa85f70a163bec415928d02a61612350cf15019e13648508f0105aa43042ad8f1109aa3c3c86486330ab211e487c8d371a6a3c4c05982eb1dfe07dc11e87d7103a1a8433a8f0d22b23c7c07184af20be3c2477e93db08d24d429bfc77303824dfa8c8c2b123f931162a38de502490c2e18580cf04e116162c28c45232216242c189a492fb25f456a83791781324e2c0858719254c0e3b189849ef71a0c18393ce91bb23749814f1b9e363dea59fcb3f078e2d92357c6af04e12ac66168c148b4316843ad876315612abe9e38bd292b3256455753f792a626b29fac51b0b314fce280913aa7e30f8474853ef809a10ba8c2c0b723094fb602181229d17012c09149af8e8a1bf436f85ad135e392a700c2d9235137be37c86fd09e613d46c94c95992a18dc31c8e8a992b380431a8dee93e712d478f496f808e32524a9c95312de27ca9f5c0c9098231f29f4c0cf20054f9e29a845d131d307e30e8c1ea24f05a489353e59a360d329f1ce39084d4f86010842ca7bf14845844d679ace057a9eec24b04dd45be1c08e188a73145c2b385389ef345bc7bc524d8456489272fc4191cbe399a2ccc485249a16628e0c38d0e69059626591c082c7058c0b2918e9e57063479552d78dd24b5a9edcefd0c3a3c229ecc5f127af16dc2d953d583160762254c68509514f4e34286288ea7092c183868304d209ac1c2924905761b240678753263d230e2e2841f1186384a9e8c2c3018e023a9e7c3bd04460af2992c76117bd49162019186854b0a94901429f853e4c9431147e9a48a1fa2594c9691d3d2bbe3ad8be293d327a465a49f98da60cca4ebd19510c125a69e78aef12d203d44fc875b279e2bbc4b480f513f215e42be89c7133614044eb4b1780be1af635e930a93f31be44c549cb896a032426b850c92d31be437f89f912d2272c58b8501165125a637f86f913f215f42c0896912c54f3e37e86f91cd925ae2c4875b184925a64b5896895772aec30f496b8dfe1be44b685010ec225aa9ccc4bf084d4b2e35e805ea3c717d42874d6d8b1a1d8c2c84c9d897e36ca577cd85279a14049e68aef0e8a13d40598d6d0c06054c64e48ef91de2f4a6b6d1e3279a35b407686f925964c1c37c86fd0dfe2afc07b8e6ca597178c0f09157273137663a186c89adb478c6b693cd15de1b843a38743075e0eb496585e70166483c6ec52cb8e8a1bfc36f8603025207840bf82830b59478e8f1875b0df21bf496d51e38df21bf465e91e3191935b69658743279e35b41ec53cf97b24f32965c74307b635b61818d6c9d971b6436f932d016532763a183030d920bb40aa826e95df141c2828af28aef1bfc37c86fd15de1bec2bb8211193e3b2c66a4c958df61bf44ed4af38df21bf44d849cf81661aac18186c893971be437f896d0afe2bca4e4c6fb192a160464e8501139e272432f89ca993b16042bc89c30cb6270264ac6fb0dfa327428089a90cb64b2c64949a9992a161c4d453cd8df244ea4e1c5790b02270a4f8ca2d01ea27c24e7cc9d0cca196c2c089cea79704bc00e8250994711d468c4c9d8df61bf464e865f0cca326a64ec6fb0dfa327432d8ca2a793136c2b053c7943203dc57353c58606091c13749b38b0226ca9e1c6ab1c0d492e35586c8937f00dc9254991932226fc4e3520b890a482a9e0c0dd073d4efe37e83c11a814ef637e8cb1125604c29ddc20705152d8e00c8b62a773010c04a53b7844e1a1c3154cd38b8a334a601c5291cb12d9e53a8c0304ee2d9a80dc2d505a20b2480d53b580a202fc1648818a76749fc94153b18dfa1ce42dc874ea75f16dc2e1817ea75b171c99840c38076030a9d5c0451c754ea679a83e900051dee28c86090806187c242877aa74f468c2df9397809615127ddc3c7062a0e6278dd3971e3606347dd53a58d0a18c29d1c4b5008638ea9d0c0dd01c216ba9cfc5c70a95345e1bf8d16a73b0d549c8539b85d2381a9ccc7470e8a06da9cbc18f1e354e560c781891e2d4e4e1aa8b46a7230b5c11f4bbd8dce2ef29c7c719211e4cec011538d98122d9c1e38b4091c3134c470538b85d20a429c4c4d908ad4e1e2e2854ca70b0ffc30f4fb781a6180a7c1c6390c763eda796cf2d1dfd3de67878f8103163e2a796cf7903163e0a78dcf2d03123c6a9c1c01f026d43ae22e90eaa70300ac02d537f83b64df63e187f2886f015421b887ea6f7009c03c49d78ec2275a91bc4e1246d4de62df8602a6ef080c8798266a6eb016493fd27f05ed4dce31c88b6a6e311d4889536f87ca132c21f536d804e016a9b5c4d71ec54da603b895aa6c7005c9b1439b862a0e6a9b3c7f511614d9631393409d2f07d414a8e968d3f3c0c77e869f1e014d8e00f842aa6c3008400f832912394d7e16482fca6bb12fc6c4479390521e4a9adc0e302614d6601e8c7ea6af00f40905355819607ba9a9c4df07de11629a8c63724a61f5c44a866ca69f370421f934d801a004c45f534b87d24b4a43ec87d0d414d260a8934781b6) (q (ReplayFast.packedGroup 6 0x46b60599241016602d469a8d3701ce039400e82510c823c54269863301c63be40378647249e229c8d6524f81661a760df92668c8f007469b8d35058e493c34e8f150c8e094407280e70c81191e92786471e060b349fe53ff914e49ea34ec2db1e0e0b1c1ed82db1e0e0da492746478d3a3c4a320c6410c8d493e77f82d185b23c5426e82d0a433138c8ac424d8d1a185490c871b049a193a90cc6150d1a007469b8d35026e486438c82030c9d110e77f81f31e16493c3eb883508864ffc09c82a68887134c31d93c708853e0e171920c975702f40a3805a950f1a342198654932b1f5c8ce88350efa10fc003805e8913096c32a427f85aa09fa153cf0f019e136c96d8f0b00163bec789846301662eac78180c1132a0a9c17682e91e0e3bfc78081c10c7229843e991af0f861fc40ee848926bd26567898f0b1e2a18d478180cf01662654993825704923c0415d8efd052a2a1a4cacf131e163c5431a8f031dfe195445f899502ae09a25d5c4db019e02cc7858ded05c63bfc7c1865517554b6e5c1801b019e01ac787855b02ae4b6aa06c6c50a21500616c885aa7b7081c148536b82923c3a965c0c1017e3bec0058eb0903b0b3c40e4da3817e4a0a6c3c0bf059a4ecc1e58293052a3c041ca87b6985f21e44184b8b8b7e152a50fc46f1e1d207635d82fc8bbf02cc85082c705d60b847808eff1e0607dc50f823d0fae20745c586750bbe3c32542c63508ce4b2c22148b589ce116234ec09d058e03546f687cd09ba135c7858f151e1a18d412d8eb104a6500477e448d87c6123217ccf0907c24daa005c00b04ae0be412e8f0502a604bc09a80e5069a45ac55442f985f23c2c789800b04ba3c141238da31e221a74349847b1e1e47bc09584630e561544617469d8016091c17c8f0b1e26095c12d8f031e120f84a0a42f980160be412d8f0285f3032c789800b27b63c5435d84d90016095c77e8a851e0e0b3406580b3264e091c7808d87052a07d477c82f90d3a22d29edc2ed057d002e787800b019613749ed88e91e014f6e77f8f1327b63c2c31c888f1e1211a4065815314c21f5c41a92d50aa2235478853db88f2002c27380cb1a6e34d40a980b3173244c403582e30ab2005c00d8269036a490c1ad8d508017002c447c1530d25002e7898eff1e2a18dc16c8f0927b63c3c234935104c2098c7818f050e5619c4447919d273a08f4a06800b1e0d4f6e7848f131dfe18dc35d8f0304ca09847828efd27b6494c3eb88951e1e11a4395866ea6a33bf49ed9350950b097478282eb0196096c7818f13282602cc78584dd1e2a18d435d8da309ae3c447878f0d0e56118c2a8930b150a19c2a0ace071e2a1aec9b5541381960bac3b7540f88b611b422983e71e11287e31c86371e16287c78a540d813a02d4530823f047a3c040f98efd04c63c141aa8f0721421ea426c8f15117e3c2aa05c1c127fb0da47835241819e3ac24ffc2c9052a27fc92053d988de02fc3be927b028e499a9c8c45b016a034c0678efb1d623c3c0a3927aa59f4f642f9526781a63bea8b3c6371e2543061318f049543033405949378256049c02b8d66801b3c4494c8f11001a0cc694683311e0900368ca8241027202d421e8331001a001c782805b06c20d7c8b88eff126e3c1a198c0d306611a5e0e082cd10fd0cc602b837102bd090609c835309920cc47588f0f281e090478584d3281a3c549fe8efe848304ac198940f1d62027c264813906a609049a98aa11e1a3c2478984cf24ce02cc78a877d05da0ba48ce8eff0bb23c02120c33127223c3c758809f02720d4c1208f15099e1a5c78642418c664e6c3248f011dfe3c4c120846f28151a5e02b8353027204ac34b8f1109924f3c9c84697813e02a426a84d11e2a3c2c1f79353102e4304319864908ea3ac477f8f131e12499c8b3823e85a30b2c1688f03259e3c02198c12b1a6e34d40a983311e0e0d941b594111e16134c34b82ef1e29504669f90c0a81f034c067939182be0d7c78383318256049c19880cf1acd0cc6095813906a6027c2648f0f1a6e34d41988eb102be0d841b1835b1dfe50347858d831a7e18cc5ba84751e123c4c933877d233a4e42a06c09f0152132423284d31e2a02cc1748f0103ee08eca05d16724f50cc677d812b024e04e41a980a709923c3c0ab92db1e16132c26884d31e1a3c4478a80b305da0ba41718eff1e023c0c0fb88c70662061c1cf8ef8a5b711e486091132712491c276873525b550261f790c09d3b247474e54079a6e34d494180591dfa00940fc802d00462474784540582963c3aa01c6391e2550060158dac8d2f134434b8f10a7ff4a6478853fd85da02ca9fdc29505f54dae31a8f0927b6117c7488a850cd9124631a867509224a662a88f0ea13301c494c4e8180e201cc7808f0d09ae4282000c23f0bba46740009098917f3c4c45f8f130d7618ec26982631e1e3c143958671111e46548ce8e80a22b18ec26991eb235e3a0621f8013249d3806257936a917f118c78742a7819e2e22005c6bb0c6e0b2c0f8800b000a07dc78082e705160a4414983ab05f63be43f8917100ba3ac445f8f1109aa071c15348bf85ce1a5a1d3c6bb0c6e0a9c038806f00163c0477c8b5d07560b9c149828c854f0b2c02988bf251633ac0f881f71dfa0a4c78082a71d0244541d38c6490b718dc42d8e008bbf) (ReplayFast.packedGroup 6 0x464a17ac14502e63c541768eff05ea0ba478081f70c8e500c11e42f5828a05cc78a82ed1dfe014c0718ef905de3c1c1748f01072e0b8c78192cb03aa02c4037864701ae007c3e791af233626048f8423f828a05cc78a82ed1dfe0ba478081f705c63c0c96582ef1e0e02c40718ef901ce03943238d371a6a18cc6a88f0b13120bd411e4173828a08fc78182dd05be3c0477f81730f9e0e9c3198a60874f05cc3e78145047e3c0c16f8eff05ba3c040fb86a1028a08fc78182df1dfe038c77c82e11e0e0b74780839701ca0ed4058801f08b2156c7888f130eae18dc5cb417381c63be40a2823f1e060b8478382dd1e020e5c16f8eff03ee0754058864701ae007c4a1919b050205cc33a88b4847f0f44785823f1dfe0e9c758805101c63be40a282eb1e0e0b9478092cb03aa02c4056806f0c8e035c00f82490876116422991f1127a04a422d9171030e3c3c93d814703ce3bea1e8c3a71d6201440718ef925960754037864709a62d0c3fa92cb103a3c4a1d3c0e31df2051411f8eff05d63c1c1728f01072e4b2c74b82571df908fe96581d5028a038c77c806f0c8e08fc78884d5074e3ac48b392cb2516426477e8f0105ce3c1c95f90c0874f07541448a1f1e250a26a008f12847f4b2c323801f002e007414484d3099e10ec7878f0b1e1a18cc2ad8b7525ce502422d8f091d623c4c35d8d9926a21df43c2919d0fea224c11f82fb0ce219b41a982930e56186409a8f05071608da144c053259607540718ef900de191c5a187f505123c1c1d38eb100163bec45883c58d763c4a1d3c1d500a6038c77c806f0c8e47c40a280b1003e0e9c78588a722290e9e2ad845908a218cc22d91a885134b2c1d38f1283ab051405880ad01c63be4323809b014e071c0df81c51e223bec7838b8900160bac78a8eb11dfe074478588a711c107462ef8f12828b07440599267078a3c2c2488f15003e051426a8f110ab62dd42818934828b038c77c81bf028a3bfc2488f1522ce051477f805301c63be4037864703a202cc05a88190f5e075478682891e0e035c00f85dd06a60f741ca81730b2a12821e2c4911e2a074405980b5028a3bfc0718ef90c8e18ec26983c483ab124478a84cf03a202cc05a82891e0e051477f805301c63be4037864701ae0f4478581d5025a156c1ee8f11072a071c8c9892c83ab0f4478584911e2a133c23f81d1016602d41448f07028a3bfc0718ef901ce191c06b801f08b218cc0ea92cf1e210f462488f15028a3bfc31d83d08923074405982891e0e039c072801f1a6e34d45ce86b30c66354478583d11e1a13fc24d43d183a202cc05a81451dfe038c77c864709960f1634e93c7269d0756029806f038e177440c83530f5e0f741ca892c83a307441e28f01099202bc1448f07028a3bfc0718ef90c8e13643d484db1e163c54788863b038e42620e8c1451dfe038c77c80e709223c5426c84db09ae3c2c78885b51e1a18ec2cb81d11d6202fc05e8f031df63c3c2a88465150e32bc61a812909e224ca0e8cef909ae3c3426d8f110b2e136478a800b036619540058efb01823c0c77f84d91e1618ec51b81d503a2098465f89bb1dfa13c422143c581c63be4a0a84d701c63be403786470992051477f805310321ebc1e28f1523e247ac06b801d1e1a0a441ca892d1e221394785863b07ca4f1c21f43c581ae007427484e31e224ff4786428981c63be407280d7003a0f141e886430f5e0a2427484e30fe63c42144c6430f5e0f4424880e31df20f140a28eff01ce039400e8d371a6a22943198d511e160a244c4c1c50c8e035c00f8397213226060b984cb116b16542508f0c914b1adc1e847f39e1a24b41cb82888fbf128424d85bb0b5d1cc690c88b48d6b15742f8464b8ab622d2321c01f01ca039c1e8878301c63be40e2806f0c8e051477f80530922206426480b30c863c443f987d3078a00743538f0305fa1ae435a863314c20a22321cd371a6a13447858d512722490a248c0b524190f460718ef9028a3bfc78a83d1016a02cc26c84db09ae3c2c7888f0d0b2e4a64248428985123c02248d15d185e17821e8cf15028a3bfc8b383d08877135426984cf1e223c2c786855b26a50f460718ef9038a0f140a28eff00a60394323801d05123c040fb839707a20a0433a8f0d2132007c26484d509a6126c7888f0b246a2e0a1e8c06f0c8e035c3ef89430f5e49440b984d3099e165478591051e190a26148925705150516248824b0c863c2c24883691e0e04b40718ef901ce051405a80b309ae137426d8f0d0b6a3c5478885970eae4a64659414581c63be4248835306d23c1c1b08f050c863c2c1448f1500aa0714093812d00de191c70384dd1df602cc0678eb1028a26244c0843b087249f2144c055038a01bc323801d09a62d0c1e887f50c9602cc06980d51df63c0c3988d9d052622941ca82891e01192e0e2864709b63c443ab83ce8c87124407280e71a6e34d41b686f7025a007c3218a468923039c072801d1a6e34d412884911e161906321864b0ded124669a8d3701ce039400e82510c823c5431980e31df2191c8d6924f09223ac2a0ac1c72827136c788449189a6035c00e84d709b63c347888f1307ca165c233843f092220b4780919b27fb24b41ca8290a49f3c542698055086601bc00584891df63c0c78981bf01822d0c920c7f51039)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac41768f15259609247268f0b103a119c3fa8ea083e707e4002800b1d62076c1728f0105da3c5405881451e1a19d417a8d991e12013401183e71e16119c31a8249188d076e3b78f0b00163ac44538f13000a4b2c0058eb10166137478a92411d4105c616493fa800b0014781415b895e1432029c8a7116d0016789800500a63bfc2ee84d91e1618d40b84053800a18dc31c8f151e160b8c15f400584f63c540058eb1000a056c77f865500a6483c0598f0107a20b845308f070fa6467492e88790efa07cc0058a1f1d61056e002827b1e2a002c75881451bda056c785846709ae3c341f283a7106a1e1c12582531dfa00ac955805e82b70b7c3e6400582b63bfc2ee82df04a63bf400281f703b500160058eb1028a02f477d800503d204e478293cb06d2093478341f780163ac40158dad09ae3c320adc27b1e2a002c75882d900a6483c0598f0107a20b845308f070fa6467492e88790efa07dc78584d302b507de0058eb1281e002c75881f3a4f604e413e405385b2002c75880b10992014c0ad81db8f9a3c2a0adc467116d014e0058eb1028a11140028833027245a45c7812e80173c4c0058efb02b63c0c130826504b63bf47828eff00a6027404d827b1e2a18dc92987d324ba076c3e6847905c23c1c1aa83cf0eae190a0edc15b1e06098477e825b1dfe3c4c029827b1e2a18dc92987d324ba026c04e82651e0a033424481db241e2a8478082e105fe3c1c1aa83cb072a2d9a0edcf0b02b63c0c1308efd04b63bfc789805304f63c5431b92530fae20d404f814509ae3c341f2915d087e153c22d84430261014e0ad8f0304b63bfc168815b1e06014c0b8c27b1e29014e789815b1e0605c455084c904b63bfc02982611dfa002c77d863724a646bc0ed91f10386504a0edcf131dfe18dc346807312323c3426f865482e3056c781825b1dfe09947828f1300163bec16382e305c20b7478a8f071e0218dc0e0909909a613547858f111e1e11e40a482a682b73c4c96580cf02b6136423c80b3058e05c478a81db04ae098c77f8f0500a618dc32392db103a3c443f887f509aa46bc6df8b4283b73c4c0b88f150d76033c0ad84d901660b1c23c92cb05e63bf40ed8eff04ba4c9c1248f051e020aec3238071052a283c46f8ceb0d3629d20edcf130d760b1c965800b1df618dc0f9823d16ba46bc14a87f11e0222c41738f0682e3033c0ad84d901664b2c179814505da0ba477f8f0103b63bf4134869f1d2e05c41a9873283b7002c77d80cf02b6136405982ef1e0e07041768eff05d23c040fb82c708f2051413191311e0a04e41aa8d030476231c77c87d3030e49742da817c82b7033c965800b1df60514785815b0ade0be478a84dd01660bb417482ef1dfe3c04783807103ee29840e0925f0fa646bc26584d10f861fc47868f1103b636a40c38efd073e098c77c8d031e090be62b78f0b1e26002c77d86bb059e19b417c869308f604e41538f110386197c9be864a8cdb095c45f8efe8adf3c2c0ad92cb1e2617d433681390d263c2422f83e10ade3c5440e90ff1d2115be78981390d263c2422f815b019e137405982ed05d23bfc7808a610fae20d496a856f1e1d056e0678f130c7218d477f815b1e2919b678580cf0cde19b4038807312323c0478684d701664c9c17486548cdf033c0a284c909a2134c0598f111e2a0bb417482a71dfe3c0422d806908f629840988f090fae153c41a92d48cdb002c77d866d1e0e07041668055019e4b2c78986970fda197c40e86b91e2a1374059851105da116c9a78efe8cdb015406792cb1e26002c77d8e810f523c5435d82cf09a6197c3f787ed245e21fc0e181bf1e223be486584db257a16548508f0d0f023c0232fd2cb05f9192e96581dc8c8f002c77d81c30c873c449b582a68bc30d7478945dd81aa37b22dac3951b39124632f8f1286bb124478185b51e0a07c612a8efd0f0a1fd43be91a503e23c1c1b090a91e02034c6d48efa83e302b412a8efd06ba094485481f113fe3c022dac4910f06201c02b80ad06e2052c35783531191124605a843b1dfa0954782814b24f510ee01580b500b905ce16592cb028a45c48d7927b23f605ca002c05725963c0c04f809d016a0f447c187cd0d4e111478a8f0b1e2220cc31a916925322a14002802b047a3bf41298efe87a33ac49658f03013e051417182df05ba3c5477f8f010c6e29843eb883507a23c2c233891b23fe26521e8ceb125963c0c16f8eff05c63c5431b82dd1e0229843e9887924ba0b8478380bd1df609f40aa824d1e0909f60a28131025e153c2ad83531e221d5c91485e104fa0e542ca83d0849b3ac41b8843b04da3bfc1aa92cb1e06027c05a8f831e2a18dc9ce87d30fae46744038835112a1df422282ff1e1e052c395846f00be0dec3378995004a00b419586191e163c2411b824d21a1111605a92cb1e063e0c78a87cd01663c2c26b83a707ca3c3221dd2cb1e0602d416f825304b637b47c187cd1dfa3ac426b8f151e1600ac786846707ca0e9c41a8787280a017a1e8c1851df10e9e2338e9085eb1e143fa80b31bda0bb47818f152596207211fc5f703b90756a018dc1269a11120b9c76b000a08ea0a2c64701ae007c0718ef900de05140ea81731e2a0b8c17782e905da3c0c7838f011dfe4b2c1cb8053047e0bd4785864b1e221cc4786892d099a) (ReplayFast.packedGroup 6 0x19e605a864e8cdf04f4552466d82762a02330c0f101ea282a32fc24d0c2e446c00c811a882f105c9d2400d899e0032325cd3f08a1191e00c801d023912a600e802123b212a42164643822604048534345868a4332320c0f71d5117862c6886110ca46543e0843d014e027c0ec45df89a217dc2a8843d13ae16322eec82d0efe10f404f805a8bb30f1c5d845b5818215be1cb8e96802b01bc0fa80151995155e30e805f24ee1022248c4cd0bee176a229c46b258a46645d5444581b21e8a221c4cd21a9110626f85590ab61f7a0ddc049008a06ea0b2c07302c910fe828855b20a910ee20190ba87a3038491643cf871616fc08883c98a8e0f1637a85250a4e4f921cfc6791f7a0e621c0c2f1173a0eb21bec31724da42321b4c04325f90d9e06283638086023a1aecd3f08a90d563b18c6a866330ac66b400b8016198419886690cc63362198c66119c218643308a6e85fb0e2c5eb42f98d0242ca17ac683044a2baa172c11300090b66290852517250b467e88b531bee10348dd42bf8806187a153c4212571043618b8381021a0d32144c3c1036d0a0630991c484fb0ef41118d16849b007c00d811a8483090407980f513dd090651580f1161508fe11f8a2701e22c0a11fc0f301ea27aa101d2bb040616042c38c84847b0bb4984423b89ae45b2118c9c31351080e95d8cb5257615ec64541f781ba05fa0f8c1f1138a26ac2b189b483e70c7c63a41f183e22c044d241f18af236420f2c6830d1214320edc3bd063a040411841d58dfe3cda0e8c3bf1bd505ce13b8fba82e3159c9744145860e1b22068c3bb0e761bf46a040b58de61b941b7405d92e226341e3897480a70b8c67f4013896a240c71d400d87c642fa005cc3d122e3104629400586324cfa000c00501aa3c3c0058eb1000211bc789400180163ac4781800d1dfe05cc3e0800100263c2c2ad8f111e1e002c7588005016a034c77d8147038608fa009cf03001a3bfc16580010a9e014c3be9195233a4f1ca01823d00261102029c00b1d62001405a814500a604bc09c93fe80a7002c7588f03001a3bfc000854f000a02d40a28d371a6a1c740298f110aae3c3c232843b00ba49ec77e802d03b643cc74e8f0880a70b2c00284d100a6070c9334053800a02d40ea400d80a63c2c0058eb1001a0014789846701a20d7478740d1828a092c097405380163ac40a2800d025e0d9c000871d000a02bc69b8d350ab234fc787864108a6116c2f0400d9e06000400280ad00163ac469b8d350256003478585590abe156c78782031e22094447286331e2a3c4c26a82cf27b21aec41d86a50eae0f6c783400d8272001405a800b1d6200343be93fe801b000409c8f030a9e001405a800b1d624654006928d04aa4c2c77e8f0d250607c431992d51c023c22006c00102560014005814501a6357a000c005016a002c75881451a6e34d409b813106a604e412080011e16014c78180d11dfe0da41b0836d06ce3c1c78282cd280e1df43c18785102a003440387f506fa0bf40b88efd03f23a7478484911b1d05c609c8353000a02bc0058eb11b0e502c77d81e50be103460008f0b2806014c78182cb00163ac40008f0b028a04dc0988241000a02d419888b68003051409b8131048204e41a98005016a02bc0058eb11a6e34d406980d51df6057c781836106be0d8c1ad8eff1e0e360c16581c10c660002029c00b1d6205140988137000a034449b400787ce1142002c053000e3c2c00281711dfe0b2c0058eb12596014426c81d11e2602cc1748f0100e207cc8f8909922e218cc6cc90d11e1107ce0e880071e16136405982ef03e5074678981d11e1a3c540038f0b09b2014c00281711dfe0b2c0058eb1259601442ef81f31b761fb440e41f39e0e13640e481c11e223bec2ad93ce83a305c40038f0b000a3c540e88f0700a63bfc0058eb1259607cc22d828927f244120f9c171000e3c2c0028f1503a23c1c0298eff0596002c75892cb102e156c7878f1103923c4c237885a83b7002c75881450272052c097835b1e0907460038f0b09b20744029c0071e16002c758800502e23bfc0a28d371a6a014c097813106a615642ad8f0f1e2213542668f151e1a3c4c1f791b308de0ba478085d9233a1df43b58d99004a3c245448afd21a1014e05380071e16002c758800502e23bfc96581450272090409b855b1e1e3c4426a84cd1e2a3c3478991b308de49ec3d482e902e61df47838f010f8246742ec83551e0a055411f8efa800f051402980a7000e153c0988241026d014e0b88eff28060014165800b1d624b2c029400783b6132c0038f0c83b700140b88eff05964b2c0ea400780163ac48d988a7000a05c477f82cb00163ac496588e11e2a3c4c17486391e0229843eb919d106a1df422080070ed505c60ed800502e20bb478a83c5058e0bb478a82e51e020bac78381f301624b2c0fb823b0fda4d7a11dc0712596002c7588051234a207c41d887f0d2e1a8c0e481c51df60f247888ef90bfe17bc14092bd0b2a004c4578f0c83ef0bb478a82e51e02002c75892cb09a63c2c23a8f131e1236643c287f526bd07ce0058eb12596116c33a8f0d1c023c24016805d0f0a1fd41e2935e82e3076c1728f0105da3c5400292cb00163ac478986bb03e63bf450781710cea1fc478691711c02366478441f3800a076c78981f30016)) (q (ReplayFast.packedGroup 6 0x1d3400a81550c0500d60aa8f7322d604ac7a887d313021d5c2cb8f771ed64e6c11e8f471a063d0200ac2bb01de04e42fa83b90526179c2ff81650aba084c0df80151ea200d47a780c103ba1f143fa812b07ae1dcc7ac403587720a8c06a8f4723163d6468181cc802b03bc15d85ff02ca157410981bf0bce172c09c85f507820ef41dc829305560adc1598a1f019202cc163812927da04ac1eb85b51f3610fc826902f2002413c06c8035031201541f080148b6b030417b937d03b9084e5b083c1077a0a4c798923f05560adc50f8ff51fc23f6c7f681f500720f8c2da8a851fca01bc7c5855b01b2084c7f887c700aa1d9a2dac15f02524fb22aec1650bfe179c03782bb01de04e42fa8b6107820ef42ae80510fc216d47988f8b247e0aac15b82b327da287c7fa8fe11fb63f8c06b8fed03ea00ac7528da28b6b17d407785e70bfe05942ae87e1077204ac0a883d700023e8c15582b7056616d23f0c13916c20f041dc80d9005204ac2ad83d710b6062405e87e10f821efc8b8919b00b61e5c0b18f592102287c230907c82c7058c50d485b80de3fc47f481c51e6201441e0923f05560adc1598a1f019202cc1638ff51fc23f6c7f18fed07c6132c0fa80bf231d1f860df8189017a07622aec55d01de17fc0b287e101b20ee43df919b10b60624095815707ae3ad477082ab19963b322aec5f501de17fc0b287e10272216c0df818903b203040ab855c90b7055c762455d9d6a0acc76741658bfe0aec07781390bea0a4c0b2855d031606fc4a2802f004e1f860a881571d7115762ff855c8d4f4434745455d80ea058409c815702a23b147bc85a682cb0ef48b583b902720f04149812b02520f5c2ae87d30d4e05947f446a783164c1a2aecfe5031606fc4a28025005e048c7ce42bb81de0f041de83b90e8e1d0429091a310b62e3c07f8a1f025615749b0810f127a081c15d823f85fe1a9a0e6cded1e8105963ad8c2c82c70f1c4fa40ef87820ef40778a2b18fe468a077cb8316c20f041de83b90526047c5b385e70302156c0778f811f5a01bc02a85ff1ef23e2c91f82ab056e0acc50f81bf1f5e3e647c88f9b1f4e132c1f282c903ea00e406081630fc103be1dc83c103020ef44a4823f02d23f5c07781cb12bd03be02a83b9077a0f044a4823f02d2060408f8f79247e0aac15b82b3019202cc1638fc11fb23f2c7e48fc3018200d40fa8961039a03bc0b2496192ee258211fc23f134603dc4b3495f9292257c078897692bf2b6c4b08dfb15ad2526567894912bd16d67c88f990b6a3e6a567c0f101e62b3a5c7c5211ccd2e0e1e08b698e5e4c1a5b3c3c10e9a2c367db81e70c0527c65b389f101e603c45864b679356254407b896c96c30ee44f283c11b0244a259ac50121e927ee33e91a293cb1cbc89d494b955e2924573437993ca252c1bc8a1892ef03dc4bf494992ee27ec07a894892ef03dc078897685af2cd45e042d385ae0b4c80b4b5d9b02398a59fcb3f180119f689485e30cf92d6637486e10dde1bd49ed4b5181ca04da59dc6f30dd21bbc37a820724664e2c3274b0b82fa16ca2a9c51b0baa154a581c7070e022d42388cb250e222d623bbc51b0baa1dda580cc2b199d043e07f810f004524de0df893690b716fc42d48a58b72229231ec7090c7919b60df866c88a700b42294afd8dfa4f7a575c071276905de05f927a803b00740bb49eb8de227aa54ac5c324010c9630c8324841318641044a8f89964a221aec6dd06b91ebe06a87ae85031c641404a878bfa4faa029c0d500a52a160a7935883ff07fc9b24a81816e4db253ac15326a929be38c933a89c7138c69d4a618aa24caa523c18925b9269639089a4946f16e46f94367834a0d9a515c521274d289e06987a8943f032464e4a0f8b7e1532505d10d16c109e638e827893ff0efc64749f9877642f24f7c32319610ea634192ee81d303a41d44177802e05da4f5c52f237927163a08f709387170c97149bb8dfe35fa4d4c739220126963808a9487073e3c1c14995864233422e8cc27186e1744619498988ea2dca4c0cb3b17d525c6290912f232e05fa49ec049226524de05c93d4925b0a5c9bd491b808e0fa425b842a82b7135c0ad43eb808211ec349935d097e47f4113842b084e0fac6f249178b5243ba481c0bb1d1a01e2472c45f27e10d7637286f30dd60d72470c1150206429a46fc3e723111a86350820491931a0c9df48c78d122a3a1acc31506b122fe098926f026d22de085815e916b112c453c7190a421582452cde31c0237ca432c6891be1216e095883b8e56468a419cb69163d2076176826e90331bf4735480787f62c7a3f9cfb70a191a8e35190a907591fbe07b853c8faf4f8411b419181ee064234acae5168a0dd460846918d2233b434c8cf28d231a4434a8ce88fa7306c60a468f99e233dc3478cf48f9f01b402880b7233d1ebe26e940c8f27233c097463d8c161a6431e478197aa03dc50d476b81ca0ca2399c2c505760ee49c54651991a16044db456b8ad6194460e89a50ae632122e2c5c50a891cc67008d628e571e6430146b386260cda352d017072e4072351c2eb04a114fe863834886871be437386ed0a7e0d0c43446a18a42386c2a2804b0856007c1f683e902a247dc0978d75000624aa34fc033080a1e4c03d469d8422220c3fc869b93f218821c4c38922d5) (q (ReplayFast.packedGroup 6 0x1ed2439c6f52591218e2ca816e90b71bd42a54839836e236c0d9481387820af2408c3c10116202e34482c48fe31a0c0ea47e1876e0be23ecc52321591f3e28d91268f9313bc96f47c78b8e15323e2c6fb0e763cec85b47bb8dfa037c2a0893c8f73007c1cd893f1a2d1ece91982bc8ecf45ec001473389da2f842b28bd28e5701b40398f208b4b16942708e588d67169c0fb46918e0a2c0a347c07100da01cc7a245db8ec22ff2101d0ab0a9507c610181f08bb3015426991ec8baf14d42ef45b5821e1522204c535006e10222d3c7390dee1676298859c851307842e182888b3b14bc011459b8ec22efa2c7c75b155d13162628db28adf305c62c840118d915762e785cd1861147e37e8a648a3b0a0c51b444180023e6414b8f9a887f1d6c4db443d995a15ec66b4437805202f409d805887ab0354288439d8d221a3a107c687041e087c206439b86fe3a1215fc40314a60afa1c4c6e90de6193a109c74b04250ca632e860727090bde1e08a1885e7197415bc889107211c2109c30704261b22159d26912fd084e1e0874b044e084c88340158e5e005489d42afa232292203ec07d236e475a155c80d08024bea119c227060e48843648213843e287c399420f846618a20c8c72f21e903be4a993f7145e03c45874035803e006c0914031878247d200ac3c1077a0ee43a38741052603bc51591a30e5e0aac1098015055e00d200ac213055606443a087470e9a0ee41de83c116c20054077872f234603b451585330bea153c1598a1917d6248c4908c1502d20abc554872b168e30b49db81390b96485c11e8bff0b1e2034408851f0a3a218c3fd87b90d660654018820e8567084c394801484271d041dc80ef03220aac15b87470e9a0ef41e08b610e5e468c0768a2b05260cd43fb880b04260bcc50c82b317d50bce19a87ff0f721fdc40591210eb6286c5f6913902d2072c1ce86030b9616742cd86d1181e19d490590f5057713f45e142b7861e0c44189892b165d0ace60a81690fb230b4157c52d0256046a155c0ef0e5e43d45c791a314560fb406d85011bee481a0c8c3bd0e5e2afa0a4c7470e824894306841301be24f2077c72f1cda03bc3a683c1161a45d41dc83bd07822d8400a80ef02921d343018293166a0abc0c081cb02561e6465c81910afa2d6c5698b330bb205a407b8f7c8323064460a42339bee08cc31841498e5e2fac2be8b35174903be00a8b6107820ef41dc82930b9603bc0a48983178e16043978bea829323f45b482ab029225d42c0872f21b9052628c81690b3621b443987fb0f761cbc3ad89f11316252c0a49138855714644c6895316de2ba42c08169182a166c8b58e4710d903be00a80ef07120aac5ea8c150afa2cd45d842ab81de0e245b08b6b01de0e2415585191cd90aae07783891cda0aac07783890b960f041de93070eb643d40b48aaf0a0213f42cd8baf178221b41fe8fde855f28642be8a06855703bc1c482ae81df2d841dc85cb07820ef4155917507820abc9838e1501de2daa157c2930eb64372077c51902d2166c4398813242e03ba155cb4914362dbc5748bed17aa1e0428c81690b3621b43fd91a706e245ac3e9423da24a0e6a0c8d0dd14322b9c5f58bd3168e05a40c887b3242d084e86e81cd8eb62dba0b1cb4901df1d6c5a34035965e2b341ba90dc802b00d400a916b060e43d200ac0ef070a0ee45b083c101de060400a803505663c8c1578fc3006204e42fa829307ae3f540b18fc1038225140a88f7882c70554077403581de04ac07783b9002a17d41eb83b916c20f040c08fcb1faa0b3409c80351faa04e41e0829302c643b47e04163838216d201ac3b916c20f040c08fcb0e9a1d1c3a082931d7e02fc01a82c702c61eac791927f19cd058e1638fcb1d7e02fc9d98fc2806b0ee41e081811f963afc05f8293006a0f5415b8fd51f860b349d9403583020f547e58f231d7e3f5405d8027059a4dd200ac0ef02722d841e083bd0e9a00547db8603006a058c095815502a645ac11e81cd20aa413482990491d9e072491f91b313021f4c7a782c7042508f6077874d002a180c0aa916b025600d45b083bd039a415411e9048839b03bc3a680150c0605548b58fb705fe02cc27a90f482c703bc1dc8cb8806b03bc1dc8cb901de1d3400a86030bea2d842a783c1077a0a4c01a923f05560adc0b1854f02561e640aa815322d60734778903f201e02fc2b741cd859a071415d8051017e05948388fb1208640440fa87c882cb01bc2cb84cd18dd058e84390852072071c2cb84cd0bb621e457590ed1dc100d6077874d002a180c0b08293006a3d6409c812b0f32054c7c385a71dc100d6077874d002a180c7db816102722d841e083bd07720a4c01a816522d604ac0e6879902a60aec179907122ca165c0b189fc85e726042cb85a7031a3ec215dcef51daa08f62cb8980839b03bc0b2916b01760b340e282f30e9a0054301806f02c204e45b0854f077a0ee4149879902a608f486281cd09ae0aec38c915907be0ca43e98981271a0bdc3f887ed23d645c46738ef51dda175c21b843c86533b54831916524c2419a15dcb610e8e1d042b086f522590a8e10b822500450736077874d002a180c0a9812902c2157c2ac81cd07e6110211ed06d213a3bc43e989810427175c3e741cd877a0ee43a387410dee4ddc194416581de) (ReplayFast.packedGroup 6 0x380c2be912a973f2e9c73349ad8afa16244d642bb857643c496c850109fa2ccc39387210eb639b47018b49131a2f0c2be870706ee0c9a4dbcb330b1215c44db46918dfe14848d18a2b020a42d215dd2d921e22fb415d443f86ee317a15dc6910e4e1c842808b33087e1d6c70191431692263430483770e5a22f44419385057510fe2c48571087d265e1df89968d670c5c38d837f04960dbc359881b22de462c0a782668d6704341bf871b0496049c18b836f214e45e437f8d1b0d6634fc1db8c8c8d670dfc89a8219062e1c6c125836f22f2049c08687e30dfe2e7c68d90a70d660fc46328c8da27a195a618cc8d1862159c6124d91876e206c1af8be5862e1bfc0968be51a3532362b8857d1919361e1e38358974f106c2058ba71aff42ac9644d5f97b614e45e54a79871629e26a8c11123450ac61588e7c9a8304cc9a385272591257e1c583b712be410230dc5670a2e186a546c311151934ee06d815e9a071b9c84790aa850b0a1468147278e421c9c87a4adb8e762b6a69bc419244134d6225938e997711e412b865485eb0f0404282f48f671ecc13545b1850616c2357c6af04dd270679693951e563ee2206c40d250108c6118865b13812b865a0837515c1270664989c0990332ec53e493f990208a410c893e9a07091492d4c81877e34e41a88113190124fe1df893f19020d2a4fac37713e933fe1ed8cf786320edc40d8ddb075919063208e6c8e4f19443934b498eb62d2267ac3bd0d063dec111830721520b14135826907164922679c5e3107508ce3418232991f323c15e4a8d81ee2a322b7c3fd0add1c9e59987270cc6442a676c721061133ae06282c0999731ac71647278e4e2cca629c6890a3d1c9e39390f085fb08ac17e4bdd88c63b7a117c6fd045d1eee924826a8e4f1c9c66592d90cfe2c7c60d92250f762f7467547bb963e109433f8339244a183438c85212346314c3dd87c507ae4ea25f6d1772345261e1bb89868e4f43c43908e6d17da4934392872117da0c24912820d163e0fec3938641957e19049834ceb8d92094c9b8865499cf16dc5854b5b87161bfc47583bf02121bbc5ad4ce1897a109a66cc6ff044628841c58f7b16760d2266bc37515bd3346056824914e5332e3348e02997f429c327444f8d52113c32a4c41818606f2208c41127a530a6306913707ce394a296c5210df618344ca852d188248ac614824b14dd31062098c408c5b399c31685250a4e32ca65cc60522bd2b0e5618d80996b08ac68b4c1b983643c2659c22d0436008a644d29116a608b40114b69a1563222316c62d0c621bc45b44cb18c1e18445d34c298df618a439e87491851310630684251881306e96c8501183532be58d8f569913043c9644c1b98364b6465784f50cfe0ce457a8b532156322437d860d178e34ba657d2d91836322438d8b1f0c1a092c4198411195e394a3edc7db000532be306824f0e3a314c6e94a318832382a127c71b0d56093c3274a29946228a264ed2d30505323e25c82c099171c74290882e99131d6c60486631761321e05781ec98c70c1c94b868307821ce451a8c6284131cec1044ba58b7e1bf408581e110721f1c1dd8dff23fa06f24d9cba51366321a3f0c73b0fc1321688d852c98ff2d3413549c1938215e44d34c7588163062637c5b70e9d31b691e84e118d7148c2dc8c59961603742d94c538d52113c326482f8dfa1bdc39f85468fb720bc3ed4c418dfa42ac6974c3d89e64d0a61bc74b0d9130d61b78c3387a602ca297c52f0a62126c0be85b086bf0c5c1af813101b60d2a5d3c119174d184e30a861291c3171c37888e10a8d184e3788613021e151a617d3970a8d30b63a486c8985324f42a54c27809a474260dcc1717db1d6c5f64c17a1e2194628092d88aeb19442b3857513592c16582813097db2ec43348c009707148c5c14bd780c609b245bc1e1116d2f1e8bc8f349493462c137434f869e29225d3c10500452e962ba8567134d2e7e09386ff021a0df25cbc6f10c9d19e638d82e105c619e25c1c6fd0e722bec53142038206080a584c9ef02610436114810c87a30f445844b698e921512295c52b21692d9e06e811c96c32ccc5d74b5b863a2d6a41dc5bf10752d6e0f08d97252e0be40618d5e8b9f17442e785d518512cce3ad8bb0946f380451b41d58b820752597c5c303c2455c0db4b0f840e0a3a581d36304052b6e4648082871f0eec56d434f82d20e3a117c521216908761de854b069e149c292822f043a008a182c2ff06092b9e05681ec95b7042c2e381e1037a47f43e34acf822e0e6a0e8c5c7022e07443e392c9009a47ca545d361085529c691d880c93070f044c149c384da270c1344a6584da09a402089c3819a01aa16cc6f105b120e62e389c31bca042c0f087c70c06011c25f80eb107125364b1894c818f031c04947e18dfe1f82104d297041128be871853a92c703dc079896294430c641c58ffe83ab1a240ea49fd90ca0c920b8cb9f02e22e8a4f0c20d1c310c9e538832693472a2c3b18ba693071a2404582c2930312147224977812a4734021854a92eb387c2d649679846247c621496193ce0844510495f81fa27824a9c4031741252e0888e2c929306640f34945881e171249fc1131911248606d813090b70f84202434f90b60d3a0e8c11703a21bd42a348fd8b0203cc15f4879910a)))) (q (q (ReplayFast.packedGroup 6 0x2314390875b0fa60422157c67f05f9042604392d902121c9c2b387070e421404276872d117a23043fc88370c360abc428867f0c8211c42b69111062213f456a447195ae2f3423888b28c832e8456983110ad9186e58f922507f608343204567810e19fc96c823505fb2bd45a9833916d10abe5e2866b15b1021e701872121ea1d6c96c808717c61c9c29c82ae810f021c4ee42af8a022cca043c08725b20f3c11a4087a5b21c9c3908087055e0dd466b88ef15b214e428b856715a62fc427b82d6855f021c08482fd15be284c5e582af01ee1ffc42b8d5e85fb1c9c04387070e420bf42768b330e5a22f48f08e6c85fb4b6404387610e422afc30482fd0c3614045ef42fd8a022f42157cadf14264d145e540878e42021c1ba8abe810f4b6438387270e42258c59980870fe215c439688bd0ff20abc0768a0d05fa380a157c7211309021e3b085bf0e0e1de404380ed2592153428a83fb13cd021e3bc85bf0dfa1c1c45d8801010e2f6c56f8bfd0ae237fc1578b64810f182430f80870ee12006383888b110e20044608a3091771c1c3fb88bb1463469c396857115b1258e96c87610b7e1c1c393872112c64b242a6851507f628344f3c9e71c0528361888abe92c728340768963111620048d3850115c928362808bfc93cf182455d47798b7e1bf418887791bfe2b924b1c609230e0fec4b14985a34e2afa4b1c0ed0b7e151428a850115ca0c4452e91a6918b4ce411586f320ad22ce3fc8bfa8cd74d1450642fd8c12220c45991870a2a471a0b8c1f70765042611a92d903c2170c0b88109130905c617e81708a7315c454f42fd8e4219aa0b8c23502e20bf496c823502e21c9c29c8ced21e115b64288517221e32e445945398ada1c1c2808aa7152203b445e87f910a2469c29c8ad88adb23142b68ced10dd231653685db877620e2238c20d08e20fec910456d8a0228c44374171a5b21c1c39388c50a6615b4276872d117a220c428817109fa440c5a585da8adb231496c823503c215b44b18a788adb08d496c88c512c614cc0f087070e4e2a9c276872d117a220c42881711cf6279c8818b4b0ad9279e11a92d90e4e23144b18aa70e0e14cc276872d117a220c42884fd02e314cc4f391e902e1258e29987070e4e03b408489630a0213b439688bd11061fe48d38adf23d22b4a4b1c7070e4e2a444b188bc95231cb42b3932492c71fe48d38b2a918b4b642e1823503c21c9c4628963130b0efc54849638e4e08d496c88c50e0e2a9c4c287f112c613b42b88ba52205258e38388c5154e261439688bd11061fe44b18ba50f8e0fec8c3856d8ada2b7a4c2c1e11cf62adc2768c5f13092ade0f085c3078206f40428e7b1bca47cc3e34985930a2f2a553c5c303c23a240db81b309ee236c00b8136918b1c1c076810b02122b5c8d388010ec223145e8872d0a0213b2536c5c3154d279e5e58bdb175244445dd498597662b245d0497f8a46362c91e48c3a1e21944599485f8eb61c8455f8e03156e29f23f8cad914da2adc5ed457992fe15e44c24235a3be4b6411a858915c22cca3bcc31113cd1b3e94b90f488e710e4239466186661b3c396438390be19844bf4377822a040c6fb43278e7216dc3f84235969243dc878823507060c9c115922107f6001456688c30e4e0ddc3ad8f5709fa2c6c8e68f7486ef1c1c3908e6d14824c0c07983770ef214f2461c005159a08ac57a88c3012a1c9c3ad8caf1ee92b3659d8cf4846b1c8487a83270cfe0e0c11590570de608d2193c32721e1279e18a8acc864f380c4f387270e0e2d6c19392d909fa2fce3ad8bc293cf27744f38b5b86ee477a4f3c1351c061c9c383872d117a220c4f34b51971e44ea4f3d18707f62e3c96c4963979629ac7cb8ad6929b258c4a689e685bf0b7c12849ff8cfe434a11ac23513fd2cee11981db83b6083a570c50121e1230e7098cb111851e7e3418223060e0ef416286fd0b7e20646ff83d70f3e000a514c0b1265927f605b8a2892bf0c644af47b98fc62d6a33cc2df0cf117262e489fc8e230efc3dc47058e0a1c424fdc5b713f5154e3858552938b1b8459d492d816e24b21b9c3732355235606988d4803b007c00e472b8e7e2712208c60f0821155e037872a86cb0d945a84279803e09e2015c02b0aad0df637f837c945300cc68a4a25838e4cd24bdc46726e512a600c84a88923070c24844458282111234bc0c10d2d25ae060937e918f4c8462247a381a63b2a359cae1180d190e0a087a28adb1d845fe869d11d90f463ad8cae87071c841c983830e4e41ca1b4ca290af215b451242ff85fe16042be897a85ff25ac4bf42e58ec62fca15dc5f316190a163418818800b0aec00290f1077a3362002c2bb0dfe1acc14288c705760a1434482230d66001418c827d077a0b948788307058a022408e80dd1cb50b9615d82850d121acc39d83bd0a3d0a1615d82230d66001418c827d0dfe0bfc17281010c864d1c39d83d1050a42d217fc2bb04461acc00283bd21e21a0c183836905890b0e16282c305fe0a425f6cc6b0936049463646b3982e1acc15d4ba788020ffc4ce46b3877a088c8788683060e1ecc92482c485770aec390822b244a43d215dc2bb21e21acc18b871b06fe092c1b791791b22092c1ec918b0d564f146688cbb04d10aee15d90f125b20f3c28084fd16661c9c21387211cda) (q (ReplayFast.packedGroup 6 0x2a4428082f9171e2d84185806b05be008422a884881e72adc079850115c903ce08491c1156e1d2c111913b01e60c74115828e863b4a44147c4fd084d03ce08483b7077e0ef455b91c1044644ec0438ab107ae27fc5b0828f063a480c27e80f3067f141c89840f3810e2ac41eb897f1f42416c1a689c51cda0cfc07989f4863b27fc8e084fd027f25fc4c58edd20b604fc7d0428f93fe0ef41db91c1077e0d1c18590030c8e0a3c1388ca109fa25fc4af8a7a84472b94111831d0e25088e57281090e9a088c5c79346867f256c4e6899f07fe257a18ec1090e820cfc0258105045e4d1a18dc1192661074618d81d115110c6e83d8edd08ca41f217cc74b0686399a128c11127d1088e1e2854a83a311ac22e8ede82272e4413b8ab482131bfc0848a910b862adc0898dff19fe140418c881b060602b410c87b914da2a9a089ca91156e13f45488ab70a022a440848ab7022608ac11187b905f242bc39b83d7010e2ac40e8825085f32a4455b850115222adc27e8a9122d6044c1158b610212170c55b80871562372c11190af045208341eb87b9084e25fc81b86a305f20d2c0768101063619f44bf8b7d1176222442b853b0a7a14642bf89bc8637395c37f852a85f308a411185c30dea1ba418e83410f7606148ee411382122a4455b85c30dfe021c1eb83490dde0be47c286e910d22ac408987b9132e4a5c37a8b0f0a0209462138b6113a2201a089c1091522170c55b83490dde3e1437486ff05f21bd43dc87bb146214041a486f506361bcc1a88113132e109c12883f9089a24fa4afd037200e0a647aa425185be270c1288a6c8f77358c2f1893f07de15821edc0b107b51cce6538ca50d3232b2351cca70f762dfa1fcc3f9127d14fe00d80210b4e1272084c1090a7e2cec3f08ab682132cec56a8b3b14ba14fc5108b4b012a257c00f8109107e1a8c1f78737151a021c5d78087084e25fc3998b1b96ca3d82546c3191ac62a32439c6630cd2326a351ca5d0a7e41040a7853f14ba257c010831914422adc59d88730d4613d45a6826e90e721cc32a824919fd2b363ad8bae90e71aac67f453f90e6088c29f88731ffe1bbc89d81d510e6088c56690f4873b002c1ce86ad21292c069e882bc92ff2c0458d8c9e90e72adc39b8873045625fa439cab7152213f452e8b4b152221cc55b850116c2109c04a83d7010e2df45588b0116ca3d5255ece0317fd292e334865d16023d5463c8abd00ee292a5bec08717fd2d969838a7b16bf01dc5e04b5d8eba2ff25adcb5f17a921ce0888872969708a48a942df84e20b7c1364b3b94ba49a489d4807a0fa201c81c48bb960239e48738ce8900f22ec580880716370ff42008c7296030ffc2008c5a95cb470489d41d383a62fda56fca9115ab1cdc59a4ad3a1562e7a566c3070d064bd255bc73721e92a9e1378cd10d4529768bb8a5c953f1ce4637487390e60d2a54ccc3f18d52a4639b913a84a302b41284987a71a197459f4973939a261c4b94a8d82fe396a4fac9f514312a2677084612101052e0a3814b1fcd271e3b18581138d29e618a82770d320e7a1aacbc10eb60d522e6d0b90b5d10f621e89d8866330ac1988b010b9a32f2536d13100d600f41a8452b8a5624fa175c2eb07b9297673a812e946304bc00f849e940303544c4492f8d9213fc2778a00909337844978ee51091285e959857f0b1228b2471c8e3153615fc4ad4a13803e10b2506c5450e9218ba504cdf720ad279e84e90a30cea410a3ffc1f718c91c1e3ff8706930b261431b863920d526168108635205525fe33f8c9092f3012c21649638c9245224a9cffd1e7a0a6480b48c1896223fa45dcca707fa31ea08ec01f003604722e8c71b12f10f5626c83d48b9f023c05693da8abb173c2e8855d187522ce014802700011ffe62687fe90bf02f40ee4849925e3ba241bc41f0a11201e5be8277153120062008a5323d11ffe6248c548f7709dc54d477b804e1e6a3bcc349069601248704731880233247e34707989e3142316c4190c591b466fb8a89125519ae3988b8e8c3f148c4bf83e90b65186e74c8587a14e34ba2bcc683060e092c3dd82c4887715e42c385811791021e0438b48855f220c428861f0da214ea043c08721ed08d696c84fd21e1021e8788b2321e2021c96c8235055e1ee430d8d510e4e231421d461b8b6e178c5ae85b72252358c2f1852902f63c7c30188f70f3a4102157d0f1010e4b64335877b0c361c1c39387210ef20abc3ad8e6d0fa62ba45b58caf260e2f0c18893450a3212143fe87f710921dc4255880711710abe393823525b2186c15787798e421d6c3e9885e8cd74b6404382350e4e1c842808309225e1d6c3bc461b8e4243d43938235010e4b6430d866b0e4208cc3f8c501061119ae390866b21ea1c843ad8779064e10ee3ad87211cda30047ab8bc316d649142018519090a2204444843b2242212c50491da8cd71c843ad87790ec21fc4572869517a219ac50b8f4911151fc6390875b0ef214045998e6d15d21f4c6008f570afa1004546477b8b6e358c2f1828316b91de60f085c30c0639b46008bc30b96178c3bd8b6a8cd72f445fe9245177d19061ff89528c374b640438721171e43d441d8cf30d0648dc2df86fd002a20642b6cdff0acf0f5c00144718e72498a17ec38b1c5104261c5822b1035021e8788087046a) (ReplayFast.packedGroup 6 0x44ea1acc2ab000a05cc02e836d0e3a09f418b86ff226a38643a08219045629145ff8c8506b23a74913856f087d0d1e02e831704460d1c3bc411d86da05cc8b5817300ba0db4095800507160aac213844b02e6017413e84952772047424f843e892b05cc1b6916b02e6017413e8e1905560e2c002849521e90e2e0b9805d06da04ac0b9805d06da1c74155822b062e0d3465a874107910aae1b68173040a0aaa1b6c17300ba370c295817300ba09f400282ab071608ac1b6456f91b239b21b6c0ed06d90e2e00282ab02e6017413e852b01da0e2c1b6c36d0a734fcc87a437ba0ca3bac7b2837b101233ba1b6cbff06da39b429c8a7f145d0e2e0b9805d1a2e1d2c295838b01b60b421c5c17300ba345c3a582ab0a5643d41c589fe855714ac08c82ab043215bc569913a8adf0014155822b17fe05cc02e827d041a0db429ec3c51102225c29ccc0722862dac5e0848506374c545638dcc855743d49f9817300ba14ac1558d170e9a14e4121831a8a7314ac088811902e6270a1b6cbff17820ffc5d742ab82e6017468b87410a56041408c90f514122d8c3a6831702220aac1b689c28a5705cc02e8dc302e6017413e8e190456001487a841727e612565228427089644ec51a843e889725fc4b3443fa2862dac5e0848516ca3d7a20ec173156d105e0b9831500b90fe63a58df70c5d0d2637386e90dca0d243a5874d0c5e31648ec92f087a70f144448e6d10ae443c5f04113822633721e4ccb50e961bfc50590d2878b188c873860719d10ef685585bf173e2c0a1cfcc9f0af633521cccb63123a185a1c6c74d0c050016002827d027d0d0e06d8022800b001409f8cb50e96434c0028343118a43c21c5c04b17010d0e002822b027e0dfc70c804b062e34e48708005045604fc1bf8e19009604146fb872120ae43d21a0c5430e9d001600290f102e604fc1a183b706821c7447383d30f920d0409f81730686410440d83b7062e22ac878838d02c203b41068c1b07150e361db871d11ce0f4c5558082868304fc18b8343076e05cc40d8219208222ac06e8229004643c437f83410d021f8482287ff0b7612542ce89350b590d060b9813f06860c5c1db881b208222ac0b080ed041a306c1a0933707171c849838e030eb6450c65791a110f206521c4d14506dd0d6637f91351c321d046428d1a868743c45918342862b0f1418a4357a2f2000a1a5c75b14b50d0e09f817306864cdc60d90f10e4244ec701875b228632bc2808c8111722f0c53e8bb1270a0ffc44587550fd611fc193829d18d627821a1c13f06961f8c1cd80ed068609de3ad82768687306c1a1435193524bfc6b1434b827e0d0460d812b0e424c1c701875b1cda22e45e188fd13190d0e3908e030eb639b445c82bf17850d0609f8c1b0e42305c5998e030eb60cf673691430a722f8a193c7210eb62dac8a184851785074628d81d0863b4b1c9e24223862e34e41114315a65e44d2155c10502321bfc011891d0635088e18b836f1c32206c8c5822284ef26342c08bd484474b1c13341db862e33dc12388ce83a305a42cf417386fe04fe111813f0456076c82b86eb249a05cc0e88cf4844701741c6817303b604fc11590570c0a49340438ab114f6301c6068b47182a29e45b6413f80ba05cc09f838d028504fe111817303b601741c5838d010e262c5ff8b4716da0c5409f8f7b064e1e7c280827317d62f4c5b083990afe0aaa09fc05d071a021c5ff8a7b168e05cc5b68315182a1c3411183d703b60dc437f8c0d027e182413b880d101e0e7c40288a3113a1a3434c835906ae14546e68c0717c208e423f83890caa1c6400184fd0d22112c5878bc1084e190481b430b971e39b217ccc3f1995074e4c581d314310a3e349826a84a316fc7338c2f13c505ce18c83b700ba0e2c0b9422380ba0e3489d41db80ba0e3487a41d18456105c37f83bd0d0e076c8be93b7043e107437886e50586173c5804173a05a396a09fc087181a2d1c53d817316d90426182826a81e7151c70d86e722c5017656f805d156e23141118109076e0efc1de8ab701e62a4439b814316c20f5c27e8427027e480c043897f16fa292c83f413f884e2d843a581d1027e1364283876c844704241db83d7156e01740798a910e6e050c0438b610e9613f44bf842720fa41fc2378edd00ce13d44e74143810e2ac2079c05d022204243a683c880bb1cdc55b8cab156e094402e80f30d26050c21391d904560b7a0a1c73700ba04243a58ab701e6050c3498b6305be1bfc3a09363067a3a74111913b23461c7a0a1c22b15ea0be202ec73700b904fe364881d0d5d017655b93f3156e27fc39b828f044603cc55b8109076e0ef41df913b09fa2d8402e83d7027e480c18e8a4b0616416c7d0907d028625ca18ed20316c20f5c844907f1f4a41847ad88e3142e14d40a18077133904fe5b0805d07ae021c09f430b92fe21cc331856e80bb261c5ad8b3f08020172147c22302121d342a64223956e088c128c73727e5088e39b8109077e088c3a58ab701e60d1c02582f9051e0944084874b156e03cc1a3822300960be489d84fd16c60b7a02ed38d1562017459f927516ae162421f8b4885f32d4c185806b05bd0a3e08e897884472adc548850102120d1c55b8223007a0c2c035422382120d1c1df82230c8e03cc16f422382120d1c55b80f30232))) (q (ReplayFast.packedGroup 6 0x145314165838e05921c5c7190a5900ae236802a8713148447b437f8eb603ba1bed21303790dee201862486931d84437910f17bd07460e8922521e1049e0938df683a31c840e8913a864f0e3c41c41d18e4243d40e882778e421fc20e8d0f125b209dc00285bf03a219fc11983c30691074600281d104ee48841bd85bf0df637fc2098c9d17361ca419383d11ed50d2e11983c28577010c15d41d18e4243d4390913b03a209dc69b8087000a0d1c1a5437b884a0dfc50441d18e4244ec3ad837b04ee1c9c1be9221134a1cb445e886b0e420e241938b6b1eae2f8c0e88b6e8713104c5f68e2c86fb1d6c9108bc304ee16fc37d8dff0e4e0dec4d2872d117a21141fd837d064e0f44255437d84ee10942df837d14110dfe2dc837d82f6187a1bdc277010e0014390834722750dde29085b4868f04ac1a342ff8f022ba213bc377000a1c9c17f8277069b1c84605427784ee0d3217fc377000a1c8460582ff000a0ddc393843b06f50bfe1bb80050e42302c00283770e4e140417f80f78e422afc73680f71ead0dee3908b19148203dc73643778e4244ec570872121ea4884390913b21e2021c37d90570dd61bcc3728d2b00820e141b7cc3904e10db63788377273d0d7e21284130da10d666658e2d1bc60fa45f6434d8eb61c841a64351a7ae4d2c2d7434d8ec2367c65480f7149d0d2637d930f0c550d1e8d18a2b063b04b408d431b82c24bda18ac4dd05e10c0633f86fb15061bac82b40f781ee1b348aa872c819b033416242fda3ce4c42160c7e919dd0aee5808363015a0a42158c9ad184a16044cd42af8afa4582155c5b70b5d08f61e38169047909f648e822a84171bdc10590aa84732f04606848517d508ae8798d48837706ec8ee4229808a0ac2111c0770433121452841db8a322f4a0b9c683015a0c041738c8f09820b0209fc871216104666fb840c821b28fc51685631465017627b90c2800b0174002873b076e0c6409f827d06fe44d468b80db043208a45f2813106fa1f8c2ce87fe820b325c2018c68800b04fc082800500ba0c5c38c837f04960dbc8bc812d17ca088c08c822e820b01740028719027e0c5c1bf824b06de45e45f28e18800b01748e0805d02e60414002813f062e1c6c125836f07b20bbc0ed810d024e32fa0edc3170e360dbc098935b06be14c43a685cc800b0174002813f062e1c6c12585d1021a049c1ec90a705de193a002c10502e60174002813f0bda0cc418b871b04960dbc0989157003e036c07383d918e202c417787df062a07c44f38c0c820b05cc02e86ff027e0c5c38d824b06de45e408281db0456043409382230432167430d422b83b616dc02e813f0e360c5c0b9824b06de45e437f8b0906be4d6c54b874b231624bc87a41db820a017409f871b062e05cc125836f22f21bfc0ed810d024e088c1ec8d1b214e0bbc69f865683b7017409f871b062e05cc125836f02620d7c388874d07b202c415d4105879e04fc02e871b062e05cc125836f22f24cf437f8b090262248430a801717d20ef2080c0470585017609f91ef00b903f665590f480bb43d4655805c812b46fc62b405d82e603f40b9805d020a0c647ff809520820404475808303b62f6487a410582e6017473281048227095c1c4806a820b44ec37f800502e6017413e8317012a0efc65a87e3159e0e6c0768d17041a08648578b350896041408983512275044e29e8bfe820b109c4e8844b20761a8c0898a53078902560b98095076e0c6440d90411ffe08a402e8239115604140958b66820b025439d817300ba08e438e86ff0632206c10c822b190a3a7408285b91a4508e60b9805d0472099e8f7913a847302540b990410472017420e850709ea0c74059423982e60254820883f1241047673290f4820b02540b9881b04320c647ff9041076e1ffa04ac173012a03f68f7805c812b14e40b9805d23de05cc08e809501fa44ec092912881fb1bfc02e8317135214a439c91351c321d3410c822b190a4bfc5854095800a04740b9805d04fa04140868095069a0bf4225834901fa08e41068219215e0c6c133859d19cd099e2258d9307a6237211cc105069203f4002834d02e6017408e82fd04fa043418b86ff0656345c3a68267048608e46c08a970b4d08e61008247048608e43a6844b084e0e74076809506a61b9c62c847f26a6008c1ac84970d6e0aac12d8c368557112c213813906f61ccc1558c0722861a641a342ab855e22346039143178218f4155426782e6017468b874d000a0474082834d05fa112c213839d0692088c3738c591b024b1c2d7826709c22d321a4c00502e6017413e811d020a0d3417e844b021a025489a8e190e9a083410c90af063616746c085b2863711fc9a98359078a220444b8c070636450a17ec10d0e720c5c37f822b196a0bf407e83f9069234aa1a6c94b02390416002817300ba09f408289d1069a109c225836d27722c6a1b6c10502e6017413e8005069a112c21389d11c32291458d434d820a047439c817300ba0c5c1158cb5069a1d2c819862f0dca0f22082c11d082e041454c435998e6290c55a8cb719b6044c621807708723d0a1a3cce50cba315a155c93918ad041608c8105023a05cc02e822b196a2fb420983f8823b05cc02e836d055647bc08e42ab8256017208ec17300ba0db438e82ab06b20d1c123811d0a06) (q (ReplayFast.packedGroup 6 0x4ac13383290a02099c19480c70e420d7419687f1271213f45cd8c1b06df1d6c6048b33195e2f8c21c8f6886bb031c032c0651c050d362df8b692156104c2a24329a1e2031a17ec34d018d0b4688883fd05f904763ec81f72591031e133811d0a020f3c08e82d104ce47bc184834709fa04ac06342d1879e047433f8329065a0d741684329823a099c28083cf023a107413391ef09fa2f8433f8329061239b45cd8a7b175e2f049838c07155e0dba0cbcbaf14f62abc50c8bc107fa065a063c97d14f60dc41bc811f13e2031a20ec3cf04ce0dc43168e65023a0cb433f832917c218b427e867f16a62bd419c8b691896301c21c8a7b1316312c2b9897d06120de45cd80771ecd04761b8811c882f176c21d43cf80ca47bc5ff40c780ee000490180c7148a09c21b7c43900ee0ff400086a71eb90d7600f86fb0e3613cc718860d09360d5c4f7433d8cfe2d4c211841100450cbe0968cb2865b1c6c58f824b18510ca61ae8ac50c510a8e37a8321064630bc2a382a302350be615182f3822a106c9cf41598de22c22032c0650e2e3db2032c2f900ca00140ac82f317a644ec4dc90f5181a0ca46038699065a2fac20b851913721c24304865d080242ec55d832f157d0cb66b1850108fe312c32e84011c890ca6032800502b2303489d82f317a60be487a824b14de113c1948beb082e00141b88401157e262c2bf8667041a0844134830714f50ca66b184fd09350be60ac800500ca2f841948c070e1e181c87a82f317a6145c89d8abf131623cc4278771065a140417c432980ca00140ac90f505e62f4c5f0851722760dc44dc870b06522fac2ea8abf131625542aa88f28653092c38d8b0506521aa435583d90a0e30ca194c5b70e3613f4327935b152d0bce89d815900ca0dc41798c0d0cd62fac87a833d0a02056400289b900ca301c34c8b8f07f6312c32e898106510cf651591a30a421c7437e824b01b634d42278a6f067a2f1c49e42f386de01940ac913b079e0bca20bc50118950f3e0ac831f0e761c6c9de89210de24b221b7d13b02b201941b782f397c2001460390f505e60ca627e897c85e700142808c4b06520ffc179857313150dbe1b88159227643d4125871b160a0f64170850119a10d265bb842b0a910566133815924de2cd20acc12b00ca49bc5d7806502b20d2420e926f000a10046038abf17c20be4303832d0aca14da1a4c36f06e20d2434183070d924f7435486ab079d0dbe032815904ce105c1a442f9980e2f841b782f9159910769378e6c882f49bc002812b09fa2afc30c844b17a6450c5f08a7b0422439c44488571f8e2eba1b7cc57197a33c417cc65d0e6105c640b9113098d05660b8834909fa0dc40b883490a022e942df86fd0c3204ac0ac8dff05f213d41b7824708e50dbe183841704de018c21f8d7e82b305c41a485bf06e204ac20e824702b2148c27a847282b30dc40b88349083a091c30c85bf000a4b2473383d106de05646ea44738be63edc059441d8c3204ac002841d087e11cc73383d104d911ce2df8523029a2eda21fcba5000a2a1220ec619000a16fc964854d0a4a0f445eb842a869349bc87a41f9840e2c0204ac09519e105c6937913a80cb00141a6812b00c9021638092ea80cb08d4002817125b2019460d8729010a1404437859b080607e2042c171183602120fccb2b11da0d24911928682e3001496c80650c320dc420e843b01ee2b8421d85bf07a2399c2a68de30dea149408781f903f62ef40b88a85149110ee2df81e10216310445b441da5b22b8403292d90bb603dc2df861907a215346f1814d0c062c9c8784065800a019220bc243042e09a219eca6504da270c01e8b8a80cb1c84605806521e21a0c183824b06e209bc96c86c90d5613d41e7406582564b648788c1b0c32140427e8065174a318c2138e77057e2cca032d2d921e213f42808c1b067a13b4032433da5b243c418384fd01ee089410b868309ea1b241b886b7278a053c6bf42bf88020ffc5d940858e421d6c19e8b3280cb1c843ad82bf1785013e042822500ca106c08a804e854731d49d64203842e089410182a2881b271c64c43f98e4200143e942af88020aba1e8cb63268103de0e880f71c050f1e00a83c285770aec16142b78baa4fd207bcbf325b21d6c07b8087078e0fe4394812b0e4243d428081d107a216fc60d8b33056e1c6c12586130ca60b6412842b797c6302415b8328878f0fe43ad80f706e2021c60d87210e52103412583c71666001473682ff1002450a206c005010e306c39082bf9cda302430382ff057d0fe63ad80f70e4200144dc43d3880614ea07bc0f717e50f3e03380b281ef001404383cf18361c843ad80f70dfa28f487a913b1eae16fc6ff8a7d07a23bbc94380ed1112212c716931116d612148a143d18e420ffc29c8b3281ef021c60d875b01ed0f3e0438a3d07a2306c390875b16de303c18992ed14fa43d489d86830a020f3c5998753068e01841ff8c0917c6269452d847287a3306c3ad8b6f14362f54607924523623e4a1e7c75b0e4243d489d88190a0200543a98b3314b62f8c60483ff05e60ca207bc72117aa43d489d80f7079314042be8b3286eb2b641ba8b38878f01a413643c580d2033c28643bf8a8e30bc2a2936302350ef62dc861e876f19fc72f439d8a9e1c121cdc525128905260a48b1e871f) (ReplayFast.packedGroup 6 0x4445b98c7d204e4084299805d204a11742a885df17460e247ee41118376407c275902307c604f4299805d019e116c298811102160d8c79e8033094a1014414878715022a147644531837613ac811857b1bc614c22bdc45b203e0f8c299805d0a9e348c0d88f3d006612942028821105246543c3930b1502408423c8ec88a6301742f68991204d13ae09e81bb1bc623ea0ddce01037510562a785510a6106ee0dd847b1d92116c09e80cf131240848128543009614cc8118415204e136c28784eb0a3f153c49a44eb80ba379c6f4930b06fe20d479e878711b605dc67d9018882b0f9402e85510bbe0dfc7ee83671e790e6e4eb8590837704f406789890a16137481487370caa26143938c06827b379c6f4839b027a408426c81bb082a012c2a084bd083e43449b890f90a3e00541c7826d0d2603fc13487af197d06ee2e28de30dce148443490fb204e08d4198413d87364094299805d03763f742bd901f0b8a378c22e83e10a42177c09e902709d617aa2bdc1bb1fba4094299805d097e12bc79e902307ca12c4764846506fe177c2a78531926a409a258c14f0d250dfe232824084f3118c81441bb829a06ea120c6bd150106ee06781ee827b2dd4810845d174615442f6902680bb033c09c813d1fba07bc0028de9027a3f741208ec9204a05047ca83f50f321c7402e80cf0272036c0f381a71bce436413c8187129244a42ff90271f8a06ec79e8027016e48e4660901f0962408c1bf90c284f318042ff8b8f0a4212f451485610fe63e14128405d827a3f741208ec9204a05047ca879901b6033c2bf84f10af601740cc8c3302f901762989019027a3f741208ec90afe13c4067857b2142405c16485ff204e17d481281411f2a0fd42a7879903763cf405b80510272379c6f48fc522520594811827900b915ee09e8fdd0afe17fc81384f70bea14c480c82411d9240940a08f9507ea153c3cc80db03763cf405b8051027240743c98bbd179e0b342bd457f819e04e409e81ef1fb914c609e8fdd019e14c427b84f1241e244409e8fdd0bfe409c2fa82411d9240940a08f9507ea153c3cc80db03763cf405b8051027240743c98bbd179e0b4c2bdc57b0556436c7e28165204514c609e8fdd027224ca120c1390d2604f47ee857f0c02162c120854d007a00142d342418b1604f47ee857f0bfe409c81281390d26407c298845b08f2140439b902920420f84530882d1046001409c811f1f2a0904204866513e114c62c590250272033c9f4806b1f2a005c00285310b1204c48b589f08b1704f47ee857f02721a4c80f80cf0b3e3e54507858b00d6005c00d8131025e45ac2da90c909b2078c33c8a728b6b409429a90eb2041162e81281390d26407c2cf8f950a6a15fc09e8fdd0bfe409c2fa845b08f240a4810855114c220c443387250b15167e0c3813d1fba15fc2ff90270c02409409c8693203e4fa40cc847909ee00147e29021038e29842da882d26ae48e48cd80d72742430c2cf816e8b9b036c9ab45b5827a3f7499983f48b4f047c08d80e10a8915fe09e8a751fb90ad6114826c837706ec09e8fdd0afe066c0d281ab035a04e47d441bb827a3f742bf81a51f2a06ac0d6819b1bce37a43ba90d9204a06ec0a08ec900760ad4134457f827a3f742bf813d1fba04e49248d8909ee43922cfc597204515fe2bf8d091f29166e488826e8aff15fc7644555819e079a09ec5551f2a04f4812455582721554764869301b604e42aa8ec9007a001408d9357266624822c9c005023d048600281208aff050481240d5831e03522bdd025027205048168f95063e357206ac0d51f2907de0c5859503ee3f122b7c5512049158e812846f205103560c3818b27823f12067c0cf01aa09ba2aac147204914f61d590168a6f35ec6bc874e8a6325344c78a1d01e22bb2296c6eb276d14ae0e0887e843b171c08b821c8a534bcc3a7432986520c22292c0bd158113ce03288ee89831544260437580ca0dd45f044ed808e1a4c23d84bf143e47f407d810b084e37dc9db44c188ba298441888670b2512c61f184a5088612ae5dc807a893f1a0c4094497800a2afa24ac72118360e4a243c07119c510ce219848704b609844c290052052232c83c44879db618d476c447381b2165c512443d8b8e1a82206c51b0baa347a1b4c9f7239d0ac64db8b8f056104361b4810c87b3103421e41fd83fa1daa165c4d10595031606284b8837b06f40dc80dd26ad093e39380870e36093a080c04d0201093e2e3824f0a8a11cc043428d81060a32127c087049e0f64239c65105b10f6630c86fd010e2384125932307b2171c61743d987ce10ac69784770fa1093e04388e104961bf412784732646193c20a8421081e139c5c982d9160e34bc1ec93a888e7171427c82d8889f3b5c2cb8eba887f2d7c983443b80ca2aa2211c0650d650de61bc845f08da3b0a20ec1fb000a08da15cc04511b64eac15c90d687fb30c457b42cb817e0b2c4bd43cf8ab63a220ddc7ab03750dfe258848686f33fac2338ec086db005c50940ad815a33320acc6e702b10d7681084d1204d0196002806485a32ebc5e98bc114322f8453d823905a10ca620c836d0c510c061bf89f085fb093492340c799d6323a032c0c713aa0c1c17e8065044e08cc40881d080cb019417ec9d5018e099c1e7822704260c0411940c785fa))))) (q (q (q (ReplayFast.packedGroup 6 0x53c764802d017a016c3bf878310461f0c42d893709460d9a019c039001a033c6f480d500663cf48a580db022307549f6403381aa003427b80fb09fa409480f845d0072017496380331d92408c05b84cb1b1e18cc09e40d5a04a03ec80f845d0072017406783631e7a035481184a5258e3b244fe8a8106fe1df42a7881f07ea2a3c0fb8fdc81ab033c01c83631e7a00ce81280fb203e117401c800d00ba4b1c7648a810efa465453090270bfe4a7c7ee80d5006503ee00680fb0b6e048c81081250221048e00680fb0b82150c3a68749009600e41f380db085e3a2c0918c90824b03ec2a181b10072033c07d84c51e7a4094006805d06fe15442fe902681f7409401c800d0bea017406780fb2042015450f8f3d00da380481184cb029212c47648a81016e0dfc3be87830a9e15443e1902709b617fc7ee92d1126e3f1409280b318660b1c295901c829303ec81082792049048e1108122821b001401a40fb81f63b2423b804b019e460207dc10d1e7a036c025803900ba379c6f4805726e2434438c80fb0a8205242518cd305820a4c1c7826c8293036c01c847501f6150486893710e32136402580cf1bd2237c28681491f09043601c8a1e81bf287c79e4039821a407c06f8f3d034a3f740cf8fc5037e00340c385f500ba00e4764802d017a07643e0917100b603ae23590248073037c79e8043019e00e423c91808073037c79e8043001a033c810803909ee460201cc10d203e0f84812845d01be3cf40d28fdd033e3f140df81af0086061c006805d019e379c6f480910072234486b902701d6177a01cc2930bea01746f38de9203203040ec87c123d61f2c53090270572435c7fe82ad0072405c81481f50429043606f8f3d034a3f740cf8fc5037e010c0c3800d019e12fc1b2810d09da3b22086d0210bea017405e81d90f821f0c8b8810d1ffa4e040acc465204904368fe84bf1bce37a48c882a90572406480b835d15d5037e0b28fc5034205647ee810d1d92037c80f804b001a409405b81870bea017406781a706ca40842328a810efe1e0c3c587c303b24b140e09027203a136c8508cc706d7405c496901886cb11d49b884d922d6237c184850c834f009c05b8de71bd2128c25e807b21ae1e3c81387c3258905960ac8fdd021a3b2400685f500ba24dc3e091710ac62a020acc10d1d92037c80f800d03323f141fa854f225202dc02885f500ba17fc8629027204a408c1bf816520420b1c26c81e282234314811410d81be12c480f40df801a17d402e80df016e02e47648fdd0bfe2ae4812902708f240a481087270981037e81283fb001a170c0c38de71bd2037c0198ec9007a053c5c78d4102b21512019cfc5006600342fa805d08d606a44fe8a810946408c3c184d70f8624dc7ee85ff0f320fd438e8c032252436c2b040df87f6061c00681991fba037c810845d07c2043425184a5204604447648453204e16a447d4111807a053c5c7935a821b00cc02e81a90d3e3b24075c5330079037e0cc8fdd01b600cc0c3800d0bea01740678de71bd2037c251807b0f1e1f0c0ec81c30382409c80e855b09ca0f3c490836506d630cc0838d831a7e03ac2c340df83323f740198187001a17d402e80cf01be01ec3c4878f103e1f0c0ec80a703860704813901d09ca48748508b892046472c24640df894a3c7c811400d80ba044406f845b021a407c0068389030e069c25184b51e7a00cc0d481b1807a3b220d4ca81016e34420d3c00d071204440d88fdd0352069c01e84d7019e143c6f48de7255d06c6086901f0222037c0068389036215ec01e847c8af73cf40c3845b00ba11e48128ec91502114c3c190270f8648747e285fb126d06c61c4800d09ae06c21c4c3891d9204442c9806901bd0e2606d81110712147e00292cc8713015c136400d801a3cf40888389022200f408680df08fa13640068f3d0363010c49481b11bce37a45b8438981b600149f6400da052044401e810d01be11f4764901f20460f8c22d805d150202dc252877d230a49e440f82930c3218747fe8049083a405c14b800d203240ac120c2e30f9906ee16380b282433b2402e805e821b012c08880cf021a12bc1f484d70a1e404c217410d8222037c0908fdd08ea408423d8ec9204a116c02e9023021a06ec0c3819f07123cf4813851f048106ee02e8a1f1e7a1054120410da046044406f81211fba11d4810847b1d92409422d805d1f8a15ec50f8f3d0482062c2a781bb021915ee067811101be04847ee8fc5037e11d48109023099611ec76480bd204a116c02e81870712409c26d80b3058e15ec5da43898aa20e24962412181b6012c0a681208af7153c2f8403d81b600f40a7812086cf0d8c79e40df86ce037c2b5d0250a63407c275c46920510d9e4d1916b204a04441b340df8222037c8128d9306cf49a42b541bb9cca4b4206fc54f01be408481281bb1d920d9c02e84bf095e3cf41bf902286cf037c8108465022201740678ee707d2408c1bf930b1e7a20c41b38db30f863f740c392c518fa409a0ddc04b019e06ec0354389a3064c2a0ddc111204a49a44d8413d8e0e1ab481540df8222037c06d80fb800a3a2a06fc1110096276c1f38de71bd204f407d862701be136487c40fb819e03ec801826c827b044402589db07ce10a43428c891a4d0446067813d0376407c275902307c6) (q (ReplayFast.packedGroup 6 0x436047801b093502960188f3d014a409c25a84d7204a066c7ee849b0bee00347ca805d07be0fa41f7901f204214d422e85510bc102962d4823a8063003403a80311fba0294813810d1f8a16a494f91570776365c95e410d80623f740068f95031e409406c81bf016e1e943378125203e1efc862919b10c502de3e0819e806340940068f9500ba00c476480b7027a40842328a8102b63f140c68445034e043480f415b80623b2402e9025027a40842328a810f06219c23f815b204e00347ca85a9218a123c80f854f0a6a35b209ec47f0062056c8138ec9204a04f47e285ff257904f605b800d1f2a063422281b1203d00c609e8479006104f6810813d204a00347ca805d019e054c0358017008204c480f8e2127cd04f68109025001a3e5402e845b027a407c814853502a605b4813855114c220b4418917310ce24c42c88fc5183640b20b6c15311a900c60a99025001a3e5402e80cf1bce37a440b8e4d00d644c42ac80411ffa001491587350a92407c2c28535131e25944d38ba7042212cc4ab803121b1029623f815b001a3e54017902500ba02e40e1818f0bee2e540ec84a3027a1f0480f91eb0149056e76480b700b102ee05d8fdd019e379c6f484b502b611e476480bf056a40620adc4b521b60fbc26f88171396142c9428a9f128200545cd40bb817227cc79e4059a04640940068f951d9200a402e80cf09ae01640ad850b08b6016c3be91951c0202ec812415b801a3e54014805d019e128c25a84af1e7a407c23581a9030e063c0f68fdc80b340940068f951d92016427b84af270e407c235853517410166812800d1f2a3b24014805d00b21df48ca8e010177407c052ca611e3e4082040c00d1f2a00a402e84d709b2408c81084650aa21af402d407f88de409203cc07f00f240a203fcffd0536406403a8953019e02ec16e807f0d8e13f4040826d14ca2e940208b81084d01fe16e8d4a80f300347ca802f00223ff48158079203201d403f80a5017711ec13640a592a60b7414980cf061a0b741498ffd0d8e0a34040c293000a47544b0407f801a3e5401780111ffa40ac03c901900fe01744568ec908f600347ca802f00223ff481580792032033c1ea850902b640844c284a320464dbc6d7808080ff01744568ec908f60c1c533407985360b3c35d8902802300347ca802f1bd201340088ec908f6098480c807920560b3c35d8903175a0a4c14b8c37185a405c7c2841c80f300447648261203202ec0068f95005e033c26e807f0f1201e414b88e9202d01fe26e80111d920984349847b019e029403f822702da144428580e3067905b626e9019019e02cc2fa82e905de405c80e829713be25ac0f08fdc80ff137423d80cf036605b421384bd00fd05b6067847b036600340b641b38976142c2df842680ff11ec0068de71bd21d3c03f816d9c364dc45d190210ade4a4c813407f800a11ec026842700fe10b4010934110ca0f040be40a5839e13740088ec904c2406405d847b001a3e540178fc501b206cc149821700f21e440fa87f50d720bec05282c902da405c1ca931f05e106ce0068f951f8a46540088ec904c2406405d800508f60134017807500ba06cc251807b0f1a1e9444889310a6607d40eb87d683eb1afc5d641d78c321ae43938672836700140ff84dd0d2611ec026800d019e0f141e8850b0cfe086c1a68e1f08524f8c1f3902327ae4084985854f0ade409c24781b3140d00460068f95005e017402b81a91502128c3be877f232a45cc9049019009a00347ca805d03ae40ac0fa88df20420e9c1ef801125424fba0fad02b0c4e380481181f5204211d41f384d910f643420fac3e5074d075e0678f8283ab0fa495490da836312bc78f41a7801a3e540c680d90efa1dfc0e7878b02de00347ca818d019e071c0e29027203a1384850891106d504960068f950312036402e9025024a2a9476481a1827a407a0cfc0cf2366135c0068f950f5a1e5c0cf9019241e0b84352419f801a3e5406c81bf0f5a05bc2ca80cf23660594815805d0182076481285f5218a407c0068f9501b2135c02e8aa50bee1e8481391950bd643ec2a7902109a649520b2c05d05c6052607d9018827b0fa4020847b255904960068f95017a4b142229027203e4b9c86290210b2a1194336410d8b2a431207dc0c103ad03860068f9501b2134402e8551144a1654862901f0073298498e8aa4806712e407b400d8066408407d901f001a379c6f484d9021a00e42df8b8f0a8a1b9c37a94110c963b2422d802d024100e606d80fb203e409401c92c71d9211ac070410d8066408426c80db01f600e40068de71bd20494086845121f22e3c2ac92c702790436019902101f600e400683f11cce0432092c77f104600cc81080fb203e00e400680cf08b611e427b85011d920d8c8148737005a3cf409283df07de111c81184a518ee101a092c033204211e406d8de71bd2049437a86e9027b24f41364125806640840678039001a13dc1b18f3d0f061f0c26c85f500ba04947ee89371f8a360409e855b079e28e438d8c34827b003406d93af0072180c092c14d0bfe1804586412389d64092088c0050235038601c800d00ba033c6f48a811e7a452c088836281ab00b45d54033801a00cc2df80fb0a8a03846f18b8f0a66407c812845d007217d402e80cf07ea456c7ee8fc50262) (ReplayFast.packedGroup 6 0x3640c485970cde4a74523402f88f200da008c011058e002401780378ade4082017c0cf0edd004604e800f00223b240178ec9203e00240e5800d1f2a0174812815f0bee14d42358993141e263a017c00d1f2a003c80f80370012017422d805b0f06219c81285f71d5500460189023001e407c1f18009001a3e5402e801108b611e481085d7204900460179019058e003c80f80090b9600c40068f95002203647e280790f9a455c6c0902119062e8c22e90248023033c01c901705a60b540084039805e4064163800f203e00240068f9500ba1f34810808100724092040c00d1f2a061c0c782a51e7900be06782cd059e004680e87a92055003e00780111d9200bc8124079819e0b1c05984dd20560b6c16a853d203900be05e80510062408c00484cd038601cc02e80cf0bee02040dd85248023003c0189023001213340068f95204a17dc017801108e63f12008c6930082004422d80090b9600c46f38de901c601e481084d907ce4dc487c802312e2156482f84a880f3409413c8010805f153c2a8937120410046812800f0012070c0068f9500ba17dc01d8ec9008211ec00881d901723cf425f83eb005e47f2008c7bf0f16004425f800d1f2a00240e1800f0bee00ec764847b23fa01041f5802f806240a4134827b060a453426c91cb091226146234011801e3cf4008800d1f2a243c0078ffd00f224ec017403b80522eac8cc87a6801f00347ca8187031e037a004c0312046409c00484cb2042003c973901e801f409c01890230012132c81084cf2056003c812800d1f2a00ec764802917561e0c3e1877f10461df48d280a70992033c29a83e3080a128c25284811e7a2404059827b202e059480c81871d2a12e47fe403ba04e00c48118009099640840079025001a3e5423c8d5b203e14d42ad8b8716ea1cd400f92472052308c60d8136801f409422d8d5b0a6100268128009204e003c07c901e801f40942758009801240ac052901d038240948138031204601cc0068f95019e003c7648029017a0304086400f801240ac052901d204e033c01d808d001e030648082d2811b409c02a90210ab640940068f9525ce11e45ba901f248e14d4493403b818200be13d9018801f409c004902b09d2029480e81c1204a00c48118073019e49445a1887f0f161fd43de800f1e7a00ec0178187011a0a4c05982e30ee64062017c1c10062408c03992510f1621fc3de800f1e7a47c4412805d158203ec2fa90190f5e11ec81480e1203d003e0e0800d1f2a01740c7890f01f60a4c02990188013029480e81c1204a409c018902300e600347ca805d0d1a0b6c004901f001e3cf401780b9031e048c08692e7204201541f285d91b7610cc3de8148821b014408641238012407c812902701f34b9c13c9020801f002480f9027019e379c6f480f908b6136c8fe8a1f097e003a07cc0a5203a0b6c0e090250062408c039800d1f2a03e47648051005202f4086d14f175503e6004901f204e033c6f38de909b647f450f84bf08f6003e1e081e521ae142a004c0a5203a0b6c0e090250062408c039800d1f2a01741fd8535016e3b24007800900aa40840868f3d024603e42518d890f8e11e449340f98062408c1f1800d1f2a00dc02e84051042209c40f8483091603e42ca81870312456c7e2410d894a2e12007d02509d600c48118073204a029480e81c105b602dc764800d1f2a14d41fd9027001e02e40608f3d203200ec468902901c220848ca88e5204211e41308a871ffa18c42a68c1e81c300c481183e3001a3e5429a80370812101430e84a304523ff2007c031204601cc0e082db016e3b241f1800d1f2a14d401b805d23e249446dd87a5104a250c3de84050946129479e803b1b12030c0c3829301f62a9480c800f229a09fc80b40b780a211ac05e914f01a902968129027039600c4811800d019e136c8509017014a407c1f180b71d92057c028846b017a03543be9171103e2e248158487115e06fc2ca8fc522ae038c619812e816f409c06780b7171240aa05dc0d91f8902de0529027019e136c8508cc72032405c16a8031204619d4346800d1f2a409480f8535205211a435d80b7204211e45d68c2d0a9a308205bc8e50c6a21f2052d027019e136c8509017204a00c481192e720420f9481484631712331c81591cb2036261480c8e910d7621f2008c0112051026e45886970fd901666c49297018500c600680311e7a016401d80b70136407c25b847703a9026e05d8187016e0fbc26f80a51f8a026c81381c7001a3e5406c80311e7a409402e8aa50f42073c0b78595096a126205dc0311e7a016401d80cf256102de0188f3d00b200ec06792b10136409c812902100b200347ca80a51f8a036402e81870072068202cc09b204e02947e280311e7a409423f80cf1bce37a47648059017e02f480c8fdd09ae12d405d82292042119405b8187035a06ac0708cfb23c502de2a8800d1f2a017450f80f7203e14d41cd8a608137026c01884b51e79026e04d801b25a5026e9a5901f0b4a13840068f95014a3f1406c80311e7a409402e80cf1bce37a40478187154a1e840e780b71fba06b424e801d152e16540b7809b038a190c80e8ec9171a06d205bc00d1f2a40940528fc501b2017455287a5016d02960188f3d019e135c25a80a5030e0432052c0cf00623cf425a84d7014a))) (q (ReplayFast.packedGroup 6 0x2c8433f8b53000a13f437d872f0bce0c241198dc7011a1b2428385fd171214a404e812d02fe02d41e3409d811a13f42f3867f0a0e1b2405986ab0e5e2d4c2e58087180e02ec04e8a2b069902765b58e6d0a32027205dc72f0cfe023436485070bce02cc176800510a902362f38b4c81031d6c158405f8bfe19fc27e93170102017c513867f09fa4c5c040805f09ea244436440818cfe1bec86c8081144e09d4364405f89fa19fc3a685010176017c0f0808d000a2d4c1098dc70786456c578408d8cfe13d40468b4d0d9102369e184fd0e9a140433f80bb00be001405b808c80bf017c11380c50a02033c00283c2819f02dc18440c58a0e19fc37d91c303cd02ee45280ba811b021c04640b7a23e1cbc38b92690269017e33f8e35000a017a04ecc0d17d630545e0860b0d32166202fc67f09fa4be402f81e103a218042ff850103961bec04e80b7114a355c2d68dff0a2a065c5e940c18c1e18ba05dd31712e902de33f805f03c2027427e8501023a05fc00b8b80813b017c27e81d1244a078404e808d811a2afa04ec6010bfe13d427e85b10a5e0aaa046c4fd182a30342ff8c070c161a645f58239011a19dc095889b168e20ec0ed8c12811b30345f58be1056e2f02040c6fb0cfe2a7c27e84f50c0214a202fc5010612141c0f3405d80ba11bc232908280bb2f747714059933e4da44a8402f80b21a0402e802f0b761ce40bc83bb0e9e1b84455402f813a023402e80590e7216ec340805f0102008448b8493014a00ba05acc3315e102960fd8dc6811b027402c808100ba1ce42dd868100be008427e84ef011a1ad45c1409d80ba016439c85bb0d02017c040802105061474046c68109f229dc55684c681031a0402c805d0436371c116859d08220174116868120160cf40bd8db7076a124c5a6892e80ff1b841d1874e80f31d3c37083ac80bb017418187c880bb0164340805d00fe16ec03c84fd0d921f24176826904d6480c263828f072244ea03fc17900fe411203cc05d0e7216ec340805f09260a0c2d4802f80f20a0c34086e9076a2d34040802f0d91020634087c9169a492a03fc7470dc20eca03cd11f1955017e37f926480bb01643408dc7050e1f2202dc055013501662dd83b90e724ca46554039827200de52a8033800a10ea018d249037900ae03286948043008400d8236801b05441a24009801e00cc0048475203d0026007845b001a3e5401b8ec900520174004877f00bd00260068f95204a14d402e80371d9200c481183e3001e00a422d902900563ff40048fdd019e208c8b984050946129479e84b9030e066c05d8aa4801f00dc7648039203e03ac0078039203e00cc0048fdd0062408c0068f9500ba033c8128e210a6a263c2af80590946129479e8b73094621a40f08c23018a03da02cc00f00ba003401c8e211f2a407c8128535131e00dc09480312046016481384cd07c63b2401480091fba10144108829103e1e1c2458443150216547e292b71e790166007855b0065003e0048fdd00b2003c81385ff1269016601c856a801f00347ca80371d9200a40908ba30062408c266800f00660164228801f0072407c1f180091fba01743be881f0916110c2ca85d51f8a05fc2ae81e11335003e019805908a2006c01c901f0062408c0678de71bd2128c252800f1e79016626c8032807300cc868937109b240a41f3800d1f2a00dc76480290062408c039805d019e356c03f80b3204e45ac16384cd007240740e4805904f6406405f876880b34074813902b10f61d5c05a808718ad00e601984d9006e00242cd8fdc806f00247ee888f204a00cc23c84d900123f74018800d1f2a017480f8535006e054c8728b992492283c6b18f3d129e456c0c68fc4806f00247ee8153001a1f1c7ca9025203e14d4019847900ba13ac4c7403380123f740189023001a3e5402e9021099600dc01981870072054c349901f204a1f1c29a9255134220b4814916b22e626ac5528c1b01ae06d201cd0211d9205640068f95005200dc01890232042017458b4033806e40840048fdd0062408c0068f9500ba00cc2fa90250072054c764837f08ca3cf49858a1f1062407c4338eaa806700dc0048fdd0062408c81083e5001a3e5402e80cf21ca3b24014902506fe119479e930b0bba287c4188823203e219c4df8535094600cc2c84039801215547ee4037a04240942a89027006e408420a9024806f00242ff8fdc805f13a45ce401187563d2a007c4d9001e2dcc04788db1505003e26181e51c7500260189023001e407c004800d1f2a409429a80371f8a00bc2ca801101c6456c3e384eb001240942fb85cb039630749d78602802300c48118073001e407c00484cd0386004405b8ec9001a3e5429a83e300ba116c23c85df204100be018902300e6003c80f8009099a070c0089025016e3b240068f950a6a17dc02e805910c200e422d802f0b1900e6812805910c200347ca803120460024007901f006e3f1403984cd0386004405b8ec90a6a17dc1f1805d019e379c6f4805b0922163443b845d245e408424584d90946129401c405b8b9600c46f38de90a9e1544744902109b22dd422b83f11d323d3456181f280b300c48118073001e407c00484cd0386004405b8ec907c6033c6f38de9232a207c43a8a610916124481084a3094a00bc26c803996e6143402c8f3c806f) (q (ReplayFast.packedGroup 6 0x40c01186fd0e3a4d2c1ab8207093e43d2066c035003214840668c2f018d033601a8019011e022439f85bf0b7224ac06680050cbd033686588b48033331404780890e3a005429086fd1c36048c7108c8b260a1d2439f841b025a08bc00c4035806a0e1c00a857921e900d600a803518a604942908035054e023c1c380150e76046c09a4035802a022409291a3011e0e1c38e85210dfa04f43418101273e152c07b873f134624ac00c801b07e634cc06681d30069040609e8683024a023c1c38089002a2d8c0a4873b026a040408d41498e3a1bf41cc892a827b04948d18508826b0054290873d0e7e1f442a58041019904960928387024d049600a808f01121c7403285210dfa04b4088804b019a049448e842b0046081c4c180c6824b1ce409283e92211046e08d800a824b1f748fb800282232e3c1c3913a818f04b4088408f8d0e14b4113812d06be18c200cc617045600640fc4089870e04ac063808f022a0c8404493ac82371a0c18380cd0f65031e047831706460c8418f8015023620f402183a921e9023e71080898dde005437e81250d060d040928683002a4ec4063801503e602242e381b6811304d40448321064604f401183e7081e1484047871d21fa1582092c12521e904d604483210646008c205812b081e1bbc1af83170a421bf42df8135077d04f6063831f062e099c3358947068d0226190831f0111031e190831f018e022609e80150a421a2404482a700920b0a09ec01b002a148461787490b8e04041bb8e21107a0aea063c32306420c5c37780150dfa314c01180c723462e3c2df812b054609341af81358d421b3a063c3210dde005462980c70d061a1c09581eb010210f487a41278d0643d2063c6ef002a314c18f93bf15ce321c5ac91e5018d04961ad8204819b4924066806a8247102c7104121a34644ea08ecd6f1ae21d3a089cb25073a32f2023c427085a011c405410d81ca424207dc00f21e903e65778571118503ae7168a3a81c3199460340df95c61c9c8d040dd800a0e4a01ac3790069036601381a881af019416b40d580ca1f4a067c7210065031623580d4817701941fc403f807e044a05acc93073d029622d88e2813b0a8418a86c8812719fc194408d80ca2b72040c52105f1017e7d98ef71eea42247fc818f1ad1016e6968e8708c239da02cc95b14ae03d454d40359fe63fbc2308ec6803b1704432400f8a02003c33f84fd00be00d49eb8d63003a3a2201ac67f242a016a00ec00f0cfe13f400e80590df62a7c0028b53042647bc05d8dc71736141c27a80b502f602cc5a682470102309c0118339006a29ec557843f0001020631886290c1e32ca02ed1ef0611007600784fd003a140402e830880bf148c70f405984ee016202dc4fd11fd016602c84fd03a21bec33f800f153e16dc314860f152e45f40028cb302f60f0a02cc233000a1bec33f800f153e0f0c02d84fd03a2189c02c86fb001e021c18f89a90a024434098405b89fa0744313804d00b21c9c37d867f001e2a7c2db805f0d72140488684291c3e38e41f383510b5a05f42f28dff074a0e840438a4500ca1a3c1c28b4d1fce41bc83490612096132c02d4059801e148c733800f076e19ac27e81d115f6148c39386fb0cfe2a7c2db8739077a104c02c85e5010211446ff83a302f6021c4bb861b06dd020600784fd06b1016651b800f811a017c9bc8501001e016427e910d00bb1cbc45f4059801e19fc2898628801f023402f8e710102003c27e8238801f19fc27e93170102001402e800f011a017c02c9379023e27c475b40598cfe13f498b8081000a0174046805f00b24de408f89f11f11016627e808d0a020174002808100b2003c33f93170fce024c02f813b028e4de408f8fae812726644e9899f137a25444b689d908da119c2379009108e210c429885d112e1fbc2a99315135626d4603838b1075016602f867f09fa4c5c04e8ff7001e3bcc3f885070102017411980931ede01640a3909e813b13f411c808189fa07441138501061219fc27e81d1014a003c39387d1000a017404380810092047c08d881901ba0f0c28384f50169020604384fd0a02020419691a31065020628083090e4e017427e867f00be023404380810c0616fc04e8fb28103180c2df80811c3e274486891d2817700141a5405d8cfe017405d808d0a02006c3068d272372017c30180170b7e003c27e80c524423b9c6b340c5845a017205dd0df0c55017633f80bb0c5213f4046805f0c0616fc280842907ce47645c085070b86023c3a69317001e001411392690d4e371c0af915b254a0e1436480870f520ec45d78ab11e5e01745268a3b1446121484240bb811a017c30185c309fa16fc33f85011702003c372860f0c1a447c69391b90176089c1c280c4817734ec28f815e801f140404684fd00be19fc37d800f0c56488437586f30dca01049bc8d2a801f023402f838d0cfe1404130850716a6089c6e384fd0186098c39b86c911f6095c02f87f10176456c067800f1e36035c3938087206a412c7a9914706a605aa06bd15b149a28ec51187a9090a0ec47e7903120ba0e5c50140cfa2b6019404387a9143201944e093931e5d02ee280803f000a02ec1318737011a017c30185bf0fe2089c27e92cd0d4e4a040948127018b021c16840bb8a020cfc3499220813b0014180408d8a02) (ReplayFast.packedGroup 6 0x1d6c3b18bf91836019403d90f10eb6010c00c8bd50afa230a00cc00f1802306c032801923462e3c53e80ed07f63bbc0028ae8808743c40078c1b00ca1d6c6008061039a1cb43818c0900be27ec2908019049e28ac0218a7d1eae0604096807102d2429c5748d951375017e60d80650eb61cb4390805f17a901c6108808e80c3306c032875b0e4243d489d80610dfa16fc6ff807100f7021407c872c80e329f437e800f18021cec60d80650e3a14848d18a2b171e03b41c783fb1dde2ba43f0811701ed018660d80650eb61c8487a913b17aa01841e4872c80c301943ad8bd50e421c8c042805f800a2afc02f812b1319017e07a86cc8023004404d405780224ad2009c0131c91011618892c08087010c8f78cce80871c845b54025804a0a6414d8e04804b371414b8dc8802725a46b7400d804a022c03084cd05260034747905300263dac06480430f523ebc84280571fea4e6c81f8295201e01149d58a0511521ec202bc4cd013e029c05488f1027610dc6b48fd90efa1e0c0c388150f8636040ee83950ba60f32021c29300263dac0648e8f00c2010c551401385260a6c14b900f1bbe40fa006c4d1099a02bc05380571d3e38bc72486dd052644140098e011aaa0a6c0068ddf1bad015e26884cd015e172c02f864900ad017e05c8f1e80af44144528293002613241f7806100ae029c31f864500f61bd43ef80c713da3ce40508d7500e20d6c879833b03fa11040748e0900be44743938aae80f73c7c31f864509464414149801300c21bdc07385590b5627ac22d84f909c627b4098813902aa05444598f790f360364798403b8b1e0bfa012c4d50b9613345bd8293002600948238f7705320a5c80a905904be41d2012c4d51d46172c26480a9014e027c26a84d1099a2dec012909b1c020a4c009806107de441478f915126a6393446085af0946157c27b84fb01c641d47bb8b0f010642849078027072a00ea012c07b1d46009203dc6e70e321c6c74493830fbd00961498201172e41d4149820100f601841038025161d01ee1f783f70cad0096149828b05ce0e547c68e010026128424d87df02f638242518023004a00ee7bb909320b2422c852829b1b3240543be877f1a1a20543c583cb00f60d4c3ce803a818f0ba49dd4073827601ca006c0751e720a5c81d8de31b321df40e780c70882036c00640c78b2a385c9188fc900e204e40aa80731fc102e672684f90d5902be149909720a202bc7b3829b052e40346ef903c815f0a4c00940a186b603943ce40978d7218cc393867081170a4c02940738172063c0e185f9086d01c6816935b06b626a2037cabd080213ca036c9b3196d00ee7fd8fb5031e3dda008c0110eb62492008c03b11a6001447a8011124601b43da87fb06e647bc482406d8076234c00288f500da0044078806f032900ee93489228023235c491801125ca2452008c03b0782004400280c6802301cc03680710e761ce437180111a8a03346a940118dc6210439c873b011649cc0088291000602c424e403b80e601b4038803b0dc62c74938403b800a025c07580af169e1404080803b0776038c8ab8a95117d00ee1dd882b08b617d40c38109035e030c71d8017003600ec45f8a95218500ee050806f00e63f647bf8fbf00763af2084c91900de01b40388f190aae1edc3588f171e5218dc793410189e214045a786f900de01b403885ff128206740f18f251e32155c17384e31e3a3ca43ab892481d713dc057c8f5018e49a41dd80eb0e5e0eec4698039122602bc080890d0ae6242a080c0af10560eec485890d00de01b448c938908723d9c0d18fd6815f02bc0768b1481d723d4469803901ea02bc48440cda54e4502063c097169d02be70786c2811f306c032872d0cc21b2c8da40898dfa16147244035824200d45a8854317de44ec87a8019002a1bf42b68284810302048d189e4810344bc00c9176806b1cbc01a801513ca0a1487a403f81da03c498280ea806b331400c873b0e721cfc6918e2b0acd0066290871d011200640958035007e013404786eb105e001410b80810639023e0448019025600fc38e85210dfa43cc0968e9c807f38849998049018d00d606680350032023c1c380890e3a019429086fd007e040412f811104fa1cf4057872b0016246c6304101807e00d400c808f070e022438e80650a421bf4080827d0e7a02bc12f800b0d92380462e4101807e03342e3812b0032022438e85210dfa2e3c9cf931902ce0694101825f0202168c1fb83690a7d040657f8906807f033400c808f0a42171c57c86fd0e3a0224095803f21e600d413e93ac819b00d40958019011e0e1c044871d0a421bf4066822b04fa001417e40cd8e3a0194002834703d600fc13187d5015e306c0e9403f8e76019401f87dc815f394413187d0806b00641128035002a314c05786fd006a0e1c00a81270e9d02be09585c7018e148404486fd006a3a64047842b1c4100d603280190256148439f8af9006a02bc00f80cd0fba095400c812b006a29bc05740cd84ae4e3a057c6eb0e3a0334375871d00ca02bc89887dd06c2194a066d2e11e6900d6226852100321cfc57c86eb01121c744178217068500660958035019a4ccc205852105e6006408180230486148401a80cd266604048e9844908ee0422080c23f0a4200d40668387198a0064999840b05e6)))) (q (q (ReplayFast.packedGroup 6 0x2346c2800b09f21404282845b005203140518da0818b00b40e486b9017e0b346cc80570f0a13344498097018a05540668db112d2153c9a940c58df61be437e83d90462174c0828672817b11d46d580a382aa07ba047c47508b6002c05e808f1c4e39bc0a387a924f639549b38784811f002c0478e2f1d3e36643d4878526ce3972047c5f7028e03143c187c3018d022637e86ff02a2047a014c08d1b0a1ae400587430052388c72580a31b4a022428285011c9217dc04784751c821b2406287850f521fd44588e3c811f1bf45e48e491c961b6437c86df1c8615842a889e8811301ec0518029011a1d1437d86f90dfa3924301846b08ca02247208e43011e057a051cd85011a00a472480a300f6119423780071c85028e72480d31c961d143a386f90dfa1d0c28084f903de053408e80130a9e154472193711c82393c29a87271e3e26bc65640538df21bf46c9854f12d100a66c2800b0e8600a4364826f05da30f2014c6f90dfe1bf42798d8500a6029c37d807b0052109c051814d014b39bc6b9856512d1028e3a286f90dfa180c4d88e6e8053361400586f90dfa13f44d88e2f0dfa1be437f8d8509fa26c427f808d00a6029c01c80290146036c7378e9b1b6a12fc74581c31aaa061c3bd40a3811a00e40538d8500a613fc27e86fd0df226c40af8029817e128c0a68e6f1aee07b425f80291d5e061c6888d5480a7014c03784f900f501be37d86f90dfa1bfc037408d811a34940058d0f1b0a1d1c37c86fd0e861bfc059854f12d233f406d80a3219a33e41628d0505362564052808481671be437e81f10a022742046c08d1a521d1437c86fd02aa05446928d010c0633f42fb89691792153c2a885351b26328c68e408d9a521d1437c86ff1a26029c69280b30a9e25a467e814d1a02180c2fb808c8167344c0328d290166330c67e40b39b0a34946f78d1300ca029c005874301da25a40af81370aa2034c00f8d1d0166492c22c40cd82a205546b040c78386217a05dd1df131502be0058e371bba0a5470e409f912a1e1c0bb813901b9027632c80e0804b002c0128d471a7a0a546a1404380f61bf40218576800f13643a287470e8601ec072800700b6153c02589690a6d022e31c8c0680b71bec37e847513b5014e37d86f90dfa1bfc55e84f30806035a005c0530482016c0458053015e1bec36e86d90df2194c362800a80b7022c029805b015e01ec04f896304b64a52045c08b00b6096c696408b80a6016c057809f011645246968e8704ca393c057807b013e1be437f80c706e9022e02982e300b61b7436c86531a5a139c55040538176016c057807b0dfa014c129825b04b202746968d13019a019425482de80a702ec057809f271202ec02980af00f61bec37c808b001632541838c070cd22aca045c08b04ca02ec37c86ff1d0e3ab46fe8e4f0c76108a045c08b00b61c9c696408b8176016c057809f0df2301c9c4808a81771b7436c864f109a02763a1809f015e016c3a286fb0df21bf412d82531a6234b46828727013a05c4213844b1a310276393805b013e02bc40b8d210df61be44b7921b1a32342c30e867519b9016e02d809d09b20c1204ec05b015e027c3a18745013a05c403a80e8813b1bec37e80af084e039a02dc0af00f6016c74384651d3d016e057807b08de119c73f4053815e01ec04f86fb0dba1b6437e86ff0526014c010826114ee094c729845500b5014e149809f0176014c04e937101d23464057807b1a5a11a469240e9815e027c04e937101cf01ec06cc0d901cb11bc2358e7681b339bc067c46d1d3d027602980af00f602748fe805b80b6033606692a31a39033622f84671a3102766ac8d4f08ce33e2029c25b00a61b6436e8653015e1bec37c809d015e01ec6ac8e8723fa033a029c25b015e027c36e86d92712014c32740c78872108a05dc2930176033407280af00f603640638e6908d239fa072c0cd1d0e036616e87cc819b02bc03d80cd018e033e73b845d1d3d0336057807b08c6117c73780c785ba02bc37e84a9051502ee03a80af00f6027c3a286fb0dba1b6437c86fd0e8602ec2138171018e033c23380cd04b6194c04ec00b0e4e027460340cd9a160a6468240bb80ea02bc03d809f0e8a1d0c05d80d902e2033406340d9815e1bec37c86fd08961c9c067cddd05323872066c45d1c2e0a646eb40c79ba20a6470840bb9b9e0a6470640b98eb602ea058c6ff092902be9e685011b0902a637c92d90661029e01c86f9019e262a050c6f914f5027e37c90f50db21b7c1818b4d0f9a4f2204ec30700a6325204dc5012799023e02589da8117341c68e863b1a610216280807a81072ac41eb80dd1c7a38fc94b407b816e2d82021c57d008501c61be81b8808f29dc02340618e5e47bc9a4405da76e08cc02e860f043e0bd44fc405d80c20f6c1198071002e083c02e407180c2003c1198adb0e7635f430680b107721bcc3438df702ea0ecc04e8c3d1701018630683b90de60e04343814480bf3cfc5bc8e6d0df201840078bcb00be2f34002850109fa318c56b8ba1084e0afc934811f070619747d54061801e01845e9807100720aca038c00f179629ac0028ad7042201845e9805f179a47bc59b8f970ffa221c73c8a1480c300145e5805f179a196c3908a6b15ae13cc34e8795117a006202fc82b1cd9010e2c18bc88033) (q (ReplayFast.packedGroup 6 0x2144328807b00a601cc009405380da08d407b83c100a501ce15789dc80e316b4009406fa47a004a036d31b000a01b4043806518361a7451e406d917a0064043406b8d36037a034c5c3005243d2016c56500f50036006806521ea061c023806b09fa23ec3b3400d865600cc0328bff001a0eec2ed84f3156229ec1088b6d062643d4280807b0802303453890e8801b00b40198bff06e201a4076810b1cda43d453d800d0a02084448f914300f64c04759406983c2365c0af8325018500b6195806517fe2ac4032803307ae20e40f085c30c0601a402b8021005a2cbc9d1876680d300cc0f085c300d2178c0388b2f0192130c083809080d313cc019806506e20dd4968806900f615942008ce120f901ae17b80538d06014a003c0072275019e05b806395de2f82000c0011515016e000810c80b30004105405780022a7a029c00108e101460008208808f000494b40438002192a01ec001216900c60009360805f00048e1402d800244fa014c0011bfd009e0008994804b0004961402180021d3a00ec00115f20e3a009c0b716d5003600085c880170ffc0424009880201ea003c01d0003015c003800904c6003400480070042000412e80128003002c000800700d225a42a786f9016643d2010c00108f2001a005c001001a0024003800b04ba11e4009cdf51d3e1b7436c86f91cfe194c045400b8df20034013898b0002002400386fb0dba1bf412e80210016004c0128d650c3a327c05a85690a0201b490286ac804b001c37e803c8027001c3a287470dfa1d0c00940218d26001a005c0070dfa00f46b94001800e00240ab8021001a0024003800b0e8a1d1c37c86fd0dfe098c924803113e2022412e828f000100860068009000e002c3a386f90dfa1d0c37f80cb02ba098c55c806b24920104162800100b24e6c01240018e86002c3a382c50e8a1bec37c85371aca35ac6b980010c3a0a6c55a400d8012001c00587450e8e1bf43a186ff001a0574131875b016200a455c9249058a356471b8ddd0a6e0a6c0104029800e0024006815d0eb600a437e80070db21b7c23c8e9f0ac215d2014c75b00161d1c3a18009000e003413180cb12020af40ae86fd0dfe00a424a80af12ba160454e40298012001c006815d0dfe125474f402192ba2a7407a8a58801b1bf43a287470dfe0084076802d0eb6003407781b726b6153c594400d801a00a2016c0290012001c60d806914bd00a6393802100f63a7c2b88968804f00240ab8006804300240038157000e00243a287470dfa1d0c52f8c1b002700f429b4009801202e400480a7000e053c0108009014e004c0f087450e8e06dc003806700ca1b6c3a1860317123a2407189010bc601e40c240138026002401386f917d20082013c0070dfe1be437e84f300f601bc37d84271b1235340138dab15720292013c007014e1bfc37c80630dfa2abc50c8d730316366c6c6402180261be437e89b125b20024009802100f61bec37e806f273239ba010c00b0012029c003801300c601ec37d86dd0db21d1c37c86fd0e86355401082c504ae3a7c0378abd1cde19744ed8653180d00860058e2f0042375c14d80a08043004c03d80090df61bf437f8021085a01bc73740138012003405340098012009c00380691c92001c37c86fd0dfe07c42a785cd0025003603480068013003400386dd0db21be426e802708f213dc7278e491c8600a400486530c72301c1e289c88053009c1768502804f001c03d8e4f004e3904020805b1c86118c72440279c9e01ec2348e48801b1bec37c86fd0a0213f403d8e4f084e3904393897e800f361404d8007005200346c284fd0059001e013807b000e0032014caf3004d001e2378006801b009c6c286f90dfa003427e89b0801b009c03d800d0df61be437e84271a3211744bf8d1d0ab603e2013cd25001a009c0148d5b1cdd00a6067807a804f01ec37d86fd004e00a2016c07b0df61bf4014c4272535009e03d929b1cfe1bec37e836d094600346c2800b0e8a1b7c71784fd095e12fc05f8e8f1aaa009c8658595005e2c2c5478187095500366c287450df61b6437e86df011a003403d8029005a158494d8427095e13f42d680a8805b003403d808d1b0a1bec37e802d09fa109c06c402d801a01ec04680d9005a00a4006808d1b0a1ae400586fb0e8e1bf421384bf07ce4dc4251897914ee011c02880431aaa35dc03e8073058e1e8c6da40519bae014c6b2402d801a01ec046800b1c5e11bc71b40299d36003403d808d08de3a9a006cd850dbe1b64006856100a202cc28086f9005a13e422d8029011a002c3a287470db61d0c23e838525b2023c71583311c663a0c7538e611d2602fc1668ab1099625ec04f80791bf2025c854408f8052361436f86d9001a158402880b3070a1d1474485ae80a300b40068d8509f200a404680510d72002c37d86fd1d3638bc72e8e7f09a211f474f80ab059600446fa81e91b69015e0058dd91b0900b66c2800b0e861b241778c3c801b361400587430d9211d428085050052023435c87a9001a38cc7398ea71cc236643c287f51162028c6dc400d9b0a1ae404680290a0a140400587430d92023c00680a31b4d00366c286b9011a00a4282850100161d0c364808f08b60dc40e480bd005a031471780bf059a49ac0068056818b36142808505005203140518dbc818b) (ReplayFast.packedGroup 6 0x1d242a1803f141a0304308810f22ed00fe06d85430e9201246fb8628807b064401e8e25243e34dc308804901b6046201ec72f00b100d68d18764803747bc00d802181f644ea00dc38700b1005e38a9142802744ec00b803f0025005e002803f157a014c00190f5007a08445e180310776014400b80150a020ff200bc5c322860c9c00580bb14221c5407680170daa283c18d8b128027170c01883bb0042029c01a804b0d16013437a8319002602ac969801b23ba38ec8bf9238809b029c1dd83af07660b9c555402180fa008455e801500c500868a18485157a00c42e1803d07761cec66f886d110a008434580970016439a025c01900de02ac73380a91ec500fe0188c04807b00c403640358e760eec0528020806301a489d4027801e2af200fc7590cea0a7200ec0dd004d005e00c803e800343d400f8001002e04dc0028001084a2af4210801d07f628ac01a80b90a42028c6174001803e4fcc002804f195600c438c803d00961bac306800080974fcc00f8cab006200f40278719000a2f9c025842b000229bc17593a8809700c40278be727e6007c655803d001e104c91280ad19660f749d4805a807b013c38c8521007a104c30687c4807b1cec290804f26c62d8c21588df214e4bc401e828117ce1aac3608dd3009602c4453404b8e76028c03f80aa806344ec007804f27e632ac5b1936325e2450c27a85bf26e2340c00e83fb00624b24076804b02fa2cf2025c00f157a00a4036807d260e010404e84ac8063013c9f98cab2276003c5b1936325e2450c55e85bf26e2340c00e83fb004a00c401480418c1201b404b807d04464c1a018c04f26e2340c9f98cab2276003c5b1936325e2009455e91430c12001400f83fb012a2afc02b806300fa146c804884b0dad00960518070803f00749f98005009e0b6400f8025083e103c018812b00960d22018c04f27e60b6400f802504964dc432a86ab0f910096125871b00624dc4614865525ae4d8c26e86ab24220092018c24b14de10ac1979224803f092c16c8421084a309c0208251140100769f9804f003a108400f82d9049602fc61393711456280200fc01d009e007c9b88031008319543628c2680630074020804f003e4dc40268115002e092404086e70de2193426e86c504e203740ef8d66803f005c897812e803b013c00e824b048a42ac01887191832007c040cde5026500c6027801d0496092404993f3000a020401887c9085500c601882808103013c00e8245049600149b88c1900620fb432640318d8238040688767006100769f9804f003a1b9c3788521222d007604985c727e602fc26c83e726e243e446f8081225e12bc34987db003a31fa05fd3f3009e195426e86ab2422013c96b85c711c203cc6f2932315fa040c09940b9a286182458c8c670b420d5403b8211043102760b080aa809f02dc027913a810b106441b406181da00640518546809f013c20c80610a0202143978b1506a64d2439b4085957a02740424061809e140420c89d50a022d040308b5d16a9018632c8b44809f013c39b80611629013e07d8037811e013c55e4027806e1a4c3ee80c5004e3b54061906709b20f9c9b890cf018e156c9bc4027806e1a4c3ee80c50b7e02e405f8ed109b20f9c9b890cf234628ac290855b0686380401380711da640b422740c78a4228ac8d185ff1076009c1a140c58e6e02ec2df80370d263b6483980c50296050483485ff1f3e4dc441d90770a8200140258e01033241bc03885971fa501ee21a807a818b119403d40c388ce01ea05fc46300f502f622f807a817311bc03d40b58ae601ea059c43900f502c62ca85ee815f16540c140138b5e004a055c5b3002502a62f28012814f05e400940a58b7a004a051c5b9002502862db8012813f1ce4009409b8e161032025c04b0639024e05b809281330dc420b803280eb0ffc03d4059802a2af202bc3130622016200ad0f5002a015c8a190e71112212c03a80131956402403e4075a27613f489d8d6308fe015c00a914321ce222442584a700f9015e89d853900f60fec200830a805f188c42c86d32619005687a9143041a44ec29c807b012e01b4341801500ae004c18382bd058a09cc03a802f09fa01f204bc211092d0036006913a805f1824242918d07fe10c2006c683005e0ee401481731555000e001800c8107000c04140958006044a01fc003007d024600181d2811f000c603408d80060252045c003262502260018b6c810f000c5fb40858006304203ec003178101e60018ad080e7000c565406d800629ea035c003182901660018b3080a7000c596404f8cba01ea001d2d921e2003c00140198a46004a001ce030172021c60d8019117a220c11a800301ee083431086d30ff2001419980de8007021c00c88bd1106306c029806d0006468431283fb043a01ac06f4003841a01e40438019117a226444180530006148c00986f50de21bb4373807300da1824564918d00f609cc02790ab0486016203cc06d00f21a0c2f4407980da000c37693bf00a501ae94780ed141e0b92001c08700a608d403580f700da0f0460d8019117a220c03c8683060e23249d888fb0006317404c407980a617a45fa88f9230d01ae10680050e4e021c00c88bd11061fe40354053810e43c43908e6d1836006445e888300a608341bd8073846a2fca029c019117a))) (q (ReplayFast.packedGroup 5 0x54044400f811e00dc93a4003811201b4108800e800344ec24b801d0626000400b80130006002455e801b003e43d403188c90106450c04f860917d201f4005848501361404008808c803f171c08588c70511007600080130111005e0008013011214e424b8313157a01b4108800322861c5405e91c8801f0c4c00b4003892e0004001913a80032af4004800f00ca001400a8089000e01b455f8211003a006489d92c902c6399c076831107f60cdc3fe888700024a1a00ed0f5227613f40078005002a022400390f5003e035a00ac009003600141ba80d500ca0e540a18015003a175498380570f9d00561ca913b001200640198e67259203fc00680a3185e4bc400280d5002a2cd45b140158eba13f4015400f801e43d434180090036019c89d83070a0213d4059808f16221b22008c753041a005a007d0f500da4c1c07e807d157a003c005913a801f003c00a80770d72015455e8009003644ec03180970a0201ec8a1860900220a7a00ac07701fa2af4004913b012e007c2df8019002a11fc055816103261ed444290e72285003e007806a803f2af489d800b003d003e87a80fd157a002400d806d2276018c983809700fa002c007801f8082450a007c0770e1644ec005800f002a450c8738881111623343f5801e802b002489d800b2622211c00a8496801f002400c913b0b7e172c3a8806f001e058423f88a11526450a00ec51b00a601e453480730baa08f200ac0a300323cca006c0a30019003e00c8024801343d4004800500be01ac55f802301120074031913b0a2e1c2c0078abd002a213c8fc86092285005689d801d00c60054887402380be001c01180670a2e01b40028abf001244ec0078abd0026084401d9301005e14ea004ce6d2276003c55e850100110056280802c801b05f40554007a1ea001c89d80a10051001e01c8161228643d40068027157a0ee439d80310fca09cc003807d0c12463489d8015113e0a14045813e806300e40b08027157a450c87a8031006a00ec003801d011639b403e83d3224642c201ad0f507721cec01a4039a1ea00341dc83b104e60ebc1879259004e2af48a186090e7644ec00a8007050a0254045807d090a19ea01ac2852275009e02e90f4804743d400ec015004e44ea00dc72f00b21cbc00e8035003a388401e801d234619fc19c842500361cbc01c8023025219fc19c8cb28047415c3088129004500e618480dd0071007601e872f0a4200fc025804d003a0c2400785451a1a00e605d803903d602440008fe6803b0124397804d007a006c00e8084809b00fc691841301fe32cc025c19101b601242128a088093348c01fc01b0a42) (q (ReplayFast.packedGroup 3 0x361c0b18011001d0006005930700d6000c00380fd01120c4c004801b00ce14e43af80870b7e0004964854501da2fbc07f800d0a3617541a740018a72002c9838003000e022403580090036019c00086e70dda1bd400c8527008617540b480af0f9e3f341c281428027000c00580070029002e89d8b350012000c003913b003e02ec07e807d00d6006c0338001016a43d43858047013e1ddc8a14003a276002c00980fd00fa2af40048099000a2afc59a80750005002e00280fd157a01f489d806d157e43d4005801700ca058c8a180fd157a002402080610089005e0048abd21ea002c10880fd228601040308a10802b) (ReplayFast.packedGroup 1 0x2dc01090f5000a004c0018abd0012006c033806b01fa01f400580070a721d7c0438075260e022455f831309ea000405d80f1066a1ff43fb88871006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40686 : (runProg 6 (evenMask 217) (s40686,get4 s40686 0) p40686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h32 h64 h69 h75 h79 h84 h96 h104 h108 h116 h117 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s40686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7518 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4976,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1726,Z1726⟩,⟨(R u104 Z2495 104),Z6446,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z272,Z3775,(R Z7778 u108 108),Z272⟩,⟨Z1049,Z5248,Z1049,Z1049⟩,⟨Z1874,(R Z5752 u127 127),Z1874,Z1874⟩,⟨(R u126 Z2812 126),(R Z6640 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z472,Z4303,Z472,Z472⟩,⟨Z1212,(R Z5372 u127 127),Z1212,Z1212⟩,⟨(R u104 Z2073 104),Z5970,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4829 u32 32) u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1423,(R Z5550 u127 127),Z1423,Z1423⟩,⟨Z2258,Z6240,Z2258,Z2258⟩,⟨Z3353,(R Z7064 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7590,(R u65 Z33 65)⟩,⟨Z899,Z4996,Z899,Z899⟩,⟨Z1756,(R Z5668 u117 117),Z1756,Z1756⟩,⟨(R (R Z2582 u54 54) u58 58),Z6492,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3809,(R Z7839 u108 108),(R u7 Z308 7)⟩,⟨Z1103,Z5280,Z1103,Z1103⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5778 u127 127),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2848,(R (R Z6696 u108 108) u116 116),Z2848,Z2848⟩⟩,⟨⟨Z490,(R (R Z4461 u32 32) u96 96),Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z5408 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z6006,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6926,Z3071,Z3071⟩⟩,⟨⟨Z684,Z4859,Z684,Z684⟩,⟨Z1476,(R (R Z5588 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨Z3412,Z7137,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7675,(R u65 Z65 65)⟩,⟨Z943,(R Z5041 u127 127),Z943,Z943⟩,⟨Z1789,Z5695,Z1789,Z1789⟩,⟨Z2652,Z6538,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1126,(R Z5307 u117 117),Z1126,Z1126⟩,⟨(R u104 Z1965 104),Z5821,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2907 104),Z6785,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z561,(R Z4707 u127 127),Z561,Z561⟩,⟨Z1322,(R (R Z5438 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R Z6967 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4883,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R (R Z5606 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6348,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7303 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3725,(R Z7739 u116 116),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),Z5230,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R Z5724 u127 127),Z1822,Z1822⟩,⟨Z2672,Z6590,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4203 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5347 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6852 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,(R (R Z4786 u32 32) u96 96),Z599,Z599⟩,⟨(R u75 Z1375 75),(R (R Z5513 u32 32) u96 96),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2236 u108 108),Z6110,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7012 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z797,Z4931,Z797,Z797⟩,⟨(R u1 Z1663 1),(R (R Z5623 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,Z6400,Z2427,Z2427⟩,⟨Z3524,(R Z7430 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z7539,(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R Z4980 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6456,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z3782,(R (R Z7792 u108 108) u116 116),Z292⟩,⟨(R Z1070 u69 69),Z5256,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1888,(R Z5757 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z6648 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z478,(R (R Z4371 u32 32) u96 96),Z478,Z478⟩,⟨Z1224,(R Z5378 u117 117),Z1224,Z1224⟩,⟨(R u104 Z2077 104),Z5980,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z653,(R (R Z4833 u32 32) u96 96),Z653,Z653⟩,⟨Z1430,(R Z5562 u117 117),Z1430,Z1430⟩,⟨Z2262,Z6256,Z2262,Z2262⟩,⟨Z3372,Z7076,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7595 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z5014,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,Z5673,Z1760,Z1760⟩,⟨(R Z2607 u116 116),Z6504,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5291 u127 127),Z1108,Z1108⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5786,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2857,(R Z6704 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u75 Z523 75),Z4531,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1282,Z5415,Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3090 64),Z6931,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z691,Z4863,Z691,Z691⟩,⟨Z1485,(R (R Z5592 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2336,Z6316,Z2336,Z2336⟩,⟨Z3441,Z7149,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7693 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5048,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1796,Z5699,Z1796,Z1796⟩,⟨Z2658,(R Z6554 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3868,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1132 7),(R (R Z5314 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5832 u117 117),Z1977,Z1977⟩,⟨(R (R Z2926 u116 116) u128 128),Z6808,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z565,Z4737,Z565,Z565⟩,⟨Z1336,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1336,Z1336⟩,⟨(R Z2186 u108 108),Z6060,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3207 126),Z6979,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4889,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1569,(R (R Z5610 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u126 Z2394 126),Z6358,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,(R Z7339 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3733,(R Z7752 u116 116),(R u84 Z187 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5236 u32 32) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1832,Z5736,Z1832,Z1832⟩,⟨Z2680,Z6602,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),Z4219,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4792,Z609,Z609⟩,⟨(R u75 Z1384 75),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2246,Z6124,Z2246,Z2246⟩,⟨Z3318,(R Z7020 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z806 u79 79),Z4942,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6412,Z2438,Z2438⟩,⟨Z3533,(R Z7457 u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R Z7561 u108 108),(R u1 Z16 1)⟩,⟨Z882,(R (R Z4984 u32 32) u96 96),Z882,Z882⟩,⟨Z1744,(R (R Z5650 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6466,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3795,(R (R Z7813 u108 108) u116 116),(R Z296 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5266,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1897,(R Z5767 u127 127),Z1897,Z1897⟩,⟨Z2827,(R Z6660 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z482,(R (R Z4427 u32 32) u96 96),Z482,Z482⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2081 104),Z5988,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4840,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1440 84),Z5575,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2266,Z6268,Z2266,Z2266⟩,⟨Z3378,(R Z7091 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7646,(R u1 Z41 1)⟩,⟨Z908,Z5022,Z908,Z908⟩,⟨Z1764,(R Z5679 u127 127),Z1764,Z1764⟩,⟨(R Z2612 u116 116),(R Z6520 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5297 u127 127),Z1114,Z1114⟩,⟨(R u104 Z1952 104),Z5794,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2874 u117 117),Z6713,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R Z4575 u117 117),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1302,Z5429,Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6026,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6942 u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4869,Z696,Z696⟩,⟨Z1497,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1497,Z1497⟩,⟨Z2345,Z6326,Z2345,Z2345⟩,⟨Z3447,(R Z7167 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7714 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u67 67),(R Z5056 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1813 u67 67),(R (R Z5704 u117 117) u127 127),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2662 u116 116),(R Z6564 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z5338,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6841,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u75 Z575 75),Z4749,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1340,(R Z5480 u127 127),Z1340,Z1340⟩,⟨Z2194,Z6076,Z2194,Z2194⟩,⟨(R u64 Z3219 64),(R Z6997 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z769,(R Z4897 u127 127),Z769,Z769⟩,⟨Z1579,(R (R Z5614 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2407,Z6374,Z2407,Z2407⟩,⟨Z3501,(R Z7358 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R Z7763 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5240 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1839 u40 40),Z5740,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2691 u20 20),(R Z6616 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z452,Z4247,Z452,Z452⟩,⟨Z1177,Z5357,Z1177,Z1177⟩,⟨(R u104 Z2061 104),(R Z5868 u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2961 121),(R Z6870 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,(R (R Z4800 u32 32) u96 96),Z623,Z623⟩,⟨Z1394,Z5524,Z1394,Z1394⟩,⟨Z2250,Z6132,Z2250,Z2250⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨Z811,Z4950,Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6424,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3547,(R Z7470 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,Z7578,(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R (R Z4989 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1752,Z5661,Z1752,Z1752⟩,⟨Z2560,(R Z6480 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z303 7),Z3803,(R (R Z7828 u108 108) u116 116),(R u7 Z303 7)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R Z1919 u69 69),(R Z5773 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2836,Z6672,Z2836,Z2836⟩⟩,⟨⟨Z486,(R (R Z4451 u32 32) u96 96),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5402 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z6920,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,Z4847,Z679,Z679⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5583 u117 117) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6288 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R Z7656 u108 108),(R u1 Z45 1)⟩,⟨Z917,(R Z5032 u117 117),Z917,Z917⟩,⟨Z1773,Z5691,Z1773,Z1773⟩,⟨Z2623,(R Z6528 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5303 u117 117),Z1121,Z1121⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨Z2878,(R Z6744 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z546,Z4639,Z546,Z546⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5434 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6040,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z702,Z4876,Z702,Z702⟩,⟨(R u126 Z1535 126),(R (R Z5601 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6338,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3715,(R Z7729 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5207 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u67 67),Z5712,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2667,Z6576,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z4111,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5343 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5854,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2949 121),(R Z6846 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z583,Z4777,Z583,Z583⟩,⟨(R Z1364 u11 11),(R Z5508 u127 127),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u75 Z2230 75),(R Z6094 u116 116),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3237 u61 61),(R Z7005 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z780,(R Z4903 u127 127),Z780,Z780⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5618 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2417,(R Z6388 u108 108),Z2417,Z2417⟩,⟨Z3517,(R Z7384 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z268,Z3754,(R Z7768 u116 116),Z268⟩,⟨Z1038,(R (R Z5244 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u104 Z1851 104),Z5745,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6624 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z4275,Z462,Z462⟩,⟨(R (R Z1204 u20 20) u32 32),Z5366,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u104 Z2068 104),Z5954,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,(R Z4825 u127 127),Z635,Z635⟩,⟨Z1410,Z5537,Z1410,Z1410⟩,⟨Z2254,(R Z6162 u116 116),Z2254,Z2254⟩,⟨Z3337,Z7055,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4968,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1706,Z1706⟩,⟨(R u64 Z2464 64),Z6438,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3564,(R (R Z7484 u108 108) u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7527 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1729,Z1729⟩,⟨(R (R Z2503 u108 108) u128 128),Z6448,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z288,Z3776,(R Z7780 u116 116),Z288⟩,⟨Z1051,Z5249,Z1051,Z1051⟩,⟨Z1876,Z5753,Z1876,Z1876⟩,⟨(R u126 Z2813 126),Z6642,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,(R Z4311 u127 127),Z473,Z473⟩,⟨(R u84 Z1215 84),Z5374,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2074 104),Z5972,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4830 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1424,(R Z5558 u127 127),Z1424,Z1424⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3633,Z7591,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z901 84),Z5010,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z6494,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R Z7850 u108 108),(R u7 Z309 7)⟩,⟨Z1104,Z5286,Z1104,Z1104⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨Z2849,(R Z6698 u108 108),Z2849,Z2849⟩⟩,⟨⟨Z491,(R (R Z4463 u32 32) u96 96),Z491,Z491⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3077 64),(R Z6928 u108 108),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z686,Z4860,Z686,Z686⟩,⟨Z1479,(R (R Z5589 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2330,Z6308,Z2330,Z2330⟩,⟨Z3413,(R Z7141 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7682 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z5045,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨Z2655,Z6542,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),Z3863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,(R Z5308 u117 117),Z1127,Z1127⟩,⟨(R u104 Z1966 104),(R Z5828 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2908,Z6786,Z2908,Z2908⟩⟩,⟨⟨Z562,(R Z4709 u117 117),Z562,Z562⟩,⟨Z1326,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1326,Z1326⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨(R u126 Z3204 126),Z6975,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4884,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u96 96),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2390 126),Z6352,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z7316 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3726,(R Z7744 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),(R Z5231 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1826,(R Z5731 u127 127),Z1826,Z1826⟩,⟨Z2674,Z6592,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4207,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1165 71),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5861 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R Z6854 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z602,Z4787,Z602,Z602⟩,⟨(R u75 Z1377 75),(R (R Z5514 u32 32) u96 96),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2243,Z6112,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7013,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z799,Z4932,Z799,Z799⟩,⟨(R u1 Z1666 1),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z6404,Z2428,Z2428⟩,⟨Z3527,(R Z7440 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7543,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4981 u32 32) u96 96),Z859,Z859⟩,⟨Z1740,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3783,(R Z7793 u108 108),Z293⟩,⟨(R (R Z1072 u69 69) u117 117),Z5261,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1893,Z5759,Z1893,Z1893⟩,⟨(R Z2821 u117 117),Z6650,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z479,Z4375,Z479,Z479⟩,⟨(R u84 Z1227 84),Z5379,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2078 104),Z5982,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z654,(R (R Z4836 u32 32) u96 96),Z654,Z654⟩,⟨(R u84 Z1434 84),Z5564,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2263,Z6260,Z2263,Z2263⟩,⟨Z3373,(R Z7078 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7596,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z5018,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1761,(R Z5676 u117 117),Z1761,Z1761⟩,⟨(R Z2608 u116 116),Z6508,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5292,Z1110,Z1110⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5787 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6708,Z2858,Z2858⟩⟩,⟨⟨(R u75 Z529 75),(R Z4539 u117 117),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1288,(R Z5416 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3091,Z6933,Z3091,Z3091⟩⟩,⟨⟨Z692,Z4866,Z692,Z692⟩,⟨Z1487,(R (R Z5593 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨Z3443,(R Z7150 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7695 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z5049,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨Z2659,Z6558,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6823,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z566,(R (R Z4738 u32 32) u96 96),Z566,Z566⟩,⟨Z1337,Z5457,Z1337,Z1337⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨(R u126 Z3208 126),Z6981,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,Z4891,Z758,Z758⟩,⟨(R Z1574 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3491,(R Z7349 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3735,Z7753,(R Z189 u67 67)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5237 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,(R Z5737 u127 127),Z1833,Z1833⟩,⟨Z2683,Z6604,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5352,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2057 104),(R (R Z5865 u117 117) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2958 121),Z6862,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4796,Z615,Z615⟩,⟨(R u75 Z1386 75),(R (R Z5518 u32 32) u96 96),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2247,Z6126,Z2247,Z2247⟩,⟨Z3319,(R Z7023 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4944,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),Z6416,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3534,Z7461,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R (R Z7562 u108 108) u116 116),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z4985 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3799,(R Z7814 u108 108),(R Z297 u69 69)⟩,⟨Z1076,(R Z5267 u127 127),Z1076,Z1076⟩,⟨Z1899,Z5768,Z1899,Z1899⟩,⟨Z2828,Z6662,Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4431 u32 32) u96 96),Z483,Z483⟩,⟨(R u57 Z1242 57),(R Z5396 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2082 104),Z5990,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z3046 121),(R Z6899 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4842,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1443 u96 96),(R Z5577 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2267,Z6272,Z2267,Z2267⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7648 u108 108),(R u1 Z42 1)⟩,⟨Z909,Z5027,Z909,Z909⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨Z2613,Z6522,Z2613,Z2613⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3835,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1116,Z5298,Z1116,Z1116⟩,⟨(R u104 Z1953 104),(R Z5795 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6725,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4579,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5431 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u128 128),Z6950,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z699,Z4870,Z699,Z699⟩,⟨Z1498,(R (R Z5598 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2346,Z6328,Z2346,Z2346⟩,⟨Z3451,(R (R Z7168 u108 108) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R Z7719 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5195 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1814 u67 67),Z5705,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2663 u116 116),Z6568,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z3999 u32 32) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1143 7),(R (R Z5340 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5839 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6842,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 Z577 75),(R Z4750 u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨Z2210,Z6080,Z2210,Z2210⟩,⟨(R u64 Z3220 64),(R Z6999 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z771,(R Z4899 u117 117),Z771,Z771⟩,⟨Z1590,(R (R Z5615 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2409,Z6376,Z2409,Z2409⟩,⟨Z3503,(R Z7360 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R (R Z7764 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5241 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1842,Z5741,Z1842,Z1842⟩,⟨(R Z2692 u20 20),Z6618,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z453,(R Z4251 u127 127),Z453,Z453⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨(R u104 Z2062 104),(R Z5869 u117 117),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2962 121),(R Z6872 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4807,Z625,Z625⟩,⟨Z1397,Z5525,Z1397,Z1397⟩,⟨Z2251,Z6138,Z2251,Z2251⟩,⟨Z3326,(R Z7031 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R Z4951 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6428,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3548,(R Z7472 u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,Z7587,(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,Z5663,Z1753,Z1753⟩,⟨Z2563,Z6484,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R Z7829 u108 108),(R u7 Z304 7)⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨(R (R Z1920 u69 69) u117 117),Z5774,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2837,(R Z6690 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z487,(R (R (R Z4455 u32 32) u96 96) u117 117),Z487,Z487⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6922,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,(R Z4848 u127 127),Z680,Z680⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5585 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6292,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z7124 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7663 u108 108),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z5034,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1782,(R Z5692 u127 127),Z1782,Z1782⟩,⟨Z2632,Z6532,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,Z5304,Z1123,Z1123⟩,⟨(R u104 Z1961 104),(R Z5810 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2885,Z6769,Z2885,Z2885⟩⟩,⟨⟨Z557,(R Z4679 u117 117),Z557,Z557⟩,⟨Z1316,(R (R Z5435 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2161 u46 46) u58 58),Z6044,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6956,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z703,Z4878,Z703,Z703⟩,⟨(R u126 Z1536 126),(R (R Z5602 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z6340,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7297,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7733,Z163⟩,⟨(R u84 Z1002 84),(R (R Z5209 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨Z2668,Z6580,Z2668,Z2668⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4191,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u7 Z1149 7),(R (R Z5344 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5855,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2950 121),Z6847,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z586,Z4782,Z586,Z586⟩,⟨(R u75 Z1370 75),(R (R Z5509 u32 32) u96 96),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u75 Z2233 75),(R Z6096 u116 116),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7007 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z782 u32 32),Z4923,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5619 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2423,Z6392,Z2423,Z2423⟩,⟨Z3519,(R Z7407 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z269,Z3755,Z7769,Z269⟩,⟨Z1041,(R (R Z5245 u32 32) u96 96),Z1041,Z1041⟩,⟨(R u104 Z1857 104),(R Z5748 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6628,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z467,Z4283,Z467,Z467⟩,⟨(R Z1205 u20 20),Z5367,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2069 104),Z5956,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4826 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1418 u20 20),Z5543,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2255,(R Z6164 u116 116),Z2255,Z2255⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4969,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨(R u64 Z2473 64),Z6440,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3566,(R Z7485 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7529 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4978 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R (R Z5644 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2507,Z6450,Z2507,Z2507⟩⟩,⟨⟨Z290,Z3778,(R Z7783 u108 108),Z290⟩,⟨Z1054,Z5252,Z1054,Z1054⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6644,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z476,(R (R Z4319 u32 32) u96 96),Z476,Z476⟩,⟨(R u84 Z1220 84),Z5375,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2075 104),Z5974,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3021 57),Z6891,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4831 u32 32) u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1428 84),Z5560,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2260,Z6248,Z2260,Z2260⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7593 u108 108),Z35⟩,⟨(R u84 Z902 84),Z5012,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R Z5671 u127 127),Z1758,Z1758⟩,⟨(R (R Z2586 u54 54) u58 58),Z6500,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R (R Z7851 u108 108) u116 116),(R u7 Z314 7)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨Z2850,(R Z6700 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z492,(R (R (R Z4467 u32 32) u96 96) u127 127),Z492,Z492⟩,⟨(R u121 Z1279 121),(R Z5413 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z6014 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z6929,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z689,Z4861,Z689,Z689⟩,⟨Z1481,(R (R Z5590 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2332,Z6310,Z2332,Z2332⟩,⟨Z3415,(R Z7143 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R (R Z7683 u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z5046 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z5697 u127 127),Z1791,Z1791⟩,⟨Z2656,Z6544,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z3864,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1128,(R (R Z5309 u117 117) u127 127),Z1128,Z1128⟩,⟨Z1968,Z5829,Z1968,Z1968⟩,⟨(R u104 Z2914 104),(R Z6789 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z563,(R Z4711 u117 117),Z563,Z563⟩,⟨Z1328,(R (R Z5440 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2183 u108 108),Z6056,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4887,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R (R Z5608 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6354,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z7322,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3727,Z7747,(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R Z5234 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,Z5732,Z1827,Z1827⟩,⟨Z2677,(R Z6596 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4211,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u71 Z1167 71),(R (R Z5349 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5862 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6856,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z605,Z4789,Z605,Z605⟩,⟨(R u75 Z1379 75),(R (R Z5515 u32 32) u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7015,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z802,(R (R Z4939 u32 32) u96 96),Z802,Z802⟩,⟨(R u1 Z1672 1),(R (R Z5625 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z6408,Z2429,Z2429⟩,⟨Z3530,(R Z7449 u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7548 u108 108),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4982 u32 32) u96 96),Z864,Z864⟩,⟨Z1741,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6462,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3786,(R Z7799 u108 108),(R Z294 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5262,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1894,(R Z5760 u127 127),Z1894,Z1894⟩,⟨Z2825,Z6652,Z2825,Z2825⟩⟩,⟨⟨Z480,Z4387,Z480,Z480⟩,⟨(R Z1232 u96 96),Z5380,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u104 Z2079 104),Z5984,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R (R (R Z4837 u32 32) u96 96) u127 127),Z657,Z657⟩,⟨(R u84 Z1435 84),(R Z5565 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2264,Z6262,Z2264,Z2264⟩,⟨Z3375,Z7086,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7627 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z5019,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1762,Z5677,Z1762,Z1762⟩,⟨(R Z2610 u116 116),Z6512,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,Z5293,Z1112,Z1112⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5788 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6710 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u75 Z535 75),Z4543,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1290,(R Z5417 u127 127),Z1290,Z1290⟩,⟨(R u121 Z2125 121),(R Z6022 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3095 u58 58),Z6936,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z693,(R Z4867 u127 127),Z693,Z693⟩,⟨Z1495,(R (R Z5595 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2342,Z6320,Z2342,Z2342⟩,⟨Z3445,(R Z7154 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,(R Z7701 u108 108),(R u65 Z71 65)⟩,⟨Z958,(R Z5052 u117 117),Z958,Z958⟩,⟨Z1805,(R Z5701 u127 127),Z1805,Z1805⟩,⟨(R Z2660 u116 116),Z6560,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5327 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5836 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6825 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u75 Z573 75),Z4739,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1338,(R Z5463 u127 127),Z1338,Z1338⟩,⟨(R Z2188 u108 108),Z6070,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3209 126),Z6986,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z759,Z4892,Z759,Z759⟩,⟨(R Z1577 u32 32),(R (R Z5612 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2402,Z6368,Z2402,Z2402⟩,⟨Z3498,Z7355,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R Z7755 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5238 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R Z2689 u20 20),Z6608,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z440,(R Z4239 u117 117),Z440,Z440⟩,⟨(R u71 Z1174 71),Z5353,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2058 104),Z5866,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2959 121),(R Z6865 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z620,Z4797,Z620,Z620⟩,⟨(R u75 Z1387 75),(R (R Z5519 u32 32) u96 96),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2248,Z6128,Z2248,Z2248⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4946,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1695 65),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6420,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3545,(R Z7464 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R Z7563 u108 108),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4987 u32 32) u96 96) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3800,(R Z7817 u116 116),(R Z298 u69 69)⟩,⟨Z1077,Z5268,Z1077,Z1077⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,⟨Z2830,Z6664,Z2830,Z2830⟩⟩,⟨⟨Z484,(R (R Z4443 u32 32) u96 96),Z484,Z484⟩,⟨(R u57 Z1248 57),Z5397,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4844,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨Z2295,(R Z6280 u108 108),Z2295,Z2295⟩,⟨Z3382,Z7097,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7650 u116 116),(R u1 Z43 1)⟩,⟨Z910,(R Z5028 u127 127),Z910,Z910⟩,⟨Z1770,Z5682,Z1770,Z1770⟩,⟨Z2619,Z6524,Z2619,Z2619⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨(R u104 Z1954 104),Z5800,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2876 u127 127),(R Z6727 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R Z4633 u117 117),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5432 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R (R Z3121 u108 108) u116 116),Z6952,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z700,Z4874,Z700,Z700⟩,⟨Z1499,(R (R Z5599 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2347,(R Z6334 u108 108),Z2347,Z2347⟩,⟨Z3454,(R Z7169 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R Z7727 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5198,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u67 67),(R Z5706 u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2664 u116 116),Z6570,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4069 u32 32) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1145 7),(R (R Z5341 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6844 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u75 Z578 75),Z4772,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1346,(R Z5498 u127 127),Z1346,Z1346⟩,⟨(R Z2212 u11 11),(R Z6086 u108 108),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u64 Z3221 64),Z7001,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z773,(R (R Z4900 u117 117) u127 127),Z773,Z773⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2413,Z6380,Z2413,Z2413⟩,⟨Z3505,(R Z7366 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3750,(R Z7765 u108 108),Z247⟩,⟨Z1025,(R (R Z5242 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u104 Z1845 104),(R Z5742 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z6620,Z2735,Z2735⟩⟩,⟨⟨Z456,(R (R Z4263 u32 32) u96 96),Z456,Z456⟩,⟨Z1198,(R Z5362 u127 127),Z1198,Z1198⟩,⟨(R u104 Z2064 104),(R (R Z5871 u117 117) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2963 121),(R Z6878 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,(R (R Z4813 u32 32) u96 96),Z631,Z631⟩,⟨Z1398,Z5527,Z1398,Z1398⟩,⟨Z2252,Z6148,Z2252,Z2252⟩,⟨Z3328,(R (R Z7032 u108 108) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4953 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z6434 u108 108),Z2454,Z2454⟩,⟨Z3550,(R Z7475 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,Z7588,(R u65 Z31 65)⟩,⟨Z895,Z4992,Z895,Z895⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨Z2576,(R Z6486 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R Z7837 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5276 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5776,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2839,(R Z6692 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z488,(R (R Z4457 u32 32) u96 96),Z488,Z488⟩,⟨(R u121 Z1271 121),(R Z5404 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),Z6923,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z681,Z4849,Z681,Z681⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5586 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6300,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R Z7133 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7669 u108 108),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z5035 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨Z2635,Z6534,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z339 7),Z3859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,Z5305,Z1124,Z1124⟩,⟨(R u104 Z1962 104),(R Z5816 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u64 Z2887 64),Z6773,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z559,Z4683,Z559,Z559⟩,⟨Z1319,(R (R Z5436 u32 32) u96 96),Z1319,Z1319⟩,⟨(R (R Z2162 u46 46) u58 58),Z6046,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6961,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z704,Z4881,Z704,Z704⟩,⟨(R u126 Z1544 126),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),(R Z6342 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3719,Z7735,(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5222 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,(R Z5716 u127 127),Z1820,Z1820⟩,⟨Z2669,(R Z6586 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),Z4197,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z5345 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2951 121),Z6848,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z589,(R Z4783 u127 127),Z589,Z589⟩,⟨Z1372,(R (R Z5510 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u75 Z2234 75),Z6100,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7009,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4924 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2425,(R Z6394 u116 116),Z2425,Z2425⟩,⟨Z3521,Z7413,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z270,Z3756,(R Z7772 u108 108),Z270⟩,⟨Z1044,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1044,Z1044⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5749 u117 117) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2745 u61 61),Z6632,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z469,Z4291,Z469,Z469⟩,⟨(R (R Z1207 u20 20) u32 32),Z5368,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u104 Z2070 104),Z5958,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4827 u32 32) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1419 u20 20) u32 32),Z5545,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2256,Z6168,Z2256,Z2256⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R Z5640 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u104 Z2482 104),(R Z6442 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3568,Z7491,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z7531,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4979 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R (R Z5645 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6452,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z3780,(R Z7791 u108 108),Z291⟩,⟨Z1060,Z5253,Z1060,Z1060⟩,⟨Z1885,Z5755,Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z6646 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z477,(R (R Z4369 u32 32) u96 96),Z477,Z477⟩,⟨(R u84 Z1221 84),Z5376,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2076 104),Z5978,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,(R (R Z4832 u32 32) u96 96),Z652,Z652⟩,⟨(R u84 Z1429 84),Z5561,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7594,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5013,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,Z5672,Z1759,Z1759⟩,⟨Z2596,Z6502,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z3822,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1107,Z5290,Z1107,Z1107⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5784 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2851,(R Z6702 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u75 Z522 75),Z4473,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u121 Z1280 121),(R (R Z5414 u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R Z6016 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3089 64),(R Z6930 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z690,Z4862,Z690,Z690⟩,⟨Z1484,(R (R Z5591 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2334,Z6314,Z2334,Z2334⟩,⟨Z3417,(R Z7148 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R Z7684 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),(R Z5047 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1794,(R Z5698 u117 117),Z1794,Z1794⟩,⟨Z2657,Z6548,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5312 u127 127),Z1129,Z1129⟩,⟨Z1975,(R Z5831 u127 127),Z1975,Z1975⟩,⟨(R u104 Z2920 104),(R Z6791 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z564,(R Z4727 u127 127),Z564,Z564⟩,⟨Z1331,(R (R Z5441 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2185 u108 108),Z6058,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3206 126),(R Z6978 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4888 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,(R (R Z5609 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u126 Z2393 126),Z6356,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z7337,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3729,(R Z7750 u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R (R Z5235 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R Z5734 u117 117),Z1828,Z1828⟩,⟨Z2678,Z6600,Z2678,Z2678⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4215,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u71 Z1169 71),(R (R Z5350 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5863 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z6859 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,Z4791,Z606,Z606⟩,⟨(R u75 Z1381 75),(R (R Z5516 u32 32) u96 96),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2245,Z6120,Z2245,Z2245⟩,⟨Z3317,(R Z7018 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4940,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z6410,Z2432,Z2432⟩,⟨Z3531,(R Z7451 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7553 u108 108),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4983 u32 32) u96 96),Z873,Z873⟩,⟨Z1743,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3793,(R Z7801 u116 116),(R Z295 u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5263,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1895,Z5761,Z1895,Z1895⟩,⟨Z2826,(R Z6658 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z481,Z4411,Z481,Z481⟩,⟨Z1235,(R Z5381 u127 127),Z1235,Z1235⟩,⟨(R u104 Z2080 104),Z5986,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3032 57),(R Z6897 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4839,Z663,Z663⟩,⟨Z1436,(R Z5571 u127 127),Z1436,Z1436⟩,⟨Z2265,Z6264,Z2265,Z2265⟩,⟨Z3376,Z7088,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7639 u108 108),(R u1 Z40 1)⟩,⟨Z907,(R Z5020 u127 127),Z907,Z907⟩,⟨Z1763,Z5678,Z1763,Z1763⟩,⟨Z2611,(R Z6518 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,Z5296,Z1113,Z1113⟩,⟨(R u104 Z1951 104),Z5791,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6712 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R Z4551 u127 127),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨Z1291,(R (R Z5418 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u121 Z2126 121),(R Z6024 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6937,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z695,Z4868,Z695,Z695⟩,⟨Z1496,(R (R Z5596 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2344,Z6324,Z2344,Z2344⟩,⟨Z3446,(R Z7159 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R Z7708 u108 108),Z87⟩,⟨Z961,(R Z5055 u127 127),Z961,Z961⟩,⟨Z1808,(R Z5702 u117 117),Z1808,Z1808⟩,⟨(R Z2661 u116 116),(R Z6562 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3881,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1139 7),Z5330,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5837 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6835 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u75 Z574 75),Z4741,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1339,Z5479,Z1339,Z1339⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6988 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z762,Z4895,Z762,Z762⟩,⟨(R Z1578 u32 32),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3500,Z7356,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,(R Z7757 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5239 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1838,(R Z5739 u117 117),Z1838,Z1838⟩,⟨(R Z2690 u20 20),(R Z6614 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z441,Z4243,Z441,Z441⟩,⟨(R u71 Z1175 71),Z5356,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2059 104),(R Z5867 u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2960 121),(R Z6867 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z621,(R Z4798 u127 127),Z621,Z621⟩,⟨Z1389,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1389,Z1389⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨Z3322,(R Z7025 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4949,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6422,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3546,(R Z7466 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7568,(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R (R Z4988 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1750,Z5658,Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z6478 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z302 7),Z3801,(R Z7819 u108 108),(R u7 Z302 7)⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z1908,Z5772,Z1908,Z1908⟩,⟨Z2833,(R Z6668 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z485,(R (R Z4447 u32 32) u96 96),Z485,Z485⟩,⟨(R u121 Z1265 121),Z5401,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6919,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4846,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R Z5580 u127 127),Z1461,Z1461⟩,⟨Z2310,Z6284,Z2310,Z2310⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7652,(R u1 Z44 1)⟩,⟨Z915,Z5031,Z915,Z915⟩,⟨Z1771,(R Z5686 u127 127),Z1771,Z1771⟩,⟨Z2620,(R Z6526 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z335 7),Z3840,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5302 u127 127),Z1119,Z1119⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),Z6742,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z4635 u117 117),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5433 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6032,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6953,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z701,(R Z4875 u127 127),Z701,Z701⟩,⟨(R u126 Z1533 126),(R (R Z5600 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),(R Z6336 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7172 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R (R Z7728 u108 108) u116 116),Z141⟩,⟨(R u84 Z999 84),Z5206,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1816 u67 67),(R Z5707 u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2665,Z6572,Z2665,Z2665⟩⟩,⟨⟨Z387,(R (R Z4071 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5342 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5852 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6845,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u75 Z580 75),Z4774,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1363,(R Z5502 u127 127),Z1363,Z1363⟩,⟨(R u75 Z2228 75),Z6092,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3231,Z7003,Z3231,Z3231⟩⟩,⟨⟨(R Z779 u32 32),(R Z4902 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5617 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2415,(R Z6386 u108 108),Z2415,Z2415⟩,⟨Z3506,(R Z7379 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3752,(R Z7766 u116 116),Z267⟩,⟨Z1032,(R (R (R Z5243 u32 32) u96 96) u117 117),Z1032,Z1032⟩,⟨Z1848,Z5744,Z1848,Z1848⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6622 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4271,Z459,Z459⟩,⟨(R (R Z1203 u20 20) u32 32),Z5363,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u104 Z2067 104),(R Z5872 u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2964 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z632,Z4816,Z632,Z632⟩,⟨Z1404,(R Z5531 u127 127),Z1404,Z1404⟩,⟨Z2253,(R Z6154 u108 108),Z2253,Z2253⟩,⟨Z3333,(R Z7033 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4966 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6436 u108 108),Z2461,Z2461⟩,⟨Z3563,(R Z7477 u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,Z7589,(R u65 Z32 65)⟩,⟨Z897,Z4994,Z897,Z897⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6488 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3808,(R (R Z7838 u108 108) u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5279,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5777,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2842,(R (R Z6694 u108 108) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z489,(R (R Z4459 u32 32) u96 96),Z489,Z489⟩,⟨(R u121 Z1274 121),(R Z5407 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),Z6004,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3069 u127 127),Z6925,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z683,Z4857,Z683,Z683⟩,⟨Z1475,(R (R Z5587 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R Z2320 u46 46) u61 61),Z6304,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R Z7135 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R Z7674 u108 108),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z5040,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5694 u117 117),Z1788,Z1788⟩,⟨Z2651,Z6536,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,(R Z5306 u127 127),Z1125,Z1125⟩,⟨(R u104 Z1963 104),Z5818,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u64 Z2896 64),(R Z6775 u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z560,(R Z4691 u127 127),Z560,Z560⟩,⟨Z1320,(R (R Z5437 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2169,Z6048,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z6965,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4882 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R (R Z5605 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),(R Z6344 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7301,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3722,(R Z7737 u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),Z5227,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1821,Z5718,Z1821,Z1821⟩,⟨Z2671,(R Z6588 u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4201 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5346 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5859 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6849,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4785,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u75 Z1373 75),(R (R Z5511 u32 32) u96 96),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u75 Z2235 75),Z6108,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7010,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z795,Z4925,Z795,Z795⟩,⟨Z1659,(R (R Z5622 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2426,(R Z6396 u116 116),Z2426,Z2426⟩,⟨Z3522,Z7428,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z271,Z3763,(R Z7774 u116 116),Z271⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z6638 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z470,(R Z4299 u117 117),Z470,Z470⟩,⟨(R u84 Z1209 84),Z5371,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2072 104),Z5968,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6888,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4828 u32 32) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u84 Z1422 84),Z5549,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2257,Z6236,Z2257,Z2257⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),(R Z4975 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R (R Z5641 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u104 Z2489 104),(R Z6444 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3569,(R Z7508 u108 108),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40686 ok40686)
