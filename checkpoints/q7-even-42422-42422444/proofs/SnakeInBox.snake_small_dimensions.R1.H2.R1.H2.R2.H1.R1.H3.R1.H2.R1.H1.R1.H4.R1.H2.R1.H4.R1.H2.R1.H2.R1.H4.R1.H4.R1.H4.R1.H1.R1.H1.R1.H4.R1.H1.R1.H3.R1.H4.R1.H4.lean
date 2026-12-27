import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s25859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937272333533268) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 8855446060660679245876) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728595) (lf 1103500667370799146) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 972886377069330470) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 1026904284635660312) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678124) (lf 131948912115770) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101272217) (lf 87963480621064) (lf 15101272217) (lf 15101272217)) (lf 3244315)) (node (node (lf 29139004497941) (lf 1008892084880998428) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216672799) (lf 981896874993221704) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305049) (lf 891789696731234316) (lf 15101305049) (lf 15101305049)) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 9371864818334892130348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 1103464381473275916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 972859988790083606) (lf 16175177901) (lf 16175177901)) (lf 864776899690758172))) (node (node (node (lf 1335429) (lf 7084252369413516525592) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1080963973643714614) (lf 2886000675) (lf 2886000675)) (node (lf 1531272257522516036) (lf 1103512763743715396) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204310388959) (lf 999917870841004080) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 647185) (lf 9371972893730832941080) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 1117012562409111610) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867210) (lf 118753161691144) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411)) (node (node (lf 99516339626117) (lf 6715425585324827770924) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575585) (lf 1117012562409111624) (lf 12953575585) (lf 12953575585)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779)) (lf 3482023)) (node (node (lf 2214830101) (lf 9371765743541136310324) (lf 2214830101) (lf 2214830101)) (node (lf 1679437) (lf 134700106907668) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 7969876230037792391194) (lf 140203907735759) (lf 140203907735759)) (lf 819754091852234763))) (node (node (node (lf 4630585349) (lf 7084360455804573614104) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 1008906378532159542) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14967054535) (lf 76969035268104) (lf 14967054535) (lf 14967054535)) (lf 3482023)) (node (node (lf 1433759) (lf 8412526031313100505116) (lf 1433759) (lf 1433759)) (node (lf 1581239) (lf 954868679756546112) (lf 1581239) (lf 1581239)) (node (lf 69825498701915) (lf 999907975236206600) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 7822239236948668891180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 882786895388868628) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 2214846491) (lf 8265006135112823734324) (lf 2214846491) (lf 2214846491)) (node (lf 15906480269) (lf 1103512760656707606) (lf 15906480269) (lf 15906480269)) (node (lf 811059) (lf 972865486348222496) (lf 811059) (lf 811059)) (lf 1080962874132037643))) (node (node (node (lf 1237127) (lf 981868287690752024) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 105557948629050) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 972858889278226440) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 1812111379) (lf 1080949679992553500) (lf 1812111379) (lf 1812111379)) (node (lf 483381) (lf 8855392024062220468288) (lf 483381) (lf 483381)) (node (lf 14967070879) (lf 8191020978444014092300) (lf 14967070879) (lf 14967070879)) (lf 3375445)) (node (node (lf 10330573015638421438472) (lf 7822284272944942678060) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 954875284410613892) (lf 134699569741832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960171) (lf 7231817313704694988822) (lf 16040960171) (lf 16040960171)) (lf 954846692946640920)) (node (node (lf 14966579355) (lf 8043699249423435006004) (lf 14966579355) (lf 14966579355)) (node (lf 16040714443) (lf 16442064932) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 882809985133166628) (lf 2007221) (lf 2007221)) (lf 136347495383051)))) (node (node (node (node (lf 548869) (lf 1144030862041055243) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 9150611980239078457396) (lf 123705863938201) (lf 123705863938201)) (node (lf 14698586323) (lf 134703462531120) (lf 14698586323) (lf 14698586323)) (node (lf 25233924184) (lf 7453376411968333201450) (lf 25233924184) (lf 25233924184))) (node (node (lf 81000834017446539126980612) (lf 8412634115505134338072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 981896874993221690) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 891800691847462920) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211553)) (node (node (lf 46732801187861) (lf 1144000075715379228) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551833775) (lf 1117004865827602504) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 7231979437793722482700) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 120407194820755) (lf 9150539918246993887276) (lf 120407194820755) (lf 120407194820755)) (node (lf 1477229061188665352) (lf 134699569954828) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1957999) (lf 7969876227838769135638) (lf 1957999) (lf 1957999)) (lf 1026906486007955484))) (node (node (node (lf 1597575) (lf 8412417942723020161048) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7527136373262611120182) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522401300) (lf 1103512763877933126) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204243271870) (lf 8781532989073698357310) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 647215) (lf 7084324429206577840156) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 1080987063388209210) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 108856349163528) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 6641530511650192507012) (lf 7527082324569524437036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5033730115) (lf 1117015860944044104) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 8191048004439824875540) (lf 195719848542276) (lf 195719848542276)) (lf 3424627)) (node (node (lf 86322065875085) (lf 954862082686664756) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495237412451287052) (lf 1103500665894404116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911023) (lf 87964151742496) (lf 16040911023) (lf 16040911023)) (lf 98965106786356))) (node (node (node (lf 2483200005) (lf 8412526029114077249560) (lf 2483200005) (lf 2483200005)) (node (lf 11745452195) (lf 1144014369366540342) (lf 11745452195) (lf 11745452195)) (node (lf 16577667223) (lf 972854491231649800) (lf 16577667223) (lf 16577667223)) (lf 3178761)) (node (node (lf 1187857) (lf 819740897981153308) (lf 1187857) (lf 1187857)) (node (lf 1581237) (lf 1035933474257174592) (lf 1581237) (lf 1581237)) (node (lf 12913288357932668928030) (lf 5534689831825006821388) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3408201)) (node (node (lf 6715326495144419672198) (lf 94562832302124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55530505183301) (lf 9371954912317672259668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 7453367392674450538516) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506559)) (node (node (lf 2080595991) (lf 9150449850652492824628) (lf 2080595991) (lf 2080595991)) (node (lf 5302214727) (lf 1103492969715548186) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7453367399271520305184) (lf 2007251) (lf 2007251)) (lf 1144013269854748683))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525132824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1008911876090232890) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 82465788182536) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 10134659219) (lf 7527136358968959959068) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 9150566950839874437184) (lf 532525) (lf 532525)) (node (lf 17114587295) (lf 7969669056758351577100) (lf 17114587295) (lf 17114587295)) (lf 3277145)) (node (node (lf 10805780631) (lf 8855301941074556616748) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 134700912082952) (lf 1630279) (lf 1630279)) (node (lf 15235375275) (lf 7231844335302459260950) (lf 15235375275) (lf 15235375275)) (lf 1008889888475185176)) (node (node (lf 1318945) (lf 9371864822732938641460) (lf 1318945) (lf 1318945)) (node (lf 15101190349) (lf 134703730999332) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 909835981346619428) (lf 8121147447) (lf 8121147447)) (lf 1008911876090232839)))) (node (node (node (node (lf 548875) (lf 1117015861950873696) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 9372026952319524274228) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 134706147213360) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 891817184522125360) (lf 2007261) (lf 2007261))) (node (node (lf 95118293049477) (lf 8855392002071987912728) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1144026463994478650) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275530) (lf 1071944679626637320) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195173)) (node (node (lf 117108257235091) (lf 9150503880653881835548) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287656606) (lf 1026937269984591944) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913024035) (lf 7969885229540465754124) (lf 6913024035) (lf 6913024035)) (lf 3162479)) (node (node (lf 981870491076804746) (lf 9371981911925203976236) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12175202411205714526218) (lf 1103492968776024076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 8191246163922941165590) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 810742494416699403))) (node (node (node (lf 1335443) (lf 774702702684110872) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 8412580088802280210486) (lf 30239724199971) (lf 30239724199971)) (node (lf 121510330671253) (lf 1103503968992739416) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 6715425576528734748700) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1117018059967332410) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 972881979022753800) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 7822230220957683957892) (lf 8412526040109193527340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624713411) (lf 1117018059967332424) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 7969714097152671875092) (lf 15906676933) (lf 15906676933)) (lf 3424633)) (node (node (lf 121506840682637) (lf 1035926877187293236) (lf 121506840682637) (lf 121506840682637)) (node (lf 15906480331) (lf 134700241027094) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 972865486348124192) (lf 1974385) (lf 1974385)) (lf 954862082686615559))) (node (node (node (lf 13221601413) (lf 819738698957897752) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 9371900852629469298742) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716375) (lf 693635708220506120) (lf 16577716375) (lf 16577716375)) (lf 3293449)) (node (node (lf 2214731785) (lf 9371765730346996776988) (lf 2214731785) (lf 2214731785)) (node (lf 1581209) (lf 7822338327135587500096) (lf 1581209) (lf 1581209)) (node (lf 140202833862875) (lf 666609713215078412) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 48929945346069) (lf 1008900880973905964) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289283) (lf 9372026969911710318676) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712081639) (lf 7453376399873705295892) (lf 16712081639) (lf 16712081639)) (lf 125353386082315)) (node (node (lf 6375596055) (lf 981883680853655604) (lf 6375596055) (lf 6375596055)) (node (lf 7449731143) (lf 134700912214048) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7453376406470775062560) (lf 2023603) (lf 2023603)) (lf 105557411708935))) (node (node (node (lf 9740205143287027277830) (lf 8043645190834743672856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 1116998268757737530) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 891795194289242120) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 10403111059) (lf 8412580074508629049372) (lf 10403111059) (lf 10403111059)) (node (lf 368669) (lf 9371954901322555981888) (lf 368669) (lf 368669)) (node (lf 193520556818520) (lf 720652908743622668) (lf 193520556818520) (lf 193520556818520)) (lf 3473755)) (node (node (lf 119307817394325) (lf 954857684640268332) (lf 119307817394325) (lf 119307817394325)) (node (lf 98531217785703672605851654) (lf 134702925594632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757540335786) (lf 882787994900398102) (lf 129757540335786) (lf 129757540335786)) (lf 1143997877296545816)) (node (node (lf 53330676293661) (lf 8855392017465150701620) (lf 53330676293661) (lf 53330676293661)) (node (lf 15101173905) (lf 16442064934) (lf 15101173905) (lf 15101173905)) (node (lf 17114800375) (lf 107756703318054) (lf 17114800375) (lf 17114800375)) (lf 116557561364552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653854679160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 954863182198292534) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 999906875724562480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6346382602072256233604) (lf 8412724187497681911832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1117009263874179130) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 3221536776) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 99516339658901) (lf 9150539909450900865052) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581121) (lf 1144030862041055304) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 5903633724897170210836) (lf 15369789603) (lf 15369789603)) (lf 3375473)) (node (node (lf 18143888236557) (lf 7527091336166825705524) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698520779) (lf 1103464382010146836) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 7305631313796454940698) (lf 17114734831) (lf 17114734831)) (lf 1026915279751708683))) (node (node (node (lf 1089541) (lf 7822194189957278826520) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 9371810780636921724982) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9003002017000365523092) (lf 675616911396012040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 8191327255104513048646) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 7527082315773431414812) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 1117024657037197370) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 999906875724562440) (lf 14832804045) (lf 14832804045)) (lf 3277117)) (node (node (lf 30238650343447) (lf 9371756731943835041836) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161600707) (lf 8265096220299510841420) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 882786895388786708) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 990879889489084556) (lf 864790089333997620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832738501) (lf 1103490770423824406) (lf 14832738501) (lf 14832738501)) (node (lf 1974509) (lf 909815090625429536) (lf 1974509) (lf 1974509)) (lf 981883680853491723))) (node (node (node (lf 73735) (lf 864774695634288664) (lf 73735) (lf 73735)) (node (lf 15839109290) (lf 9371954895824997842998) (lf 15839109290) (lf 15839109290)) (node (lf 1108007568621060246) (lf 81367081844744) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260685)) (node (node (lf 1187981) (lf 954848888547131420) (lf 1187981) (lf 1187981)) (node (lf 1116998272919437464) (lf 8855355995265201438784) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 140202833862863) (lf 7231790286609372577804) (lf 140202833862863) (lf 140202833862863)) (lf 3391821)) (node (node (lf 18143619751945) (lf 1116987273641410604) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 7969903248337021779988) (lf 2040037) (lf 2040037)) (lf 810731504870522904)) (node (node (lf 12819112095) (lf 1080962874132201524) (lf 12819112095) (lf 12819112095)) (node (lf 1827023) (lf 1103500666699710496) (lf 1827023) (lf 1827023)) (node (lf 1108019663920054450) (lf 108856349081636) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 112155286781963))) (node (node (node (lf 614411) (lf 9371810764144247308312) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 119852807815226) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 720660604922314760) (lf 15101272277) (lf 15101272277)) (lf 3326231)) (node (node (lf 14161240211) (lf 9371810766343270563868) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 9150666030031676768320) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 7453205258689818394636) (lf 15101321437) (lf 15101321437)) (lf 3342687)) (node (node (lf 1269787) (lf 1116987273641525292) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 134704670638088) (lf 15503777987) (lf 15503777987)) (node (lf 1941709) (lf 891795194289373206) (lf 1941709) (lf 1941709)) (lf 819740903148535836)) (node (node (lf 87046200935750735069642768) (lf 8855419039062914973748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 123159128408208) (lf 134704670638118) (lf 123159128408208) (lf 123159128408208)) (node (lf 17114783927) (lf 891820483057057830) (lf 17114783927) (lf 17114783927)) (lf 954875280248963148))))) (node (node (node (node (node (lf 90117) (lf 1035944469373550603) (lf 90117) (lf 90117)) (node (lf 106113677910169) (lf 9150593965840568942644) (lf 106113677910169) (lf 106113677910169)) (node (lf 6107603027) (lf 1103503965905731626) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 999917870841004070) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155085) (lf 1116976278525247512) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 136347495497786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711884953) (lf 87964151709704) (lf 16711884953) (lf 16711884953)) (lf 3277083)) (node (node (lf 46731190542357) (lf 1026906483658915868) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117047) (lf 1008918473160097864) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101304993) (lf 882782497342357516) (lf 15101304993) (lf 15101304993)) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 8265096202707324796972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964745) (lf 1103466580496564236) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941)) (lf 954848891969896476))) (node (node (node (lf 1597573) (lf 702645109585575960) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 1116992771199549494) (lf 3422871587) (lf 3422871587)) (node (lf 1531272257522515988) (lf 1103492972668338246) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204310388927) (lf 1071975465952673840) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253963) (lf 9150666008041444212760) (lf 253963) (lf 253963)) (node (lf 1387137825643986964) (lf 1144034160575987770) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 130849265991688) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 117108525670533) (lf 810742494819418156) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953567392) (lf 1144034160575987784) (lf 12953567392) (lf 12953567392)) (node (lf 1859747) (lf 693635709025861652) (lf 1859747) (lf 1859747)) (lf 3506545)) (node (node (lf 88521223397525) (lf 864790088797077556) (lf 88521223397525) (lf 88521223397525)) (node (lf 182524098199620) (lf 1103486372243030036) (lf 182524098199620) (lf 182524098199620)) (node (lf 140203907735727) (lf 7969885237237047148570) (lf 140203907735727) (lf 140203907735727)) (lf 98959939239947))) (node (node (node (lf 1409392645) (lf 810731500642664472) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1026920777310076982) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14967054487) (lf 882782497342062600) (lf 14967054487) (lf 14967054487)) (lf 3514795)) (node (node (lf 1695903) (lf 8855247889082935050268) (lf 1695903) (lf 1695903)) (node (lf 12953510041) (lf 981890277923422272) (lf 12953510041) (lf 12953510041)) (node (lf 69825498701903) (lf 972888576092618760) (lf 69825498701903) (lf 69825498701903)) (lf 3260743)) (node (node (lf 10671562903) (lf 8043600165833586163756) (lf 10671562903) (lf 10671562903)) (node (lf 46734143692867) (lf 9371972922318135263308) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577781959) (lf 891794094777827348) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 2214846487) (lf 8412580087702768582708) (lf 2214846487) (lf 2214846487)) (node (lf 121509793800333) (lf 1103469879971020826) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 1071944679626768416) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 1008889885857628184) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 918839882200645690) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 999880487445102600) (lf 53332287332425) (lf 53332287332425)) (lf 3260687)) (node (node (lf 1812127763) (lf 1116978477548388380) (lf 1812127763) (lf 1812127763)) (node (lf 483373) (lf 9150539929242110165056) (lf 483373) (lf 483373)) (node (lf 140202699612367) (lf 8781316788803793485836) (lf 140202699612367) (lf 140202699612367)) (lf 3391829)) (node (node (lf 88520954929301) (lf 8265006130714777223212) (lf 88520954929301) (lf 88520954929301)) (node (lf 1026932878448541828) (lf 134700106678280) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040878283) (lf 7305604289999667413014) (lf 16040878283) (lf 16040878283)) (lf 954846689523597323)) (node (node (lf 12819095703) (lf 8265060178308352278580) (lf 12819095703) (lf 12819095703)) (node (lf 14966972615) (lf 134702925594660) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 891817184522125348) (lf 2023543) (lf 2023543)) (lf 139646432919559)))) (node (node (node (node (lf 548871) (lf 1035947767908483083) (lf 548871) (lf 548871)) (node (lf 106113677893777) (lf 9371972909123995729972) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295916739) (lf 134703730999344) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 7969885246033140170794) (lf 2040055) (lf 2040055))) (node (node (lf 95118293082253) (lf 8265096191712208519192) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1008918473160097850) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 909815090625380360) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 46732801122309) (lf 7822338307344378200092) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551833759) (lf 1144026463994478664) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 7969849200743446724620) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 711654513434574986) (lf 9371900847131911159852) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1477229061188648968) (lf 134699570036748) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 69826572574823) (lf 8191237156723686408214) (lf 69826572574823) (lf 69826572574823)) (lf 1035913685262712860))) (node (node (node (lf 1204363) (lf 9150287705672744402968) (lf 1204363) (lf 1204363)) (node (lf 124256760709283) (lf 7822284278442500816950) (lf 124256760709283) (lf 124256760709283)) (node (lf 121510599237829) (lf 1103500669518282826) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204243140798) (lf 7969885257028256448574) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 81605370723245044590002182) (lf 774704902646890524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1117015860944044090) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 118753161773064) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 7822122132367603810436) (lf 7822230229749414133804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5033746499) (lf 1144037459110920264) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 720657306790133780) (lf 195719848542244) (lf 195719848542244)) (lf 3252619)) (node (node (lf 121506572230797) (lf 981883680853540916) (lf 121506572230797) (lf 121506572230797)) (node (lf 182524098150412) (lf 1103503964429336596) (lf 182524098150412) (lf 182524098150412)) (node (lf 17114718415) (lf 855771894291660832) (lf 17114718415) (lf 17114718415)) (lf 98960878764043))) (node (node (node (lf 4630683653) (lf 8855247886883911794712) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 8265096208204882935862) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14967005383) (lf 999876089398525960) (lf 14967005383) (lf 14967005383)) (lf 3211529)) (node (node (lf 1140957193) (lf 7084369465202851627036) (lf 1140957193) (lf 1140957193)) (node (lf 12953493657) (lf 1080969471201968192) (lf 12953493657) (lf 12953493657)) (node (lf 12913288357382577569822) (lf 5682263784414951669772) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457353)) (node (node (lf 1253401) (lf 918828887084318764) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 8855464092651374805076) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128805) (lf 7969876226739257507860) (lf 16175128805) (lf 16175128805)) (lf 83571943604235)) (node (node (lf 4228112411) (lf 9371810779537410097204) (lf 4228112411) (lf 4228112411)) (node (lf 6375989323) (lf 1103500666297057306) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7969876233336327274528) (lf 2007219) (lf 2007219)) (lf 100059450884107))) (node (node (node (lf 79791760533807327459983364) (lf 1143997876692008984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 1026926274868150330) (lf 3154468903) (lf 3154468903)) (node (lf 48933972287513) (lf 82465922400264) (lf 48933972287513) (lf 48933972287513)) (lf 3195157)) (node (node (lf 10403094675) (lf 7822284264148849655836) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 9371927879724791709760) (lf 532509) (lf 532509)) (node (lf 9371954918371161129118) (lf 693631310979350540) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359067)) (node (node (lf 119307817394327) (lf 9150449846254446313516) (lf 119307817394327) (lf 119307817394327)) (node (lf 56629748359235) (lf 16441966600) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857723248842) (lf 7305631311597431685142) (lf 130857723248842) (lf 130857723248842)) (lf 1026904286984699928)) (node (node (lf 53328528793625) (lf 8265096207105371308084) (lf 53328528793625) (lf 53328528793625)) (node (lf 16174932173) (lf 134704670638116) (lf 16174932173) (lf 16174932173)) (node (lf 8523800679) (lf 972886377069330468) (lf 8523800679) (lf 8523800679)) (lf 1008911876090232843)))) (node (node (node (node (lf 286739) (lf 1144037459715145824) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 864791188308705334) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1728659) (lf 1103489673596534846) (lf 1728659) (lf 1728659)) (node (lf 1941725) (lf 972881979022753840) (lf 1941725) (lf 1941725))) (node (node (lf 112710479093893) (lf 9150539907251877609496) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170915) (lf 1008922871206674490) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 108856349065224) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227941)) (node (node (lf 99516339626131) (lf 9371864809538799108124) (lf 99516339626131) (lf 99516339626131)) (node (lf 1144019871287591070) (lf 1035944469373550664) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504023779) (lf 8191246158425383026700) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 819754092120686644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12175256455500821782538) (lf 1103500665357533196) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 110621361578709332299202606) (lf 8781623039076013375510) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 810742500255236140))) (node (node (node (lf 1597587) (lf 7084324427007554584600) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 8486367065097252634678) (lf 56628540137507) (lf 56628540137507)) (node (lf 9003002018649834406084) (lf 1103512765085892696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 8191327254005001420868) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 810733698726395932) (lf 1695889) (lf 1695889)) (node (lf 12819292339) (lf 1144039658134208570) (lf 12819292339) (lf 12819292339)) (node (lf 15101305045) (lf 891820483057057800) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 7822230220957885309060) (lf 8486313016404165951532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14161584323) (lf 1144039658134208584) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 8191075026037589147668) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251)) (node (node (lf 121506572181645) (lf 1080962874132086836) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758980237) (lf 134700241043478) (lf 13758980237) (lf 13758980237)) (node (lf 24696987758) (lf 87964151758880) (lf 24696987758) (lf 24696987758)) (lf 954862086109429812))) (node (node (node (lf 13221666949) (lf 7084369463003828371480) (lf 13221666949) (lf 13221666949)) (node (lf 3288703013) (lf 8855419040162426601526) (lf 3288703013) (lf 3288703013)) (node (lf 16577519767) (lf 720657306387382280) (lf 16577519767) (lf 16577519767)) (lf 3178765)) (node (node (lf 3288473609) (lf 864776894657544220) (lf 3288473609) (lf 3288473609)) (node (lf 2040001) (lf 8043699256020504772672) (lf 2040001) (lf 2040001)) (node (lf 123710025195679) (lf 6272559594774731063308) (lf 123710025195679) (lf 123710025195679)) (lf 3244363)) (node (node (lf 18143619768329) (lf 1026915279751823404) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311491) (lf 9372062998708729348180) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974503) (lf 7969885233938512265236) (lf 1974503) (lf 1974503)) (lf 702645113813434392)) (node (node (lf 6375858207) (lf 1008905279020531764) (lf 6375858207) (lf 6375858207)) (node (lf 7449862223) (lf 1103489671583268896) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7969885240535582031904) (lf 1859795) (lf 1859795)) (lf 105557411708939))) (node (node (node (lf 106507) (lf 8265006119719660945432) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1144019866924613690) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 909809593067159560) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 12013723795) (lf 8486367050803601473564) (lf 12013723795) (lf 12013723795)) (node (lf 11658630516849915559964) (lf 9371972915721065496640) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1585320401457315872) (lf 720652909414711308) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162463)) (node (node (lf 14563877013) (lf 981879282807144492) (lf 14563877013) (lf 14563877013)) (node (lf 12027736542807803314182) (lf 134703328296968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857051963562) (lf 891795194289356822) (lf 130857051963562) (lf 130857051963562)) (lf 810733703893778460)) (node (node (lf 53328528744465) (lf 9150539922645040398388) (lf 53328528744465) (lf 53328528744465)) (node (lf 16174915729) (lf 134702925594662) (lf 16174915729) (lf 16174915729)) (node (lf 2040055) (lf 108856349163558) (lf 2040055) (lf 2040055)) (lf 119856096297032)))) (node (node (node (node (lf 1106053) (lf 6346382606463792283672) (lf 1106053) (lf 1106053)) (node (lf 8265006124671490523280) (lf 1008906378532044854) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933972369429) (lf 1103492972534120516) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640414) (lf 909835981346619440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7526974222789667537028) (lf 9150593950447406153752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 819754100241744018) (lf 1144030862041055290) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066955) (lf 107756703236104) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 117108525703317) (lf 9371900838335818137628) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362592305) (lf 1008926169741606984) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 7231799298206673846292) (lf 1892579) (lf 1892579)) (lf 3408241)) (node (node (lf 2214830107) (lf 7822239241346715402292) (lf 2214830107) (lf 2214830107)) (node (lf 14698537163) (lf 1103469879568367636) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 8781370839695903424538) (lf 16175194319) (lf 16175194319)) (lf 1035922479140667403))) (node (node (node (lf 872488965) (lf 8264916047727113371672) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 918834384642572342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834291348) (lf 693631310173929480) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 8781623065464292442182) (lf 3293443) (lf 3293443))) (node (node (lf 1302663) (lf 7822230220953321111580) (lf 1302663) (lf 1302663)) (node (lf 1107989974220161174) (lf 1144046255204073530) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 1071964470836232200) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 819749694074175532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 891794094777745428) (lf 65427854647335) (lf 65427854647335)) (lf 3187075)) (node (node (lf 990878240020267148) (lf 7527136372163099492404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906480325) (lf 1103492969447112726) (lf 15906480325) (lf 15906480325)) (node (lf 974947) (lf 972865486348140576) (lf 974947) (lf 974947)) (lf 1008905281637974068))) (node (node (node (lf 188423) (lf 83567716024344) (lf 188423) (lf 188423)) (node (lf 129753983303820) (lf 9371972910223507357750) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108004269683425430) (lf 882786895388639240) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293453)) (node (node (lf 1319057) (lf 981870486714007580) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 9371864829330008408128) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 7305577262904345001996) (lf 140202833862815) (lf 140202833862815)) (lf 3440973)) (node (node (lf 48930482233365) (lf 1144008871808286764) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907840311429) (lf 9371972933313251541088) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 8191264177221939052564) (lf 2040049) (lf 2040049)) (lf 810731499300257803)) (node (node (lf 14966595743) (lf 1116991671688036404) (lf 14966595743) (lf 14966595743)) (node (lf 1958095) (lf 1103503965234642976) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 891806189405683748) (lf 2040053) (lf 2040053)) (lf 116553870163979))) (node (node (node (lf 1155211) (lf 918817891968155672) (lf 1155211) (lf 1155211)) (node (lf 130854635823274) (lf 123151745351738) (lf 130854635823274) (lf 130854635823274)) (node (lf 16711885013) (lf 882790193923571720) (lf 16711885013) (lf 16711885013)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 918820090991411228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 9372026958916594040896) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321433) (lf 7969714092754625363980) (lf 15101321433) (lf 15101321433)) (lf 3375457)) (node (node (lf 50031738724379) (lf 1144008871808401452) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503843527) (lf 134705073340424) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 972859988790001686) (lf 1941677) (lf 1941677)) (lf 85765799510023)) (node (node (lf 87046201075363972919820304) (lf 9150566944242804670516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 131955221430416) (lf 134705073340454) (lf 131955221430416) (lf 131955221430416)) (node (lf 2023655) (lf 972885277557686310) (lf 2023655) (lf 2023655)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 9371954894725486215220) (lf 123705863954585) (lf 123705863954585)) (node (lf 5704933395) (lf 134702925594672) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7969849217236121141290) (lf 25233924214) (lf 25233924214))) (node (node (lf 80999653353768227677749252) (lf 1143997876692123672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 139646433034298) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709622493337) (lf 855771894291628040) (lf 123709622493337) (lf 123709622493337)) (lf 3293467)) (node (node (lf 29138736029701) (lf 1035913683047874588) (lf 29138736029701) (lf 29138736029701)) (node (lf 140200686117039) (lf 1026932871938015304) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101272225) (lf 891789696731316236) (lf 15101272225) (lf 15101272225)) (lf 3375461)) (node (node (lf 120407194837147) (lf 8412670155297269645356) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933166948361) (lf 1103469879031496716) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 7305793441184017317910) (lf 15906676909) (lf 15906676909)) (lf 954848892238331932))) (node (node (node (lf 1204359) (lf 7822122132363240767512) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 1144014369366425654) (lf 6644097059) (lf 6644097059)) (node (lf 12544182333624451366932) (lf 1103500669249847366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773386943) (lf 7305793463174249873470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 385055) (lf 6641602571436743295004) (lf 385055) (lf 385055)) (node (lf 12148170901) (lf 1026943867054456890) (lf 12148170901) (lf 12148170901)) (node (lf 999920078253801626) (lf 104457765781512) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331)) (node (node (lf 117110136348821) (lf 7084360466799689891884) (lf 117110136348821) (lf 117110136348821)) (node (lf 1597507) (lf 1026943867054456904) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 88521223397517) (lf 98960878813236) (lf 88521223397517) (lf 88521223397517)) (node (lf 1495237412451287052) (lf 1103489670777962516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114718439) (lf 7969903251635556663322) (lf 17114718439) (lf 17114718439)) (lf 98965375107124))) (node (node (node (lf 2483134469) (lf 7822230218754297856024) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1035927976699035702) (lf 11745468587) (lf 11745468587)) (node (lf 16577667271) (lf 891789696731021320) (lf 16577667271) (lf 16577667271)) (lf 3547567)) (node (node (lf 1695919) (lf 9150395794262824747036) (lf 1695919) (lf 1695919)) (node (lf 1499289) (lf 1008911876090298432) (lf 1499289) (lf 1499289)) (node (lf 69825498701855) (lf 999917870841004040) (lf 69825498701855) (lf 69825498701855)) (lf 3293511)) (node (node (lf 12282175639) (lf 9371765739143089799212) (lf 12282175639) (lf 12282175639)) (node (lf 55530236715075) (lf 8412724220483030745172) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 7969849205141493235732) (lf 131407143526599) (lf 131407143526599)) (lf 3408255)) (node (node (lf 4228128799) (lf 8486367063997741006900) (lf 4228128799) (lf 4228128799)) (node (lf 8707854107422429315212) (lf 1103489671180615706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7969849211738563002400) (lf 2023669) (lf 2023669)) (lf 1116991671687872523))) (node (node (node (lf 40133852209157) (lf 1026904284635545624) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719399) (lf 954868679756480570) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 1071938082556772360) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 3422740499) (lf 1144000075715264540) (lf 3422740499) (lf 3422740499)) (node (lf 483357) (lf 9371900858127027437632) (lf 483357) (lf 483357)) (node (lf 140202699612319) (lf 7231799293808627335180) (lf 140202699612319) (lf 140202699612319)) (lf 3473749)) (node (node (lf 10268893333) (lf 8412580083304722071596) (lf 10268893333) (lf 10268893333)) (node (lf 1026937276495052932) (lf 134700240912392) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878251) (lf 8781343815899115896854) (lf 16040878251) (lf 16040878251)) (lf 954846693215076376)) (node (node (lf 14966579351) (lf 8486421107193269551156) (lf 14966579351) (lf 14966579351)) (node (lf 16040714439) (lf 134703328296996) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 972881979022753828) (lf 8523817079) (lf 8523817079)) (lf 139646432919563)))) (node (node (node (node (lf 155659) (lf 1026943869403299936) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 9150620987438333214772) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295916691) (lf 134704670638128) (lf 14295916691) (lf 14295916691)) (node (lf 2040025) (lf 7969903260431649685546) (lf 2040025) (lf 2040025))) (node (node (lf 112710479126669) (lf 8412670144302153367576) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1080976068271767610) (lf 3691405347) (lf 3691405347)) (node (lf 52232909905947) (lf 972865486348091400) (lf 52232909905947) (lf 52232909905947)) (lf 3277089)) (node (node (lf 83417800140907063963435012) (lf 8043699236229295472668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864796144030826654) (lf 981901273039798344) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 7305793435686459179020) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 8043492070650799079562) (lf 8412697176895033917484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663051) (lf 1103489670241091596) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 8781532967083465801750) (lf 69826572574799) (lf 69826572574799)) (lf 1035913683047514123))) (node (node (node (lf 1335435) (lf 9371648634557661675544) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 8043645207327418089526) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510599237781) (lf 1103503968053215306) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203706269886) (lf 8781623061066245931070) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187975) (lf 7527046286976412385308) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1144037459110920250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 882809985133166600) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 7822230220957885309074) (lf 8043591158634331406380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 5570617411) (lf 1035953265466703944) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 7231844334202947633172) (lf 195719848296484) (lf 195719848296484)) (lf 3375481)) (node (node (lf 88521223348365) (lf 1008905279020417076) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758980293) (lf 1103512760522489876) (lf 13758980293) (lf 13758980293)) (node (lf 17114718383) (lf 882793492458536992) (lf 17114718383) (lf 17114718383)) (lf 98965375221812))) (node (node (node (lf 4630814725) (lf 9150395792063801491480) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8855392018564662329398) (lf 1417261) (lf 1417261)) (node (lf 14161600663) (lf 1071933684510195720) (lf 14161600663) (lf 14161600663)) (lf 3227913)) (node (node (lf 2214731789) (lf 819740898920677404) (lf 2214731789) (lf 2214731789)) (node (lf 1482905) (lf 1116998268757803072) (lf 1482905) (lf 1482905)) (node (lf 15101321435) (lf 5903624713299868942348) (lf 15101321435) (lf 15101321435)) (lf 3490121)) (node (node (lf 18143619768341) (lf 954857684640153644) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999717) (lf 8191237155624174780436) (lf 16711999717) (lf 16711999717)) (lf 112159246352395)) (node (node (lf 6375596059) (lf 918833285130944564) (lf 6375596059) (lf 6375596059)) (node (lf 7449731147) (lf 134700912115744) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8191237162221244547104) (lf 2023651) (lf 2023651)) (lf 954863185621057590))) (node (node (node (lf 9740205138888510980100) (lf 864774696171208728) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1035933474257109050) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 82466593488904) (lf 66526426865689) (lf 66526426865689)) (lf 3227925)) (node (node (lf 12013707411) (lf 8043645193033766928412) (lf 12013707411) (lf 12013707411)) (node (lf 434221) (lf 8412724209487914467392) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 14563877015) (lf 9371810775139363586092) (lf 14563877015) (lf 14563877015)) (node (lf 56630151028807) (lf 16441982984) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857723248810) (lf 7969714098252183502870) (lf 130857723248810) (lf 130857723248810)) (lf 1035911486239457304)) (node (node (lf 35736342732825) (lf 8412670159695316156468) (lf 35736342732825) (lf 35736342732825)) (node (lf 16175079631) (lf 134705073340452) (lf 16175079631) (lf 16175079631)) (node (lf 8523800631) (lf 972888576092618788) (lf 8523800631) (lf 8523800631)) (lf 1116998269764829248)))) (node (node (node (node (lf 548883) (lf 1117018060974129252) (lf 548883) (lf 548883)) (node (lf 8265006124671624773784) (lf 100060390441014) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14698569923) (lf 1103490773108179006) (lf 14698569923) (lf 14698569923)) (node (lf 16376496348) (lf 891820483057057840) (lf 16376496348) (lf 16376496348))) (node (node (lf 112711552835717) (lf 9371900836136794882072) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 1035944469373550650) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 111055640756232) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 9371810785588483047582) (lf 1080980466318344264) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876195) (lf 7969903243938975268876) (lf 1876195) (lf 1876195)) (lf 3309935)) (node (node (lf 1286173) (lf 7084369478396991160372) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 1103503963892465676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 720660605190799386) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94561892663307))) (node (node (node (lf 1597603) (lf 774702703623634968) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8855301946572114755638) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9003002018649834406036) (lf 1103512765488545886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 8781623064364780814404) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 7084360458003596869660) (lf 1302667) (lf 1302667)) (node (lf 12282388631) (lf 1117019159478976570) (lf 12282388631) (lf 12282388631)) (node (lf 15101305037) (lf 909834881834975240) (lf 15101305037) (lf 15101305037)) (lf 3522871)) (node (node (lf 1237015) (lf 8855247897879028072492) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 1117019159478976584) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 891794094777729044) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 720662262378037388) (lf 1116991671687921716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121509793849541) (lf 134700241125398) (lf 121509793849541) (lf 121509793849541)) (node (lf 24696987696) (lf 882793492458553376) (lf 24696987696) (lf 24696987696)) (lf 954862082686615563))) (node (node (node (lf 107762072780933) (lf 819738699897421848) (lf 107762072780933) (lf 107762072780933)) (node (lf 26941055082509) (lf 8855446061760190873654) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621060294) (lf 81366276538376) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3195149)) (node (node (lf 3288604689) (lf 85766739279900) (lf 3288604689) (lf 3288604689)) (node (lf 16711688345) (lf 8265060184905422045248) (lf 16711688345) (lf 16711688345)) (node (lf 17114603743) (lf 666609713886167052) (lf 17114603743) (lf 17114603743)) (lf 3293515)) (node (node (lf 48930482233367) (lf 1035922479140782124) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377182403) (lf 8855464095949909688410) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040039) (lf 8191246162823429537812) (lf 2040039) (lf 2040039)) (lf 702645114081869848)) (node (node (lf 10805829787) (lf 1026919677798449204) (lf 10805829787) (lf 10805829787)) (node (lf 1695947) (lf 1103490771094913056) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763)) (lf 9060286522))) (node (node (node (lf 221195) (lf 8855301930079440338968) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 112155286896698) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 972859988789870600) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 14161207443) (lf 8855301932278463594524) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8855473088855513284672) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 7231844329804901122060) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277151)) (node (node (lf 14563942553) (lf 1008900880974020652) (lf 14563942553) (lf 14563942553)) (node (lf 12027736546106405347334) (lf 134703462531080) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1974509) (lf 972859988789985302) (lf 1974509) (lf 1974509)) (lf 810733698323546123)) (node (node (lf 53330676293657) (lf 9371900851529957670964) (lf 53330676293657) (lf 53330676293657)) (node (lf 16175079569) (lf 134703328296998) (lf 16175079569) (lf 16175079569)) (node (lf 17114783975) (lf 882809985133166630) (lf 17114783975) (lf 17114783975)) (lf 125353386082376)))) (node (node (node (node (lf 1138821) (lf 6641530511643681980440) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1026920777309962294) (lf 2617548835) (lf 2617548835)) (node (lf 46734814781461) (lf 1103500669115629636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 972886377069330480) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7527046280383705464964) (lf 9371954879332323426328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1026940568519524410) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 108856349081608) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 117108257235077) (lf 9150593952646429409308) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356162593) (lf 1026940568519524424) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 7305586274501646270484) (lf 15504007363) (lf 15504007363)) (lf 3441009)) (node (node (lf 15944730714125) (lf 8264961099116549947444) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698504387) (lf 134700106809364) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 891797393312710682) (lf 16175194287) (lf 16175194287)) (lf 1116987274648551468))) (node (node (node (lf 1409359877) (lf 9150359763266782461976) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 954863182198407222) (lf 1400875) (lf 1400875)) (node (lf 14564352199) (lf 720652908340805640) (lf 14564352199) (lf 14564352199)) (node (lf 3318163) (lf 8191327257303536304202) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 8043591149838238384156) (lf 1433735) (lf 1433735)) (node (lf 12953510069) (lf 1144050653250650170) (lf 12953510069) (lf 12953510069)) (node (lf 14832738461) (lf 909835981346619400) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 10256524826167014998022) (lf 7084369473998944649260) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161633475) (lf 9371927886321861476428) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 999880487445250068) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 990879889489035404) (lf 7822284277342989189172) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13758931085) (lf 1103500666028621846) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 882793492458635296) (lf 974931) (lf 974931)) (lf 1026919677798285323))) (node (node (node (lf 319495) (lf 918817891968040984) (lf 319495) (lf 319495)) (node (lf 129753983303820) (lf 9371981917422762115126) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568620961942) (lf 891794094777597960) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3162383)) (node (node (lf 1204243) (lf 1008892084880883740) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 8265096213702441074752) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070927) (lf 7453151215494289850380) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 48929945329673) (lf 864785691287486508) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182341) (lf 9372063005305799114848) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 8191327227616722354196) (lf 136355549855972) (lf 136355549855972)) (lf 810731505138958360)) (node (node (lf 10671579287) (lf 1144013269854912564) (lf 10671579287) (lf 10671579287)) (node (lf 13893198023) (lf 1103512761327796256) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 104457765781540) (lf 2007269) (lf 2007269)) (lf 125351036928011))) (node (node (node (lf 1269899) (lf 954846689523990552) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 125351037042746) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368537) (lf 891797393312530440) (lf 14564368537) (lf 14564368537)) (lf 3162395)) (node (node (lf 1220629) (lf 954848888547246108) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 9372062987713613070400) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 891789696731217932) (lf 123710025179297) (lf 123710025179297)) (lf 3408225)) (node (node (lf 50031738740763) (lf 7822338316140471222316) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177349128326) (lf 134706147213320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 882787994900496406) (lf 16175177957) (lf 16175177957)) (lf 85765799510027)) (node (node (lf 87046201075363972919787536) (lf 8412724202890844700724) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 131956429406352) (lf 134706147213350) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781943) (lf 999906875724562470) (lf 16577781943) (lf 16577781943)) (lf 1035940071326973963))))) (node (node (node (node (node (lf 286725) (lf 1144030862041055239) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 8855464075059188760628) (lf 106113677893785) (lf 106113677893785)) (node (lf 1745107) (lf 134703328297008) (lf 1745107) (lf 1745107)) (node (lf 206716307161176) (lf 7969876238833885413418) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000833945388945089052676) (lf 7822338305145354944536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 954875276826345530) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 882793492458504200) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 46732801155093) (lf 1116978477548503068) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 1035940071326974024) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 999876089398820876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391845)) (node (node (lf 120407060603027) (lf 8486457131592242069548) (lf 120407060603027) (lf 120407060603027)) (node (lf 1477229061188665412) (lf 134699569938444) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301)) (lf 1008892087498440732))) (node (node (node (lf 1335431) (lf 8264843990133075312664) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 864791188845625398) (lf 12013887651) (lf 12013887651)) (node (lf 1531270608053633044) (lf 1103503967784779846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204243271902) (lf 7969876249829001691198) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 647199) (lf 774704901707366428) (lf 647199) (lf 647199)) (node (lf 134152566751380) (lf 1035951066443415610) (lf 134152566751380) (lf 134152566751380)) (node (lf 990912328639266970) (lf 107756703318024) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 117110136283269) (lf 810742495758942252) (lf 117110136283269) (lf 117110136283269)) (node (lf 4765294659) (lf 1035951066443415624) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 7969687075554907602964) (lf 55531981545509) (lf 55531981545509)) (lf 3391859)) (node (node (lf 121506840682651) (lf 918833285130829876) (lf 121506840682651) (lf 121506840682651)) (node (lf 182524098199564) (lf 1103490770289606676) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040911055) (lf 87963480653856) (lf 16040911055) (lf 16040911055)) (lf 864790088797028363))) (node (node (node (lf 4630618117) (lf 8264952076524132401176) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 1116992771199664182) (lf 11611234467) (lf 11611234467)) (node (lf 14564253847) (lf 909804095508938760) (lf 14564253847) (lf 14564253847)) (lf 3383707)) (node (node (lf 7600842271574581133446) (lf 9371756723147742019612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2039991) (lf 1026926274868215872) (lf 2039991) (lf 2039991)) (node (lf 12913153249393756454942) (lf 1071975465952673800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663)) (node (node (lf 12282159251) (lf 864785690750566444) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 7305793440084505690132) (lf 135805726941383) (lf 135805726941383)) (lf 3441023)) (node (node (lf 6375612447) (lf 8855301945472603127860) (lf 6375612447) (lf 6375612447)) (node (lf 1695823) (lf 1103490770692259866) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7305793446681575456800) (lf 2007267) (lf 2007267)) (lf 1144013269854748679))) (node (node (node (lf 40133852274697) (lf 1080947480969297944) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 981890277923356730) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 720658405899026440) (lf 53332287332377) (lf 53332287332377)) (lf 3326223)) (node (node (lf 5570224147) (lf 864776895194464284) (lf 5570224147) (lf 5570224147)) (node (lf 532533) (lf 8265123235300205346880) (lf 532533) (lf 532533)) (node (lf 17114587343) (lf 7305586270103599759372) (lf 17114587343) (lf 17114587343)) (lf 3490133)) (node (node (lf 119307280507029) (lf 8486367059599694495788) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026937276964839556) (lf 134700509380616) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040681643) (lf 720658406301761558) (lf 16040681643) (lf 16040681643)) (lf 981868290710913048)) (node (node (lf 14966841503) (lf 8855355988668131672116) (lf 14966841503) (lf 14966841503)) (node (lf 16040845519) (lf 134703462531108) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 972885277557686308) (lf 8121147495) (lf 8121147495)) (lf 105562176553024)))) (node (node (node (node (lf 286731) (lf 1035951068658057312) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 9371981916323250487348) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794259) (lf 134705073340464) (lf 1794259) (lf 1794259)) (node (lf 2007277) (lf 882809985133166640) (lf 2007277) (lf 2007277))) (node (node (lf 112711552868493) (lf 8486457120597125791768) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 1117004865827602490) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 999887084514967560) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 83418980732527781374738436) (lf 8412634117704157593628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1144019871287656622) (lf 1008922871206674504) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778806307) (lf 7453376395475658784780) (lf 6778806307) (lf 6778806307)) (lf 3457383)) (node (node (lf 981871590655615114) (lf 9150593961442522431532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99739700883462732043010058) (lf 1103490769752735756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574767) (lf 7969885235038023893014) (lf 69826572574767) (lf 69826572574767)) (lf 1116978478555529244))) (node (node (node (lf 1597579) (lf 6641602569237720039448) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 8265006136212335362102) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119311307415701) (lf 1103512764146368586) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1080989262411497530) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 891817184522125320) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 7822230218758660702340) (lf 8264952087519248678956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13356277955) (lf 1080989262411497544) (lf 13356277955) (lf 13356277955)) (node (lf 15369789637) (lf 7305631310497920057364) (lf 15369789637) (lf 15369789637)) (lf 3408249)) (node (node (lf 121506840682645) (lf 1026919677798334516) (lf 121506840682645) (lf 121506840682645)) (node (lf 14832738507) (lf 1103469879702585366) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762097385646) (lf 891800691847495712) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 918833285130780683))) (node (node (node (lf 10000375941) (lf 9371756720948718764056) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 9150539923744552026166) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907031) (lf 675621309442588680) (lf 14966907031) (lf 14966907031)) (lf 3260681)) (node (node (lf 3288473613) (lf 9150404801462079504412) (lf 3288473613) (lf 3288473613)) (node (lf 2039989) (lf 1144019866924679232) (lf 2039989) (lf 2039989)) (node (lf 123710025195727) (lf 666609713080860684) (lf 123710025195727) (lf 123710025195727)) (lf 3162443)) (node (node (lf 13745439023113) (lf 981879282807029804) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505150469) (lf 9371972926716181774420) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892581) (lf 8781532965983954173972) (lf 1892581) (lf 1892581)) (lf 116557292929035)) (node (node (lf 4228112407) (lf 954862082686779444) (lf 4228112407) (lf 4228112407)) (node (lf 6375989319) (lf 134700912132128) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8781532972581023940640) (lf 2023635) (lf 2023635)) (lf 1116992772206690358))) (node (node (node (lf 9740205143286557491204) (lf 7822284261949826400280) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 1080969471201902650) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 882787994900283400) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 14161191059) (lf 8265006121918684200988) (lf 14161191059) (lf 14161191059)) (node (lf 434205) (lf 9150593972437638709312) (lf 434205) (lf 434205)) (node (lf 53332690018337) (lf 720652908609404940) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 10805780629) (lf 918828887084433452) (lf 10805780629) (lf 10805780629)) (node (lf 12027628456416746422278) (lf 16442064904) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857723052202) (lf 8781370837496880168982) (lf 130857723052202) (lf 130857723052202)) (lf 1116976279532273688)) (node (node (lf 53328528777241) (lf 8486457135990288580660) (lf 53328528777241) (lf 53328528777241)) (node (lf 16175079629) (lf 134706147213348) (lf 16175079629) (lf 16175079629)) (node (lf 7986798647) (lf 999917870841004068) (lf 7986798647) (lf 7986798647)) (lf 112159246352456)))) (node (node (node (node (lf 548899) (lf 1117019160485757030) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 918834384642457654) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698569875) (lf 1103500668712976446) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 972885277557686320) (lf 2089087) (lf 2089087))) (node (node (lf 112711552966797) (lf 9371927857734559154200) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1080980466318344250) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 118753161674760) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 117110136283283) (lf 8412670146501176623132) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019320927797406) (lf 1117009263874179144) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789635) (lf 8191327223218675843084) (lf 15369789635) (lf 15369789635)) (lf 3342703)) (node (node (lf 18143888236565) (lf 819754093060210740) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758980291) (lf 1103512759985618956) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 720660605325017114) (lf 16175194343) (lf 16175194343)) (lf 94567328596012))) (node (node (node (lf 7158066364012550996100) (lf 7527046284777389129752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9150449851752004452406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9002984002601856041108) (lf 666609712007053320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 7969903275824812474438) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 810733699665920028) (lf 1433739) (lf 1433739)) (node (lf 12819292311) (lf 1144040757645852730) (lf 12819292311) (lf 12819292311)) (node (lf 15101304989) (lf 972885277557686280) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 30238247673875) (lf 9150395803058917769260) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624729795) (lf 1144050653250650184) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 999880487445233684) (lf 56631493189671) (lf 56631493189671)) (lf 3506553)) (node (node (lf 990879889489084564) (lf 1144013269854797876) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713566560397) (lf 1103489670912180246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974511) (lf 891800691847512096) (lf 1974511) (lf 1974511)) (lf 954862086377865268))) (node (node (node (lf 1105927) (lf 9371765728147973521432) (lf 1105927) (lf 1105927)) (node (lf 11611226252) (lf 9150593966940080570422) (lf 11611226252) (lf 11611226252)) (node (lf 999917878626533526) (lf 81366410756104) (lf 999917878626533526) (lf 999917878626533526)) (lf 3244301)) (node (node (lf 10805715085) (lf 918820090991296540) (lf 10805715085) (lf 10805715085)) (node (lf 2039961) (lf 8486421113790339317824) (lf 2039961) (lf 2039961)) (node (lf 15101321375) (lf 7010429357724455305228) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 48929945346057) (lf 1080958476085575724) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 8781541973183208931348) (lf 1974501) (lf 1974501)) (lf 810731499300257799)) (node (node (lf 10805829783) (lf 1035926877187407924) (lf 10805829783) (lf 10805829783)) (node (lf 1695943) (lf 1103492970118201376) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 7969903254934091546656) (lf 1728691) (lf 1728691)) (lf 9328721978))) (node (node (node (lf 352267) (lf 9150449835259330035736) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 116553870278714) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210304249880) (lf 999881586956746760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293463)) (node (node (lf 12013756563) (lf 9150449837458353291292) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 9371981922920320254016) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769312) (lf 7305631306099873546252) (lf 193520556769312) (lf 193520556769312)) (lf 3318163)) (node (node (lf 972865490711134356) (lf 1026915279751938092) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12027736546106338197510) (lf 134703730999304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941733) (lf 882787994900414486) (lf 1941733) (lf 1941733)) (lf 810733704162213916)) (node (node (lf 87045020344130017658339344) (lf 8412697181293080428596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 131956429406412) (lf 134703462531110) (lf 131956429406412) (lf 131956429406412)) (node (lf 2089207) (lf 972881979022753830) (lf 2089207) (lf 2089207)) (lf 125353654517832)))) (node (node (node (node (lf 1204357) (lf 702645108646051864) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1035927976698921014) (lf 2885984291) (lf 2885984291)) (node (lf 48933972254741) (lf 1103503967650562116) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 972888576092618800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 9150611964845915668504) (lf 253969) (lf 253969)) (node (lf 29140480991253) (lf 1080983764853276730) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 111055640772616) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 117110136316053) (lf 9372062967922403770396) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477601) (lf 1035947767908483144) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 7969669061156398088212) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 18143888187405) (lf 8412535051706494795828) (lf 18143888187405) (lf 18143888187405)) (node (lf 8043708269824413548682) (lf 134700106825748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058031) (lf 7305793443383040573466) (lf 132507192058031) (lf 132507192058031)) (lf 819754097288069172))) (node (node (node (lf 2483101701) (lf 810731499703140376) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 981884780365283382) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564352151) (lf 76968364179464) (lf 14564352151) (lf 14564352151)) (node (lf 3449251) (lf 8781623067663315697738) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 8264952078723155656732) (lf 1695879) (lf 1695879)) (node (lf 1499317) (lf 918839882200711232) (lf 1499317) (lf 1499317)) (node (lf 1826911) (lf 972886377069330440) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 10256632912558071889926) (lf 7527091331768779194412) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 1071938082556919828) (lf 15504007367) (lf 15504007367)) (lf 3416479)) (node (node (lf 1302559) (lf 8043645206227906461748) (lf 1302559) (lf 1302559)) (node (lf 14832738445) (lf 1103503964563554326) (lf 14832738445) (lf 14832738445)) (node (lf 811091) (lf 891800691847594016) (lf 811091) (lf 811091)) (lf 1035926877187244043))) (node (node (node (lf 581639) (lf 954846689523875864) (lf 581639) (lf 581639)) (node (lf 15839109260) (lf 9372062982216054931510) (lf 15839109260) (lf 15839109260)) (node (lf 1108007568218308758) (lf 909808493555515400) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211535)) (node (node (lf 1543675923) (lf 1026906483658801180) (lf 1543675923) (lf 1543675923)) (node (lf 532539) (lf 8486457142587358347328) (lf 532539) (lf 532539)) (node (lf 17114587355) (lf 7969660049559096819724) (lf 17114587355) (lf 17114587355)) (lf 3490125)) (node (node (lf 48930482233353) (lf 7527136367765052981292) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026937276964839618) (lf 9372063007504822370404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960203) (lf 693636808537489430) (lf 16040960203) (lf 16040960203)) (lf 918817895927611416)) (node (node (lf 12819095707) (lf 7822338320538517733428) (lf 12819095707) (lf 12819095707)) (node (lf 14966972619) (lf 16441983012) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 108856349163556) (lf 2007253) (lf 2007253)) (lf 126450682773515))) (node (node (node (lf 1400971) (lf 1008889885857742872) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 126450682888250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 87963346403336) (lf 16711950553) (lf 16711950553)) (lf 3195163)) (node (node (lf 29138736029715) (lf 981870486714122268) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823216672815) (lf 954875276826345544) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321377) (lf 882782497342275596) (lf 15101321377) (lf 15101321377)) (lf 3440993)) (node (node (lf 85231410240267290920763402) (lf 8265060173910305767468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 1103463281961631756) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177933) (lf 891795194289455126) (lf 16175177933) (lf 16175177933)) (lf 85771235573788)) (node (node (lf 106113677910173) (lf 8486511179185817124916) (lf 106113677910173) (lf 106113677910173)) (node (lf 131956429389968) (lf 1103490771766001706) (lf 131956429389968) (lf 131956429389968)) (node (lf 2023607) (lf 1071964470836232230) (lf 2023607) (lf 2023607)) (lf 1008922873824018516))))))
set_option maxRecDepth 524288 in
private def p25859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c36f46cd8e061b3237cc7210e1d1b7639086dc8d971c8436546f78e421c2a2e1c7430b851aee35d87168deb1aec37c46e98dee1c52179c71305e51ae638986f48d231c4c374468d8e261a32319c73d0c6518e639e86908b871c942e142f38d720bca00cc639003118d631a80188c6718cc00c462f8c5e0062766c0d100b23b327b0c0590382034c0ac803d032e3b3275dc05d1d753b76071805b1db905fe0e0817e9d1f01fc7474e6d81b639b21cfc081073d027603d809c854f1784153424b80fe092a21ac5df08690df6031837c829301840a4409b80f6026a04cc07b013114ce2ee85328877177c21d44378bbe10da219c5df086510e62ef84389c8f01f4723418d80fa06320c5c07d0315064603e81909e37059478d4f5f8b0618527aec15f03f13c0e03081d702d20522766cf0300d1058e0eb806102c63b320bfc07501c2065c0bf4f5b8a4200da7acc3bd07f53b160698ec49eaf0f047334eeb84ce035418e827e8d473bac3514f558b6e3d4e28283fc9ea3103c2534f4f8af6096a7a6c5990c591b5e06d83fa8d3b1aec36b467d8e7619f231dc0190c761a727a5c0df029a04ea7a4c033003e0d927a3c1d7018d3c267848242846f017411b466385c6234a055c66301551a5634a80889e8b232417d88d289fb13f422d4f4380ee18da7a0c6bd0c913cfe1d083fa9e7b0cac1ca4ee59dca02aa75dc26b1d753cee35f86d18e7a1b4232ec0590156197439d864900da001c75e4f35839601d479a4f39845e0b9c13f4f3785563b2a79ac0e31e670aac31b4f3185520c5a797c03b01113cb627684c88ccf199c0554f2b8c32132a794c0ab0cba1cec324806c9e4f01640a9813c9e4b19740554ebd9d7a08da393c73f0e4e170a78bcf170d393c8602c8f209e471934355407180b201c2790c03f00d13c7e0a980d104ca3b2a78ec0591d693bc618e82849d97016477886f70d3a08d400980071d953bc602c86510cee3bc2772cee504713b5e00c80ab1dae18ca78dc0e91e151b1e35d86c68d2b1a54055465f8cbe02aa781cf0303ed3c663268656847f01dc11f46b78e7e1ada78bc6f70cb518ee37b863a9e2b100c2368ea88c87190c3734f138bca1812376c73f0dd91cc639987308ccb199405546e38e7e1b8a788c20f06453a860ef83168e831d0c3a08ea09e1f0f6c0634f0d87ce13aa759c0af016a3aca785c06103c60adc0a44f0981563b5c35146a18e761a82783c4fb08b53c160f380c68d331cac34c4f038d161936395864c9d8b01747624f0182a607da31bc05b0c6d19ce06d85050431198606183168c6f02ac33086370ce6050277fc6a31dd60a0a762c03d00d1195639e86549d6f3adc14147058b863b143824ef580ee01741108ef504821a5c77ec73d0d453b9677286989df7017477a4ee18382066405580870d2b197439d86528c7b033c12a82828c631a5434e86310c7a19243628ee09df319840554ee19dc201b2360c72b0d813bde34e86f70d893bd611082369de70cac1bb4ef180d2001409d4eef810a09fc776c6551dd71cf43544ee981020f540634ee39dc602aa773c72b0ce53b9639586609dc7198c73e813a8d5f18f43574ee180120dc2337c73b0cdd3b4602d8ed09dbf016c01f80d102a63ad603480ab1d6a1922341c7130d053b1e76386949dbb072409d4edb8e761a5233fc73d0cfd1af639d86bc9db302ac33f8ed78e7a197a76ac68703f13b4e06a81f701563ad4343418f80fa063a768c0e31d9f02ac33086370ce604f2766c0e9029119d633a87130d353b2e09d80691d9319bc763c73b0c9119ae39e866a9d8b1d0c3924ec381aa3ae2760c3d9018d3afe31e869c9d7b1a74055863d0cc9064e03e81929d77088411a419381e2064a75cc27f1d6f02ac3538eb58e761972759c04f01313ac6057871f81620c5a320c6410e3d1c662f587190c3918fe398863f0e3a16ca757c5e50c8e1872756c4c109e13aae03e81929c97116422d83e31cc10c462f28e4a861f0c44060830e8d6b11bc74646458c8a1ad2754c4231d4f1b9c30386438c861cda752ce990c8f191c3a04ea38bce180a750c5e50c3d1ac639f86b08c8f191c39686069d3f259416f89529d3b1d0432386fb09e13a6e2f286069d3317b430f46b38e861aca74bc5df080e11f425d811b08691ca639485c29d2b17c431446eb8e861baa749c4930b861bbc39987289d23171c72a4e8f84ea092a38cc5b30e821d0c38c4e8d8c063a2e27883ff8e621ccc37f43f787ee02cc1ff4e89803e00cc1b04e87889e112c07d4e69866e39a2742c2830d2a1cec3534e83815e02cc27585f708b53a0605980c3042539fe03185fb06f939f638986749cf70df429f85430bb139e605c80bf006d115e2fd845700c60f741be4e778c1a39d60ba84889ce70f9c0634e718b9a174c22c46f382e2122210dc73b0de5085610d80af042939be2c386149cdb13fc735c3d907f939a604083dd073d117622e85cf08ad399e28186149ccb13e430a4e5b81020cc472d4e6387ae3986031832f06f9397e0ed84ff1cbb0f642754e5b875a0f541cf4e598bd211cc3034e578b92395625e86149ca718142958e518e5e1c1e39f87069c9f12d430a4e4d8bca15242c48e4b8c0a18743968e498e861d02723c0f9031939162f486069c87390c16f82eb11c1390e47a82e514dd3906205840d006d) (q (ReplayFast.packedGroup 6 0x3eb239cc5e90e71191632282ae8e730abc30386458c8a1ce23c0c4d50a0d1dfe82d877f05ca0b7c3c0505f8982124a7a8c08100fa3d4282dc02b016a416c0a4505d80f601f425b82090371416e03d807d02d205940da477f805602d40a481650056416c3bf807b00fa3c0c0da505ba0b60bbc3d2505b805602d41668148844f089c11485d89e770f2419583771e760e52317c05d043a18ba82cc3cd065614e41bb50578a720dd282ac07907961c2a829c26f03a63be2828c0cf01aa30f2827c21d045d41360ef818a8c3b17ac30e504b83b2031a3a0c7410e59410656682e912f13fee03090408ff712dc23c87f5880e3fea3f7c7f50fde0d2c3fd47f5869a0d1c3fa50498c821cd2823ccdf02ae3322822c5730af20e7a821c14f02ba3602820c06308b934fe13282691a7d40fe7ab8656a07b3c64042503b80fe09d406350398af215b281bc0d300d140d606f80e3199540ce07b8eaa9d9f0c8418646a381620c32131c05b1d9d08fe131827f0d4608fa818c263043e093c120501d87ba4072817c1df04ea0c32816c47906c13a9617e8ea4a057392430d502985ce26da813c9b705da256a812c8d905d629923a4c4f30e021d22811c4b30c2940862598432a03f103c251413381d6062a096c133003e04b280ec33706f90d9e2ed880a86bf0d7c0118366a037036404e43b780a20edc1988360a03317542995017898213ca80ac4ad081210d2809c6e30e0e14a42df8420a023102421c500f8bba1852804c4af0bca14541cc84a1201215aa806c1450bfe117a805c407086d40262c484bf0c35401e14482fb055d4016203843486af0d5c29950038bc21852800c5150ad53ffe257839909413d7e2f0880b8af61852401c5dd1ebd14660fa84f68a2f146428b80368ffb119421180fd037a07a427b47df881212823dfc5cf094108362d180c68403083410080c68f370494153478d8b8e15aa378c6f10f3618542f087bf05c21f7a378c7df00ea01e403982e50f1a12ec25884bd1006202c3fe8ff90de21b741d34ffd80f201cc1d3479b8af61e6c17187de9ff7049421a4ff988061252750c2751d413fde02e86c50d823afc77c800f046d3fd603c83cd0e153fce03d80d7018d3fc625784a69fdf014404d4fa781b63e9a7f6c6550d7d3fae1b88fe99e8201b27f3c1db01b63b027f2c51b0ad53f8e25b81bc80d73d040354e159fc238741c28e149fc30e041c18e169fbf01f426c84d1018e00940c644dd89ba103c2504fdd83ba03c40c54e478b0e0f1224ec49d1c8d3f6e07b818a9fb30c740e28ecc9faf073c155813a9fab103c25584cd09413e4e2bb8f929fa7062c0c780f909413bfe127821f1dfd3f4606283fa9f9f140430a4f5b8a463d6a2a3c5450a8e17627e6c4b91f97177c30a4fc989761852784c5f90c4d0ce619d83390bb109b603b826d05b63c227e3cec7046d06c61df81b101353f1635c84c89f8706c430a4fc187ae0df2387c40708651bbe38786ef09213efe2d086269f7b08747908ec704693eee03081e3018d3ee62fb84d50c553ede0f281489f6b15e42b84fb38b56189a7d8c5b10b213ebe2ba8fad8b3215ba7a3c0611e8d3eae065803b00d13ea606283f89f4f13fc10b4fa583ce0c327d1c3bf0c293e862bf86149f3f05d4282860d09113e762bf8e549ce7079c7394f9b8b5e3e6628d85709f2f166c0634f958a6a0df2344c1f9010e19543444f8d87ce3e32739c2791ce53e4e28a85709f2319b432b4f8f9f0e0ff271fce3f07a638f27c6c6251ef13e2e25c84349ddf3e1c7774f8987ae0fe2777c0d71ddd3e1e2dc86149e7b3cf43244f85806a0d8a7c1c5db0c293b563858ed49ef309e42d746699ef219a27b9cf7306193e061108edb046a0aa41864f7f8c4a0c5a7bec4b90c293dee1f28e609ef319bc09e4f778bc2176c16c4f75861e0c342fb8f7384f2189a7b8c5f70c4d3dbe2bd82589edb078c7b5c0e902913bfe1318eff04813da673e813c9ecf15e430a4f658c4a09e418a465981c6070432b86591dce1a3409d81f705520c641864f63800e3d5e32680689e9707040cb803d1d993cf633787169e6b03641de809c9e5f0cbc1b24f2b9dce04f2764cec900d13c9e25a8216866b0cd419985d89e4b076410c830d061e09e478fc5f709aa189a77ac0cf008a095476f4ef381b60fe2778c69b1cfa0502086c2e102193bbe1fe8f5707f53b9634c82349dc33bdc1b84edf80e63bba34ac0730d293af602e8ebc9cf701747724743819a3b8239fc0631cf518c602f86308e7b070c76f445788ae116239dc2671de11cce03c8f3c8e570f4c795472984de3cd2392c3cb1de51c860e18f4a8e2f070c793471583863c7a389c0731e5d1c461358ef480db0164036406980b201a2037c05900dd01ae02c806a846b017411a408980e60222120c0770481060603a8180830701d40c1437380be0dca1b8c05f06e102160398084872301e41c8436f80be0dba1bbc05f06ed0dd602f83748477017411d423980ba08e20a0c05b028104f602d813c827f016c09f413b80b604ea1c7c079071d0e4e03c8392810f01cc043424380ee090a1cac07907291c3e39987288cf71ccc33d47098e661c2236cc73f0db118d639586348d271cac349466d8e5619b2385c73b1e4918be39d862e8e071cec38846cf8e761b3a380c7030e011b9e38186e68dbf) (ReplayFast.packedGroup 6 0x34c40bb90b706c2054c1de90c719be06d4693867b83321d4a27acc630cf6429c23f8c6106fe13d43668c5a8cf7039c631867b0f86018427f848102ed1f0e0a58c5700c60184836801518ca314c29c8175101e17ec2a485d308b519ee33d837f18b613d4366876908ea2042366cb6300ae00a400d84cd20ce13fc72d90b706c2314c62f8c5507420ef48638079079230dc40c8c508cf7318427d867b18c113d662b826518b1088e11282230b8506be2e1872c81cf13b40d790a709ea039c630867b02ea314c0a584ed002b018462781c318ae018c62e805720da31646328d3f01aa0f4429c86cd06ee004400a82628d9b1b0c3608e7d1df2003409e467b817e02b41fc90ad16c643ca073c4f509da429c0d7806301ce42b47498cbe89eb13b485380bf0176018c030846108de118c402845d218613ac3e1901482c318243b740e7835e429c07387c309ea1bfc33d81610e621b3430481730edd1b360d790a70f8602fc0568b7907fa0fe4856906d1efa1b32749c1730912177c8574819808a1d0a40bc5d30b9a116a073c0bf015a0ff485380e702e612242ef8815885a3e1a073c0bf015a0ff485683f901ce1fb42ef84b91f0d1fb6012801b025e04ac3cec5e11ca9039e05f80ad035e0ff483690a701ce1b36366846f08c62012366ccc7194214e42a990f081cf02fc05683f9214e046c25c82d10e1e0d04073846f0cbf18241c585378d9a1cda073c78f03e21fb2072c26500ae197c33290a50c663afc29d853701ca039c11a85c321721cb4301876e835f1e7487b81ae8bc710b487a41af835e0e0c74585e28e8b09bc79b45e3817e02b41fe81af07060e0485380290036154c40b90ed21fa155c40a83650a16430c85988190bc6186c7498744a1fb41b471a50ed87060e0405f80ad0a722fe48768dfa835f1e7485381af0f8711bc2318471100a1dbc08f811b0f860bbc3c741af8f3a429c05f80bb015a018c61283fd20da38ec70e8e8b21fa374c0b78213035e3e1a87ec0631c02034c13880611b1e02f405d815303861c543b78f3705520b441868e2aa1f7154c1fe50f98bf642ca87bd0a702e6122421690a7091243d62ef90b0a1e73df424450f19d16205a876c3f9215a1dca3ced0a7017e02b487683fd07f242b43ce846108de118c4028d35897240123cec0631a8634d474590f1077e336c12f82550f3943c60318ba71f0d43be1d98cda9a6b018c69a50ed8702438e6a78d48a19b02ec05690cc9d173a2c3044d4f8052006c2ef85dd06ca2e926a4c0bf015a0fe41fe906d21c6353c87690eb1a9143b669c853904e20f4405f80ad07f20e841fe85b106561b52875c3af1f0d43a666681c31991439e0e18d96a1cb00ec75a50e387723e1a7c8c03b207e021a6ccc19f1f2133b66768d99033a33da676c19f032e33b2870c55706c5437e03180611ad6053c69750dd807a436e06f8ec90e2d436625790c6a1af179430d50d5873215aa869c3210431434610e90a4a19f00a400d857f0afa0d8a866c1750431432e195838ea193072476850c78176009472a818c821b100c21086e10dd6124c0cb810d02fd4316014801b0aae0d92861c5f7216543062568614a17f42fc61e819d18f142fe0cf819718753e460438f91021d3fae00b80071fd542f62858528a17712bc80147a98f520b843ea50b9827204dc76b50b78052006c2988364a16b041c2144db180c6331c29c8cbe992f35d464b81531b6142ce0318061080e116a778cef1047542c68568614a15f10b430a50ad817e02b41fe857f07f142ae0a781531a651bee81586fa8ee70ee430a47598ee61d62854c4b10c29373e6e78db50a72371a853c0bf015a156c1fe506d817e02b48364499817e00a41d78499073d42961328ebc8c6318c411b50a38ba6175c11550a1843a427e13882369cf339e41be509d87ca0df284dc51b0ae54266198839ea12f17e4314509589be3aaa36ac3910b221ba436a5093891e060a848c05306c5423e0d48132a0d7073c0a045458bc239ba15cc1b91fc603ac755416389aa3c7c7dc847920ce1e0483581630572101c2ef84550866398c2a285d89053423c8488829020e245a848c10102122232847c8491182040c4f647b38052006c1f783628eb31d4c3b081090eb11dce3d98773020e1e0a3d9c10302021eca846c72f1d271c1c294417b851605ec749508b8bea189a844c4070bfe1762151c5c10545421e2fc83030c55421620784a1203a117a841c3490a5142060ec903aa0ff118c83ec34b202541ee38d85b4a0f306e40db804f013941de1cc83c4a0eb17fc22a5073852a045c15350718982124212dc587012e096a837c48520293e66040807f1f311c76384871c84bb01ec03f858504b93f1e7e3806ca0db16dc1fe506b880e13542fb84589f5b020403f8f9300f600bc00e857920d51e962ba8fac8f2f1b9c210478589561e123c9c7a50f2e419416482e10f2541ae1b283c4a0d317a472947978f4a41943cb506180f601fc83047a585c61e923bbc07b00fa1dda3d2c2c905da1e92833c4b308f240123dbc2fd06211e16040807d09a212923bbc4b7041e06e23b2c4670ebb100c21147558eaa1ddc3ae81090ec91dde08181010f6d1d563aa8777020e1e12832c07b00fe095a831c61303711dfe05a802b02920b443bf50618b02096a82dc07f00f6096a7d6c08100fe))) (q (q (ReplayFast.packedGroup 6 0xc84792406780c6374c0328cc11a8e02fc056806707f242b403181731832039685787ec80cf374c032806300c2361466085051b8e054c6a3817308c20e1c30686cb0ede1cd43044065902a10141c08dd31982018428280651a36054c6964065998220542828d39096a1014033806502960e046e980e70ff2317430a8cc10702374c40a8505080a054c3068db501ce07441e7846118c6372403c832b01ca36f262ec3a100c2015c6bb8d69038e20041e08ce51ae234f46be474384ca1d0a40ac40502960e0466090e30bc702fc05685e307f910166608381080a05cc24090e2880b33041c08d39080a0fbc87185e38ff2183440a8488880b039c6608dd3070234e42f183cf017e02b41fe81d108c213b423f84790ede1d84304872f0dc610942028403027a131c37a86788bc7118425f80bf015a01845db8d1b0c1a05cc3b785e307fa182439786e318ba11e40b98461004a006c0978761054a37642fd84250802176262ec55d08f231722f1c17300c235dc1f785b71b1a14e42f1876c9a730e046e98cc101ce02fc0568d391baa12041fc4d39879e02fc056806100ae353c68d8d391a920fec0e885050a0235346968d4119b2054c0398c509bab33043fc80bf015a0fe41fd85011f0d374e6608dd50052006c1b0842b1ba508ce03081c703a2319a072c26501a6015c6288ef90296019436080e506ee004c11986369a87087411a4d3b80c634ec1328d428a7b162c29e46438c8618226ecc06300c2174c2e6845e9bab0ee46e9c3bb1a4218526d8c5d71b47174422f4d378c861082660c0e718bf12fc7fd4c5181a6099438582630c92001403444f596f2185208fcc25070a3062073c4f5023e314466080e707020e0c62f8d3709f238ca62fccc101ce314462f4d2984423af262fc3810706315462dcd211839315605f80ad18a91ece1358efa81cf3304628806100c61ecc6c7811f09ea316c27f8dd302a603440738c5f1c5e0104034806100c6363c27f8dd30386054c0688e01017e02f405d80ad00ae00a4324864f0d1a07e40fe8195063238741328715063a0aa471583151eca13447ef8e3b1b463fd40cc8e371a220ecc1cf4c5f98a2018c3d9811f09ea330462d8c2509f2317a409d0e107f50eee05f80ad0776433c1fd47b399820e1408f84f518a2316c40987b309f2018c60c8f868f67155c3d9481399820e1408f84f518a2316c27c8d2900c6306405680bf102534a605680bf07f6047c27a8c51198234a462d4d5d81a6018c6ec8d01007e349612a903f0e25316e05f80ad00c638e461383851c62349462d4d5b839e3cda6aac7411e2534de014801b086234ce25a83609983047c27a8c51198234cc05680bf07f634dc69080ad017e0fec8678e649aa7095475b4d3789f234dc7c34d4d8036406c69fc5810c2934f6132821d04aa1a54044836d0cae1a6411b4d3389ea047c6288cc11a6634dc2bc8e649a6f018c5bc8b7506fe2dca699c11f09ea31446608d29877634847324d278b4a18a2690c0290036177c2ee83649983018c6628cc106fe32e46908d258052006c1dc843106c134860318cc1198a0dfc65c8b7b18bf02fc0568c5b9f0e18541dd83fa98a3047c62d84fb0a022dec05f80ad18a22dec7b347f9804a006c2f087f89003400c012801b1f9604ba3fcc5df025d1fbe3f787f90692200262dc11f09ea316c23c8c5e98cb1854631c0bf015a16e41d883fa98bf0e0405f80ad00c6018427d85050a0236446ea8c2702e6054c3b086151f0e0d2c1fd85830ed5316e08f84fb18b531762c187ec98b7140423c80bf015a200c60f8c559f0e204e30a880d8af20fea401c02900360d9440183608f7717742c18e54823f047c87b84f48bc702fc05690fa823f178c073880d023e0e0c3dd80bf015a42cc1fc90ad075a41b4407c5cd0ad5047e40685e301ce047c650881321f2203a409d0a7102214ec29c860321861cb48158812901b039c8538811017e02b43ff846918aa328462e8cb70696316c4064c5d81ce429c40887ff08d23154014801b06ca328405f80ad18b70ff4836854b1b62203a62ac0e7214e20443ff84690bc60e043ff867b0c111eee1c080bf015a37ec87e8c5507f9178e07390a7102213d405f80ad00c61eec2f187ff08d23174717834b18b6203262ed0a702e612222f1c4f50bc61eec05f80ad07f21c3e25c870e8f7700a400d87bb06ca02fc0568c5b8aae0ff23ddcc59077243d23c3c5df1f0d047e07390a7102213d423a87690236047c3c382ef0f75316605f80ad07f119ee39786e3085113d603184f518ba355462c84fb1aa60e1433d8d4698a33e1c1fd467b80c631740308d1d09f6354c0ab84ff02ee34bc27c8ba70052006c83384cd06c231441de8d25036a19ec66d4c5981ce13d40318c5d017e02b4853881107fa0fe42ab8553101a203c62c8461070a11a46a387ff0772401262cd0a71022179c30187350d960e1c1a0834b0ffe315e25c86cd880e10e227ac4f507021b348714c558a72154c40746cd89ea0e041c186cc98a302fc05d80ad004a06347f18f871eb120662a783648d9b353c03080570052006c83386cd1aba34f46908d4d0902141481690b71a6642ac1d68d3701a23c843a58fd51ab600fc10e864b218e0cac69480e30c651b3683384cd0d991f0e79e8f208d9b353c0308029003613ec27f8d4b1a3e) (ReplayFast.packedGroup 6 0x40541b04027850602fc05680290036204c1dc83ad0742053c0698d21007a01a4324864b0cde19546ae8265004e31147c38e6c804f018c0138089102a093412887ed1d1e376a622c06300ae344c68781d120a90a0e069803d00c601846c7815d00d2192c32886550d5e06c4673828307423114044428380c2018c6bc8265017e02b41fd85b10506311612a8d728363348405f80ad003606c47774bc7823e34843358048901b095410e82651dea203418c86570d261a648278235053a0aa416c480d84aa02123f6c06300c235cc6f180df1fad1d6613280d31ab5047e024811f00311b3625d86cc86870a9c16c411f80c6047c33583430e8b13fc7fd44198422083c16487588687018c08f90ad06860c8420c466b817e02ec05681750fda14141098e5507f1047e2ef8f9f023d106603180bf017602b403086151cce0fe425e84b9042639dc0a58e1501a619ac1c28d851bf21064712466b81a6018c0308d8f1c0238ac20cc2651ab50d0e0318419023e02fc0568e6706860fe220cc50521990d0e30a8099817602b425e8f268093018c02480991b7d043e0e78744813300540318049003202ec012810f032a02640c58cec8133005400c804900c6043c0ca80fd21be36dc76286510d5e099406980ad0036026412682eb04fd043e03180611ad6037c07e90df1b6e3b14324864b0cd61954069803d021e10644068dc7068e0d0c0438cf71b5e18bc03c874d07663742406c0630052006c1b083a1077a021c67b465981be1962402c1c31d99196679e8ec480cb018c012826504de4134708404980ca070c0308063038e36440e08d631772006400a815901fa196473284fb09f201240bb8801037a1d4a32cc06100c62ee405f80ad07f242b41fe80e7a1b23e1a032c019002a0564068803d017e02ec0568063004a01941fc90ad07fa0e840738805101a185425c84bd095e0ee40c68ced0f0619641a585570f11196605e80bb00c601846868d851b3e085c06f86590cae38947738fd6901b03f403180610bba18446908bb918322e3c0de80df033e36641a58788900b02fc05683fd215a0fe40ac806300c2015c1d983bf0c2a2ee461180790b6e302461483cd18a1039e05f80ad07fa0fe400c8063002a2fdc0738d010ea30efc7c340e780c2018c6bc80df017e02b41fc83a1007a085c32b8ee70e2d019600c801502b2034401e80e700c919a6280880c81cf3d5c345406589da006400a815901a207e4024c0bb032a0094031801500320124676818d0956067c0308ce701be34040ac80d1007a01941dd8d0d070a344430680e718c6153c687806919fa1d44194862f0c9101960318b8f0c2901260cb819500c602ec05680250036026c25a83bd009206340328c1910190196056801b01360ecc25a8063070a01942e48c2509f61282032c0ad0036026c25a880c8093018c5e3880c8033018c00a806116ea31c406f8049197e0194644814d038604f4773868b0032140433480cd18d119a628084ed00c6018463881c3029a2dd40fc819f18d10066031806118e200540328c890386037c0a6813d0cee1abc73e867100c6322405f80ad07f20ff42d880190cd2010c0258c45077a32ca334c3a10caa018c10b8c45015a006c04c824d00c63274654826501aa0a0a10bc19f042d00661d0865500c601846388c8901be327402b819505aa31141de83b3196632f4025832900f2006410e8c9285ab010c10bc0cd010d01960318049197e2dd405f80ad00ca085c1fc90ad1ca9085e03180490a0a32fa032c175017602b428282128093018c05d80ad0052006c024841908c6107c2348cb306c219a44028065096a085c10982d510212016031806118e2054423080fd017600940bb8c570ed231f422e84cd0319019685b80648cd3012420c80290036018c20f8cb306c242dc25e806580c60192024c06300c231c40a8846101fa02ec01288050cd231140248c7d031a06ac0d28177200a1d82024c06300c231c40a880fd100a19a46228b75015a006c024809b0132161c7d14c5780c60184638815108c203f46448177032e1d4a024c06300c231c40a880df039204f4338866b032a043c0248c928cd3018c0308c7101be330463e81c90cd2315a660c0bb004a3aaa402c46100c6018480a845d099a429c3ffc7ff08de201262bc043033a043a3fcc029003612cc6994689896a3e82072c19f0d1101965ba8614802b33046e980650ff242b405f80ad07f2183407290f718a600540a58c5709111c9630a826504660f3c02b880101ce318c828853519163fdc39247f980ca33043fc850118a931a6622880d8c2a200605f80ad078235341fd457d817e02b41fd857d0fdd1fe6012801b0bc2177c5b18173025d178e2db85ae81cf02fc056860f0c263e1c1fd85830ab9019e05f80ad00c2015c5b28c6f1872011c06685011f0e0fec1d08c691a7a31b2032c06519822034033850100c6039c5d3861481cf05cc4004067901a01946e98cc100ce018c07290f71a5d039605f80ad07f202ec0ba82131cee178c72b84bd0871019e40680670082019466080e7038e034405f80ad07f2018c030805701ca34740a98d3b20da355c1e980690c9241543858d5100e643ba072c0bf015a0fe40b987f901c931761558714901b02fc05685b91019205612a80888fdb141485647518ea20d242bc874c880b)) (q (ReplayFast.packedGroup 6 0x3f3a24ec1c307420ecc24e80a1079e0394625449d80ae127464c813b188112760e180df01aa039461f849d189513d60e18c9b194e32e413280d5079e098a24ccb690907318c05f80ad1f9e0fe487583fc81cf006404480a5078205d40a5801501be015c0738c8b193e32d40e1832700961064319821d192910760e184f481cf006419583c9011202941e081750296005405f80ad01ce12641fc90ad07fa0e841e2854d0c2212f425784b90096431c85f8783083a0d2c3c485510906070c052814b0112118400a80df00ae1e3c2a58609027a1e2c39686710bce19543198217044630fa2a8cc81190631e48288265039202f224cc501090a126462a454d80ae326c643813b1885126630785dd16e60f143f740e78792037c24c80e709f619a45bd8b6916da2dbc24ec1d10ee5039e05f80ad07f242b41fe83bf0a9a070c2a8849d01aa2dbc07345519f0e2db41328b6e8a9b2da4073449d8792098a24cc49d09f619a45bd8b6916da2dbc5b381d10931127605f80ad07f242b41df861516d22db45b78b670386126606a82651da10f0624c8079093a0efc1d983c116ee185224ec0bf015a0fe43a684850cd21d3c1a38b72893301d403c807316c230ec623849918c91066338813c86db0aa481740bd81be098a052c08902ea052c00c8015070202f4052811f1b7a047c6da8bd301be02fc0568ec50c9219bc0138dcd09f60a3e1fc875107f9029605e80190702005401e808902ea052c0528db519e20e3c0658da7074234946d940a5817a02240ba8019002a0a3c05280cb01a633ca052c38f075a0e840ba814b06da02921c7c0bf015a00a400d83f9090a0d82052c03d01be33cc0528da886db00f406f8ec50c920db467c8079065618bc677436d81be3b14324866f1fae192c32a803d004a02940438195033a36ac8268d94851f02f400c8381002a00f404481750296037c67a80a51b5902f600c8381002a00f40a58089017e02b406881c3017a14041fc83a107720efc1b68659093a340a05ec019070200540a58089051e19641c780bd017e02b408f83fd180e3e1a05ec6590702106405e8d02893b067c7c8438f8386034401e814b01be00a400d84ed09f6121428881f906c20e84072838f004e341a0fcc1c301be1274773868b03f2067c681451181a2047c764849d804e386208fcd21023d0a3e00c8381002a0224240828e871f0344764428f8386034401e828f08320db2086c2171b320f2419586570ca619b4773867d0d9e009c086838e883302fc0568d211f1d0db605f80ad07f20e8402b8cff20da01cc10b8dff1be2194c1e882690e150a3e05f80ad07fa0fe41de8bf51f0d02f6068803d00d2067c0e180d1007a192c32786550d1a021417481f6814b087403980cb1e4219243378edb0c5e04f41b580a5046d026630484031a6d022604c8015017a053c00c8381007a0e0c06f80fd00c2015c20c81770e96317c044906709aa13343b087710ece100c21086e10dd6124424983c90656072409e86710cf219fc31986c706ee17ac28882230b8636ec147817e811300641c1838118b6005407e8e330112047c1b644198e8a02621b6c019002a00f41c18e031a2e38f4710807306563b14324862f1bdd026600c836d017a00540a780fd00c2429c3b78177214e0e0c1c08c5b017e02b41fc90ad0c2a02641dc8321058637ec71382ab0f9d0db605f80ad07fa16c400a80bd029e00641c0838301be0db47f08dfb21fa3b1413283d10a7219243378703004e3f5c6aa859286db02fc05683f907fa005407e83b9200a4312118c0bf0176018c0308029003611741b68361202a430c27540bd802a08c400c80fd017a1d1405f80ad07f20db669a90a70ffe118c2348810817b05441bf80df01fa018c030817708ba127483384cd0832321c0e1813d0ce219e477386550d8e1a2c1b680bc883300a400d8d21023e0eec20c90c706c112763b490a708de1dba20cc0fd217e06d43a940bd80c2018c22e837f01fa02fc05e900b19361d8423184690ed21dbc26a84190eda14e42f18cba883302fc05685350aa20ddc1fd800906560e8410b8cb50766310a1b6c06100c611741bf80bb0052006c050836d0eda43e42fd876108b6118c23481f90ede06540cb854d093a0d9463d4231802a037c00c80fd00c208c420c8c8d02ee070c3bc836d07921db409e8cc321f219c404487610caa32dc1a3804b0ebe085c1d98c488ef308c400a80fd00c210640bb874b191a070c65080df19561dce13284f581aa098a20ccb791942005405f80ad0e8a0fe48568419064232c43b9861505560b0c165820709721f343bc81090f3d10660568745017e0fe404c90ad09e908c65bc8015017602b40a5814d191a08c420c87450431106607e87730a0610ec20c4773817e02ec05683f9215a39541094231802a05346468b790776399c1dd80bf015a1dcc1fc413b808601cc06f81c3042e033432b86531dce18d4385823102750a0e0e1821703633cac32b411f877602fc05683bd07f201963fc86148093037c09e402783a204f200cc0490032005405f80ad00c200a400d811f178e009c821881300c606c468280cb007a0e84032864b00d10196065806300c235fc6f9803d004a19540438195033a377c6ce80651f7a41341558e10804f2f1c08f8049002a00640d88026811300a400d83ad1cb6) (ReplayFast.packedGroup 6 0x6323ccc72f0c091e3e39786088f170d0421347898bd6162c30d47838212041c4164779880641c23b9c4130bb11dc6809872e8edb0b9c538476b88ca10a23b4c2e714c91d9e4d482df13791d063a0860686b70d6c29947618e623c4a3afc5e50542394a30ec58b0c391d4e231846516611c9639786028e071c94381474f93660b94461474d85c2207a3a2c74505de1d2e17088dc8e8b26b417288be8e871cac39dc2e105de2362395c8bb05ca26a2392c2e705de0b8446947218bca17a44d047038e061c4e17582df11651c26231846513b51c0e45a82e513451bae4dc82df13491b8645b82e513491b561e686d4857312dc15c46df8bda3a9236dc579201109b60e5826c8d7f033c76f453d8bd614f233fc05d20a519f60688f5c8cf3011440a4671839a424a336c4af20ed19a62ef90888cbf00fc827465987a2415a323c1591e9518c606a873a8c5f074c39540bb83c202ea10bc043042d178e25a8fac82c717dc0b1459383ce3d922bec1db1f4d154602d87208a9b032c389454b8aee4002298c55306f9147e29c82d48a230f9c280c277018d131e17382e10fa512662bd85770f31094e263857b0f221eac24c85770f7a0d2403c8073074e1b6c38482530a59126624c85750f81126624c84c78f5e161c3c8849d85c61e8a24ccffd0dbe1c8c2da44838606425a20cc5f70c510f0669a836286730ce47e043bba08a15b21c7c0d305a90c4e193837285ab3fac318428f89be407a141c2e105be2102119d02505be0b9447542318212210c234884c83f320944118469105506be259843481cb00ec0724161843a09bc11a413b8812128a099c1e10265047e28f8036821b150484e40e5819640f403440e383be0adc05680f11d4205b4755840f212a17dc22a40bf86263c2418640bb87be127c27540ad81e23c2a044c5790a420e5c2b54067896e34fa032c03d206d015e03a80e303923b5a014c5e70a164234302401b8a1606bc30240198a72427a00ac0bf015a018400a8019003600a402b8383007a0e046bd8d89023e33a46c080cb00ca0fe483683a11b2614e46ba88151e2e4282032c0290036006400a806100ae0e0c1c08d89023e33a407e806502ee35b40cf81591fc61d4a032c057070601841c08d8907762ef4733405780c203f45b28c7506fe31bc1dd8065046100a6030801b003200a402b806716ca19ac6334067817e02b41fc838100ce02fc0568f8f00ce018433583b91ad1015e014801b00320054044803d0702019c62c80bb21620e84033806100ae184c25790c707720ebc6bb8ce51ac2361c03983c90e8635f205dcc59077e0e0403390b0811300a405f80ad07f2005400d8061011230e4021802900320e8410b86530d9e42b405d83b9075e31bc639832707920e4205dc06116ca1852052c4bd0379022600d802900c22d9405f80ad051d00a600d8019002a00a41c08067007a140427d850509da018405f80ad0c2a19a41dd8d691b1633940688159038e16e479f80e480cf01846908bb68053018400d801916ca3f3c28284fb00c231dc1198c6718d62d9428083bb1002019a00dc0a50112006c33585050bbe176c244401b814a0054014808901fa02fc056801b0175009e25c84388037029400a801b029e1d2c00c8381007a00a404480df09da13ec08681c301a2009c6fe86590a2207e2013c4ed002a006c0a7801907020294044846101be03f41e7802720ce19e423f87610dea1dbc04c84c6821b015c6e68db503a20f3c6288dbc803700a40528089002a006400d814d0c1a043428284fb0a02323c5b48c810e4a320a086c0fd017e02b405dc60d0912101c21c84b907f1006e01480a501120054086801b214e122200dc0fd017602b4012801b080e10e425d84b9095a084c3a9818d013642fa086c0a50112043423f876e821b022423080a50c121cd4365801501fa419c3b0838b068e0d2c3af876b0bba160c7e740bd8b0617747274029814a0224230801506821834014814d0ede197c01480d1002a00f40a690da805300a400d82831032005407e9067002a006404480a5021a02f4306846102760ffc0b0410d821a0222141c0890c1a34840528283091210ac30a90cf0a621572141c01501fa419c3fc88028363100c210413b88c213dc3b440bd9a4202fc0568057029e32041dd811f187a320c02190511f9e0fe41d080bc821b348433540e78c8e186a05ecc7f043a099440a8d3d0cae04e477240a58032005404480a5017a039c09d834102ea052c1c783a10086118406f81b11902327c066810c8363010c04181b11906322c828826507920a0c0e881c9039e323c63c8c8509f60b5435f905920da324216ac0250caa021c0ca904c8507015c0d88043010601cc06f80251dc610641558655190a021c0ca904d217d06c602180df050504ee0ba814b01be047c6238c3d187e01e41e4813b1881039e04480e7017904ee132841c81cf0eb41c740bd814a02240ba814b002a037c00c80bf015a0f040738499038612741fc83a1076602f4621819f03620b5205ec0bf015a0fe41d983a10386037c193804b017a0f4420c8655042e41b462640bd817e02b41fc83b3017a2d8424140bd817e02b41fc83a10386015c066813b017a3264134906d194513d62e485c508bd12760a581750782126406f84ed09f6121427a8327009612743f785dd0afa)))) (q (q (ReplayFast.packedGroup 6 0x11941ff4df3a09218126f8c21d0c7605826c5c5751b15340e04b8d0286b7161c1ad43578b060d5a389c2e70e2519e606786788cdb15e433641878962061a406c0cb101909ae1358f808463040c1184def8a72416477b82389bc714e477080189bbf1a6c3278069000e08da6edc075219137660298e89025537562c485b29ba7036c787420d8b4208326e8c307060a031a0b1c4b302c537362608e989b97022c12f4dc980a2014c0da4dc780f602041e24d519a6e35426dac5cf0ba203ea26ec4b109b936b62ee8cf29b57083c7f1485185f2214226ecd01094e13740f080c69b530f541fc4da78e12293e1738b5c9497292c5274d0786ba341a6d0c1d51d55367e029812e94bf297c57e4d9d81623ea26ccc411067d365664e84ea993317fc64c4d938b3a15b26c8c2df1245363e08d906e9b1b0d5420584389b17165c2b647738bf61dca67cccf91c4d35e60408d789b130bec17c893a9b0f0b7c4aa4cf99c66186471a49a185ee26820c3c18719f1295e52b9074993b02bc64e4d8585ea0c426bfc2df12b535f60ee80f1029135ee0ef8eaa9af30cc401b4d778662356e1ea839e9a6334c453d8469152534c62328d5a9a3f0bb4170895098eb0b8c170893898c331d46988c6102a6347a6b6c46510bd31d66468c7502b235b2646c14d029e32326bacdcb196e385c6a58f611b410cf619e839e9497292c2378d6a9ae70f8c1be4a5f957a0bdc52f4a2d945a13045174d71830a128a6b5ca3d1482119452346458bca191474d4d1385c60ba45394c779a2631da6b1c2f9142935861978e789abb0cbc6a44d5b88de29da6abcae305f22a626a8c5ff0ee5353e2b8859d049535364ba846512e135261498295006d341e1aa8d069a6f0a5c69b4d4780a23cd26a0c2b50bb134fe4bc898f08c6262269ec0c306f934ee224843f0bb134e62078d009a6f0a6401b4d3387b20fe2697cd2f10fa11cc5874d2f88da119443f40e78bca039a628c05d18a110862de84209a0f04946904c9f9a0e317a63bca7105fa28da594cb2918ee327c5a34d2594e60b844e54d21a0e60a9c14980369a3b14e48684c7b8bfe104c14c85d88e8f12fc3a34b37966e2cae5958c7a98f32a6c17089f494af40342444a4f94ae293a5aecb5d159a2b8c2318aee96bb31e4234846515892cde59b8b5308c62d72595c46908ca2caa551c2df1545346e17b886a9a2f299417e8a2a9a270bec17c8a229a232a6c16f8ae49a1f2ba42608aee81db03b407785d89a1b02cc06182189a0f076c0db4d05837205c40dd4d03897a391a680c4b1094109b6110826c99ff022c0dc4cfd8402031c04582b899f3105c2514cf7932a0bf44d147478e8e435a67ac57b19e712dc30a4897912e11ac5914cef908a33b623a89ce906b33b4234846d106933b64b88475107132fe0158cbe99cf0ba443b4ce588b63edc22a4cc3816202bc18a4cc198e2180a65ec34d1979147607e851c997f00740978c62997b0d2c5844cbb869a0d2c5804cb987e20fa406346cf8d9e261228ec0830379047e2fd85d90a3a047a65ac351087132ce2c486268e8317943a04491897e0e342484ca786f61522367c2ed13d9194e36786529947139c313498d869a0d2c581474982f206da37dc98d13ed187e3a4861e89e71bec2794965824a06f2475c96505ce23aa4b2c9651385270617389c09943013c0974c9f88e22c5a3c5c403054e14cc07e878a993b030c1fc4c9b88d6274a64cc4110bb11c8e3808722992b3214649c0510375323e62a90491d451d960838764991717a475381b0990b06dc0dd80d7013931f6010803506c130f6201905e98770d4c2994b29965231da4dec46508d211b443f48bb987a30ea45ac8bb116a26f2594c46708d62ca263dcb4908de2c6252bca5708c6291a321c643084931e663c8adc8e131c244ed8a0308c627ca384cc7b0e1211bc4e74c7b93a611a44f54c7988de2b02525ca4b08d2290263bc89b18e7220c231889298e317942f485e714b931be237884298d711d44e949c1938224a2634c2e91241315e25d8c5698cb07640db4c6380fa01ec0dd4c5f836e06ec06b821898b717a435a4c5984160c8a62bc40708f610ca62ac58b0b65313631f8f12892b05e424a4c4b8292117a61dcc3b1391311e1768966988b39443014c438bf61762461c0d521a122d6174892a8f2f1e5c386482d905a0b9c17788c2905b20b445a4c41938a0ba44994c3d85ce30f261fc34d20252636176898c987b0bb44b54c3b85d224da61ccc3905ce0bb44b64c3992720ba44e54bc78206213a3bec77d0e19270617489ba9373173c31549b1881e41d24b2c2ed12c923ae174893091870bb445448b5914a0ba445a42118422141a45ec693045d20b6175882c91770b9c1768960905b0bc4492477d8dce10a23bac77505de0b843be47758eea0b943d14047808e1afa411c5f70bb120662fd8548902b0b9445b481390262c9423a8898902711bc239888087ff13cc1ff86028dd71bac17382e114c11f9e00a87e69023083c15c476d85c21db2401c033004604ba400c2df13551f3623287cd0c111ffe16f89b08ed326b416f89c08ecf1d9c17087688ffb0b9c3fcc2e114cd1fbe0838f148fdb05e40dd47cf8b76180a3e6c4bd0e5e1cdc37187010ff91f0617288bc8ec317d42a447478ec21d1a3d7c58b1d5d1eae0ee879f81e2) (q (ReplayFast.packedGroup 6 0x177c0a8815b02ba03fc082847716d22d942ae81a5056e0fb45b68b6b16ce2dc402e829f00ea37c4192853116ea0dac196853b162e006c58844778c2206ec5b28b61015a01cc5b68b6b16de2dc402e826f1be23c5c0b0414380ca012c2ed85df0286224c0ad815d04fb176c2f08e4716d1050e032804b0bba177c13e84751622050c58c427d8bbe1774307888d10fa22542858f1305da1cbc41c87072106097c04b8886846318447dc8f1f0f0209e47d28dd2844b083c28341438a161d7a037c72d1c921cd437c85c50b9214f43c48369097e1152032c04b0bbe176c032806f028604240fc41938e0a14a20a1c06f0bc2176c118881c81533ee478f8781060a0c1c6e9406f8bb61784236810702062312032c04b0bbe17847d1806505de33ba032cfa30bbe209423a88fc80970b4431981430326052c2ee85db0152012c1c2855d0a8214d45fa8c2117ca301c8508ec700c9012e0a586330326012c037864f0d22192476d80a907ae050c2ee85db0bbe183c2ae85410a6a08945fa8bf1083e2c54560847704fa3faa112c5dd0bb6177c1ba82370472089410e8be5083e2c5c8348b1086eb09c41328c10815318cc0a181930096052c2ee85db1f9601bc32486bd1db6157429a80a917ee2f9c6048313843a085e132823681530c4c1ba837317ea02a40bbc017046d050e0c9804b08c217142e4814302d239b422c41438bbe17741af83bd07420d040a5877f0706050c4c28bd5171e192c32a82168287177c2ee835f077a03f430881bd08c205dc1d683a1029617241eb844f0286141c25083fd0f3e03245c180690c96193c32a868d010e2e1433e8b948eff177c2ee835f077a03f430881bd08c205dc1d683a10296176c2f085c900de3f5c324864b0d7a19543bf844f0286141c25087090f3e3e7c5c1846511f91dfe7ef82170efd3f7e5c7836f17213e7e5878109120126162ee85df00de01a41c180cb18322f5c5c746339fbe2dcc20f8b6b032617742ed855d0a6a012c0a584610bbe183c5b68b6f00ba099410e82370d2e1a6c34f86550d221b1c7f08ff10c662d8412f82550cf20d244c2463387ae184406c83fd07f60ecc5bb8079065218cc06f8b6502d23e7a7f8c5dd0bb615742ef860f0bc2273c23b837b05da3fae276897107fa0fdc047c08f04bd3f865b98b751f960c4a7efcb6b032617742ed855d0a6a177c1af83a116da2dbc132821d046e1a5c34f86550d8e19e45b080511fbe3cbc5ba4fdf8bba177c7ef837f17ae2dca7efc5dd0bbe0c4c1b98b73064a0d92025c5dd0bbe00f4021804b16e62d845ebc3bd06bd293e1de8fee8eff2f541b78bd68ea7073c024420585ce2b720c9c2d1149e1d4c23086110b8a1724030877f07da0814063819308b205a428342058c2208146c9c4d70a0d1dfe230877e8327064c2e3860f1b25064e52784cd09ae118407e861109fe05dc0c981b7048a17844164fd78bb6177c2f08b1713b604244834fcb9f9630641c18b729f970dfc1c28b749f93139c7df477f8b8a172401780b90a62116c0a2877e9c2b3e9403085c50b923854063475387ea293a116c5e10bb6177c38485dd1a7e08b45a6875316b1293e2f085db0bbe1c241688a4e9f5b0b846984fa98bba177c7974fa78bb61784426846b13b53e962e285c903b6075c22c4fa38bb6177c2f089f31126040448c4fa19232041c462475581fa18442ef85e118c61d5254aca9505c227ba7cfc44f0a0d050e2e285c9028611640ed817680c317142e4806100c6116a7c7d09d08bd3df62bd851b0ad93d667be887305923d627c2c2751f493e062ef8fc89efb0b7c43141339fe204cc2504f65a0261c927b0c0211f093d760698f209eb3211c7abc2e110c53d2e2d284829aa3354401b4f3f8bee13a43154f39881e0cf279ac96d12ce18744b44f2b863a099c77a4f298bbe4302793c4c121ad3c9683384b308f2014c2194d8b8a36362a78bc255019e005c0048f098d2e1a6431c86ab1e713c161d9804f203503be07580ef09453bee25d84389def165c7f24d2b80fe09dc6e94ceb8c2206da0cbc19f032e33aa691c26f047128ce57b8a6d05fa28ca28fc3d10a3d2f0e6e8862a9707348c5e1819f1705348e0ce8197170906666688d23033234aa6f1c22107a2378a6f9cdf30b6936060fd8cab8d1a1ab2636cc6d02be054c6c04c6d98da05546554eef8bbe408a113c22704953b960ef8fd29dc70f7c84c4ee1844e3a3a76fc0af01860fea764c01f1d913b5e019801f0af215dc1b14ed185c2255a11fc21f049e08fa764c03306c50cd601a803305360cd272ec1e51cb93b1662f81d7036d3a9e0088ea5802e3af274cc3d309e1380e2bb8e028563016c02e82b09d27160412c461b89561344251458d8b1a130c30d44cf899e0f542504e53895a0a3a728c2ef1251391e10782d89c7b0b844a54e338bee189c26f8e3187be0e7a717c5d70ba2116241dce2f1076119441c498f9312263c233883c9c5f11cc23689829c43162c3db471d8b661c74294459b87aa166c2b54e1987e63c1245fc39d09411d2e47782c90e9622fa213c4df1a710e3e132838e85431c1c371852d0542109a70acfe707ae1152708c0591e510dbe1e4832b06dd08a612582290ad519f627781c70cf9380e28a856c9c0316642b6413b895a04ea6ffc0d300d937f61e8821d1bc537ee1c6856a9bf3) (ReplayFast.packedGroup 6 0x332c0e5807503ca334402e8677015600ac0128161078e031c3618ce10d5a1a6c5bf80db199a335418e82850b62151c66d83c919ba349429a87b30ace334a692c5af0ac618842ec454796fe151a361cb7f079e336c2a3c547213919de012802b02c20324787462f81e2332c66880250056058467186770192031c1eb83d907aa336c6708cdd091e4164361862e8cef338c0788ccb0396334402e807503ca19dc1398ef90d821dfc66d8539101f3a941bb477f80663f0233bc5fb01ea03cc5bf851b0bb109ce07980f107a60f446708e8719b509be0a98bc683cb2ca466841e3901e189a0b0c161186d066e1e7819b19b505860b08cd703b2078c0ef8ccd199240d40f281fb9cfa1c5a0f2c16119ae34bc0ec8ccd01a2193c0eacf21199d066e1e983cb19c605dc66e416182c233520bbc337021905860bb81611992075c66680d103ba332c03a81e519c206fc06180af063a066c0fe84ed07fa3344137805d037e16c42db863119c61dfc353419b82ee058466481d7199a03440ee8ccb00ea07946708cd104de01740df86870d1a1c2c6ef83cf0a6a349466d417782c233240eb8ccd01a20774665807503ca3384668826f00ba06fc06180af02ee09cc67185b707fa13b42238cdb079e02ac3468cd5063a066c0fd4161818602bc0b0817704e6054c6718f551999058666882ab04de05840ea8ccd01a23ef466741618cee3afc66882ab02c2333a697c1d903c633340a98cc89a53159c66e4d258796346e80e8cdc99e3034c61b472999b2398c66d41d583ae07546648edd19951b0e35c86c282ef05dc139ccdf208e057c0eb8ccc82ef346c0bb8ccd03ae07540ec8cc91996335c6688ced0e5105de6688d1b02a633242238cdb01a206fc02c81e319ae09cc0ee8ccb00ea3be434c86c119e205dc1bb4cf18a7233c268dc3d31a3233840f290469a330f441e98cdb08823382678c44719b533b60698cd484770df41978cd8801f073c02d82ab001e3be431b8699002608ea007c00d001e3bc263bc07704424292639cce3018a02c41e883d319b633841bc851b1b160eec26683fc9887052c0a98bf7829233225e3c0db19992e0e009823696a70e0c27d8cde968f0714133870a9653099466a4b118886337a362cab30a721b1475f90a0956f01dc6944711888633221b8c53907a21b0434c8371002e0062351c24f0e211966664844f19c1038e66490471e6d01ae0b68c370706337a004c1bf00123334781816901e2332c0e58cd706421a8c2024009837e07040e381c51996338466b8cd1089e038c6698cdb1afa30dc0b68cdf0706052c0048ce304f23dfa004cde30cb200240354ab38a720c9c1e883769537113c2988ce107fa0f4c30c81d31e59297e18e81c51b0113f627e845e937b3f24063488b9652209e69789bd08ea11bc4454825904a209c232882a94bb349416f9028946725ac16f895893471e7c17182e9134528c65198ab705ee297250fca5b15e60bdc559498f931e28c417e8a6a931f0bec17c8a1c888b28cc17d82f9143d10f6222843d0bb126164a2893d128e0bf44b649459b12251417b895a90af1c6c68d88788e371c6c42b48f398ee297a451ca2f05fa29a244fc15702ba057c68c489181a23c02447c2df129920ee41d898e90a71c1444a485188a6176241cc4b11ae11e7e17382ed05c2251a3ccc28310b20b9c41f478997d61e0e00d8b9c8eff0f4c385476f80a604c23afc50509111d560288fa88e37214442947058f062f1c46343bf81b20efc69946f9845215ba348c2f905f6286a33ec2fb1ac518ce5288a9b05ee2b9224bc2eb05be23521dac3b5092e3b8a2a6c407188514f609284bb18c5108e2018103084514ee2c2825e89af15ec7cc44778b0e395220fc08100fe426a20dcf9b0add06760ce8cf0816b02dc05a879306190dee01a803305350dae47a88f90c3a23ca14fc585201d08c603f80811f25050e26f8f7081ff17742ef8c071e5e3022032cf190a9901862a4855c8097184410781b6803703f42ee804b00ca006c20f841b01fe041c0a184691102006c07e804b00ca107c20d80ff020e050c234829f0eaa118403085df1a5e08c4442429f803603f40258065083e106c07f81070286179415087988287176c2ef8c730bb603fc230889b053e050c2ee85df07de0d7c196c5b71841050e2ed81430b120fb42ed876f0c22171c307820f0a0e0c8c1fa84d7207615b214fc5db1136177444f80ff0b8e183c45182a10e3616cc2c4856b05ce21dc6d5827d876603641ea83fa82870b9c43b40ff9f4e1784037c46908da210a00dc04b0bb6177c2f0801b108a33b44f9401b8036012c2ed85df00de224c237887c80df176c00d85df08e211cc58b401b88c2018400d85df0096176c5a3888b08ea34ba00dc06500961d5423080fd0bbe08c400d806f111e177c176883901fe36ac082c2e710dd03fe2ef887d0bba022c04b835f1f96154c1bd83fa80df019402585db0bbe05440ad815d00de2d4c5b2827d05820adc6ab8b7080df041407f815d02a2019402580fd0bbe11d458c85e51e261cb4359806f1b5611dc8038ac080df177c2ee8b1105da25c404b835f16e62dac293875e80370194025875508c208c40a184610eaa08c42ee85db0bbe006c446889310fa22542858f130e5e01bc383889121060fbc443401b855214d407e85dd0bb6))) (q (q (ReplayFast.packedGroup 6 0x336c2a08e6083cb00640b08edb1d760aa47818cc90556335c13c832104d5073661b80db07b605845bf807f04ee34ac7a38063002a336c335904700e23d041b78d28827b0cbc08640f78af6097a078ceab199502ee0e3905481430c740fe402d803200b400e802f010233741e48cdb0a8239e202ecccd186e3354668802502c21c5462e82a91efe335a015c5351bbd009613c8cd118ba335a00cc16116fe00ac012803300ba33240508cdb0032332c07b80f901e20f1c1e883cf0792338c6708cdd093e0e7c2b185d90c42397c05d8ccd197209e46688cd519ae317461b40f180ba33240f280dd004a00ac0b080f119c208640e68ce3027a0f9c06380db199a335461b8153083907360508cdb19a214e40788ce10432073402e8cc903ca0094015809f03863f9c666421999a2028466d805d1992079410c8453046a338c29c800f19ae09d466987b30d3e1b1c82c8ab319ba396c66c423599a2017466481e501ba09e413b8cd719a6073c1558f42843333440788ce10032332c02e8cc903ca037424f8cdd00f2114c10c8ce304f2335c0e78f328433006466580f119c2127c66e848b19a2028466d85391e750736012802b02c2032476040f199a233540788c36830714e404f40f199e2017466481d10142336c0f2809f0a72338c078813d80ee01e46948cd281e3017466481e503a2006466580f701ba098c31b814b02a6411c15482ab199a183466b83210685027e7fb8ea706ed006600c8ce307b63354678805d199207240f2807500b604f433386f519a203c41558cd70552027c00c8ce302c23dfc670831700ba332400c8ce3039200cc5bf86170996122c2478cdd073e157c1d78614827b01746648cd101e20aac66b82a919aa027c00c8ce30142336c0b083cf1efe3382078ccd5013e334402e8cc9004a00ac0b080f1078e031c06d8c370e2a3332078ccd519e203c204fccf10032338c668805d02f236d466481c90142336c0f280dd02c209e413b8cd719a60aac16d809f01e2060c1e7848b19c216b478684131e0d006622980a119b60f44668853900ba33240e4807500b6079433286671d7e1b1c00c40f180ba332403a81c901ba079431b40a199a20174664803316fe02840e881c919c2332c1f180f701f21cfa050ccd500ba332407882ab19ae30dc3bf853503ca037467880a1064233340a98f691bbd02863bf81e5014214d402e8cc901e20aac66b813d05520584186413d84ea33546698cf1156d028661b80f10552017466481610142411c0a98d19199a338c66882ab19ae09e476740a18142029c3bf853500ba33240f280dd043204f20a0ccd72076334a078c3d7186e3354019837d00ba332406e816116fe03c42208ce103a2050473e81cd0296054c66680db0a0a0ff41fc8f9d04250736678853503ca0732078ccd519e200cc1be8535082639fc02e81e508b2411c07882199cfa07366ef8cd0827f37fc003823481e3017466480dd0882411c09f409f8d021a64110806b855608d202ec1e501ba2dfc07880f301ea332c03a826d013e0734671827904ee335466b8cd319a233c416d805d00d6336c2278ce110a2337433883cb1db101ae13681cd19c6335466880f1199609e466b827719a60b6c1108cf103ca30dc10c814b00d601c432486a10485086613681cd19c63344139827719a602c466a827919ae3aec15480f119960b6c6788161199e095c127823f128a0c6418e8fb904323332139c26d039a338c66880f1199609e466b827719a60b6c11081e50655073666a8cd119e2073467083d3013e01740788ccb00ea079477c86c10cca3afc1398cdb0a72006633b801884e709b406280f501e600cc5bf873e847719747088535008208ea0e6c1cd07a21ab20e6ccf1186e027c02e80f1199601d40f28ef9089e336c1398370813f09b405880f119960794012802b013e07340e58ce119ae39cc6718c3719a2113c66d851f04e70e0c588426d805600940b08451018e2f1c2a38ce304e603c466581c10c5e151c671802b004a058422880c70192334402e807503ca1994374826d0b2918be3418cdb08a200cc7ca426d81e2332c0e084510d06336c01986171f2a33440788ccb00ea0794015802502c2114406380c904da18bc66b46838a8e338c015802502c2114406380c919a203c4665807503ca14e41e880db199a07047fb880e8cef005c1bb454782c209b466b8547028e0c5a317cf311cf5151e015802502c2114406380c904da335c668805d01e2332c03a80f501e607945bf86170c4618942ec8ce1039a158c66e83cb091e02ac35c84ca88a31144229cced186d11461368cd708a20adc004445187aa03c4665807503ca0f1c668805d0cce1a742288cdd078e01d40f2805d0cce1a742a58453091e0f646704453878e00cc00f839507260ca41d0836319b111461e383e507ce0f8466d8ce119ba123c399432b8d2e3bf4121426d8c5e0cac33b80f11996334407980f50d8601745bf84510bb21594136432b8c5e19dc0788ccb00ea07940e58cd100ba03cc07a86c30cce1a742a3868301ba2dfc6708d2519ba123c33882db19a615942ec83950656114c66d4d25999601742b3826d84da334a361cb7f0d8633841e783cb19b63374428c56310a11b0e5bf844f19b61b0c1e48cdc8d87158c22885d88d5b113c66d4547806603cc07a862f01e2) (ReplayFast.packedGroup 6 0x1c72038c35506ba10c4690406d852a044c153406b8b0a14ca02ec03f1f8d00b62e2861480570b8c4d6402585c22ab200cc3991f69005e09382a6802709e4825401181aa08fa007c71b10ae0bec17e8858801b0aac2a886751a4500261948390800f16bc1f08570800b15e47f2400399a22ca400380db0006003466e8ccd014e336c0048cc9186e334400286490cde3b6c80e853517061c5a006c00919920f341e5800c800b33346688009199230dc0a980070022000c0538cdb019201a4007800519b2398c29a81fb1bbd00461548cd1001233240038c3701b6333438a8cd4801b338c02e8ce0800733440048cc9000e30dc137800d0012332400380c9186e335400883190006193c32883210d1a1abc666827f03860bc44484003800e032461b80690032000c0094011801a002466480070022005c0094019800e0024664801783862f1a009ccd5001233246288c36802300246648007019230dc03b80750146334c665836d1d95003600380c9186e01640048cc919ae073c0068ef90d323b9c66882ab00d6004c835400f986e0104007400d801a333a007c007019230dc00c816100d2036c135400d800e2f1c61b800d0012332400380c902a61f0a004c00919b6111c66f800f0c92001c0648c3701b633340af81d4801f002466d844719be33546688265186e001c064801101b6003c66682190d1a057c01540118012336c2238c3719aa3344038868b001f086c0048cdb089e33842238cdf19aa33441328c37000e032402c80db199a057c0e384ef017607f466e8319063a335c15b8cc30c2e13241e98ce30b4a4072004ccd519a2099400786490d7a3b6c004833b046e005c1b94009801e192466a8cd104ca30dc1c18cdf0676110c0048ce0801f30dc66a8cd1000e003c670844319be0e0c0368cce801f099400383cf001e071c5e3400f800e03240c14009879e1af400380c9186e01641bb801101b604fc3854007839a002466d83d700c630dc66a8cd119e20584003802d2076334c07185351cc63364020800f0da6193434c806904da3aea007c00919b60f5c071853506fa0c940078cdd000e00945bf839107420fec7c485b901e233840e38e67199903c622784ff21d1038e0078cdd19c6002466d83d702c2018c003802d2076334c6688221004a335413280190f661a5c34f8efd0da21aec12185910b620fec1d08393091605f40784007801e337403c800919b60f5c012806319aa33441328cf102c2038c55b80070281038e66a8cd104ca33c40078cdd00f230dc02c80250cce1a746718ff50d4e002466d83d70476058429a8e6306fa086466c832519be01042238eb51992052c0a982731999001e0128cd519a2099461b8cf100b200640b08ebd1cf6001c15482ab1d6a095c664402d99ae073c0e98658801f002466d901d0a6a338c0168cd70012336c0128cd519e23344132800f1992113419b83d7186e2dfc39f80e31bbe1ae454d40e3803205840a582b5029100b60048cdb07ae00940318c3719aa334467881612076334c80e853505b61ecc63b8cd91db601043248dff070a337c22384411992074467040258012336c016802519c60f3468d402582c2002466d8063005a338c1e68cdd1dd20f1c66a8cd104ca33c461b8175004a038c66b903b18e500b60cd8ce119aa33441328cf1186e05d401280e319ae002466d8063005a39ca0cdccd519a209946788c3702ea00940718cd70012336c031816107a60f2c6718cdd04f23ba2012c17519920f1c0048cdb00c6335461b81611a32338c0cd8ce107963374774901d004a167c7a98ccc8337002411a41758012336c227819b19c1002600480a7814e0caa004ccd1067633541328c3719e200640b082d50706337c1958239055200246648149088605ac09f8ce080130cac11c800919ae30dc66a8cd104ca0cec67882d50706337c0b081d1038633846668b5302ea434a136c2a9003205840a5813917ed08e661b8cd519e23344132833b039a338c16a838119b208e434f86bb1bde33741ea8fb104d90cee29c833a8307060c19dc1cd19c50cae66a8cd104ca33c40e68ce307a2060a004c1cf1992335467882a900110b6e6c5826c84e709a4282867306320a142d883f707420e42136c3ad07f509ae6218ccc84af052c0a4423f84d23be211ac44119b504fe0e38ccc80db00fc064806c80e30994678801902c2193434c8071027e052c82382a90291038e66481cf01c508661c183850e51079628a8532839b0f6c2db8cd519e207346668c3700b233441328ccf007e08fc66f815f043208d403886490ca21a84357903103ca334c66b85671f1a337405d8ce0847f30dc66781cd199a16dc1ed860d047e098c12b8cda84c71504730810d0aba0cec2bb853284af18341328cf1003205845bf82570a6a157428a82631992054c39e8f21001a3cf2131c16d029210fc2248d4084af08741328cf10032058411b8edb0c923c840a98c4319920adc66b81c5013d08fe0cd8ce100ba1c4211ac54119b614d461b8cd507b607346688265199a33c40af821900e2377c1c786490ca21a34053819b1db61abc11a8ce104720c6418e82a90b26335a11ac27f05e207da0f2c15f1dd60bc47ec41cd847e337c67881cd046a334c32481e519a108fe06d85b707b63d4a11acc3707b60864036803f199d08661c2838319b2)) (q (ReplayFast.packedGroup 6 0x2b266278b7f06ce154c5a983670b32322c5668ac90bce154478f8ac499170b7c6274b5396a6313e1b38a7d14ee29e4541834d192629dc2cc826b189e322c50a4c9394ee0d3453c8a770b32313c0d886eb0dce178439b8ea31c8a29fc50a85f50a3618dc148833d0bb1323616f8acb18ef0b8416489d898e70b8416489d498933754845436798920d9c2e985cf0aba16942a4844b12b1317661f878e989f3c7c698433d8b9e0cf424d8fb286cf0d9c624c2d316530b3c375436786ce184c2ae851b0b4a1c6c734876086cf0d9c5948e690aba146c2d28760988b29f45418a1514f617a42a84c4385c6310c2bd897098870b8480189ce986f0b844ea4b2996520d9e1b382d317ef2fdc4aec2e305be25725fbc94905d22982594cb290aba146c2d28572978f2dfc53b4b8396a629f2594cb291706176c74a85610c292e0e594855d0bea349a5bfc2df15812d4e16f8ac6966303641fd4b2984ea2ca4307857b0bee089a594cf830c2a171c2b58b178b4a1572588c4af07323b9425248bf962e32f45984415802a105445f8036956f1764559c0151eb52a6e1c683a294bf13443134a4f895e3d9a219c34d15810e6e1cd8432943f148471849fb8bee407c6be90848e471c8c2d949a3895e0e642bc8fff094a395c20b818a93431344283498f8956118414749598b4a422a0decda103791f5643f84d111090d461a8836e8f530c9c6fe40158faa005416487a8928b12fc11248e189e216cc25f8cb29127224c153479b824a1e6c2eb8efa91a317b417e861e827304e40e98738918b130424941af854e175c0d748a9895a4042449c5d70871224626690848fcf025c07847d58fce005416f87d490af1604801485383aa174c7ff4851841633fa421c05319250cee171833a907315ac2b8881784ee089a106c20d1ba21062407c2e112990f761ee8f38900b189c18b449b89360f7c19e45eb9932354220ac417082a00da009c62b0026141a10cc5eb04311f7e1e18fee8f9f0d241d141c985ca0b8446240bf815e02c426880bf0c5907063e781c10392359a3e7d0e71abd1f0e2bd8523048e15b23d9c7b31ade07046b247b38392070c6cd47ab89f60fda37fc14f0905144603f85108d731bfc35c88e48e331c64738478188d211944ba477f8c2615c23b8c1b5037a12c46bd474f807a03440ac80688e93175c3cd473f869a1df40a047338a16420a0c8c247045500161cc8004831f06440c78c9b13d50646421884708c621120c7c47108ce273a07cc191031e1eac07c803301861cc61be845e8e5307840c7463d8cf23bb431e47278cfa2a1238ec4650eb91c6e2d28fe48c43188412f42438bee1354315878103b2090a382c155189d04063828853123604044fa40fb828e03ea38ccd73102d1c5e734833d08b51bfe35c8f4483fb035413f8cab03f91ae635c86ff11f11c46744876e8dff0bf446546ad8dfe1ab441f46ff8202040c4d446e9880e4082084c1091f42040c08089f28213224c415810910991b0e17d82f913251aee4d089b68d730be417b88d086db103c1b646b1856a116a356c6ad11b2041c40f46ad8212040442f436d86da1282147c40f09be0a3c2fb8fdd08b10db6207836d203d1a7e20784df051e17dc315882303be3f6a345d0850d07110c7ee901e8cef263c50f467594d60bac46f46738e9e0b8417788e0894f16941dd42a38546129a338c5d10c4d047617089fa8223044408e80368027036c009454d8bbe1532335c1c31121166e2ba859a8ccb0f2486544f98b0e42ea1dfc4f9077d198e12689a28cbb12e465a46598aea380210dc4ad0fbd06b60d6821a8ca317dc7e446378aea3bda317c4071e49188606c8a4e8b3f15d46a7405780b6015a0a8c151191914062b5857107ca14022cec0d71fdd165602d81cf0cc9164e0678d528b23077c81d4551869a11947b2454788de13c437e86ff0e0e1cc43e790828a671dc4304452b8b023e0228fc2fd0f5d138e2718fbe89e741f43c7449388061d7424980fd0e9113be0a58272874b0e341d24225896e089226ec58b0e31004e1ed801289a70fb41fa8dd11f710c8606a832089970424214448380e6016406590e488a7087412a80cf008a3c22228c1c7038a1d02219c0c709c616ac1c9861303c50e4e7e984a487230e4406384e517850e462718fb2871f13741cd80c709c220e2099c3990266105c0958053009e19b21b9c5710ad60dc613b85ae80ef162c03b436f897210ca139c42f04e50db67ee845686b30b84493434388b603a4672433b85ca22aa195c2e112b107962bb81e4864b0a2c393432194be18c216dc15302aa312216ac153100908366e88f3f04190aae15588a905be229a155c2e90cc5018e0318d5c8547062c0c881e1094100261e6800884e7014c401836484df0084018812a84db27544e6834d139d09ae2cc848284af0f3c1bb42439ee618aa11fc2f705fa2b3a11dc3811fd20dba11cc05904ca3ad211ac5811e51088628b806a8437035c027809a80e3184c0389019054d086626084f283f7134c41c41d58af243520e6cc450a59066e01a824b04ee02220c1c7070d620a8c295417d8b02097a0bac5990c5105862ce8f9682bf35241534141869a14a2013c359004d04fe09082a681e3161c12f40e394ce0b9447640bb8066008c09440a783c23aaa051ccc5198e186465840778a16) (ReplayFast.packedGroup 6 0x1bb435984350bd20a1c07e8f151976404a143c5e9096e17ec1538c630bae0a1c2ea8295055e045409a809102be0de422f8e4d09fa12fc58c8493164510d651e8c5d1475109e2d385a9018d08fe213823f144d01762ae85351c2637dc6588de504ca0874069805c847f109c11f8a60881b21f42068880884f1c9c17b867d149110364418c5d10f5064e2cc8575032605d21bdc81515050d66455851083c734cc58081e286070b9446641e186b2078215ccbf70a5606ea135c2df10b5064e1358192851f124415c407b80f60b94177828f134901ee03d828f09222352147c2c9051d004e0098626851f01ec0dd41bd89be0a3a0ddc4970d1629820d6c4e7018d02d625d9015086a103408a40a9860602d4564407b815204f403d41a989b618aa09ec4bb0bbe3d9a08ac1bd037501ee09e80a90976177c30a8b0709a604540928123080e01ec21385f70f5a2c3455981b91046082c0ff81a90c5618a427385ad018d06a656484e70b5619c203dc4070bee048c09281150bbe01ec0d481ad013a2acc72980b101660c8c411822706063c6c1bd83bb094e18947c744d38976177c30a84071df63b5c64a8b0d084f109c2af8142887712ec80a843508761034205836309a601440de47ad8f5a1f5a586cd7b1e7e3aaa584cd7b06451eb617087ac960f02a4582c4bb0bbe202a45bc4d909b60c1442841eb84d207ac421c1f31d7116fe6368dc0827b04f437544d390860d8a0f0c4d3129104f609e88b7015212ec09282cd03c20a9a21cc5bf1505078664f81e109be40ca09ec6eb057e02a445b8b05059a049425d8749087217dc3168b07027a117a583cd7d1d892c1615f80a9097604940ef8f7496071fcc54149278402031c06c8fe283bf077c63248b782c602a2137c26f054d194662c820d8ca20832455c2ef05e2249a288c8b705da22aa00ac0150a21004e00a80128bd700542f54111802a0442280c0150a010e3e00a838e8b2300542c84391802a0e420afc01502bd088600a8220823f005408f4071802a01c20b0c01502c1083600a820c9603005477449bd802a26f228bc0150a2d2bfe00a8bc2959300546e84a47802a35e24edc0151a91263e00a8d0692bb005469048e7802a34da428c01519f91e9600a90808b7b00547f94201802a0802063c015018d00de00a803689c70054720439b869a21ea19dc4d11ffd05ee1a688fa815305ec054833b095e15fc80185bd09c6124219dc4e311ce02a42de817b0f4a0e6c428833b07f203640be4851802a1e942688f4d07ea3742271c8e7015205ec24fc015096216642ba87a51f0e17142e384e302ea189c2b58dd1093e082c67588511e0a06e2473c5bd12ba1a2e16f82e511cd0e6e00a80c50166030c1cd44a38b323d3431385cf0b9a17e4251902f0cb10a3e2fb868b051d1efe3df8a5e92bb05ec25880a90dd61bbe2f08f86815302a41698b29015116fe16f8acc815302a42de817b131e12443f38358815316f40bd80a905ca23f42588c4281530fdc37785bd18ee05ec37785bf0b7a0b8405487978592276a054c01509561e1405484d1210e12ac62e8a3b0bd2180c39a8641189227ec16589cc8ddf16f45bf85bf0b7a1bbc16f8abf159a2d742a88ac48ddf05ec2de84ab12ba3d7c37545bf8b7a30dc2de82df05922b1a054c461015116f637782d316521bba0a0c5bf028115461a685510b7616f43cb85288ddf05ec377898f134a0bb44a4858705de235404b825e931f178452746ef8dde29dc0bd8a75131e137c843498f950629f46228a1509a217a44838461044a263a483cc3f0e491bbe3758a6102f6241c27c86ee920f29dc0bd8a75057e241a4bcc46d18b9241e53e834d15063114268802912b229fa15cc2b911a924166988a8291ff0b4442d481585ca241a3f9c2e113b51f361c6863684b7005423b906104b6171c2e2859902ea166c1228e190c4d125604b8d0303760e3424a47518bc215fc3a8825e86cf0b9c4ea435985c60d620bdc17b05a60d9a269c2ed13491246170881485730bbc4d2417b82f60ae453b82e305c20b944b889cf09a623f215cc36702f6291c15c82e305c20b944bc89db09a6241a15cc17b06ce1fcc52382e305c20b9415c897313a2134c47f42b985ca0b84171817b080612443d68927116e025c23b85c505721f344e942b9802a0ae2248c2bd0bc2100c17285790f3a393c46689010bd21194301872f0dda0c9428589050e3612444ac4a479506005453c84030fae0b244d282ed05de252446a809708ee1f342e28a7b0573083c15c80af0186136c5e14a1f8596216a3f9c17b14fa0b8c17082e512ee275448184d38bc211da1b3c17b06ce25742c384d286cf05ec53083670b0e1bbe174894889a70b7c17286eb0f3a239a1b3ca610dd61e7424b426b84ea08a419e8ee082f705ec2ad836683273ebc50f865882f70d9c0c98b0114ea2bfc2698abf0aa62c2458385e7160a142c20185990aea09ac51d828b064a1cbc3f984bf02f61bbc47d838d0ad6171c67982d11606396443d47f38b323dc2269c2df14e9064e1b38c4f1592154c00a8c7303261fcc5868b21163e179c2a884d31635064e63981930592291617089ce8bdf0b44445419384d60d342018a45166a291c285828b0bde064a522c26b0b32100c5a98a450bd2154478f8b2696a70d3428585e7032615441458f1f1481))))) (q (q (q (ReplayFast.packedGroup 6 0xd8e833836306f20d0a3d7c7af05be0ba44ab47af92d20b8c53747ad9f720fc45644797836227e23c3c78705c60b9417088a48f0f1e1c49182ef114d1e1e17882ed11651c9e4c982ed127515fe74f82e90afd1bbe300805c8dd30b8417689528d4b39f402445a3a036418a076c0ed02550c2618485a3212d1a2e160879e8cfb0bb44c34671926a0b8c4d9466d87ea0fb47dd462f8bba145463d443583ce13aa1f5c25f10590c2e1f983eb018d06a62fc830b0351102621a84088c4b0b9c620461392ce0b8c53645ef85ca29b22d4c2e511e115fe1718a6a8a8b0b7c17489548a4f12ac30a451d803e0272288c56b0ada0e7c01a824a89fb177c2ec44f98612031a155c2ab05d60bc4172894689cf013c12f44d385d2254221cc1270871129e1fa80c687830f0421b43638c5e0d8a0a6c5e502990d8e1b186e889231244173849785be26ca249c2e11551124653782e1138d004e26a801288af27541708a7c887713344d84439822e00da17ac2f511820b8446f443585ce0b7c4d7440d935e0b8c498440994d60b844e142f585ca0bbc4d742cb85c22aba157c411023d09ae13582ae85730b44244426d8b12361210dc51b0a9906ee02e8a8302320b243f941198872017602e811905ca06ea02ec05d02322354164849083770bbc16489a4823306ec02ec05d023212ec3c3414d89823a3208cc119043617bc02e821b023209b415c82f505a20bf475785890516191409a86df097e12240a68613096212f4738845d1cd215aa0a6c6df05fa3a6c39685e90516191425f8e4908120b2c0a68dcd05c60b844b9885713a10536587887f1636053478a44098dbe12fc74d87370e0217a416584f716362c3c43f87ef0dde274a17ac21b023209b415c85e9081a0c8c17a82d114f63a6c3968e490e823734204440d94f629dc74d87370e0207a41038df9202e102625f840914f109b608c821b00f6292413682f5064607a41038d6b1d361cdc38085e5148228f46fc9017097e28fc204c4b10597407c20784091a7109b603d8a491ad629043a084bf098228fc258901f081e34e416884088233086c08c82b904d610343a084bf08f2089208cc21b00ba046415c82cb05fa09b4206c461055d09b61f782c9148a3a6c39786e30db20b8413689cd036227441d1838d1fa90b2e53e8a77059611b447f42cb841e12dc74d872f0db21b8c1f78a75069a0eac28e8428857301ec54282c905c2277208cc21b02322852135c2f51e21046617081188437017415c821b04d6103416582df0dd62d7456286df097e130456184b1203e103c69c82cd08110b2e165805c881b017403d823f04d60b2c4828a7b0e8212fc2608a790962103c80f8d3908120b343754409891235f422e845706f24072165c6eb053712dc377426b80f62a1416f8ace843f15fc3ce421b944e0b7c50a405d80ba060e54182df05c21e5c566405d80ba060c147421183de13da0c1c05d059206ea02ec18303c22c1402e40b58876025c05a4209830e0a6a0c1c05d0976060c104826b04220b7c171821b08c21fd210dc21b05922b2a10dc2fd051614f4092829d1d363abc3a0872f0e5a163c25f87070d6e3924165840d081204ec10d8efb02f20cc41a082dd0a5a0a9c10f824113b61a9401c88bc881b0b2456142cb9b9a1fec1648ac484230174104807b15020c0c23082cb14f20844164823e842304942048efb06823a6c39786d90e82134c25f821114e90c0e25d87f485973a6c39b87010ff63ab453d426b824a12ec53e82e311260d0480287fb08c22c9472286df0e5e12fc26086d9163a1514108ca9b0435082603d8a8505be0b245674183942a0b7c1708a2702330b244cb405d80ba2c0c02e807b0dd6078408c849105c227744e789d513b2265c2f282fd0412241c28f8eaf030627344eb8589000a2742104c461055e1c220c1c4030bca241c3a08ea9139a130407e80971b56274a08cc05d03c21bac03d8a7d14ee28544d28a850bda0bbc1448f1311aa1cbc396811914f2060c23082091a61060e483901314ea0d0425341198dda100c2e182a10a4e0d041a68183086a29d202ec11906f601ec08c8493060606ec02e826b05ca0b8c47e890305961184232846d120207e425584cd04210b2e2f6890711f612bc2a2426b837629f453b88d5092e31741788a7509f2252208cc11915060b7c1648acc84131334112411980ba01ec10482df09ce11841658119081a0bf415782cd111504665ae811904d50b2e2308b19159e2cdc232846d044a0b2c3ea44e785c612c42738e9b0e5e1adc28885a90fe228f458a897105160bf428f8eaf0e8213f458945a98bca241c17184b10a8b17848018a4f0af625ba288ce9b0e5e1adc25887f7165e290c4bb828b05fa147c7578741165a13f62c484bf1efa1f0c0c3823d082a0b7404881210fd9139e03d8b33163225ec62e84f9161508262f08a7d14ee139c2368d3110b6046610481191faa09f47f144e7942a17a44838a4f14e9134e75787af0b12001453f44a7812e19b224bca7708da287a24ac4b50a89124e54282e512110c0e1818a14886b03f4143440d947a11b41658854855f25146aa405d85920172143c4bd092901760dd805d059a09ae5e3826b08da10e2135c26b10d9017603d823f061e01742ae82cd091201ec11f8bf717061f9c2068bc708721824397872d0dc6) (q (ReplayFast.packedGroup 6 0x178414e826f02560c3c08c8529115614fc2a0854301da176401c804f026607e40f78de11c5237d4707895d1a1107e618781190a5204ac455853f0a8603b402785d90af2097c733844d03f20882099c30f023204ac29488ab02660f742b585730af6092c0588fd082670c3c08c812b0a5222ac1b480fd074204cc2bc825f1cce1134447822e83f320d40fc8ce708d60bac57142218a823f9413e8221192e0b6c2df8255115e0bac4b5428d896a3d9a117c6090e5a1acc39a86cb0e5e1b8c1c48221192e0b6c2df867904aa195c32d88d50d261abc2f4865f045e36ec1468eeb055907c616784530ab904560f8882a813b02740288114897315ec15544538a6a0b3c16482cd07ee12e444584890bc20a7408c8453097a3d9a229c30f042a14a46fb8e131b8a37946588265043a00fc11b86971db6114c31c86491a1608bc3a78f5d049a35140a98eb31ed6360a25cc4b90bc23d9a33dc9d3146500d680e86f9006a19ea0bdc8fd02f6240a1cdc87d07362202095c12b128d22ae4ec88ab132927667128cad0706389a455c38506fe32ba294c6b90b26276429447f186921fc41a588aa942b285417e82fb14c5285650b82f914512766081800e93ab320c6df83811b79168e76f8eab0a0a168a04ec295022a2084642809d015e3aaa4e9c2e305d229c24bec7f105c625f219fc5d7067d26ce57c82df157126c637186770b2630fc3ae8ad315120be459e49af99821cbc2bf87f3187e11e244dc5410ab90e5e290819b072d0bde5568af105ee2962372c0b1016616ba33dc5210b3d16ee0d99002847f23cc2c9823f134231c433d86028a5319dc479859313420d2c21486e50dce1bdc39b86030b7614a20f7c1ef11362d321b6c4cd06d9268647984690b2525262bc8fb5129215aa44dc34706962d020f7c34906962cea0f6c1ef03da2bba0f8c89b03e221da4cdcc5d114d265e43b82df10d1262655582e5123920864ed819b13111be61be909d203a031437c422184422082438c871098221ca2cfc5750b3e15aa4caccb1070238aa4c7c5f70b56328a4c4c5d5072e276a003c24b000d244654782e512210e5e1cb8fb4930f2d2c3ae8b548477034c11d4983968a0d1c59f497d86920d2c4be497786920d2c59c496d9f3221ea3cec79d08b110f629f843c83f307e42358475123121ee28d87738ee60abc01b483da1320dca41ac835131211ac41e479d81863daa038c07110f51dc63b8832285b733a416d8cfa8b07160c3ce4967a14208dc1328e2292c7175c2058439054d257622990a092a707945238f92800f001c2b6494b81660dca4a4c2770495251e0298364875f0ebc6d443b987720d7a4a2c0d3050a3c8c034412b8066008c095471f8e3e0fea109c0b10182084a01ec03d0076000a10bc21d08a6085a19fc5d5067d198606286608efb1df485e45178a2e239c33449438bf2297a4a0c07b13b9232e56a834d15b9215642a847308da2b7245ec8bd119524f650c8a1b143a154450b493b933626742a889988b0f12ac4d042a188ca13da0a0c14105410d6e2d984f709e216d474c8269038e3b4a143c469120d09763ae81b101fa0a1a0afc587054e057c2ea8c3a82bf0974153815f0baa0d6a219c349086521be3f9846509a721bc16f84d28ff31fe44df49318b0a237e2ee90a890f73634449835d12b9005e46f825d002e0a9c6c6835d13b521be43d896290ab21bc232887280c7018c42a4925908a1194423491598de211a484c4750ddd241625588569203122467248fb93d6241c4f148d592821d744a1463391f623544ca44e984d2210a23cc63305be0ba44a543638bf6101c23c8362835b13a40d648ff85c2298a47dc2e718d123c62f08cf2917b0bac16f88c890370d043cd422185d60ba440d4017a0e6088403585d5002d004e2fb80128aa311942a8480d917a1e6a32ec40b0cb9114e132845287cb00ec4064133895e04ca11cc0d30471098e1f28262871f103c1c7423b808208ea477c0d5168d23a606d8e148f031e0469f48df84ba01c2110c25d04412356176893c868b0d1428685288f0335343c0846f1305223e41a82e910db223c236846910d9223e437847515811fce3f982e9111d2166236883390b20bac16f881e80bb1804304805d0e5d208641082f11065017683e805c9197284c17288ca90b320841728858919b23bc1728a68917b14f44c748a7914e298c17288e891570b7c56848a785d60b7c46b48a58b023bba047c587011d15262fd85d50a92276a443c34b0692221a44ac46908ea22523f8c34b06922a1a319c7f112bd164e3198d1705f60b7c50c407380e6164a2a4c3790a91047e7a8840f023d220e23784751eb121fe4f882e1152d203e49582e3135119d6176880e8c4b18946238c40850f0d0414345a98b5219d20bfc75d202e05fc61e45a985be16a2309ca5508ca2932272c3d907b62012254c9fd08ca27b2222c7ff1389067617082e714d906662228a308313105c27281890951065e0cc8197033a365a2a2c5450c2521ee1718a6890b731d481347278e4e0b8c170892090ab175c14a8ce4905b344c6bf896c902b07fc191440d8dd210323fbc0b1015e082c18b83228feb1fd417482df12751fd650982e312791e7e3cf86631b2224923f9c96105c629923f8c2e314c51fb6236891484df0a4c13747d785920aaa3eac5871f99) (ReplayFast.packedGroup 6 0x285409b8547023104de1c78a2c81c723cc089800f08e6182439b870101ce093450987d30fa2038c17f8301032a0bcc05581f309ed039e74c84c301cd038e4798113001e11cc30487370e02084435c406d859e0b2403680e315560b7c57740e380da015403880f701063a4c11e824520c20b24166813705be0bac5528aad01c6237474d87e70e5e2a2c36c817900520ea43e68aa682f30d041a6879b152504de07b808315da2bc45348a2f0fd61fa443988cd0fce022c56a838f15ce04dc230830310a904de14585e50e823abc74d86450e5e1cb409b86b70db21acc16e82ad091a123c138832504460ea4285850d046e0d3c31d40e3859a0b3c164886308ea0462036c05500e203dc749824520c20b3c16482cd00da265c07182df05d607d45118abd11c617b404581790c3e11842338303153105e6260838f1541038e4cb80f715fa29c417288f701160e3c5748d0f01c61184233830315c5038e51b8e9d1b9901b616782c900da11bc08c406d85920b34038805501ee3a4c122906100da0b7c071886b144a391439b87010a31038e16f87411d36130439b870101c6022c28c838f10c1038e28c883280db0b24166807100aa03dc071808300da2bcc56d8a7314720b9472288f90e5e1b640af802907521f3457b415f85920d041a6879b15c901b602a807101ee3a4c122906105921d0403688bd02be28b2036c2c9059a01c402a90611d26091407b874103da3a6c39b87010e5a1acc39786b70982131425f85e51d5e0b3c071823d049a0c3c2d8829d00da065404581790516191416e82ad026e09c40c086810d0a1a4c35782811bba197c6524179871e299a036c5a9043e0b9414588ed05ba05e409d806c843f084446941ed906621c40afc08b071d038e04b8833117a11cc722872d0e6e3924380851904de1d047578dcd097e162442980e282270bdc34888a280e30b3c164867b0fae0b2408980710fae01542a982c90afe1514014881b135d044e230830310dd01c602a821f0fad01b608c848906be1fc4713406383da018c0fa891c80c721dc0f688f680ab0b2416780631366018c164822f059201542a78c7100c607941a082cd00da08ac18885890a96390c40683b701ee1eba036c6050e5a1acc39a86cb15962bd451a8a6f10ea1edc17e828b08ea0ab429c838680c70b24167806300aa153c0f28577059a01b40af80170cf501b628a8577026601c433d853b00da1f9c1db809106c2152c1b9833301860f9c0a485bb047d01c62bb85e10cf614ec1db854b0dca1f7c30a4063859201542a781e50a2a15dc0998341059a31c4302872f0dc6018c038880d105a14ec03687e7076e02441b0854b06e6344419980c307ce05246808113047f368c153411381fa0a94214878b112d01c616480550aee0794038815f052501c60318113059201542a78c710c0a1cbc37182310a2a15dc0f282ab0a760edc028854b06e6344437280c307ce3fbc3ef839306a6276c3c58aa280c7044c16482cf00aa153c63886050e5a392439a864103ca018c40682e900e214ec1db8dd50a9501c64c2861d1b0d018e118857700c601c40afc5e1055d018e0af834101fa08fc18885890a960edc0314113859201542a78c710c0a1cbc37181e50aee0d0416685e1022629cc567887908ea09244068ae5036242a45754113859201542a78c710c0a1cd432081e50a2a15dc09982cd02260b6c40682a70bae174414a82f90a760edc2a5837301860f9c62542f998aa151216dc15f0527005c155415f8a2a15dc155853b02be0edc4a58fee82270b2416780550a9e31c4302872d1c921cbc37181e506820b3407e805305262034089886d05b631f43f382f90a8a18742c9875d084a100436d82e314cd0be64c28f3485b70d04523854b0b1208fc18842938aee178414982af88621852149c0fd068208fc30e85ef06d509be539824985ca23e2117cabb05be2bea115c2f905f62882110c295013a0e7c3bf41f983f6031a0f8c1f105be0b9447b41f191c60bac5384133a03a3dec2b5412b8966224a02ac2cf00aa157208fc5791f99018e07b82aa80ab015403181f1096e3d7a02ac05503e2018c08f82a70ff612dc1af82950526175463189490732027208fc5e1054a04940908113128e00bc157405580aa047c03182a703e212dc631857b04be096404889db0a920de42b3833e823f015403184d70af6048415285e104b2091c43d4055823e146c03181f1054e174402a85a7194d015615384b718c60154410901b0dae3f8a02ac05501262cc208fc0630226048415282c9059e1e6c0fc81f1059a178418780fd0a3612dc2fd811f0bb2100411088190b1204ac47988ab1f9e3d9c2d1412b8a3604cc72688950255088628d85fb0bb2104425b8541087a0f5c225841f07761dcc12482010a0d04ae30487350c821cbc37185b316a204ac4c341f98dde4102099c6770b262684095c34b0c850226119899b0b51018e03181f105920222076cfcf09f60ec425040898bc212e47e7406383e20b2416782cd01da06bc08c830f0a52018c1af88ab0a820464294830f06be22ac155857b1fca39a41ce84ab06d9018e15381190a520c3c2bc85e30556097c04a89db00c602242a088aa80c7174403140ed83e20b3416782c9054a03b41b1851b0af23e64095822b048e0aaa095c96306a210e2076c2a50a6a))) (q (q (ReplayFast.packedGroup 6 0x26485e90130cfa27ba04cc6fb03621b3a003c54f000e02642fc85dd0462079428a82bf02660d741aa88e70bb206442714133854a0afc146809903ca180400381330682003c166888b0c1224c40c982e10e5e1b8c11f41338a2a15dc2fc85dd0612088c2cc856b0c4e0ed424d829f044d026615280990c020a340fe82cd054a155c003800f0aee079428a81331d12367c15f8931107a030c6868eab036a372413142cf8c02369a166c2c5000d0a36152828d057f07f401042af85be26ea155c5b307460a9e2c48dfa852b08c40f2862f052909be2ff84ab04de1a0c21d42a583fa057a14ec33d0ad50a6e237847511390a561ae83550a2d0a4e28e881084e3083c25b907884df12ac4484263876e0d842a583331e1a295a0fec2c1000d062e76f818a82f33a5c48a400783fa001c04cc5771f01001e00381fd001e18040f2834104e20a4c0bc8099149618240c982e104dd026652686130132294a117c00f0e4d001e003858503fa3e040f2834103fa09c42f4800f0c020a4c0bc86050e5e1b8c11782e11a6208fe1378262845f1c240c94021801e1e7a003c57703fa177400390a91f020082003c1fd02f2079428a85770526153c0038f8118f9064e39786e3045e064c11f429383fa15dc46f428d896e0a7a140c2e3135509c62bb8dad03f909be39786e303262a240d88a8684c72a7c0d88a968497372c1c78249848a0962121c2e1129d08fe3cb89f0847b24a417189a6805700ac49741938e6a190439786d9032505e60f285770bba42a40bc423385de0b84464422f93be06c44f0422b84d203540e38eb88447166470141fd8aae0fdc007815f03ea161412f854f0aae07f42ee85850a4e14540f280511fde16741db836101660c8c2a583350c4620f2110c00f0ce507f60fa855703fa0fda10fc9e91332269c28f89e483fb16142ee902283e307c445c41f5801e1e1a0f9c2f105de24ba0f8c2f11ca107b6177891280cb01947d541af84ce0c740fe415f801e1c0a010c57703ca145463e8e8902be16b4010824b12a5064e1d185b3071a064a0ccc16d08bd064e2c4854a8303225458c846d110905e62db8e5b0a9505d623481b082c311b44834031806600c46ad859e82bf380c2a5824b018a426209bc47d201504ae1ed83d90c59049e2d685ab018d04962398d6c82431d8c1ad411388da218a04ac82508e61fb2044caa9151a2abc2a88a96802f0c1c0c5400f859e0afc04a8017001e044c3f3857b011104660f788be800f001c062883c80bb3edc02e41178912222c6304113822615ec07b81210b76044c07b812101160afc00785e10af633cc15385d5022e215c2cc83af0ad5045e167855d054e175409082cf052a045c2eb85d1023104861678017802e0b240f84119857e0b3416785e103ca15dc0998118822f20342ae409585920252089c2c9059e025600b867a8043008c01085ad0b56092c1cf857080bb3c2c31540178226017415f800f002e16943e1857b20b6178412f80950a9225b2089c05d057e15ec007801701131c6c28d85a50ec20de471940178112005c3a8805c8113017415f800f0bc20b242bd808919e6005c42b85991d26097c1228c9d077e0c34316409d848e428a00bc0170249022616682c9013a022442c823281130b2404e801701110276089805d057e15ec82d809d001d044e16482bf001e0a9c2e885d5022e044c1538295059a005c15f800f0c020b24090888b01110496300855c824317442eb86011e3e3ee426a8f0b04c6117a089c2a70baa174416482bf001e044c08bc59902ea19647c286268227044c09583f68227017415385d5057e15ec007811310ae16642568d770ad5044e02e857b0bc2044c0d783f6822710ac30a401780ba079400b853b07860a7a00bc01700ba07942bd905b059a14ec7b78247022e37640d9829e802f017416482bf0a2a15ec0f28133001e18042f082cd002e0a9c74485d70ba23dbc1228113023333cc4804113802e3a2429d82a70ba2175c28a857b026618047f780af061a3ee4480405d857e017408985830fad045e1aa8438822701740f2800f0fae203463e8e89022e0484089411783ca203463e85770a2a08c415385d1022e15b47478628822f178415385d10bae20e419885670b5642a4110411392a6291c12585ad0a95040e0b0856c805f00bc1b28dc681c71204009409d880e17841528117024e038a02ec05d057e003c2f087d7097604943cd87490a7a040c2fa851b0bb241cc04e84df12b1040e02e87d70f360b241a0857f00521512071cab3104501b62cc81930c4d017615f82c9001e01742f0806c80e3134419d8b11137101b6155857f0fe60a3425b847918ba1184121405d857e0b242bf87f310de017202ac5a51e3d003e02a855700aa0b24036857511e20aac164807100aa01b416788f30aea23c435c82cd001e241445284950b260464235810313621e3a038c05500da0b2418782cd059e17840388581114a0a6c11981190b5220cc1a5846b0d120d7c7e78e2680e30b2402a829b055501b616782c9059a01b4479800f022611cc30487370e02146416482cd00aa0b3c03880f700da23cc33b8113001e11cc304872f0db2020c0718a7305ca1ae43f38adb02be00a41d487cd0331038e16482cd00aa0b3c038906101ee3a4c03688f30cee044c122829d01c60bf445e87e70116) (ReplayFast.packedGroup 6 0x1bba056c0ad013200c401a879305a203840d8847308ca0b8442f40e1863209340d88f130e6e1c0439686b30e6a190439786ed0dc61b642f2806f032a149407382e1011224f414482b102422a1c3ec80e104962a22090cc5d0b6a3ff42d984f109ee062409041b185ba0baa056c099049a00c401a831905a2179405681b108e624920d8c2a50bca02b4789872f0a4a06dc0d889de836f3c4c3968e490bca163439b87010e6a190439786d900de065462e85b5044e3ff462684f109ee1ec40c4c269098a210a0bfc4c10a4a0afc4f0409990b600d404c41618a4a242442340998a4a1bbc78987370e021cd4365872f0db21c1c0158223013203061768e3c81333c4c39b87010e6a1b2c39786d90e0e02641718928815b05844f1406d9e3602b40db4035806a01ba033c27105263aaa01ac0311e22198476f871e80630304018806700de1e4c32885811b960c1c1828ac9137a17342cd40318c0201bc033817f05a2127c2ba85530b320a7464e8489006a1064182803100da17342cd8510806317142e381e3100a00c47db8e8282ff01bc0338f1106123c7a033c0670183177c03784bb1f0d02664d68223134d019e037809920c2019c03787f7018219841fc40c18b020c8c12f81e31f85019e2a982d10b023c4403385c90b8a171c2cd8dcb096e03040638fbb03be079c401873081331494377806f05a218042a98c71031205fc44585250aea1fdc0f190a912fa02620f1c5c70b360fe20bfcf1104da05fa0c4c52505fa0604392417f8aea33cc2e38f110ada0fd4750827080df003c037870281ef1494377406f801e05fc3c380f700de17a40f1406f80de025429286050e5e1b8c0c482ef05c208cc03d4189895e0e6452785c90b8e0a8c7ff81d500320624047801480df01bc17940f7854e03dc29287450e561194299834b00f50a9e07b806f0a4a1c844fa8a050c0a119439781b1a0fa1bba07bc0950bc601bc07b898f0f5905fe08f809481c317942328403187a1c743bc817f0362170c070810b06521a04287863484af163c2378f130e5a39242f2858d0e6e1c0439a86cb0d6a13dc262861901aa1c2c33387390d0e1b1c3358257071101be007806e851b3c9c153907080df02542bc8fcd0666149437782d100dd08ce46d817511b101be789872f04660b84395806f20f908ce2f2823305de0bfc395828d1e2a26aa119c5e51166236c46c87ef103d078e11981e28667293c2e485c705850c464fc817513e10b0e0ea8fff0b121d1a0bac34b02e90a762e9829c84c706a42fc81270c4e425c26c84f8812b003c04a870284633c4c081c7350c823152060c575018209d408141f3910601ea0f1c99305ca22c204ac2d1001e08c404a874508e60b341464095812a08c40f1800f0e8a17dc33986090e6a1cdc320870111c1078e0fa809504623a4c0be85810b32091406c8c9d03c507c600782f4812b0254007800705e9025604a81f308de001c0f882c30ddd07c604a81f308e60b340f841f383e208c418c82ef0e9507c604a800f03e211bc37041f1801e08c43a24095812a0bcc04a800f01ef231c17289b6812b08c418c80f705c20bbc3a5809511ae0bbc17682e11d361cdc380872d1c921cd4320872f0db2179418c82211ffa163427b85b50b661dec22881ed84d23b0a04ac231063203dc177874b05da025418888ad046a053448640f7801e098c0f68e9b0e6e1c043968e490e6a190439786d90bca003c118831903e2093411080f70e8a18fc04184f709e216d42c6858f074e0eac06a84c104fe0ca41ca86d10d5107c674d87370e021cd4365872f0db21c1c0f941ed812a003c118831103e207b44f141f3801e07ca188ce9b0e6e1c0439a86cb0e5e1b64383800f0462001c1608745057f088c37741f383e6088c1ac41ed846a0afa04ac2d1012905ee50289f50aa227a204ac2c1062208c418c82ef0e96180404a800f000e182439786e303da20a448b890f0ed60d1c0bd41ed8c0208c417780950c121cbc18c874b066607b40a0891a8667001c17786090e6e1c0439a86cb0e5e1b6438383331216088c47e43338c121cbc299907d02f50c460078721001e08c400386050e6e1c0418889fd0952212410888c08623003c188406f80de33ba198c889111a0d1c4404325910e0e6a137cfd5203a09ba188c3110e56241c131423183ea08fc11882d1001e0c4439d846d05990c46146846d0e5508c60fa823f001e001c17a800f0c121cbc371831105de0b8439d823111ad0c4639586e30462098a184c5a107ea02a2181c4d1095627ea015cd1f00550c06205835080fb01f425341338266105217fc1950d590bf638382ff05da0bf217fc9e9141e1ccc4a042fd932225ec399898083e707cc3a542fb8702307217cc4b10af6372c30a905b0b8a0e4217bc0d9203609c400f8d7a854b0a944f342f385de0b8447241f98eee12dc26781f885d70b8454542dd9e261cbc0a082db85c22a4a0a0c70702810b36177874c847f177c11f42bf829a27820b0c9eb02c2211a152ca010aa227c2146c81d05ca20fa131c8b905ca269a125c57b049508fe2bd902284630d342108906844f1d6c3ab884b06b6211a111c73308de13c41a484c107463cec1c341b58aa2241c2f48a5882830d340a041938c021c241768780832325dc4c1413380fa0204252409998e2180c39787070dc6)) (q (ReplayFast.packedGroup 6 0xb8c4da40b585da0caa054c72309e102662908718812705e42398c6a802b091c00a408d882603ea017c34b06922b4200ec01d005d00e62eb85ea806301bc3f38019004100960ce84448033003c00040158962061c099400b8b9e133a000c00b023e0002005c06f00021f9c005806f004a081c00c81e9002a00c42fb862b097e00e42f4872680730ffc0154031802a01bc012820b01520c140ff85f709c9009600082d10af201bc0008015064612f40168307060a002c0368615004a023427280a8804b12f418c81950c0202940dc80eb025e00e4244882716f22ef416a8bd8802b01bc00087e700290066300883b05da2494236847313d50056300800b01260004037802503d2081c00a851b18e2181439b8701013200c400c80b505c224e44998c8f126902d64ab895b191e255204cc5d31cda3ffa00ac06f0416081c0ff81e90c02002c00080150062182439b87010132216c0159017048624b204cc6090e6e1c0400cc2ed05c626b44db9017135500560ea8019002a268a012c7930016024c000857900de12f419186611d6200942e985c70b9a146c7708c711ef218142b7872f073202d2012c0250cc201bc04c857907320754073842706e502d60c980c08133064c03784bd0c121cbc37186ed0132182439786ed0dc601bc25e80b505c6038205ac9ad016a26da073c4bd0732061425240c180de039c0608939126a24844918e211265039e37686e301330bb404c40e1925e24e449588c51259030637686e300de0b8c42d802b016b26a446289aa806300c4171883a815b0a0449640938002002c049806e81330b844a7895112b623144a64093897a3e1c2d88319032a180429282d10aa6064c2448c0d17d62fe45bc803f07ca09940698b93050a024c355864d1bfe15e41cb86f906ca00d617d8c2480170004005806f097a15e47b38e570b8a0cec01a84d909b63c44054808d102100d63bb83f107d22bfa005c06f00021f9c0378525001611843778469006a0bb4135898a806b118413589f48017000400586090e5e0bb4371806f0af23a4401a806f0af2395c2928fff0dde0b844a68175129d002e03780010af23a4439086030e5e1cd43718641001600d6788802583ce0c5c13a82792071002e03780010af2395c748800b041e12f429283f11ffe0fa437783110b66162478890390ad6164413e81b880170fbc000c001001601bc1688461004a14940f94031824a044c5494025804a083c3bb82251e22161c45b4025841e08942c384db1e220bdc408400b80de00d4582806f000200d4168800b00620094304872f00de1b8c1708a8b150e21743b280c1151100c601a803101132c1403740318062000400580350c121cbc39a86410e5a1acc61f80ad05da1cdc380831900de065405a85e905120ac404482e1013103062bd824905f1026654987db0131022629282e1011102d629282e1127902b603784b7041e1ddc1688f11060a0c1c03684b70bee135402a898f210a214201ac00b018200c4000800b006a182417687370e021cd43208ed105c202b44a840358002002c0b18609006a1cba04cc4f10b6a16cc27b80e706b500d661f8674801701bc0058f810af600c400086090e5a1cdc380800b00de3a5c7c080350ce2094c35987350c820c6404c85e9016a0a2c15880e1125e20bc27885b50b6613dc073c3d3027213a2070c0010062182401a87350c821cdc380867105c602d64d680ad8bee238204cc92105c6264a01ac00102c6002e00086170a4a01bc01886090e5e1cd4320800b004a24ec2f488fb054a0c6439b8701049a00d44ef907f128100d636c8c3f09e23ff42da85b309ee1ec41e9822a804b12dc3bb82d11e220c1418385f71e3e135427285a513f62142005c23d0c121cbc61f880e800300d4000800b165601bc29286ef1d2e0a6a005c001001602b44f4400b806200d404c8001001601bc05a80e10c121cdc38087350c821cbc36c824d0632009427884f70b6a3ff42d982e107a6071c13480d50fc63ae2012c031006a0264000800b00de009405a40e185c22aea05ac6090e6e1c0439a8641049a0c643e487c7140a284474b84f109ee16d42d9884f07a607aa005c031006a000404c824d063205ec00580ad85c22a42005c6090e6e1c0439a864100de06540da8b51100e20245a48a5109e213dc2da85b306b60a241e9813903d9000629280b501c20264005806f032a0c641268f130e5e1b6439a86410e6e1c0405a80e70e5a39242f2858d00021acc38385250dde0d1411885b31be602b414482e105621f6412b40ad85c2285a005c06f032a0c6404c824d1e261cbc36c87350c821cdc38080b501ce1cb472485e50b1a000405686cb0e0e26644d3821f0f6e1b7c28d8589097e05fc2a687c30411000627884f70b6a3ff42d984c1098a0354134827f1d721aa4000800b0da21afc1ca83a681cf00c407389e705c22a32073cf130e5e02d439b87010e6a1b2c36c87070a4a0afa05ac0ad013200d4073812100de149423086ef016a11d408d8f56824301bc0b0814b02f1039e01a80e705d600c401a809901ce124c78987350c821cbc36c87070bca0c6403781950a4a15ec3778349210616cc0e685091be616242c78ef5074a15aa073c035006202644f1857b14022674789872f0db214944d68c4d1c4216244ff8fe5071a1f3c37740e188de) (ReplayFast.packedGroup 6 0x39dc4458c0d16f230cc5e58c1717d630945fc80d300ea072c1e88d1c80c716e440a83230f2616c40d281a3034e018c1d0830b04c23e0430a8e77111630345c9863d0f11018e62c88150646367458082291f02185473b888b181a2de4600878901a63bfa00bc01700cd014603f8081016e02e420d4037865e4242016cda11611009e00c82f480470b14013802d053215ec00780231f0204a2013c0230af6139a011c57b1e5201442bd802d0baa101c01b80271cd215ac011810c80a300dc203800f004e00b4582809500c6030201bc57b1f02014401b40638bfe101c23d86b080a315ec3104037805a0a5c14c857b20b600dc32e829520ce101c2ef88a902263bec09b847b00a215ec23082970532416c01b85d5011a0cdc1bc84470ad6018c2cc83f680c715ec2b58589012a061c1bd825f0136035c1608063132e07ec04c8349122102665af8b5904322d5a046c2b51b61014612c8299052e416c01b85d5088236642b380510bfe0acc31440519b320f7c0ad402d80a2044410d857b0bfe101c2ef905b005a2adc0468099080e22a477d80ee805b014423d81150582044483386690436003c203802702463bec0168f6f0a4209342b28569012a061c03183f71f8216c41548dcf02722c0c63f83811b5d04e60a281391b6636e411d8db6827304e46df8dc313aa1ea209cc0d304ca3a1409c41459902321c64886c51911048e2ef80998856202a028c11120ce19a429085230af6101c8058f8b0132051c82d803700a205f41fb4099813219a208ac669028a11f404c41118bfe003c33485230a42083c20385df20ca044455b81230229083e33481470132177c216880a822b15ec273812880c7018c08a420788e20842100c201042a3b247b0820e817702ec10340e1868e0382100c40719ca080422d40f186be0d9402880f0840303cc100420f841e3582100c4130066007c100900a842b101c725900a817702ec096837d1ae6101c3ce420f803e008c69e8148840f07f4096420189fa14bc1e041fd880e0d0a0fdcd69190e053c69641df856e10120ecc00f040207320eac00f05b10736434800f039a081c43241cd90d2003c10282ed059a03ac41841b585c221920d8c20505c2219a0ccc4690a65026628d8098817f030c05f418b81b607320c2c1990911045e0a58116827708744b340f9807e3c72077c72901f102fe06284e480d701ac003407d80fa2b1c164845680fb003c1b3401785c2005a033c76900fa280c05f801913fa07f403e8769140602fc00c806713f903b632086dd0dee420c1a48509055502fe160876880fb0b4c3b4406780d600aa002cdd5000900b60da8214802f00b45558017001e26b417788dd01d600aa00bc00f135a005c0168aab001e2a94160806680e3041c39f4067935a006400b402d85a629a400782e71359005e1738a68801713444ac87850956038c18181a90f0a17e40ea8017001612ac49381bc802f134425583d507b61efa005c4d1095603bc016800b094601c403e81b1002e161c243806680fb062c09d4067801e00b400b80710956134400584a30b0e121438881e50ab900b600b858709a212ac03385cf0b8a1284076802d07aa002c26884ab0946157c05f83fa80cf12ac26881d514be0f6c20784a10c3607ec03e855f19e63e0c2ee855c802f1e1400b85f900ce077c1374067802e250c1f08fd4802f005c7dc4055821201bc414401783b2002c78f82790619002e0058017041e07d200bc4d112b2005c25581bc802f3c442c38785060a005c2688307124e05cc84384d1095601544fd40178016134484384ab018a02cc06183d507d204ac1ed80670725002e25584d10456002c00b84a10f0a202c2e281d514be0e442b380d91e9d002e2688785045606147888305210e002c493908f19ea08c6307825e801712ac00584e4802f173c20b80170c5508ae255861b0b92202a113c357000d087e170821e844b0bbc102421f801e081610f8849040a1eec1134205844a0814003884c844f2074178806b105d0896424821f840e0814426420985820062103c20700321e62103c2c10f31081641f82df05a62102100c2d30f3107fe07a8033021a11520fcc45d1c5e150419c41f3a10e1c0a0bcc17919120354654417981a603446df4105820a21120b3c16702f1019e40280670b9e07e209ec7bb000d04962018124800304f4503800105821242000c001092104f6003813d0ce507b6201825c814722ac0518cf9070238e430c8e3a83d7003c16d89ea83c7052c007818f11160b4c238846b0409077e10081d589a2297c13c862a839b13fc69941c98c6223bc35341b9801e0a0a0dbc25500c906d6366848882f303a40bc41b1801e04b20c9c1a518bd024600789ec802b15ec12f8f6f01220052035c5150b0a17740c9806a833b053c03241938c2a0f0c12f4187956a0b840c341898b7a05f20c3c00f141905fe0688ed482f712fc1e58e3e810f194c0434179885e367a049c60101261c220b0cc8d150105764ee82e11509056e7328d9482a300f4034413984ca350a099c0b1015e0c32092c72f0e5a1bb4724828c824305747d5411f98c2227c08f815102b6319a08fc89f0e0a314a089c4e3086d03ee1ed85ae81d71f9c00340e781ce1db44da408d85320232073c2df05c22722070c46b216903060e489b505de238a05ac0b5126e)))) (q (q (ReplayFast.packedGroup 6 0x2fd410b8b8c822709f4307878c81db02fc2a0853516f2303460b8c3317f2034c13390a1042e1a6475f8b9304fa30ac1e680ed022630c42278bbc824f00142ef812f0459032e06980cb171502fe2ee85db0ab9013605f8b73009a2daa092c14b02e605b45b18ba1173e2e8c3ac8b9881c717742ed889a817f010401f8be4816f18447d28d9281270f34241407d80a63cba03dcb6d16ea14e45be400580f60b4c00780050af60782002c07b024e001425b812b03060a7c104807c80f7003c3754005801e1bac0c18127028204ac0ae807b017e05840078127030600640818013000a3eb404940058e6a190439786ed0dc60574095812701c60b8405b8a7714fe07b40028a7881c71cd4320818302ba003c03d85e500ce273c4eb89070a362734092800513a102fe126800f00f6185c09381830aae01f400c801301c61cbc05f82e100ce273c2a889cc82bb04ac582812680f7057c292807b001e05720afc00f051e060c0a0c13d00f9049e007828e81c7060c00985751d22395c071809702f9038e4bd897112ea0b0c0928972817f02dc4d2402f805e049a03fc2e7017d00be09e807f01c600bc0458139801e1022071c07f028204e412d85570116003c07141418282003c03f801708ca17dc00987370e021cd4320808b001e23842484147801e00aa0a0c08b011904be234812e81c7005c20487670aa200ae01582e711fd01fe03f800f024e050425b808b0c02038c0ea407f824e04e4007807f028312dc82e8cbe80ff06a4005807f04c504e60458020824f022c0af40bf85d224a2045c08b00d6022c00780bf0f761e1a063c0df01e902fe003808b81160c1c79f408b858200640a081470272003c2bd81271f020c1405f85c50b9a188c23b856b1ab62c04019820b01161dc41688802817f0b040a3857b024e02fc182905b1b96031a093c323028e082c3c98127083105de4608205040e019a0adc01903e1052631483f31591051e00782c1004d04e626f800f210e006409c8147002a10320a3d087003204e40f8414580320506007840c8273177400384af0f7606f4289869e8207040c00941378d1a02aa015c2af134d004e009802b02c63c4c007802310b500ae0098023026e003c01541378c1211bc00980230257003c0f040138c12004c160800f059d004e162812b09aa003c3048461002607ca097c46f03d504ae3048f13058a0602094c1a50af901862e385dd00c101d603a81c8824701d40bf40f980ea03e208ec0751da9045603a88c2822701d42ca411180ea08e2008c0750021043603a8f1c81ef01d486840f580ea1072079c07518a103be03a90a481db01d433f40e580ea199a055c0750155035e03a8ef8819b01d475b40b980ea1cf205bca75028229da059c5f10bb63ee423f84d51e3e0adc0fc40af801e2002056caa1001e0472027c04f0159028e4fb82e11539026e00787f880ff02c40598850809f0bb4121401f87960f3c027807f088e159c00f8bff1812093c5f3401f879e0f2c027807f003e0ad42b18d3a803f0f3c1e5807f088e05b42b385630892007c78581491e0602bc2af80851f9e0ebc30a408586463dda00fc24d003e03cc07a80b90bb22e3c5ff8251181101fe2238e1b049a021403f8e08810b112421f84471846205a03fc24f1bd1013e1e583cf010a026c70f83c7049a028c0278d1504aa37b2027c56104ee159403f80d91a8e14047a381dd1bae36943238d5902ca013c80d800f01d21c3c09740a39c1a093c6f6409b879e0f2c0bb80848087056402140859c6e38742b38deb049e382a021c19f0086071c07282e91d99004e25b800f197e004a041cba916c6055c5cc4079843e073203ac079001e028c03a407985ce01d604180750c0a020c04285e90bca179c37880790136003c7a587c88137003c3d04079810617a417087cb05c2021404185e70de217947a587e480eb1cbc37686d9010a020c03a8079019a0064076824d0932003c04d8775016e3e0449882e101ad03b6076800f0f220b843ca40ed85da003c24e40d78f6a3fe43dc40cd8582021205bc7bb1ffa1f6204dc00f0135020e04180b681730ecc80d40b7801e131c3d380a385be1e8a04dc7dd05c21ef2042c7d305c2003c3d3408385a61f8416982e1001e1f12040c06f005e177c25d880b0032134c0408019005e1fd429285e90106151c3774083897e01bc00c8525010a1bbc25d834908de181439787350e6e1c1c36c86cb0e020eac11184f7010630e40f48964810b1494007807b069200a44ac86248103020400c806f005e00c4042896f12be24fc4bf85e908de181439b87011d2e146441b408580de2c14017c031005e07ac4c6852503321bba017c5250dde00bc23284f2805f00bc018808505ce0262042c0f700de0654040846f0a8e0d2430480290e5e1cd439b87070db21b2c38083450a5a0e8c1d5838709ee0f2c0668045010a3fb41bb402f80620064040860116ba026c0178ad112c228ac56084330af617a4014860715be1cbc39a86d901da0e8c3e68ae0805f00c400c8551157e00bc299409b803218045ae8031119614cc0f54099801e277a046c00f0ecd0206104800f0cc5018e2db814b05820b4c2ab81bb18b20c8c3c9800f0aa616e403180811de6062c7c4812b1f0239dc445835f0146216a040c5b9102a0c8c25e830b04f6066c7e08f810c2a) (q (ReplayFast.packedGroup 6 0x34c02c8c190b6e0f3c610801104d23b9c07286f500a62edc04f815302e601245d2405397a6071c30885dd0bb6177c2f0816d099218646098f1b056e01b402a8ba4805b001400680090bba17142ed85df0b9201845df80531862111c0c2802d184d014e6078005001a00242ee85df070a307c1af83bd07420fbc5ca805317d901862e285c9026a116400f8bdb02a6070c60785b7186a09a4069800500c2307c0208381021a309c1e68c2d00d3154c80e4061981e09a42ee85df06be0eb41de8c2d01262e52029c1e3036d012e12a819c805b0e041f7835f183d00362e285c9001a1164230800d16f600242ee85db0bbe13d41b483d7000a014c1f7848106be2dcc08c80611eee13d430885c50bbe17842a98531012a42140198803005a012a030c0130a6e0e22029cb650bb6177c244814b03a2016c5b78009003e05cc5b48b6300923b9c2db8b7d008b0f4c008400d96f6176c2ef800d007e2de4223848916ea0f3c02f8b6f001217742ef83ef0a0a0d7c5b48b73038e0c9c2db8b7d00221b0403d8376807f2dbc2ed85df0c1e178400d8b6301d232845b0825f16d6095441a8004801b05b40b28b7900362d8a004c5dd0bb60014006855d0a6a00fc5b78b7916d601145b9837f16ea0f5c2a08b7d16da0c4c10b869716c21b4406c827d07f600245bb404596d62dbc2ee85df06be0ef41d08b610cf2195c34c831316d900fe2ee85db001a157429a8005007e01145f5838517ca3ea40298782808b17742ed800d0aba14d401f8541008a01847d4875500a6006c0018ba080c3001400685dd0bb6157429a803f0a8201141c285c70c1e0484095827d0ad501161eb8c0d18662fe409d82170d2e2e4c36880d904fa1d541fd8c2b183a00261d08008807f00142ee85df02260504067400d8bba176c2ae800d00d2011429a803f00c2111c0428be117a230445f88bb507a60dd405c408580b2034c0428bcd17de2f7c5d881c707a6004407781531ec5021604283d307962ff4617821704fa2e5a042c0d3010a2f3c5d781d101ed021606981c701ee2ff45d9826901710036042800d07b63de430782791f3214d401f86110bba176c2ef85e101c6023c050816d1eda3eec03680d900aa2e840018b9c8143027c168830e811f0b1415b809e810b01a425f85c50c4e17742ed8b1680d3003402285db0bbe178404280a100d200bc05283d90f5613ec24483fd05a2023c45d40618b8a176c03040a5800a17742e285db0bbe2fb43138c0f0aba038c29a8c2717f60e0410b8c1f17ae2e52050c00d0bba176c05880c504ea0ff427d855d17da303c5fd8c030a6a1a8a042c03f0bb6177c15482c5056e122427d8c0f17b62fec38a8bbe80d300fc2ee85db00d22fb46078bdb0aba14d45fd83131db619247ae874f02a62eac78d8bbe80d3176c2ef81e709f60ae418a4045807e2da402284fb16f6071c2ee85db0aba14d45b58b6f16da085c08a8b61079609f45bb404596d217742ed855d0a6a2dac5b785df0912052c0b68b6503862db40b9831316c61a9434d403f8bb6177c01f400d8bb6177c022800d007f141406d816b09110036022800d16d62dc45b780bf0a6a2da40e28b6d042e04545b083c701b209f41fe8b7709f60f2c5bd401f8bb6177c2828e74801b03b402280bf0a6a007c04280db007e13b427d83230b8a172c15d8f770296049400680d31eba19243278edb0d1a0c4c5fd8bcf17e6074c050400d980a2f445f8800d176900fe06d85db0bbe0fdc24481170742049401f83fd1cd6029201fc03f0192036403486490c9619bc76d865501fa30143a98bb481fb0c4c33c8b8881b7036c736850507fa02961eb84f4810b176c2ef80850a0a1bca042c0fd0b8a172c15d81250109027e2ed85df091213ec27a401f8bba176c00280ed008a02fc29a85df0bc2043c2448505088e007c13980e9025a32840ca809f070204ac603409f981230545ea8f2b171d007e02285db0bbe043c22384890a0a13ec276800501da11842e2809f0702302460a817917aa2e9c6138267038a0c740ac81af00c2007c07c409f808a176c2ef810f088e122428284fb017e14d40528c191826301c5e98c1f17ea099c06981c5079e027a052c3230bba177c30785e106be0ef405283ea821f05b402240ed808a17742ef85e117c22f8c133800501da2f9c1c08be506be0eb41de8be9170e0f240878bb102ce2e740ae814b02d6120c0e28bcc82bb176c2ef8489088614145f680431799043e5f082670bba17840e786ff090613bc5ce40ed97c2034c2ed85df17be111c5d8810f02a6052c3af8bcc808b03b405f85350bba177c0028113008a2de4067cc0d184a0e0460e835f077a2e4c10b8bf8808b00142ee85df02822dbc5b88b7504ce017c1bf8b7306be0eb41de83a116ee2d841e48045019e095434a81c503a62da47368b7a828300142ee85db0bbe183c1c28383183230241af83bd0742097c5c7825500ca052c41a411396d62f9c1c18bea81db17742ef800501da2dac5f5838517ca0cbc4a3878281db02fc2ee80050a820f5c29a85df01da044c1fd835f01b20504090cb6f070a301a089c005017e14d42ee85df02262dbc6088bf1070a42846038edb077a0cbc4a38649171604845d04113817e001429a85dd0bbe044c1bc801b0006251c0a0c12b070a2db410b8b6080072e7c10b80028257) (ReplayFast.packedGroup 6 0x398429a80030f1100b60088005003e00341c18033070a00242db85c508c2177c2ed85c908b61784384800503c6222c1768781005a03fc7d48bb7184209a40b7823117a60ecc04b8035183500ce00d85df0bb6222c2278165174d007e008801f16ca00fc00d816516c5007e5b780090022118409a85b716fa09a402d800d07b2171400f84ed09fe02dc26683ef16d21c5c06a815503862ddc1e680f51bb6047406e803316cd007e008801b16c62dbc0048005026a007c5b985b716fa09a42ee85db0bbe178444581e30e1204bc0b781ef16d20bb43c0802d04620ecc04b8b77006b04c41e680dd01e900b630784e6803f004423085dd0b8a177c2e4801b08b601f45b1401180222de400685df0bb600d45ba84fb08862d9400485b716fa0f445b782690912052c00f817316d2031c5b14011801a17742ef8011005a00d46068c1d06be1d54197844f07422e4c4a38bbd1752012c5f5403588820032016c011001a00b42208c0c805b00440048069001a0044004802d0882113c5de85b7186609a41d080410b62177c2f08c2b065200d418c803b1ae625140a5814f1006020a01dc0090b6214d436a4035801a0044004802d088216dc6198c2b079a0ca41a086110c1e0f14069844f177a09a40208beb17f202e410e8bd900ae15f40d28bca805b0014069800d00220f8c02c84bf001217140c5844117b216dc2278c33177a09a40a981c3005a13b405b84cd0e2e30ac1e68ddb01ea048c5e580dd006706540c6402d8bba176c2ef803303dd0046002800d097e17742ed85df00220d7c016801d03de13ec019ce8b0321007600285dd0bbe0d7c016800d0012176c6038c19031613ec2db8bd309123084221814b04d20f445db80f501be05cc5d24011800a003400485b107420044016801d070230242db8c29088609a45dc8be70c7a2e3c1d98c23079a007c05c8bd4803b001401685df001a00242ed8c07183213ec06985b709123084221814b04d20f445db8ddb178a2edc60380090b6e3084134814b074200342d8804d17ca251405c863d06322f4c0948b8c80230e8400685db0bbe00446128c0909f60ef42448b8f0296019412a8be6802300241f783bd01960eb400483f3001a0f642ed85df0bba183c308801d1e920044244814b088617142f085b7006605240a181ad014e098468280350afa1dbc1e4803d02a2043432487b303821af482c4033801216dc1de80cb075a00341ec85db0bbe12240a584430bba3d2430885e1006613ac21a80a71cbe06fc68283230ede00f401a803b06ea0b140cb86b917e500ee1e4810c806b302c6178bbb179209a41e88dda80670ef406583ad0bb6177c244814b001a110c2ee8f490c1e184400e83a10012172424584e105460c2c0ca826100663e445c840338196052c02c83c90cca1b4c34e864d01ca3eac0a88b8102e2070c5c240118742003400486110b8a172460683ef075a0ef40698c2b172600ec008845b1cba122c1518665032a021a008c0090b6e30cc2ed85df005e154c5fc8539030d00362e285c90022003422a402d9f9600d2006c045002200b4002800d001218442ee85df07ae00cc27683ef07ea141c1af8043070a184428385c50bbe17842e48459003605a45d288030a61010e2db80d300b217142e48c3304d20f4c22c816903be305c0e986191f8a02aa019c0450012003400880430b6e01246198269183a010401683d70a620cdc0bd80330b8a189c06980590b6218442ef85e10b9211645f58bf900a63c2c4018c171752074c03a8619019a01cc07c8bd9020209345c9806303ae064a029c14b02d204440e38bd8809300142e285db0bbe17241c2888b003611640b28ba480870114008802d001a00242d886110bba177c307835f077a0cbc1d0801d128e03c43c4812717262ea431e804304c223a45ec40458022001400680090bba177c6068383024230241af832f17c20fbc07881268023177c2ee80110b9217142ed800906be0fbc0c283ad0c6e398a008c01f005a001400680090bbe17840088381008a0fb40248bd517a2111c06985b7175e2f740e8826907a62f3407c814b029e14c44018b9a8093010400283810bba176c2ef83ef03de01241f684ed003e16c42f085b700aa014c0a58159012a06541908061088e14c44018b9880c318445dc806d1829014e0e3800509da0e0402c85e100a630a45dc826907a605b4112812280ab16dc0208005070201240e380d102a6014c614826907a603e45f340538082014c1e983cb00d230ba029c1c70222014c1348bfc80a7071c068810c8093071c0688c090b6e111c6088bb507a6054c086837517e101160068009005a007c2e285db0bbe17240c28489088e052c0b9804500b22f445d78b9b01a616dc0e8804917ba3b9c13483d301ad01162ed85df091205cc0a5800d001200b4008804101a2071c0228ba10b6e2eb413483d30219011601681c70bb6177c244814b0b9217140c28447001a002402c874f0c9219343378049176a16dc0228bc08023007c2e285db0bbe17246038bd301a600441f781850912111c0a58173176e43745d24011803e2f4c2e285db0bbe1724008818509123e240b980d9174a010c5c6401189da004402983d30796308460d85972039014e00f8bd309da00441968447176e054c0e38c0701a609a407c8be48023007c5e981c7180e))) (q (q (ReplayFast.packedGroup 6 0x6c43c403380362712018c01b138d00be00d89c2805b006c4e5402b8c1a001a014c01b12d1009e00d86c319ed008e008807680430b5c003401f858e001a00ec08d00370b4c003401780221df2002c00520261b2200ac555000f003c015800f000e00a425e8020800f0054003801700020fda00cc00f003200ac582802100330b5c00c8555003500662ac85f308f6006416b81fd003e007401b401f85ae003c2f9847b0032315c2aa80ba803b101c23d836f003217cc16b81fd003a11647b580c30aaa398200ec47b060200642f982d703fa15546b9401b88f634d480585590be6080400cc00f058e008c0154017801e0b4c0198020801300241984015801e00aa009c00f138900161c58004801b11ac002400b88c60012004c525064900062ad800f005a00040154007801e00b2000c0010b02001c1918503003d001e00090610b020fb41fa825904ea1e94336858100020024164800b00660b4403c812d023d00060048557063216041688489111600043f3801f003a0d7c0be8027036606ac6ba400185920b44004888b0912155c2c0801b025a007c00083b91a950006164800500020d2c00b82ef000d002601188a5001205f483080d90faa0fe41068660801314ac191800905a2084c19182d11d020622004c323040601e40ed81e90a5608d40068005002a00bc0048f4d002500261728008802711c400c82e50025006626088d0802b0b2400c82ef002900060008034805f00044c4402d8002039a015c0010169008600080c0803b000408c401b8002042200cc0011369005e00089f2802b000447140138002247a004c001119d001e48c8001801204f40098001000e003c00e4009801207d2003c007001301ac0098018800f0024154800680130024345822e8013002400a800f00020bd200ac06b03ea002609e802f001e00040488009002e019c2328e9b0e6e1c04278840d029a12fc00a4019800204e200bc00f000200cc20640138582001a000c00100422c14037800100460082000c0130a4a0002009c039002e004c4bc82c503b1004e0098031028d004e01c80130e5e00c40108095057a006a00bc0390062008400c802b0aa20af404a8033002d00ae01c800f00261cbc018802105c20b9445c801b8066005c83f80048033006416f802f007200c456d8979058a21e200cc039003225e416281b8803300bc01680210af6014401882df00422b640818ad7114e00ac2fe851b052204fc00d809d003100e601c8031150e0b8404c403980261cd4320802d001e21fc01080390ece16cc2da82690b120c6401d81950e5e1b64126857b1fca0e341d38047074500ee0078a95005a003c017887f020631e201cc00f0e8500b616080130e5e1b8c002802d001a05d4046402d804200c401680948063003c01887030fce0082018c2c1006100861048020806b2ac41708034805b16040164035801e2822001c47f05ae3c7c26a85f10166000c0ff805c8007000c0fc4033800633d2016c003215100a60018e6e804f000c7e1401f8006185200dc0030bb1006600185d30071002e0018fce800f000400387bb000a0004007800b0a2a089c0f28341000e1d0c38980bd08d218243a2872f0e6a1cdc37186cb0c821c0415085b30b6a0e1c1c58429003213c40e3815901aa07dc74c826900be04da005c00b0441006617781a109ee019a005c5570003003c0008019003600140058003010201bc67a86330bd200c403f82871169000600d80310032002c00089c10112006a000c0050036009c00f8f130e5e1c1c39686b30e6a190436c85e50032002c0378081096e0d2401490830a5a14242e0800305ce3e1c00082ab0af637cc1d586330636085c15640278036058c040401f803600640378b051871002e300801b00de007c040800b1b1e00640ea400b800a006c00c808d069611a4040801f0016009c300803106be241c56d81d5001612041878a151c4d009e2f285e91471007e002801b0032003400f802f011a11a40ba86e70e6e3a6c7228a38803f006c03780190c02007c08d81d4803f006c8338080803b2c14475401b827200661648019081a0b2401387e7000a007400f808b0032006c52d8b5b0bd211bc303872f0dc60b445a18005114203845828b4e8037000c00e801f00321794016858105a242a4409800d003622643f78b0503d500b61fb801f800633d40ad401d800600641648005133e17a400e86030e5e1b8c0a2857b003e0b4467a823f0a4e081446089ed0846003200fc019133e17a400e86030e6e1c0400f82d102ed007e033808b0032282c00f84bf0982005600a800c803f019c00c8c5b133d007623a82d10409006e0018581029a42a4006c00d0036026a006c2d30019006e17380ae801b006c006800f100226fa00dc7fd001b003c00680a3041202b2006c0ad001a03ac007804e80230d2c002400d801e003417087c0801b236c17789aa8013003c5054003801a000c227801a8007000c0088005003e0e1400483ef0039006e0088005003e0e142ee85df000600241f7835f176e003427f8bd3038604842db8c2102ae0f8c23085c5099a1c5c60d83cd01e62fd2001c5c5002211842ef85db0b920034002801f070600cc22d85e10e12000c7c480d905da08c43c040038022001400f85c508c2172400683830066116c1ec801b070a00b45d28ba1077a) (ReplayFast.packedGroup 4 0x1a001c019003a004485e870d0dce42d400890bd0e1a1b9c0138701001a000c00b84f109ee042c00d81c71d9a0012006c0210069002e0008021000e014c006800b0026007c01a80038042000c7ab401f80a600340258021004606d2009c0210361001e00a8051003200b400386170042007c00082050026003426e89f0805b01040038617003e004c01580371bee379410e8e1304ca32c400a8001049a197c34786a11db608dc0218e2d048203ec1228e04800f001c0338003007d001e00c80010042007c00384ed031e00b424b898f09da00f402383fc805b006427680010042063c003804b141627d40268a10800f006400e8021040a012c017800700ce119c00a80110066001480980170dfa056427b4007809600bc027802d002a001a016c003005a01dc018403d807a10643158589097e02a2029c019003901463ff80328087003c0214031800200c2021c58b0002010a027c019009d00160088004809f004400e404d8022006e80986fd003613da01ac2e70069009e00884ca8037002c0089013063e41ea009c0270d7600b2003c01b0025000e001800680971564003402580360092024c01b0209011e00d8132808b006c204404380361242020c01b0f3d00fe00d8a5c807b182c003403b80362b6201cc01b11e900de00d830e806b)) (q (ReplayFast.packedGroup 2 0x1c401d40098006000400940038016000401585350006185c0218011001a0064025802106be002470b8cb71bce38d47ae86490d4240c470383db06e1003600b80030096008c00640178032004401080488023014c025800b000e041c00b8044801b001c37487e705e9000e00580070006012c022400585ce) (ReplayFast.packedGroup 1 0x3c00a802500060004003800505ce0bb417780290fce00e2002c0070006000402582cb00320024001800b0002001c2858005003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25859 : (runProg 6 (evenMask 217) (s25859,get4 s25859 0) p25859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h84 h92 h93 h100 h104 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z5400,Z788,Z788⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨Z3071,(R Z7614 u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1204 u20 20),(R (R Z5529 u93 93) u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2275 107),(R (R Z6780 u68 68) u83 83),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3445⟩,⟨⟨Z452,(R Z4995 u100 100),Z452,Z452⟩,⟨Z1572,(R Z5655 u100 100),Z1572,Z1572⟩,⟨(R u104 Z2491 104),(R Z6964 u83 83),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3762⟩,⟨⟨Z621,Z5267,Z621,Z621⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u126 Z2813 126),(R Z7244 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5428 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6626,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3254,(R Z7727 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z306 7),Z4893,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1305 30),(R Z5564 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2342 u125 125),(R (R Z6814 u68 68) u83 83),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩,⟨⟨Z483,Z5193,Z483,Z483⟩,⟨(R u92 Z1638 92),(R Z5685 u100 100),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3830⟩,⟨⟨(R u30 Z664 30),Z5326,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1924,(R Z6126 u88 88),Z1924,Z1924⟩,⟨Z2859,Z7373,Z2859,Z2859⟩,Z4255⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z5447 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z2220 107),(R (R Z6720 u68 68) u88 88),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3335⟩,⟨⟨(R u71 Z330 71),Z4946,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5588 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2404,(R Z6866 u68 68),Z2404,Z2404⟩,Z3645⟩,⟨⟨(R Z519 u43 43),Z5212,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u116 Z2645 116),(R Z7120 u88 88),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3880⟩,⟨⟨(R u7 Z707 7),Z5345,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1966 104),Z6230,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2946 57),(R Z7440 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4818 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R Z5509 u93 93) u100 100),Z1129,Z1129⟩,⟨Z2242,(R Z6744 u68 68),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R Z4976 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5614,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u107 Z2440 107),Z6898,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3707⟩,⟨⟨(R Z572 u28 28),Z5237,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1760 u100 100),(R Z5954 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2749 117),Z7180,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4010⟩,⟨⟨(R u71 Z746 71),Z5365,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2019 71),(R (R Z6358 u82 82) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7531 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4587,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,Z5406,Z797,Z797⟩,⟨(R u121 Z2115 121),(R Z6506 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7667,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z270,Z4853,Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5534 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u100 100),(R Z6786 u68 68),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3470⟩,⟨⟨Z459,(R Z5001 u100 100),Z459,Z459⟩,⟨Z1597,(R Z5661 u100 100),Z1597,Z1597⟩,⟨Z2507,Z7001,Z2507,Z2507⟩,Z3778⟩,⟨⟨Z638,Z5275,Z638,Z638⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6050 u83 83),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2825,Z7268,Z2825,Z2825⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5432,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6650,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7775,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4924,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R Z5569 u93 93),Z1341,Z1341⟩,⟨(R Z2347 u125 125),(R (R Z6832 u68 68) u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨Z487,Z5197,Z487,Z487⟩,⟨(R u1 Z1666 1),(R Z5691 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7065,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨Z683,(R Z5330 u93 93),Z683,Z683⟩,⟨(R (R Z1949 u46 46) u54 54),Z6154,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2864 117),(R (R Z7400 u82 82) u88 88),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1062 117),(R Z5453 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u107 Z2225 107),(R Z6727 u68 68),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3351⟩,⟨⟨Z334,(R Z4952 u93 93),Z334,Z334⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5593 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2426 u43 43),Z6884,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3653⟩,⟨⟨Z540,(R (R Z5223 u93 93) u100 100),Z540,Z540⟩,⟨Z1724,Z5773,Z1724,Z1724⟩,⟨(R Z2665 u83 83),Z7146,(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3885⟩,⟨⟨(R u7 Z716 7),Z5350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1990 7),Z6270,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7462,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4311⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4824 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5514 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,(R (R Z6750 u68 68) u82 82),Z2256,Z2256⟩,Z3412⟩,⟨⟨(R u65 Z415 65),Z4980,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5630,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u107 Z2446 107),Z6913,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3729⟩,⟨⟨(R u92 Z578 92),Z5244,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1765,(R Z5970 u68 68),Z1765,Z1765⟩,⟨(R u117 Z2764 117),Z7194,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4022⟩,⟨⟨Z758,Z5372,Z758,Z758⟩,⟨(R u104 Z2058 104),(R Z6378 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),(R Z7546 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,Z5416,Z803,Z803⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6530 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7698 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z290,Z4865,Z290,Z290⟩,⟨(R u121 Z1265 121),(R Z5541 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6792 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z470,Z5010,Z470,Z470⟩,⟨(R Z1602 u93 93),(R Z5666 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2522 57),Z7018,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3818⟩,⟨⟨(R Z650 u93 93),Z5306,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1894 u53 53),Z6078,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2848 u53 53),Z7275,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4770 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z5437,Z928,Z928⟩,⟨Z2180,Z6690,Z2180,Z2180⟩,⟨Z3318,Z7800,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),Z4937,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5575 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6852 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨Z491,Z5202,Z491,Z491⟩,⟨(R u65 Z1692 65),(R Z5696 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z7078,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3860⟩,⟨⟨Z693,(R Z5335 u93 93),Z693,Z693⟩,⟨(R u104 Z1953 104),(R Z6178 u82 82),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2878,(R Z7407 u82 82),Z2878,Z2878⟩,Z4273⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4799 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5472,Z1079,Z1079⟩,⟨(R u107 Z2234 107),(R Z6732 u68 68),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3357⟩,⟨⟨(R u7 Z339 7),Z4965,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5598,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2430,(R Z6888 u83 83),Z2430,Z2430⟩,Z3663⟩,⟨⟨Z550,(R Z5228 u93 93),Z550,Z550⟩,⟨Z1743,Z5787,Z1743,Z1743⟩,⟨(R u116 Z2697 116),Z7152,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3951⟩,⟨⟨(R u7 Z723 7),(R Z5355 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1996 7),(R Z6306 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7468,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4830,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),(R Z5519 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R Z6757 u68 68),Z2260,Z2260⟩,Z3424⟩,⟨⟨(R u65 Z424 65),Z4985,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5637,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6933 u83 83),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3738⟩,⟨⟨Z585,(R Z5248 u100 100),Z585,Z585⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7207 u82 82),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4046⟩,⟨⟨Z774,Z5379,Z774,Z774⟩,⟨(R u104 Z2071 104),(R (R Z6406 u83 83) u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3045 121),(R (R Z7580 u83 83) u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R Z5421 u93 93),Z809,Z809⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨Z3231,(R Z7709 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z294,Z4883,Z294,Z294⟩,⟨(R u121 Z1277 121),(R Z5549 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2330,Z2330⟩,Z3501⟩,⟨⟨Z478,Z5019,Z478,Z478⟩,⟨Z1606,(R Z5671 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z7038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3826⟩,⟨⟨Z654,Z5316,Z654,Z654⟩,⟨(R u117 Z1905 117),Z6102,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2853 117),Z7300,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4231⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R Z942 u20 20),Z5442,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2187,(R Z6714 u68 68),Z2187,Z2187⟩,⟨Z3323,Z7827,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),Z4941,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z5584 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2391 126),(R Z6860 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3602⟩,⟨⟨Z499,Z5207,Z499,Z499⟩,⟨(R u65 Z1700 65),Z5710,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7099 u83 83),Z2632,Z2632⟩,Z3864⟩,⟨⟨(R Z702 u94 94),(R Z5340 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 Z1961 104),Z6206,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7417 u83 83),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4813 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5493,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6737 u68 68) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3376⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4969 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u92 Z1443 92),Z5605,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,Z3672⟩,⟨⟨Z557,(R Z5233 u93 93),Z557,Z557⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7159,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3986⟩,⟨⟨(R u71 Z739 71),(R Z5360 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6334,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7494 u82 82) u83 83),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5524 u93 93) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2269 107),(R Z6764 u68 68),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3430⟩,⟨⟨(R u65 Z431 65),Z4990,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,Z5650,Z1557,Z1557⟩,⟨(R u104 Z2482 104),Z6940,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3757⟩,⟨⟨Z599,(R Z5256 u100 100),Z599,Z599⟩,⟨(R u107 Z1805 107),(R Z6014 u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7220 u83 83),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4062⟩,⟨⟨Z780,Z5394,Z780,Z780⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6434 u83 83),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u121 Z3057 121),(R Z7605 u83 83),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4571,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z790,Z5401,Z790,Z790⟩,⟨(R u57 Z2089 57),Z6482,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7627 u83 83),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,(R Z4847 u100 100),Z247,Z247⟩,⟨(R Z1205 u20 20),(R (R Z5530 u93 93) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2278 107),(R (R Z6782 u68 68) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3446⟩,⟨⟨Z453,(R Z4996 u100 100),Z453,Z453⟩,⟨Z1586,(R Z5656 u100 100),Z1586,Z1586⟩,⟨(R u104 Z2495 104),(R Z6984 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3763⟩,⟨⟨Z625,Z5270,Z625,Z625⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4739 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5429 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6630,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3255,(R Z7729 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z308 7),Z4901,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5565 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R (R Z6817 u68 68) u83 83),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨Z484,(R Z5194 u93 93),Z484,Z484⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5686 u100 100),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7055 u83 83),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3831⟩,⟨⟨Z679,(R Z5327 u93 93),Z679,Z679⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6134,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2860,Z7379,Z2860,Z2860⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4787 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R Z5448 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z2222 107),(R Z6723 u68 68),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3337⟩,⟨⟨(R u71 Z331 71),Z4949,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1426 92),(R Z5590 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2409,(R Z6870 u68 68),Z2409,Z2409⟩,Z3647⟩,⟨⟨(R u107 Z526 107),Z5214,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1714,Z5742,Z1714,Z1714⟩,⟨(R u116 Z2647 116),(R Z7121 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3881⟩,⟨⟨(R u7 Z710 7),Z5346,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1968,Z6234,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7443 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4819 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5510 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z6745 u68 68),Z2253,Z2253⟩,Z3386⟩,⟨⟨(R u1 Z398 1),(R Z4977 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5615,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2441,Z6900,Z2441,Z2441⟩,Z3708⟩,⟨⟨Z573,Z5240,Z573,Z573⟩,⟨(R Z1761 u100 100),(R Z5958 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2757 117),Z7181,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4011⟩,⟨⟨(R u71 Z748 71),Z5366,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2021 71),(R Z6366 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7532 u82 82),Z3018,Z3018⟩,(R Z4417 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4631,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z798,Z5407,Z798,Z798⟩,⟨(R u121 Z2117 121),(R Z6510 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7669,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨Z287,Z4861,Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5535 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6787 u68 68),Z2295,Z2295⟩,Z3471⟩,⟨⟨Z460,Z5002,Z460,Z460⟩,⟨Z1598,(R Z5662 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z7005,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨(R Z646 u93 93),Z5276,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6058 u88 88),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2830,Z7269,Z2830,Z2830⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z859 u82 82) u83 83),Z5433,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z2173,Z6658,Z2173,Z2173⟩,⟨(R (R Z3260 u125 125) u128 128),Z7778,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4925 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z5570 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R (R Z6835 u68 68) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨Z488,Z5198,Z488,Z488⟩,⟨(R u1 Z1672 1),(R Z5692 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7069 u83 83),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z687,(R Z5332 u93 93),Z687,Z687⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6158,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u117 Z2865 117),(R Z7402 u82 82),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4796,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),Z5466,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u107 Z2226 107),(R Z6728 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3352⟩,⟨⟨(R u7 Z335 7),Z4953,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1432 92),(R Z5595 u100 100),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2427 u43 43),Z6885,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3656⟩,⟨⟨Z546,(R Z5224 u93 93),Z546,Z546⟩,⟨Z1726,Z5776,Z1726,Z1726⟩,⟨(R u116 Z2693 116),Z7148,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3895⟩,⟨⟨(R u7 Z719 7),Z5351,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1992 7),Z6278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7464,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4825 u93 93),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5515 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2257,(R (R Z6751 u68 68) u83 83),Z2257,Z2257⟩,Z3413⟩,⟨⟨(R u65 Z418 65),Z4981,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5631,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2451,(R Z6919 u83 83),Z2451,Z2451⟩,Z3733⟩,⟨⟨Z579,Z5245,Z579,Z579⟩,⟨Z1768,(R (R Z5974 u68 68) u82 82),Z1768,Z1768⟩,⟨(R (R u117 Z2766 117) u125 125),Z7195,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4026⟩,⟨⟨Z765,Z5375,Z765,Z765⟩,⟨(R u104 Z2059 104),(R Z6386 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3029 57),(R Z7548 u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,(R Z5418 u93 93),Z806,Z806⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6570,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7701 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z291,Z4866,Z291,Z291⟩,⟨(R u121 Z1270 121),(R Z5544 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6799 u68 68) u82 82),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3491⟩,⟨⟨Z472,Z5011,Z472,Z472⟩,⟨(R Z1603 u93 93),(R Z5667 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2535 121),Z7019,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨(R Z651 u93 93),(R Z5313 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1895 u53 53),Z6086,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2850,Z7289,Z2850,Z2850⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5438,Z932,Z932⟩,⟨Z2183,Z6698,Z2183,Z2183⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R Z4938 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1368 92),(R Z5576 u93 93),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u126 Z2386 126),(R Z6856 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3572⟩,⟨⟨Z492,Z5203,Z492,Z492⟩,⟨(R u65 Z1694 65),(R Z5697 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u82 82),Z7079,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3861⟩,⟨⟨Z696,(R Z5337 u93 93),Z696,Z696⟩,⟨(R u104 Z1954 104),(R Z6182 u83 83),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7412 u83 83) u88 88),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1087 30),Z5485,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2235 107),(R Z6733 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R Z4966 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5600,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2431,Z6889,Z2431,Z2431⟩,Z3665⟩,⟨⟨Z551,(R Z5229 u93 93),Z551,Z551⟩,⟨Z1744,Z5788,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7154,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3974⟩,⟨⟨(R u7 Z725 7),(R Z5356 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1997 7),Z6318,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7470,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5520 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R Z6758 u68 68),Z2261,Z2261⟩,Z3425⟩,⟨⟨(R u65 Z427 65),Z4986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1521 30),Z5642,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6935 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3750⟩,⟨⟨(R u92 Z588 92),(R Z5250 u100 100),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R Z1789 u43 43),(R Z5998 u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7208 u82 82),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4058⟩,⟨⟨Z776,Z5380,Z776,Z776⟩,⟨(R u104 Z2072 104),(R Z6414 u83 83),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7581 u83 83) u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4734,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R Z5424 u93 93),Z810,Z810⟩,⟨Z2140,Z6606,Z2140,Z2140⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7712 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z295,Z4887,Z295,Z295⟩,⟨(R Z1282 u93 93),(R Z5550 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2332,(R (R Z6810 u68 68) u83 83),Z2332,Z2332⟩,Z3503⟩,⟨⟨Z479,Z5020,Z479,Z479⟩,⟨(R u30 Z1608 30),(R Z5680 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7045,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3827⟩,⟨⟨(R u30 Z655 30),Z5317,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u117 Z1911 117),Z6110,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2854 117),Z7306,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4777,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5443 u100 100),Z943,Z943⟩,⟨Z2188,(R Z6715 u68 68),Z2188,Z2188⟩,⟨Z3325,Z7829,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z327 71),Z4942,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1393 u83 83),(R Z5585 u93 93),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u126 Z2393 126),(R Z6862 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z514,(R Z5208 u93 93),Z514,Z514⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z7100 u83 83),Z2633,Z2633⟩,Z3866⟩,⟨⟨(R Z703 u94 94),Z5341,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 Z1962 104),Z6210,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2939 57),(R Z7419 u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4814 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5498,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2239 107),(R Z6740 u68 68),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3378⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4971 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1461,Z5607,Z1461,Z1461⟩,⟨Z2437,Z6894,Z2437,Z2437⟩,Z3674⟩,⟨⟨Z559,(R Z5234 u93 93),Z559,Z559⟩,⟨Z1757,Z5842,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7160,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3987⟩,⟨⟨(R u71 Z740 71),(R Z5361 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6338,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7505 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4838 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z5525 u93 93) u100 100),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u107 Z2271 107),(R Z6771 u68 68),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3434⟩,⟨⟨Z436,(R Z4991 u100 100),Z436,Z436⟩,⟨Z1560,Z5651,Z1560,Z1560⟩,⟨(R u104 Z2485 104),Z6942,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3758⟩,⟨⟨Z609,(R Z5257 u100 100),Z609,Z609⟩,⟨(R u107 Z1808 107),(R Z6018 u68 68),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7223 u83 83),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4065 u93 93)⟩,⟨⟨Z782,Z5395,Z782,Z782⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6438 u83 83),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7608 u83 83),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z5402,Z791,Z791⟩,⟨(R u57 Z2093 57),(R Z6498 u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7656,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z268,(R Z4848 u100 100),Z268,Z268⟩,⟨(R Z1207 u20 20),(R (R Z5531 u93 93) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2281,(R Z6784 u68 68),Z2281,Z2281⟩,Z3447⟩,⟨⟨Z454,(R Z4997 u100 100),Z454,Z454⟩,⟨Z1588,(R Z5657 u100 100),Z1588,Z1588⟩,⟨(R u104 Z2498 104),(R Z6985 u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3775⟩,⟨⟨Z629,Z5271,Z629,Z629⟩,⟨Z1833,Z6042,Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z7265,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z5430 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2160 u58 58),Z6638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3257,Z7769,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z314 7),Z4921,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 Z1317 92),(R Z5566 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2345 u125 125),(R (R Z6830 u68 68) u88 88),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩,⟨⟨Z485,Z5195,Z485,Z485⟩,⟨Z1659,(R Z5687 u100 100),Z1659,Z1659⟩,⟨Z2560,Z7061,Z2560,Z2560⟩,Z3833⟩,⟨⟨Z680,(R (R Z5328 u93 93) u100 100),Z680,Z680⟩,⟨(R (R Z1947 u40 40) u54 54),Z6138,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u117 Z2862 117),Z7384,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z5449 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2223 107),(R Z6724 u68 68),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3339⟩,⟨⟨(R u71 Z332 71),Z4950,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5591 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2411,(R Z6878 u68 68),Z2411,Z2411⟩,Z3649⟩,⟨⟨(R u107 Z529 107),Z5221,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1715,Z5768,Z1715,Z1715⟩,⟨Z2651,Z7141,Z2651,Z2651⟩,Z3882⟩,⟨⟨(R u7 Z713 7),Z5347,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1975,Z6262,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7457,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4307⟩⟩,⟨⟨⟨Z156,(R Z4820 u93 93),Z156,Z156⟩,⟨(R u7 Z1135 7),(R Z5511 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z6747 u68 68),Z2254,Z2254⟩,Z3388⟩,⟨⟨(R u1 Z401 1),(R Z4978 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5616,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2443,Z6909,Z2443,Z2443⟩,Z3712⟩,⟨⟨(R u92 Z575 92),Z5241,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1762 u100 100),(R Z5962 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2758 117),Z7187,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4012⟩,⟨⟨(R u71 Z749 71),Z5368,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2022 71),(R Z6370 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z7535 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4650,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5410,Z799,Z799⟩,⟨(R u121 Z2119 121),(R Z6518 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7674,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨Z288,Z4862,Z288,Z288⟩,⟨(R u57 Z1250 57),(R Z5539 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2308,(R Z6789 u68 68),Z2308,Z2308⟩,Z3472⟩,⟨⟨Z461,Z5004,Z461,Z461⟩,⟨(R Z1600 u93 93),(R Z5664 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2515 57),Z7009,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨Z647,Z5286,Z647,Z647⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨Z2833,Z7271,Z2833,Z2833⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z5435,Z882,Z882⟩,⟨Z2175,Z6662,Z2175,Z2175⟩,⟨(R (R Z3261 u125 125) u128 128),Z7793,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4926,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5571 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6848 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨Z489,Z5200,Z489,Z489⟩,⟨(R u1 Z1674 1),(R Z5693 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7074,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z689,(R Z5333 u93 93),Z689,Z689⟩,⟨(R u104 Z1951 104),Z6166,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2866 117),(R Z7403 u82 82),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5470,Z1076,Z1076⟩,⟨(R u107 Z2230 107),(R Z6730 u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z4954 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5596 u100 100),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u107 Z2428 107),Z6886,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3658⟩,⟨⟨Z547,(R Z5225 u93 93),Z547,Z547⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R u116 Z2694 116),Z7149,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3931⟩,⟨⟨(R u7 Z720 7),(R Z5352 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1993 7),(R Z6294 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7465,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4330⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4826 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5516 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R (R Z6753 u68 68) u88 88),Z2258,Z2258⟩,Z3415⟩,⟨⟨(R u65 Z421 65),Z4983,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5632,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3735⟩,⟨⟨(R u92 Z582 92),Z5246,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1771,(R (R Z5978 u68 68) u83 83),Z1771,Z1771⟩,⟨(R (R u117 Z2767 117) u125 125),Z7198,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4030⟩,⟨⟨Z770,Z5376,Z770,Z770⟩,⟨(R u104 Z2064 104),(R Z6390 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3031 57),(R Z7553 u82 82),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z807,(R (R Z5419 u93 93) u100 100),Z807,Z807⟩,⟨(R u121 Z2126 121),Z6574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7705 u88 88),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z292,Z4867,Z292,Z292⟩,⟨(R u121 Z1271 121),(R Z5546 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6800 u68 68) u82 82),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨Z1604,(R Z5669 u100 100),Z1604,Z1604⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7023,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3824⟩,⟨⟨Z652,Z5314,Z652,Z652⟩,⟨(R Z1897 u53 53),Z6090,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),(R Z7293 u82 82),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4772 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5440,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2185,Z6706,Z2185,Z2185⟩,⟨Z3321,Z7814,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),Z4939,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1370 92),(R Z5579 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2388 126),(R Z6857 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3579⟩,⟨⟨Z493,Z5205,Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z5700 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z7088 u82 82),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R Z699 u94 94),(R Z5338 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1955,(R Z6190 u88 88),Z1955,Z1955⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7415 u83 83),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4275⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4801 u100 100),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1088,Z5491,Z1088,Z1088⟩,⟨(R u107 Z2236 107),(R (R Z6734 u68 68) u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R (R Z4967 u93 93) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1439 92),Z5601,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u107 Z2433 107),(R Z6890 u88 88),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3668⟩,⟨⟨Z553,(R Z5230 u93 93),Z553,Z553⟩,⟨Z1746,Z5825,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7155,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3976⟩,⟨⟨(R u71 Z733 71),(R Z5357 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6322,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),Z7471,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5521 u93 93) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,(R Z6760 u68 68),Z2262,Z2262⟩,Z3427⟩,⟨⟨(R u65 Z428 65),Z4988,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5644,Z1553,Z1553⟩,⟨(R (R Z2479 u40 40) u64 64),Z6938,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3754⟩,⟨⟨(R u92 Z591 92),(R Z5251 u100 100),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R Z1790 u43 43),(R Z6002 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7211 u82 82),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4059⟩,⟨⟨Z777,Z5381,Z777,Z777⟩,⟨(R u104 Z2076 104),(R Z6418 u83 83),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3055 121),(R Z7597 u83 83),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z5425 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7714 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z296,Z4888,Z296,Z296⟩,⟨Z1288,(R Z5560 u93 93),Z1288,Z1288⟩,⟨Z2334,(R (R Z6811 u68 68) u83 83),Z2334,Z2334⟩,Z3505⟩,⟨⟨Z481,Z5040,Z481,Z481⟩,⟨Z1614,(R Z5681 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z7046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828⟩,⟨⟨Z657,Z5320,Z657,Z657⟩,⟨(R u117 Z1914 117),(R Z6114 u82 82),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2855 117),(R Z7346 u88 88),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5444 u100 100),Z1023,Z1023⟩,⟨(R u107 Z2217 107),(R Z6716 u68 68),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3326,Z7837,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),Z4944,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1421 92),(R Z5586 u93 93),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 Z2394 126),(R Z6863 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R Z515 u43 43),Z5209,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1703 65),Z5731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z7104 u83 83),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨(R Z704 u94 94),Z5342,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u104 Z1963 104),Z6218,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2940 57),(R Z7436 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4815 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5502,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u107 Z2240 107),(R Z6741 u68 68),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3382⟩,⟨⟨Z387,(R Z4972 u93 93),Z387,Z387⟩,⟨(R Z1473 u61 61),Z5610,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2438 107),Z6895,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3675⟩,⟨⟨Z561,(R Z5235 u100 100),Z561,Z561⟩,⟨Z1758,Z5852,Z1758,Z1758⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7167,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3988⟩,⟨⟨(R u71 Z742 71),(R Z5362 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2016 71),Z6346,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7513 u82 82) u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4839 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R (R Z5526 u93 93) u100 100),Z1197,Z1197⟩,⟨(R u107 Z2272 107),(R Z6772 u68 68),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3441⟩,⟨⟨Z440,(R Z4992 u100 100),Z440,Z440⟩,⟨Z1566,Z5652,Z1566,Z1566⟩,⟨Z2487,(R Z6952 u82 82),Z2487,Z2487⟩,Z3759⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨(R Z1814 u100 100),(R Z6026 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2809 126),(R Z7240 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4067 u93 93)⟩,⟨⟨Z783,Z5397,Z783,Z783⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6446 u83 83),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u121 Z3059 121),(R Z7609 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4585,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z5405,Z796,Z796⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6502 u88 88),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7663,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z269,Z4849,Z269,Z269⟩,⟨Z1235,(R Z5532 u93 93),Z1235,Z1235⟩,⟨Z2287,(R Z6785 u68 68),Z2287,Z2287⟩,Z3469⟩,⟨⟨Z456,(R Z5000 u100 100),Z456,Z456⟩,⟨Z1589,(R Z5658 u100 100),Z1589,Z1589⟩,⟨(R Z2503 u128 128),(R Z6989 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3776⟩,⟨⟨Z632,Z5272,Z632,Z632⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6046 u82 82),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4744,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5431 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6642,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7772,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4923 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5567 u93 93),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2346 u125 125),(R (R Z6831 u68 68) u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨Z486,(R Z5196 u100 100),Z486,Z486⟩,⟨(R u1 Z1663 1),(R Z5688 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z7064,Z2570,Z2570⟩,Z3835⟩,⟨⟨Z682,(R Z5329 u93 93),Z682,Z682⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6142,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u117 Z2863 117),(R (R Z7398 u82 82) u83 83),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R Z5452 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z2224 107),(R Z6725 u68 68),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3341⟩,⟨⟨(R u71 Z333 71),Z4951,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5592 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2423 u43 43),(R Z6880 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩,⟨⟨(R u107 Z535 107),(R Z5222 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨Z2656,Z7145,Z2656,Z2656⟩,Z3883⟩,⟨⟨(R u7 Z714 7),Z5349,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1977,Z6266,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7461,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4309⟩⟩,⟨⟨⟨Z159,(R Z4823 u93 93),Z159,Z159⟩,⟨(R u7 Z1137 7),(R Z5513 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,(R Z6749 u68 68),Z2255,Z2255⟩,Z3390⟩,⟨⟨(R u1 Z402 1),(R Z4979 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5625,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2444 107),Z6910,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3713⟩,⟨⟨Z576,Z5242,Z576,Z576⟩,⟨(R Z1764 u100 100),(R Z5966 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2761 117),(R Z7189 u83 83),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4018⟩,⟨⟨(R u71 Z751 71),Z5370,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2023 71),(R Z6374 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7542 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4654,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,Z5411,Z800,Z800⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6522 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7697 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z289,Z4863,Z289,Z289⟩,⟨(R u57 Z1253 57),(R Z5540 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,(R Z6790 u68 68),Z2310,Z2310⟩,Z3488⟩,⟨⟨Z462,Z5006,Z462,Z462⟩,⟨(R Z1601 u93 93),(R Z5665 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2516 57),Z7016,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789⟩,⟨⟨(R Z649 u93 93),Z5296,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1893,Z6074,Z1893,Z1893⟩,⟨Z2834,Z7274,Z2834,Z2834⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4768,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z5436,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2177,Z6670,Z2177,Z2177⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5574 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),(R Z6849 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨Z490,Z5201,Z490,Z490⟩,⟨(R u65 Z1689 65),(R Z5695 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2589 116),Z7075,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3859⟩,⟨⟨Z691,(R Z5334 u93 93),Z691,Z691⟩,⟨(R u104 Z1952 104),Z6174,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2876,(R Z7404 u82 82),Z2876,Z2876⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4798,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5471,Z1077,Z1077⟩,⟨(R u107 Z2233 107),(R Z6731 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3355⟩,⟨⟨(R u7 Z337 7),Z4964,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5597 u100 100),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2429,(R Z6887 u82 82),Z2429,Z2429⟩,Z3661⟩,⟨⟨Z548,(R Z5227 u93 93),Z548,Z548⟩,⟨Z1731,Z5778,Z1731,Z1731⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7151,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3935⟩,⟨⟨(R u7 Z722 7),(R Z5353 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1995 7),(R Z6298 u83 83),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7467,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4362⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4828,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5518 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R Z6756 u68 68),Z2259,Z2259⟩,Z3422⟩,⟨⟨(R u65 Z422 65),Z4984,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5636,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2461,(R Z6932 u82 82),Z2461,Z2461⟩,Z3737⟩,⟨⟨(R u92 Z584 92),(R Z5247 u100 100),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1787 u43 43),(R (R Z5986 u68 68) u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7201,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4042⟩,⟨⟨Z771,Z5377,Z771,Z771⟩,⟨(R u104 Z2070 104),(R Z6398 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3033 57),(R Z7561 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4702,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R Z5420 u93 93),Z808,Z808⟩,⟨(R u121 Z2128 121),Z6586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R Z7708 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z293,Z4882,Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z5548 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,(R (R Z6802 u68 68) u82 82),Z2323,Z2323⟩,Z3500⟩,⟨⟨Z476,Z5015,Z476,Z476⟩,⟨(R Z1605 u93 93),(R Z5670 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2541 121),Z7031,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3825⟩,⟨⟨Z653,(R Z5315 u100 100),Z653,Z653⟩,⟨(R u117 Z1903 117),Z6098,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2852 117),(R Z7294 u83 83),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5441,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2186,(R Z6713 u68 68),Z2186,Z2186⟩,⟨Z3322,Z7819,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),(R Z4940 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1373 92),(R Z5580 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2390 126),(R Z6859 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨Z496,Z5206,Z496,Z496⟩,⟨(R u65 Z1698 65),(R Z5707 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z7092 u82 82),Z2629,Z2629⟩,Z3863⟩,⟨⟨(R Z701 u94 94),(R Z5339 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7416 u83 83),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4276⟩⟩,⟨⟨⟨Z88,Z4812,Z88,Z88⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5492,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z6735 u68 68) u83 83),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3375⟩,⟨⟨(R u71 Z362 71),(R Z4968 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5603,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u107 Z2434 107),Z6892,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3670⟩,⟨⟨Z555,(R Z5232 u93 93),Z555,Z555⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7157,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3985⟩,⟨⟨(R u71 Z736 71),(R Z5358 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6326,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),Z7475,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4836,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5522 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u43 43),(R Z6761 u68 68),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3428⟩,⟨⟨(R u65 Z430 65),Z4989,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z5646,Z1554,Z1554⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6939,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R Z594 u68 68),(R Z5252 u100 100),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R Z1791 u43 43),(R Z6006 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7219 u83 83),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4060⟩,⟨⟨Z779,Z5391,Z779,Z779⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z6422 u83 83),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7601 u83 83),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4737 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5426 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2151,Z6618,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7719 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4892,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1296,(R Z5563 u93 93),Z1296,Z1296⟩,⟨Z2336,(R (R Z6812 u68 68) u83 83),Z2336,Z2336⟩,Z3506⟩,⟨⟨Z482,Z5056,Z482,Z482⟩,⟨(R u30 Z1620 30),(R Z5682 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2548 121),Z7049,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩,⟨⟨Z663,Z5321,Z663,Z663⟩,⟨Z1919,(R Z6118 u83 83),Z1919,Z1919⟩,⟨Z2858,Z7370,Z2858,Z2858⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4785 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5446 u100 100),Z1044,Z1044⟩,⟨(R u107 Z2219 107),(R (R Z6718 u68 68) u83 83),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3333,Z7839,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),Z4945,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5587 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2401,(R Z6865 u68 68),Z2401,Z2401⟩,Z3644⟩,⟨⟨(R Z517 u43 43),Z5211,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1706,Z5732,Z1706,Z1706⟩,⟨(R u116 Z2642 116),(R Z7106 u83 83),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3875⟩,⟨⟨Z705,Z5344,Z705,Z705⟩,⟨(R u104 Z1965 104),Z6222,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2945 57),(R Z7437 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4816 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5508,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u107 Z2241 107),(R Z6742 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R Z4973 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5612,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u107 Z2439 107),Z6897,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3677⟩,⟨⟨Z564,Z5236,Z564,Z564⟩,⟨(R Z1759 u100 100),Z5862,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2748 117),(R Z7175 u83 83),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4006⟩,⟨⟨(R u71 Z745 71),Z5363,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2018 71),(R (R Z6350 u82 82) u83 83),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7515 u82 82) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5527 u93 93) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2274 107),(R (R Z6779 u68 68) u82 82),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3443⟩,⟨⟨Z443,(R Z4994 u100 100),Z443,Z443⟩,⟨Z1571,(R Z5653 u100 100),Z1571,Z1571⟩,⟨(R u104 Z2489 104),(R Z6963 u83 83),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3760⟩,⟨⟨Z620,Z5261,Z620,Z620⟩,⟨Z1820,Z6030,Z1820,Z1820⟩,⟨(R u126 Z2812 126),(R Z7241 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4068 u93 93)⟩,⟨⟨Z787,Z5398,Z787,Z787⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6466,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7611 u83 83),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4562⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25859 ok25859)
