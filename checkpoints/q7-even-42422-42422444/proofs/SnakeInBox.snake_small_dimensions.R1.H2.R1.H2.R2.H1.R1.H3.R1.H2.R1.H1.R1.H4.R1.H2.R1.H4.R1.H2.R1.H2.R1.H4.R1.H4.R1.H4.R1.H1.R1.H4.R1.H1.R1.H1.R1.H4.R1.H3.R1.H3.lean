import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s28662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263909990454) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 117655797940276) (lf 11611185315) (lf 11611185315)) (node (lf 15906480325) (lf 1103489671583268896) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 792716003695263766) (lf 8523817079) (lf 8523817079))) (node (node (lf 13490004101) (lf 85765531074584) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 8486511182484352008250) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269653364932) (lf 630578720528236552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162395) (lf 1071950177185234986) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 1080987063388209176) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 112158239965260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321431) (lf 5534689831825006821388) (lf 15101321431) (lf 15101321431)) (lf 3342667)) (node (node (lf 1279039888305635348) (lf 954857684640104492) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377215173) (lf 1080989263351119972) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196226605860044900) (lf 891789699013197836) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 9060139032))) (node (node (node (lf 1597573) (lf 109959619084295) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 131949449314356) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 1103490771497566246) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 6493992588950267789338) (lf 2007229) (lf 2007229))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8265096218100487585864) (lf 11879702695) (lf 11879702695)) (node (lf 999917328870719638) (lf 7305586267904576503816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162407) (lf 909835982286176326) (lf 3162407) (lf 3162407))) (node (node (lf 29139004497941) (lf 774704905868115996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548461) (lf 1008922872817385556) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 6051207673089068548108) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 6936696433977169445004) (lf 918828890439909420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1103473177297993736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994217999302828) (lf 6493947549655459119124) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 131950455947288))) (node (node (node (lf 1409392645) (lf 116557293224020) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1035944469373550646) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174915729) (lf 134701986414640) (lf 16174915729) (lf 16174915729)) (node (lf 3162371) (lf 909811793030365210) (lf 3162371) (lf 3162371))) (node (node (lf 253963) (lf 8456159256) (lf 253963) (lf 253963)) (node (lf 1450159) (lf 8486529204579442917448) (lf 1450159) (lf 1450159)) (node (lf 66526963769429) (lf 720650714149552136) (lf 66526963769429) (lf 66526963769429)) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 8855337961075482624028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548449) (lf 8412724221582542372950) (lf 1548449) (lf 1548449)) (node (lf 1099004218327990436) (lf 8781343810401557757964) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441003)) (node (node (lf 1318945) (lf 1035922480751755308) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1103486371706159116) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 765693306419363860) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85771236130844))) (node (node (node (lf 1105927) (lf 125352782102539) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1080990361923141686) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1103512763877933126) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 891802893152731172) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 963886874261880856) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 8486457149184428113996) (lf 12550824099) (lf 12550824099)) (node (lf 120960373571738) (lf 7453277314084833198088) (lf 120960373571738) (lf 120960373571738)) (lf 3473723)) (node (node (lf 48930482233353) (lf 1008892086491807772) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 1026943868799320160) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 8781415867995595816972) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408249)) (node (node (lf 2886000675) (lf 1008916274136809524) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 1103492969312894996) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 6272586621870053474326) (lf 811059) (lf 811059)) (lf 102263909990452)))) (node (node (node (node (lf 548869) (lf 9329115190) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 123153758814260) (lf 15369347237) (lf 15369347237)) (node (lf 8707854107422429315212) (lf 1103475378200330276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 891795195497594902) (lf 8523800679) (lf 8523800679))) (node (node (lf 106507) (lf 963856087935844376) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1026922977675739194) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 5903624711100845686792) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 909823887658270768) (lf 3293467) (lf 3293467))) (node (node (lf 5570256915) (lf 1080989262411497496) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 112158642733132) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 88521223397525) (lf 94566053478444) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 1080990362460094566) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860028488) (lf 8781559983183671934988) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 109960223064088))) (node (node (node (lf 1204363) (lf 112159515033676) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1035930175722176566) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 1103478677137915946) (lf 16040714439) (lf 16040714439)) (node (lf 134156258083004) (lf 6494019610548032061466) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 95118293049477) (lf 116553870114840) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 954873080219074632) (lf 12819226795) (lf 12819226795)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309863) (lf 1071965570348023878) (lf 3309863) (lf 3309863))) (node (node (lf 46732801187861) (lf 1035913683047710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 8855464092651374805076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 7305586270103599759372) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 8117414155484147122316) (lf 954857686116761644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497987) (lf 1103490769484300296) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856929871) (lf 6493974571253223391252) (lf 62129856929871) (lf 62129856929871)) (lf 85771235524636))) (node (node (node (lf 4630814725) (lf 1008923973604081750) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1026938369496236086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16175079569) (lf 134702925807678) (lf 16175079569) (lf 16175079569)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 102263037575192) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 1026930674659786824) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 738665112659066888) (lf 66526426865689) (lf 66526426865689)) (lf 3375413)) (node (node (lf 10134634630) (lf 918820094346887196) (lf 10134634630) (lf 10134634630)) (node (lf 4765294659) (lf 8486529212276024311894) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 7305631306099873546252) (lf 61029942616135) (lf 61029942616135)) (lf 3162479)) (node (node (lf 87046200935750735069642768) (lf 1080958477025542188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745221) (lf 134699570364428) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210993) (lf 7231979442191768993812) (lf 7584210993) (lf 7584210993)) (lf 837764098019508268))) (node (node (node (lf 581639) (lf 131950724382826) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 8456585270) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 134705073340504) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 1071946878650482724) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 116555346771992) (lf 2214731785) (lf 2214731785)) (node (lf 169328347856916) (lf 8265105227498765598796) (lf 169328347856916) (lf 169328347856916)) (node (lf 1810637) (lf 7305793433487435923464) (lf 1810637) (lf 1810637)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 1026906485001322524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 1035951068054077536) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 792710506137124876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3187075)) (node (node (lf 15235063971) (lf 109959619084340) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1103512760522489876) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 6051252714582900473878) (lf 2007267) (lf 2007267)) (lf 116557561364532)))) (node (node (node (node (lf 286739) (lf 1080966172666970123) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 125352379449396) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 82470352125974) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 85769020735512) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 102262635315258) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 666607517547266056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 891817186803892286) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 126451891093528) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 963886875604074580) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321437) (lf 7231790286609372577804) (lf 15101321437) (lf 15101321437)) (lf 3424597)) (node (node (lf 103914386186389) (lf 1080958476085542956) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 131949851967594) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 5682272796012252938260) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116557561364504))) (node (node (node (lf 1597587) (lf 112158642372619) (lf 1597587) (lf 1597587)) (node (lf 1450149) (lf 1008916274136809526) (lf 1450149) (lf 1450149)) (node (lf 15101190345) (lf 134701583761450) (lf 15101190345) (lf 15101190345)) (node (lf 69826438225983) (lf 765696604954247194) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7526974222789667537028) (lf 7113965592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8855401035659521736776) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 7453178234893030866952) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244331) (lf 111057654448202) (lf 3244331) (lf 3244331))) (node (node (lf 85771907383428) (lf 954848888547098652) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325103) (lf 8855473099850629562452) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339076) (lf 6051225687487578062860) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359079)) (node (node (lf 4228128799) (lf 963864886311043116) (lf 4228128799) (lf 4228128799)) (node (lf 127008023109831) (lf 134699302060040) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 6272631656766815633428) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954848892238331932))) (node (node (node (lf 13221568645) (lf 123153356161035) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 123152416636982) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069697327248) (lf 134703328460868) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3211529) (lf 891800694129475616) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 1026930672914726936) (lf 1433745) (lf 1433745)) (node (lf 1450129) (lf 1035937873914544200) (lf 1450129) (lf 1450129)) (node (lf 66526426767385) (lf 747672310840082440) (lf 66526426767385) (lf 66526426767385)) (lf 3506485)) (node (node (lf 13745439023113) (lf 954848890023739420) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644392003) (lf 8855473100950141190230) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798918) (lf 8781388846397831544844) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 10805813393) (lf 8053506100) (lf 10805813393) (lf 10805813393)) (node (lf 12101532535098123534404) (lf 1103469879568367636) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132507192107185) (lf 882786897804951572) (lf 132507192107185) (lf 132507192107185)) (lf 963864887586111532))) (node (node (node (lf 1630343) (lf 131949449314315) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 900822188109135930) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 134706147213416) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227925) (lf 891803992664358950) (lf 3227925) (lf 3227925))) (node (node (lf 10805715085) (lf 1008923970718318616) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1008918474770874444) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 8191246156226359771144) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 12550643867) (lf 1035913684658733084) (lf 12550643867) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 1080987064327864416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 7453340366678639755276) (lf 57731273498697) (lf 57731273498697)) (lf 3383707)) (node (node (lf 12013887651) (lf 112158239719476) (lf 12013887651) (lf 12013887651)) (node (lf 182524098150412) (lf 1103489670912180246) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023635) (lf 6272631657866327261206) (lf 2023635) (lf 2023635)) (lf 131948911951883)))) (node (node (node (node (lf 1106053) (lf 1008916276754251848) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 126451891093556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 1103512761596231716) (lf 1695947) (lf 1695947)) (node (lf 8121032793) (lf 6272613645666841002010) (lf 8121032793) (lf 8121032793))) (node (node (lf 1155085) (lf 900814488306286616) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8486421118188385828936) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 6051207670890045292552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244321) (lf 891820484265033796) (lf 3244321) (lf 3244321))) (node (node (lf 12013756563) (lf 131949851967512) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 8412724220483030745172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3490135)) (node (node (lf 103914654638221) (lf 7822320301741961707564) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 1103463281693196296) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177901) (lf 7010438369321756573716) (lf 16175177901) (lf 16175177901)) (lf 125353386082328))) (node (node (node (lf 872488965) (lf 1008922874092453972) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 1035940071326974006) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174915785) (lf 1103490772168654896) (lf 16174915785) (lf 16174915785)) (node (lf 1040481) (lf 855768597501820954) (lf 1040481) (lf 1040481))) (node (node (lf 139275) (lf 109955995058200) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 8486511190180933402696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 6051252706886319079432) (lf 66526426882121) (lf 66526426882121)) (lf 3457325)) (node (node (lf 116558702747780) (lf 85770363125788) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564849) (lf 116556689129556) (lf 1564849) (lf 1564849)) (node (lf 125909316706469) (lf 7010456379322219577356) (lf 125909316706469) (lf 125909316706469)) (lf 3228009)) (node (node (lf 6375596059) (lf 1008900882987483180) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1103472078054785036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436235982) (lf 747678908983590932) (lf 131957436235982) (lf 131957436235982)) (lf 1080949679992307723))) (node (node (node (lf 11074183301) (lf 125351439925259) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 1035953265466703926) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839167571) (lf 1103492972668338246) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 765702102512386084) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 109959216431128) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1080973870188331080) (lf 1466419) (lf 1466419)) (node (lf 14966939803) (lf 7453250292487068925960) (lf 14966939803) (lf 14966939803)) (lf 3424567)) (node (node (lf 48929945346057) (lf 8855401011470265925660) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 117656200872022) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 7305676342096147333132) (lf 135805726941383) (lf 135805726941383)) (lf 3473779)) (node (node (lf 123156108116112) (lf 1035930175722176564) (lf 123156108116112) (lf 123156108116112)) (node (lf 110514207752328) (lf 1103478675661520916) (lf 110514207752328) (lf 110514207752328)) (node (lf 974947) (lf 909808494495481876) (lf 974947) (lf 974947)) (lf 1080958476085461003))) (node (node (node (lf 79791760533807327459983364) (lf 8456699915) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 8265096210403906191418) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531270608053633044) (lf 6493884492663606050824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 882798991359115306) (lf 3277079) (lf 3277079))) (node (node (lf 1187977) (lf 117655797940248) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 1026932873280389196) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 74773770731528) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 18143888236565) (lf 1080949680529866780) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1035953267077333092) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 8191237151226128269324) (lf 66528037642341) (lf 66528037642341)) (lf 94567060045848)) (node (node (lf 29140078338083) (lf 1026937269984591924) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758980237) (lf 134700241584150) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 747680007421476886) (lf 1728691) (lf 1728691)) (lf 9329115188))))) (node (node (node (node (node (lf 90117) (lf 112159514787894) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 1035951066443415604) (lf 15369281699) (lf 15369281699)) (node (lf 13758931085) (lf 1103490771094913056) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 13490069641) (lf 837755296490422296) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 1008908579166224442) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364884) (lf 630578721601978376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195163) (lf 882802289893998640) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 123153356161048) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 112158642618444) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 5682263784414951669772) (lf 15101321423) (lf 15101321423)) (lf 3375437)) (node (node (lf 1279039888305635340) (lf 1035922479140732972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111478853765) (lf 125352782266468) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 909804096448970764) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 9328574488))) (node (node (node (lf 1204359) (lf 109960223506504) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 131949851967540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 134701315194918) (lf 14966972619) (lf 14966972619)) (node (lf 1941725) (lf 7305649328194964455450) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 94566053412888) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 8412670170690432434248) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 7453160220494521352200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 774704906270769180) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548445) (lf 1008922873220038740) (lf 1548445) (lf 1548445)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 7896161321232462676012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 1103478674856214536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 7305604288900155785236) (lf 1957999) (lf 1957999)) (lf 9060679704))) (node (node (node (lf 2483134469) (lf 116556286296075) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 116556286296118) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079625) (lf 1103512762401538096) (lf 16175079625) (lf 16175079625)) (node (lf 3187075) (lf 84669375381530) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 954865381221548056) (lf 385035) (lf 385035)) (node (lf 16174686383) (lf 1026930673317609544) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 6272631650169745866760) (lf 53332287332377) (lf 53332287332377)) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 900805695434719260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450145) (lf 8855446079352376918102) (lf 1450145) (lf 1450145)) (node (lf 9003074083391570215076) (lf 6272613637970259607564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 18143888220177) (lf 94566053920812) (lf 18143888220177) (lf 18143888220177)) (node (lf 57730333745223) (lf 1103489670241091596) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 7010555462912068419604) (lf 131407076245678) (lf 131407076245678)) (lf 94561490010123))) (node (node (node (lf 73735) (lf 126451891093515) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 126451891093558) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 134703731114058) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 909817290588504100) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 1008922871206674456) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 954875278302806092) (lf 12550824083) (lf 12550824083)) (node (lf 122059885199514) (lf 792708307113869320) (lf 122059885199514) (lf 122059885199514)) (lf 3522875)) (node (node (lf 10330573015638421454868) (lf 1008892086894460956) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 7010555458514021908492) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 11208532131) (lf 1035937872303685684) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 134700107235348) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 7305604289999667413014) (lf 679987) (lf 679987)) (lf 112155286732811)))) (node (node (node (node (lf 155659) (lf 954865384912748602) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 1035953265466703924) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 8191246163922941165590) (lf 8523800663) (lf 8523800663))) (node (node (lf 221195) (lf 1008892084880637976) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1026922978078392378) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 6493920521460625080328) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391773) (lf 96764003287088) (lf 3391773) (lf 3391773))) (node (node (lf 10134659219) (lf 125352379449368) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 8265105231896812109908) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338137) (lf 6272559594774731063308) (lf 6510338137) (lf 6510338137)) (lf 3539277)) (node (node (lf 88521223397517) (lf 94566456131628) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 1080990362862747750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 999876089399148556) (lf 61030076604459) (lf 61030076604459)) (lf 109960491499544))) (node (node (node (lf 1335435) (lf 1080976068271767563) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 102262634922038) (lf 1450151) (lf 1450151)) (node (lf 16040845519) (lf 1103486373719425066) (lf 16040845519) (lf 16040845519)) (node (lf 8523735135) (lf 7010528444612839030810) (lf 8523735135) (lf 8523735135))) (node (node (lf 112710479093893) (lf 117653515960344) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 954873080621727816) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 6272586614173472079880) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 999907975907491910) (lf 3326247) (lf 3326247))) (node (node (lf 83418980732527781374738436) (lf 85769960456220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705567) (lf 1026937271326900308) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 675616915825278988) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 8117414157133615890572) (lf 954857687056285740) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 1103492968507588616) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574823) (lf 7010483405318030360596) (lf 69826572574823) (lf 69826572574823)) (lf 85770967105564))) (node (node (node (lf 9463472261) (lf 1035945571099918422) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 117655797940278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069697327304) (lf 1103503967247908926) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3293443) (lf 765699903489130528) (lf 3293443) (lf 3293443))) (node (node (lf 81605370723245044590002182) (lf 954873077803057176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 1035937872572366920) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769417) (lf 8781388844198808289288) (lf 66526963769417) (lf 66526963769417)) (lf 3391797)) (node (node (lf 117657878806662) (lf 7896161312436369653788) (lf 117657878806662) (lf 117657878806662)) (node (lf 5033730115) (lf 8855464093750886432854) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7010501415318493364236) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 94566456688684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 1103503963892465676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161841) (lf 7305793440084505690132) (lf 7584161841) (lf 7584161841)) (lf 918828887084204043))) (node (node (node (lf 1122439) (lf 8053932043) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 131949449314358) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 16442523736) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 7010528451209908797478) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 1080980466318344216) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 8486466156383682871372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810589) (lf 882780299661443080) (lf 1810589) (lf 1810589)) (lf 3547567)) (node (node (lf 10404098780955983101962) (lf 1026906485403975708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530236715013) (lf 123153356243040) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870067985174806694) (lf 8191147079233580695564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 11476983971) (lf 954875276826345524) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199620) (lf 1103469879702585366) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007251) (lf 6272613643467817746454) (lf 2007251) (lf 2007251)) (lf 125351036878859)))) (node (node (node (node (lf 548883) (lf 1080966174479351866) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 125352782102580) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 134701180977188) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1071939182068957206) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 1080949679992307736) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1080966173204283450) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 666607518621007880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 909831584239665214) (lf 3522845) (lf 3522845))) (node (node (lf 10403111059) (lf 126452293746712) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 8855401042256591503444) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321377) (lf 7305577262904345001996) (lf 15101321377) (lf 15101321377)) (lf 3490133)) (node (node (lf 121506572230797) (lf 94566053494828) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 8456700010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 5903633724897170210836) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 117656804573208))) (node (node (node (lf 1597603) (lf 963886877550231636) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 109959216431158) (lf 11879620745) (lf 11879620745)) (node (lf 16174932169) (lf 1103512761998884906) (lf 16174932169) (lf 16174932169)) (node (lf 14093884494345342271550) (lf 7305703371390492999706) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7527046280383705464964) (lf 131948911951896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 963880279473832008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 693629115311538184) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260715) (lf 1071967769371279434) (lf 3260715) (lf 3260715))) (node (node (lf 116558702747794) (lf 1008892084880850972) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819316910) (lf 1035944470581657684) (lf 12819316910) (lf 12819316910)) (node (lf 1603338648727339044) (lf 6125012663782550487052) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408231)) (node (node (lf 6375612447) (lf 8486511174787770613804) (lf 6375612447) (lf 6375612447)) (node (lf 7896134315035445444742) (lf 1103512759717183496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361578709332567638062) (lf 6493992585651732906004) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 963856091224653852))) (node (node (node (lf 10000375941) (lf 123154631426144) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 1080987063388209206) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080987069697294480) (lf 1103503967650562116) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3227913) (lf 909815091565248544) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 1035937872303685656) (lf 1695889) (lf 1695889)) (node (lf 1974449) (lf 109959216709704) (lf 1974449) (lf 1974449)) (node (lf 103971162662587912732344344) (lf 747672311913824264) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522869)) (node (node (lf 48929945346069) (lf 8855392004271011168284) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 1035945570093285462) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305658327697637818380) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 123705863938193) (lf 8456159284) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 1103472078591655956) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 8781532965983954173972) (lf 16175194289) (lf 16175194289)) (lf 1008900883859898412))) (node (node (node (lf 1122313) (lf 131950456062064) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 900822188511789114) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 91266445148198) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 1026938369496236056) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1008918475173527628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 891787499989942280) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 12550627475) (lf 1080949679992946716) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 123153759010912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 7305793435686459179020) (lf 66528037642343) (lf 66528037642343)) (lf 117656804573195)) (node (node (lf 15235113123) (lf 112158642372660) (lf 15235113123) (lf 15235113123)) (node (lf 13758980293) (lf 1103490770423824406) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 6493992586751244533782) (lf 2023603) (lf 2023603)) (lf 131950724382772)))) (node (node (node (node (lf 1138821) (lf 1035937874518523976) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 126452293746740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695943) (lf 1103478676869480486) (lf 1695943) (lf 1695943)) (node (lf 1693419988264484952) (lf 6493974574551758274586) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 42334217805837) (lf 954857684640038936) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 918844283200045128) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 6272568599774962565128) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 891820485338775620) (lf 3277089) (lf 3277089))) (node (node (lf 14161240211) (lf 8456699928) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 8486511196778003169364) (lf 1548475) (lf 1548475)) (node (lf 6913040483) (lf 666609717644263436) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 121506840682637) (lf 900814491527741484) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 1103464381204840456) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676941) (lf 675621313871790100) (lf 15906676941) (lf 15906676941)) (lf 126452897726488))) (node (node (node (lf 1409359877) (lf 116555346771979) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 112158239719478) (lf 1400875) (lf 1400875)) (node (lf 13758963857) (lf 1103492971191943216) (lf 13758963857) (lf 13758963857)) (node (lf 991345) (lf 7305793443383040573466) (lf 991345) (lf 991345))) (node (node (lf 253969) (lf 116553870131224) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 1008916274808094792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106505241) (lf 6493974564656153624584) (lf 48934106505241) (lf 48934106505241)) (lf 3506477)) (node (node (lf 1237015) (lf 7822257242551085383708) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 1080980466855444564) (lf 1564833) (lf 1564833)) (node (lf 130307497435301) (lf 7305604284502109274124) (lf 130307497435301) (lf 130307497435301)) (lf 3309929)) (node (node (lf 4228112407) (lf 1026915281094344748) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1103473177566429196) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 6494019607249497178132) (lf 131957436235950) (lf 131957436235950)) (lf 85769960259591))) (node (node (node (lf 13221666949) (lf 1080989262411497483) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 1080989262411497526) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151171) (lf 134703462678598) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 109959619084312) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 109959619477576) (lf 3691421747) (lf 3691421747)) (node (lf 122060556353738) (lf 765686709349597192) (lf 122060556353738) (lf 122060556353738)) (lf 3359035)) (node (node (lf 18143619751945) (lf 963856090218020892) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 8486529217773582450784) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7453250294686092181516) (lf 135805726941351) (lf 135805726941351)) (lf 3506547)) (node (node (lf 1335331) (lf 1080966172666970164) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8191264177221939052564) (lf 974931) (lf 974931)) (lf 94566053412875))) (node (node (node (lf 9740205138888510980100) (lf 9329164408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8486457139288823463994) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 7231754255613330292744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 891806190613872682) (lf 3293463) (lf 3293463))) (node (node (lf 11879587985) (lf 117656200593432) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1026932873683042380) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 1071931485487562760) (lf 69825498701911) (lf 69825498701911)) (lf 3490121)) (node (node (lf 18143888236557) (lf 1080949680932519964) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 125352379498596) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 8781532961585907662860) (lf 62129454227529) (lf 62129454227529)) (lf 94567328481304)) (node (node (lf 55528894341157) (lf 116555346772020) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 134700510019610) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 6494019608349008805910) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 9060728884))))) (node (node (node (node (node (lf 155653) (lf 9329000502) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 123152416636980) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 134700912541728) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 855766398478565398) (lf 8121147479) (lf 8121147479))) (node (node (lf 900799099506311300) (lf 900805692213133336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 1008908579568877626) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 5534689829625983565832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 891809489148756016) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 123153758814232) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1080976068808933452) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038159) (lf 5903624713299868942348) (lf 14967038159) (lf 14967038159)) (lf 3440973)) (node (node (lf 1279038238836817932) (lf 94565113954348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 126451891126374) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 8191264172823892541452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 102263641554968))) (node (node (node (lf 1335431) (lf 1026932871938015243) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 8456699956) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 134701315325990) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 6272640667264605274138) (lf 1941693) (lf 1941693))) (node (node (lf 112710479126669) (lf 94566456066072) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 954873079279550536) (lf 16040468655) (lf 16040468655)) (node (lf 1108003719927611542) (lf 675614716802023432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 999907975236354118) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 954848888547082268) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 8486529211176512684116) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 6493929530858903093260) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 8117414157133615939732) (lf 8265096202707324796972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848774) (lf 1103486371437723656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929895) (lf 693635712381304852) (lf 62129856929895) (lf 62129856929895)) (lf 9329115160))) (node (node (node (lf 4630618117) (lf 116557561659476) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 116556688949302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101141137) (lf 1103489673596534846) (lf 15101141137) (lf 15101141137)) (node (lf 3195139) (lf 738678305724858400) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 1008908577555300376) (lf 385055) (lf 385055)) (node (lf 16174686383) (lf 8855464086054305038408) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 6493992579054663139336) (lf 66526426865737) (lf 66526426865737)) (lf 3260721)) (node (node (lf 84023517546408279848181766) (lf 900805695837372444) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466222547104) (lf 1008923972329013334) (lf 104466222547104) (lf 104466222547104)) (node (lf 1099008066820014244) (lf 7010483400919983849484) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506539)) (node (node (lf 53328528777241) (lf 94566456573996) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 792714904183635988) (lf 1974385) (lf 1974385)) (lf 94567328546860))) (node (node (node (lf 188423) (lf 126452293746699) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 126452293746742) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761491) (lf 134703731245130) (lf 1761491) (lf 1761491)) (node (lf 3211535) (lf 8191264186018032074788) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 1026937269984591896) (lf 2214731789) (lf 2214731789)) (node (lf 102266595197074) (lf 954875279242330188) (lf 102266595197074) (lf 102266595197074)) (node (lf 1843421) (lf 792708308187611144) (lf 1843421) (lf 1843421)) (lf 3162431)) (node (node (lf 10330573015638421438472) (lf 8486529180390187106332) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 46734412161093) (lf 8855473106447699329120) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 7231916387398939181068) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785)) (node (node (lf 11476967587) (lf 1080973869248479284) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1103503964429336596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1666396739890462770) (lf 693636811892932630) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557292929076)))) (node (node (node (node (lf 286731) (lf 963872584167505978) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 125351439925300) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 891795196571336726) (lf 8523800631) (lf 8523800631))) (node (node (lf 352267) (lf 1026906483658555416) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1035930176930496570) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 7231790284410349322248) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440925) (lf 1071953475720118320) (lf 3440925) (lf 3440925))) (node (node (lf 10403094675) (lf 125352782102552) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 8412679184486756958292) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 6493920523659648335884) (lf 53332690018337) (lf 53332690018337)) (lf 3375445)) (node (node (lf 121506840682651) (lf 900814488306368556) (lf 121506840682651) (lf 121506840682651)) (node (lf 7822338331541218279556) (lf 126452293894246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 76972793987084) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 112159246352408))) (node (node (node (lf 1597579) (lf 1080976070084001868) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 102263037575222) (lf 11879637129) (lf 11879637129)) (node (lf 13893214409) (lf 1103489672254357546) (lf 13893214409) (lf 13893214409)) (node (lf 8523735103) (lf 7305676349792728727578) (lf 8523735103) (lf 8523735103))) (node (node (lf 112711552966797) (lf 123151745187864) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8265105225299742343240) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 6493947543058389352456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162411) (lf 1071965570348154950) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 85770363109404) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732412989545260630046) (lf 1026937271729553492) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139264581) (lf 675616916899020812) (lf 57731139264581) (lf 57731139264581)) (lf 3506533)) (node (node (lf 2214846491) (lf 954857687458938924) (lf 2214846491) (lf 2214846491)) (node (lf 127008023060679) (lf 134699301928968) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324327) (lf 7231844334202947633172) (lf 69826438324327) (lf 69826438324327)) (lf 837755301926486044))) (node (node (node (lf 10000343173) (lf 117657073287254) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664867) (lf 117656200593462) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008919579920498832) (lf 134702925938750) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3318163) (lf 882793493800976416) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 963880277192015896) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 8855473093253559795784) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 6272640657369000624136) (lf 53332287234073) (lf 53332287234073)) (lf 3424565)) (node (node (lf 14362534022) (lf 8412670146501176623132) (lf 14362534022) (lf 14362534022)) (node (lf 5570601027) (lf 1026938370838528086) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 738667310608580620) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 10625756950164884619280) (lf 109955995058228) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259970569) (lf 134699570495500) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138928) (lf 882786896731209748) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 954857688331354156))) (node (node (node (lf 1237127) (lf 9329115242) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 131949851967542) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 134706147213400) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 882796792335859750) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 116556286296088) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 963882478497087564) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305045) (lf 882780300735184904) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 10404224882845061103626) (lf 8855473069064303984668) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042086981) (lf 123153758896224) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7231979437793722482700) (lf 62129454243941) (lf 62129454243941)) (lf 3416479)) (node (node (lf 12013854883) (lf 1035940071326974004) (lf 12013854883) (lf 12013854883)) (node (lf 182524098199564) (lf 1103473178237517846) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219)) (lf 126452897726516)))) (node (node (node (node (lf 548899) (lf 102262634921995) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 126450951569460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 1103503965503078436) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 1071939182069088278) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 85769960259608) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1080966173606936634) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 5682272789415183171592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178785) (lf 104460584681534) (lf 3178785) (lf 3178785))) (node (node (lf 12013723795) (lf 8053932056) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844155546) (lf 963886876543598676) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101304993) (lf 7453151215494289850380) (lf 15101304993) (lf 15101304993)) (lf 3539285)) (node (node (lf 88521223348365) (lf 94566456148012) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167501956) (lf 131949852033136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177957) (lf 6272568606372032331796) (lf 16175177957) (lf 16175177957)) (lf 123154362794008))) (node (node (node (lf 7158066364012550996100) (lf 963886877818667092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351817) (lf 109959619084342) (lf 1351817) (lf 1351817)) (node (lf 16175079631) (lf 1103486374122078256) (lf 16175079631) (lf 16175079631)) (node (lf 1040505) (lf 792718202718519322) (lf 1040505) (lf 1040505))) (node (node (lf 7527046286980976582794) (lf 8053489688) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 963880279876485192) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 693629116385280008) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375405) (lf 122052770775128) (lf 3375405) (lf 3375405))) (node (node (lf 116558232961156) (lf 1035913683047727132) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564861) (lf 1035944470984310868) (lf 1564861) (lf 1564861)) (node (lf 1603336999258325028) (lf 6272586616372495335436) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 2080595991) (lf 8855446056262632734764) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 1103463281961631756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 738671709728833556) (lf 132507192058063) (lf 132507192058063)) (lf 1026906486007955484))) (node (node (node (lf 11074117765) (lf 123154363039840) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 123153356161078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069563076752) (lf 134703328591940) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3260681) (lf 87967910264864) (lf 3260681) (lf 3260681))) (node (node (lf 1433739) (lf 109958276907032) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 109959619362888) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 6494019600652427411464) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3359031)) (node (node (lf 18143619768329) (lf 954848890963263516) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 1080981566367072342) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7453232280287582666764) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)) (node (node (lf 15100813469) (lf 900822184887795764) (lf 15100813469) (lf 15100813469)) (node (lf 13490512009) (lf 1103473178103300116) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 891794095985967124) (lf 16175177905) (lf 16175177905)) (lf 1035922481355735084))) (node (node (node (lf 40133852209157) (lf 131949851967499) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915460059301) (lf 8486421110491804434490) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531272257522516036) (lf 6051162634893771505672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211543) (lf 792726998811541546) (lf 3211543) (lf 3211543))) (node (node (lf 1187981) (lf 1035945568885194776) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578646) (lf 8486529206778466173004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 909801897425715208) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 837755303000948874) (lf 85769960898588) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111478853827) (lf 8855473108646722584676) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243913) (lf 7453367388276404027404) (lf 62129454243913) (lf 62129454243913)) (lf 85770966892568)) (node (node (lf 8338730055520019054755) (lf 963886874261880884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738507) (lf 134700241453078) (lf 14832738507) (lf 14832738507)) (node (lf 1859795) (lf 7305649325995941199894) (lf 1859795) (lf 1859795)) (lf 9060679732)))) (node (node (node (node (lf 1204357) (lf 109960223457352) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 8053932084) (lf 11745419427) (lf 11745419427)) (node (lf 1827023) (lf 1103486373450989606) (lf 1827023) (lf 1827023)) (node (lf 2007277) (lf 7305631313796454940698) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 963864884028997656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 918844283602698312) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 6493929528659879837704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 999906875724726340) (lf 3293473) (lf 3293473))) (node (node (lf 7748434236364146507923) (lf 774704904928591900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 1008922871877861460) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (lf 3277145)) (node (node (lf 103914386137229) (lf 900814491930394668) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1103469878763061256) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 6051225691885624573972) (lf 15906676909) (lf 15906676909)) (lf 9329000472))) (node (node (node (lf 2483101701) (lf 1080980466318344203) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 112158642372662) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079629) (lf 134701986283568) (lf 16175079629) (lf 16175079629)) (node (lf 991329) (lf 882790195266093082) (lf 991329) (lf 991329))) (node (node (lf 385041) (lf 123151745204248) (lf 385041) (lf 385041)) (node (lf 1369155862660497424) (lf 1008916275747618888) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426882073) (lf 7305631303900850290696) (lf 66526426882073) (lf 66526426882073)) (lf 3522861)) (node (node (lf 47832447000599) (lf 8486340029205837201436) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243169) (lf 1080980467258097748) (lf 12819243169) (lf 12819243169)) (node (lf 1099008066820260036) (lf 7453178237092054122508) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342697)) (node (node (lf 6375596055) (lf 1026915281496997932) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 7010528441314304147476) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85769960259595))) (node (node (node (lf 13221798021) (lf 1080989264223535204) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 125352379449398) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430150867) (lf 1103503967784779846) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 792723700276658212) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 954875276826345496) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 7896161338824648720460) (lf 3959857203) (lf 3959857203)) (node (lf 122060556353690) (lf 765686710423339016) (lf 122060556353690) (lf 122060556353690)) (lf 3391803)) (node (node (lf 48930482233365) (lf 8486511165991677591580) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161600707) (lf 1026943867457142880) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 765688908372852748) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 2617548835) (lf 102262634922036) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 1103489670777962516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 81370840498196) (lf 974899) (lf 974899)) (lf 94566456066059))) (node (node (node (lf 9740205143286557491204) (lf 774704900767711256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 954865383637680186) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 7305541231908302716936) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 909820589123387434) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 1026943867054456856) (lf 1319057) (lf 1319057)) (node (lf 1414164371814629418) (lf 1035940072535146572) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701903) (lf 999873891047030792) (lf 69825498701903) (lf 69825498701903)) (lf 3162443)) (node (node (lf 15944730714125) (lf 85770363666460) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 125352782151780) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 7453376395475658784780) (lf 66527500738633) (lf 66527500738633)) (lf 9060122648)) (node (node (lf 10773132750418740527108) (lf 116556286296116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886871693) (lf 1103478676466827296) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 765694405930991638) (lf 2007269) (lf 2007269)) (lf 8456142859))))) (node (node (node (node (node (lf 286725) (lf 131950724382774) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 123153356161076) (lf 11611185285) (lf 11611185285)) (node (lf 15906480269) (lf 134700912672800) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 954848888546885656) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 8486529196882861523002) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269653250196) (lf 5682263782215928414216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3277083) (lf 891809490222497840) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 1035953265466703896) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 1080976069211586636) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160269340878) (lf 6051198665889813790732) (lf 123160269340878) (lf 123160269340878)) (lf 3457357)) (node (node (lf 1279039888305586188) (lf 1080958476085526572) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 126452293779558) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044872) (lf 909804097522712588) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 102263909990424))) (node (node (node (lf 1597575) (lf 112157300195339) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 1008908577555300406) (lf 1368229) (lf 1368229)) (node (lf 14966972615) (lf 1103512761730449446) (lf 14966972615) (lf 14966972615)) (node (lf 1810621) (lf 7305658335394219212826) (lf 1810621) (lf 1810621))) (node (node (lf 112711552868493) (lf 109955995041816) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8855392028460266979400) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553853078) (lf 675614717875765256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260711) (lf 108858631192646) (lf 3260711) (lf 3260711))) (node (node (lf 29139004465157) (lf 1026906483658752028) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 1026937270387376212) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 8117414157133615939724) (lf 8486457131592242069548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574827) (lf 6272613642368306118676) (lf 69826572574827) (lf 69826572574827)) (lf 85770967089180))) (node (node (node (lf 4630683653) (lf 1008923973335646294) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1008923970718318646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174882961) (lf 1103490773108179006) (lf 16174882961) (lf 16174882961)) (node (lf 3227907) (lf 747685506053357600) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 102262634922008) (lf 647199) (lf 647199)) (node (lf 1450157) (lf 1026930674257133640) (lf 1450157) (lf 1450157)) (node (lf 48933972287513) (lf 738665111585325064) (lf 48933972287513) (lf 48933972287513)) (lf 3309873)) (node (node (lf 84023517546408279781031942) (lf 918820093944234012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 1008923972731666518) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7231844329804901122060) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 10625473221738958618640) (lf 1080958476622889004) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729259986953) (lf 1103492968776024076) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 792714905257377812) (lf 62129856913457) (lf 62129856913457)) (lf 94567328563244))) (node (node (node (lf 319495) (lf 131948912394251) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8053932086) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1103512764146368586) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 1071946878650351652) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 1035944469373550616) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 954875279644983372) (lf 169328347856932) (lf 169328347856932)) (node (lf 1810645) (lf 855758701897170952) (lf 1810645) (lf 1810645)) (lf 3309887)) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1035951067651424352) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 7453277316283856453644) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 12013838499) (lf 109959216431156) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 134700107366420) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 693636812966674454) (lf 2023669) (lf 2023669)) (lf 116553870114827)))) (node (node (node (node (lf 548875) (lf 1008908580441292858) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 1080989262411497524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 909809594007109654) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 1035913683047514136) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1035930177333149754) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 7305577260705321746440) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 891817185730150462) (lf 3473693) (lf 3473693))) (node (node (lf 12013707411) (lf 1080990361923141656) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 8486466160781729382484) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338081) (lf 7010429357724455305228) (lf 6510338081) (lf 6510338081)) (lf 3391829)) (node (node (lf 86322065875085) (lf 1035922479140749356) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 131949449314410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 1071933684510818316) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929048))) (node (node (node (lf 1335443) (lf 112158239719435) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 918844280247222326) (lf 1368201) (lf 1368201)) (node (lf 16174932173) (lf 134701583630378) (lf 16174932173) (lf 16174932173)) (node (lf 8523604031) (lf 7453250302382673575962) (lf 8523604031) (lf 8523604031))) (node (node (lf 6346382602072256233604) (lf 125351036878872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 963880278534307912) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 7305604282303086018568) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 999910174259609674) (lf 3195179) (lf 3195179))) (node (node (lf 117108525670533) (lf 900805692213346332) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719070832476190) (lf 1035944469642133588) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (lf 3539301)) (node (node (lf 2214846487) (lf 8412679162496524402732) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 1103503963624030216) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324303) (lf 720657310145576980) (lf 69826438324303) (lf 69826438324303)) (lf 954848891969896476))) (node (node (node (lf 11074084997) (lf 123154362990688) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 1035951066443415606) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080977173958426768) (lf 1103490773510832196) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3178761) (lf 891800693055733792) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1008916274136809496) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 1035937873511891016) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 6494001586253917896712) (lf 66526963769369) (lf 66526963769369)) (lf 3473717)) (node (node (lf 18143619768341) (lf 8486457122796149047324) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 1026938371241181270) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 738667311682322444) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 10625756950164750401552) (lf 116553870131252) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57730333745161) (lf 1103464382010146836) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194349) (lf 8191237155624174780436) (lf 16175194349) (lf 16175194349)) (lf 963864887317676076))) (node (node (node (lf 1368199) (lf 131950456012912) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 8456699958) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 134705073422430) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 891803991590617126) (lf 3195157) (lf 3195157))) (node (node (lf 9731940489) (lf 116556688949272) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 8855446073854818779212) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 891787498916200456) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 10537361555) (lf 1035913684256079900) (lf 10537361555) (lf 10537361555)) (node (lf 55530505150469) (lf 1080987063925211232) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755045) (lf 7305766414088694906892) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 15235080355) (lf 112157300195380) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 1103478675795738646) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 720658409657204758) (lf 2023651) (lf 2023651)) (lf 7113965579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880280480464968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1080990361923141684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 134701181108260) (lf 7449862223) (lf 7449862223)) (node (lf 16577773782) (lf 6051252716781923729434) (lf 16577773782) (lf 16577773782))) (node (node (lf 1663115) (lf 85770362912792) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 102263038083130) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 5903633718300100444168) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 1071961172301512766) (lf 3211553) (lf 3211553))) (node (node (lf 14161207443) (lf 131949449314328) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 963886876946251860) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709958095008) (lf 666609716570521612) (lf 123709958095008) (lf 123709958095008)) (lf 3359063)) (node (node (lf 103914654638229) (lf 837764096744439852) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 1103458883646619656) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 6493929535256949604372) (lf 16175177933) (lf 16175177933)) (lf 125351036649479))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 1450121) (lf 954875276826345526) (lf 1450121) (lf 1450121)) (node (lf 15101173961) (lf 1103489672657010736) (lf 15101173961) (lf 15101173961)) (node (lf 1040497) (lf 7305766421785276301338) (lf 1040497) (lf 1040497))) (node (node (lf 7527046286980775231620) (lf 8456142872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879504) (lf 8412724213885960978504) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348761) (lf 8781343808202534502408) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440941) (lf 130849266532440) (lf 3440941) (lf 3440941))) (node (node (lf 954848892909928580) (lf 85769960472604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341489) (lf 116556286476372) (lf 12819341489) (lf 12819341489)) (node (lf 1603338648727093284) (lf 6493947545257412608012) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178857)) (node (node (lf 4228112411) (lf 1008900882584829996) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 1103464381473275916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192058031) (lf 6272640663966070390804) (lf 132507192058031) (lf 132507192058031)) (lf 85771235967004))) (node (node (node (lf 13221601413) (lf 123153758814219) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 123153758814262) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1103512763743715396) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1071944679627227168) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 1080973869248479256) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 1080973869785677896) (lf 16174686353) (lf 16174686353)) (node (lf 14967005339) (lf 7305676339897124077576) (lf 14967005339) (lf 14967005339)) (lf 3408183)) (node (node (lf 48930482233367) (lf 954848891365916700) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161584323) (lf 1080981566769725526) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 6494019602851450667020) (lf 127008828350631) (lf 127008828350631)) (lf 3424627)) (node (node (lf 15100813457) (lf 954865381221548084) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 1103475377126588436) (lf 13490495625) (lf 13490495625)) (node (lf 132507124990128) (lf 891794097059708948) (lf 132507124990128) (lf 132507124990128)) (lf 94565113888779))) (node (node (node (lf 9739988966106397196292) (lf 9060728952) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 918836586618650682) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522515988) (lf 6272523563778688778248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227927) (lf 855777393594843178) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 1080981565829988376) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 1026932872340865100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 999873890375893000) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 1286173) (lf 85770363551772) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 1035953266674679908) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 882782498684698636) (lf 66527500755017) (lf 66527500755017)) (lf 85771235328024)) (node (node (lf 1351717) (lf 1008922871206674484) (lf 1351717) (lf 1351717)) (node (lf 15906480331) (lf 1103503964563554326) (lf 15906480331) (lf 15906480331)) (node (lf 1859763) (lf 738672808166719510) (lf 1859763) (lf 1859763)) (lf 8053489675)))) (node (node (node (node (lf 1335429) (lf 109960491892808) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 8456585268) (lf 15503515811) (lf 15503515811)) (node (lf 1958095) (lf 1103489671985922086) (lf 1958095) (lf 1958095)) (node (lf 2007261) (lf 6272631660065350516762) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 7896161336625625464904) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951430) (lf 7010438362724686807048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195173) (lf 107759119564868) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 8855446078252865290324) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 5682272791614206427148) (lf 7181492323) (lf 7181492323)) (lf 3277151)) (node (node (lf 121506572181645) (lf 918828890037256236) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 1103472077786349576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 6272586620770541846548) (lf 15906480301) (lf 15906480301)) (lf 131948911722503))) (node (node (node (lf 4630585349) (lf 1080980468130512980) (lf 4630585349) (lf 4630585349)) (node (lf 58826892337187) (lf 1008922871206674486) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101173905) (lf 1103503966308384816) (lf 15101173905) (lf 15101173905)) (node (lf 925793) (lf 7453376403172240179226) (lf 925793) (lf 925793))) (node (node (lf 647185) (lf 8053506072) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 1008916276150272072) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 720650713075810312) (lf 53332287332425) (lf 53332287332425)) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 837755300651417628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548465) (lf 116556689244244) (lf 1548465) (lf 1548465)) (node (lf 1099008066820260004) (lf 693631314334793740) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359083)) (node (node (lf 6375858207) (lf 1035922480349102124) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 1103478675124649996) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436039342) (lf 7453250299084138692628) (lf 131957436039342) (lf 131957436039342)) (lf 85771236081692))) (node (node (node (lf 7231862348606289805445) (lf 125352379449355) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 125352782102582) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 134703462809670) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 891802892078989348) (lf 3244301) (lf 3244301))) (node (node (lf 927837190414745734) (lf 112158239719448) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959873587) (lf 8265096220299510841420) (lf 3959873587) (lf 3959873587)) (node (lf 122060556288154) (lf 7305703361494888349704) (lf 122060556288154) (lf 122060556288154)) (lf 3440955)) (node (node (lf 48929945329673) (lf 1008892085552283676) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 1026943868396666976) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 8191120057635816423436) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)) (node (node (lf 2885984291) (lf 954873077803057204) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 1103490770289606676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 1071938082557460500) (lf 811091) (lf 811091)) (lf 9328574516))) (node (node (node (lf 9740205143287027277830) (lf 85765396856856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 963872582892437562) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 7453115184498247565320) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408153) (lf 8191264189316566958122) (lf 3408153) (lf 3408153))) (node (node (lf 1450129) (lf 1035951066443415576) (lf 1450129) (lf 1450129)) (node (lf 1414164371814629402) (lf 1035940072937799756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357382309134366) (lf 1071931485487693832) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195211)) (node (node (lf 18143888187405) (lf 900814488306352172) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 1080989262948466788) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 891789697939456012) (lf 66528037642313) (lf 66528037642313)) (lf 9328558104)) (node (node (lf 10773348923200854310916) (lf 116556688949300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832738501) (lf 1103486373048336416) (lf 14832738501) (lf 14832738501)) (node (lf 2007253) (lf 7305703369191469744150) (lf 2007253) (lf 2007253)) (lf 9329164340))))))
set_option maxRecDepth 524288 in
private def p28662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c01d8179038d3e960338fa49e4f041c0328f269f8b06b47e24455812a115277cc0951df13bc602c8ef084eb025413a4ecd80e23b3276cc0fd1db102de04880b681670244059453f8bfa14fa75fc06f1d7d0f9604b83e4844701bc111425d812a097212ac09504a9095e04a825684b3025412c4ec3812a3b0a12dc09504b5120e2ff8482876b01c41da414d80da0532042c06b010902c604880b0815f024405740b5812202d20a5c06d029514f62fe853c8a8b17f42a245418bfa15022a1c5fd0a85121e2ff8486890317fc24044858bfe12120bac09302e90ede03883b6876701c41d94edf86b63b7a75cc06f1d713f3620386289f9709f43144fc985623d727e3c1610391071e0e380769f8b022c082817902d13f0e36786b98ea21ae27a6c0eb1e993f06314859b041d068e2cd86288343068c31381a08d830a4c07682b68d5f1b043574fbf86420a0a7dec63f03990ee603883b89e4b141c373c46509c11aa639086e68d131a2435447018dd21c02340c7690d013c2e78582411e493eee04480e704ce010c04e4fb98206053c09f4fb780620e4a7dac0931f59052603781489f6700cc1c94ec5812a3b12767c0511d9d19a615585c2842f019c10b40cb8cd2032a7d8c0ff1f5f106c06f4fad81fe3c42350c6a101413eae16080de9f5303741994f6d8dde193a775c41f1ed91d560318eea8e6715443aa87329f4f0d3c7c34f319e62032a7d2c2971e153e8e07f8f329f3b1bc437fc76b0dfd3cce04a829f01bd198e03180cb0cc61da4327807b000e3c3227fc63109fd1bce0658f330281199e06586630cce1da43ae864f0de63e741cf4fa180de0a8406f4f9f80c63e76004807a9f37097c15b4f9981fe037a78dc2f11e353db61528f6c9f2f0bc47a94f9580720282358cf570d613e4e075840d1f093bae15e8eeb1e15194e329875d0d860af27c8c0eb082615347c24f8f8b8a0af27c6c02701bd19b633680ca9f17032c33187690c9e01ea7c4c06302aa05027c3c58b07bd3e161e3864980c619227c1c66301953c3678682168eab1db43aa85e49eff018c7bf4f819eae1b0a03fc06300fd3dfe01e80769efb055407482911e353cee031803f079a01e278dc0631e761c8435482150022001c78d4f3b80c6195c33d8f3a9e633cc410c4f7b8cee1a127bcc10b1eb51be637486f88d131c8434446a18d42032a332c6650195071e7ac81c69eef18d45c04f7580c6038c04e80791ee73d5c32f4f718c7a2afa122c08d04891b763b686dc91d323a4090812512a123a6474812911213dbe7b08b929edb174c2df466b8cd6032a387c76d0e1d3dae16e82e885ff0b7417f4f6983aa0d127b3c63b17213d9616e82e69ec718d450e4f618c7a2db27afc2df06520bfa337c66f0ed619427aec41f01bd3d6e03681489ea30b747a846ad8ed21ab2352c75d0d493d6634c8f578eba194a7a6c0671e993d560aa81c69ea701940658f33028d3d4617381ef05fd1b6e3b886da9e47091c79186ac9e9f1abc36082b89dcb01347724f4d807601da7a5c5c7057919763b5865c9e931afc15e4f138bca3c4c3924f478ed61aba798cf310d493cfe0338f3e9e5b032c04f86a18cc61da432d464d81ce099c15c46438d421aa4321864d0c9e1bdc7964f458cce032a324c0cb0cc6199c32186490c9e1bcc796cf2d00f53d0e3ae86f29e831aa439086f69e7f078410b4f3d869e12441d34f3b80ee001409f4f2f9e5e032a79cc09d056e3cde32e86c18ed61b0279ac0971e3919de3ae86769e6719dc798c75d0ccd3cbe33582bb0d8f19343634f2d80120e82339c7690ce53cae032803d01d20554784c07701963c2432746878e961a1a794c2ad06653c5e78b86a09e4f06d409f4f258d423c8e32186bf056d3c863b486a08d071dac34146ef8ed21bba78fc0cb0d061dac3324f1d8832037a33cc6790e961a9a78dc13f00ee3c663398f178ed2193a78ac3d5093d3c4e3b887529e23107406f4f0f8c9a1aa2786c6a9019619343354f0b83c20852784c7690cc53c1e06883329e03272c31b89c686fb17fc1be84f3090107be78086da83db07b40f785fa9dfb0c8c27b8efc9e0b0ba43b086cb8eda1b2a249c60f073a124a781c1e700691b563b886d49e031dc43644eff827a0bd23abc7570bc91c463b187108e2f26f431a89ba8e1b1c343b887168d9b0ba416bc68d058b1d8c36641d385ae0b1406f40a589ee02940e981a69dfb074405281a69df70c8c3144ef98552095222ac2a704ad112e22580d308a93bde00e803107193bd61898317012a0794154825684eb079413a82549de7127424b811c9de3043c0984eef821604c2000c00700020a4410b8eed85723bae35087690d7d1b963b486e49dd30c843144ee780e20ed430a83b29dcb01ac07b80849dc71bd4770c74b0cf107a606b80db0069079e0f381e90bf53b7e038842107653b7621580de9db717bc2fa84a29db3144c20e8452894f0a942e044a1894e17c42504ed78a2a18a276ac5110c513b4e25184a10c2a3b4620d807107a60d4c1da4ecf80d603e41eb80849d9b106c1ea83b29d97167c2f58ec989ee0c943144ec789ee18a2762c2ab04b13b0e0f582548e4f1db43934ec189de18a275fc55d1d713af6218844501bd1dbe3b8876e96873af458f84af16853af625a84c116253aee230846300693ae60f582a70445) (ReplayFast.packedGroup 6 0x367e0488095012634d470c817f1b3d40ce39f858e9b57103481947d3812e40743e94d45a18236ac0be8d448f8318d43e04fb99f721a62373c09701261b9a864c60705be0ba4863cf7d05e943160148f5a902718ec40950c38c7a203a860c17902f6343a85fc057016507c60f881f30bf53e7683b832501610f7e206834f074e3e741ef464180ce077432050bd88220d3c2a783a6a177153c1d250b987ca13a484050b7811e103c39150b5853206fc7a250b389320d741dc50b1861e05d2857c04f010942b631a90ac959b15f42bc8acca15b18ec5c54ac58ae615dc2b78ac4a15718ec31a8ad8a13f01b484f50a988ca415a853c51d0a69429675c8238a147425406f8093062d428668b81591a01427e03884a0a13b1a941478f3ea137016409a50998aba088a0b4c1b5020e05a284bcfb90cbd425604a82a901bd19be1e584730cde01e2849c103020e340a337c66f02551bce03286f28d5f0a3c15b86af0489091e14781df04c2091a848c4150a920e82847c11302950e562108394a11b0c3c77c508b81e602ca844c4f7015a06aa843c51b0a651cc63988724a10b13b4314508389da1202840c46509b904e60868174826704e400e8132a0ff17d429e437d88be0df283ec50307c941ee22f8480a0f303d4228439586b60ed2102c525040a14fa1c5c38b00420e5283bc0f5016541d61aa838c90cb1b4c173486390ca218a839c70707d941c638383eea0df139c22f8482a0db1c3c39385310bbe11d2835c2d30bad41a61c08486a0cf1cfc2c943578bea14fc29e805d06ae0e32832c45d0905418e39e86b4a0c30e1c2a1505f83de3daa82ec5a70b21416e2759056a0b31cf4381505782e2137282ac5250a4600d2829c45f09b5414618e8628a09f1a44826c1290309412e35e826ca0930b3c1a2504785ba0c02822c2ab2087079412b5041811e023481e48658c6a219281fc41d0892037a81ec51d0b2540ee154830f066540e603386f71e863c3c7a2800d042d40de04784110e4540d602b80b0a0670d3c1e38f6d87423db403d503181fa3c42771c06509221d6c77181468d5300fc07583cd00f50cb6149866b0d520cb2817c4f1035540b601f83c107423db403c502b809602c2814c1131eb5409e282846509b540960898174a047034c06885bea04306c40e3501f83760bc409f501d88ca139428084da831304340c481749d670d4c24e8eb29e9f09840ef8f4ea03703742275019807a01ea253c5d3094d405e2a985590bf5405627a8628a0270f1c2a6807d1e2f3c5c10b5011880a066c058500385e2400a807cf830719403620d83b4a01704d427a81a6a0131174240500787d61c243685005867e18a2801c103027e19ec7878fa4a00301b406f45d58baa18a27ffc51b0a693ff60718ffb807201da7fcc0dd08993fde1518fac9feb11741be4ff386920e7a7e4c06d1f913f7e2158fde8b630a442a585c70b613b761588edc8ce319c432f4ff19eb20722759c42707653abe75984171d5d3fbe01c817b035a071a7f6c2dd05f93fae20d83b29fd300cc1c74fe7879e01fa776c2910a96171c77682169fcb12440a34fe3805e083a7f0c17702613f7e15885c0833b02bc059819d033e3f327eec2f906653f6e279862883cf079c1074fd980f63c5c7d24fd78c961b227eac2b1050b10a406f4281850a18941404fd382220df27a7c28f1e9e091a0ccc05501e209f40cc80ae9fa30ac406f47198e3217927e5cf5700fd3ee67ab80769f6303d40574fa781ea100c0594f9586a60e427c9c1ad02f2056c01d81c69e47098c147808d1e62001c7914f89811a09847c44f918cae1b1c15b46b18d6201ea7c4c1df1e453e1e0cc819b0c513e0e1ac83570bf509fe13f8fca9efb1b543644f7581ce010c1338f309e8303f42264f2782aa3c9a79ec2191e733d041d04f0b80ce3c2a791c28f1e453cc60448f388d4302243504f0d80ce3c32795c0671e611dc60478f928edb0a447c8475585221d52321c0690c851dae0d78f2a8ed30a4c15e4763811e3e1a3aec08f1f4d13fe20b84fe8eb7103c79e475981123dd23abc1af1f711d460388fb08e9b06bc7c4474b835e3df23a4c0891f2901ee031807a80ef018c03b407d80c601f203cc06300f105a60458168842b019c10a40a181120282123c08d048d05ae045816a82db022c0b643a380d20e8a1d0c06907410276044809c873f01a41cf43a780d20e9a1d2c0690749086e033821a8433019c10c414780ca051a0a0c0650281050e0328142828b01940a2413f80ca04fa1eec08f07b9027e044809e8497023412543df811e0f7a124c08d04911d0e3b187568db31d8c36c47298ec61ca2345c76d0d15191e3ae86468e731d7439c471b8eba1c6a338c75d0ce11c8e3b48f828c831da432046fd8ed21d22375c7690df91b8e37586e28da71bac36946bd8dd61af2349c6eb0d251c6639187188e271c8c38947098e461c2237dc7230df51a4639186908e7f1d443a147358ea21cd2383c7510e0d1cae3a8872a8c971dc4325473d8ee21cfa398c7710e611ba6374874c8e771ba439e47218e421cea38fc74b0e3d1c763a5871c8d371d2c34d46458ed61912376c76b0dd91a7e3b5869e8bcb1d6c2f247538eb21792325c7530bc9005e32580168c8f191c00b46458c8a005a320c641002d071e0748063038d3f3e03181ad01d6)) (q (ReplayFast.packedGroup 6 0x7e478647cf80de01ac668807119de1534072808900da32940d780d9004a0a443e7826304ae336a3e7c5c500c21f547978dbd0f9d43de0358bad00e233bc1dd862919f2409c1df8ceaa1eb033c00c8f9d20ee43be2cc8628a1d301c403590e921de43ce67790f199d60efc67c50efa1d243ae038806b21d633a41e48cf2a1d701ac87550ed80e201ac5d68ba9077a2e9a875c3bd078633b2874d0d121b633f41dd840121ba439a872c07100d64392873c02300323b541918130a1cb339466f83c319c5438e0ab81af0399438613182671985437e1328cd4a1bb009c00c85ff0bfa0e4267ec06b00e233c467b83c319f91f3e1cc87cea1a3434442ac84f0c6a215286dd0db00d601c48608c8ea1b7430c03590db19270f0c64950db80d6324286cc6f51e863b847a2800b0281435e290853ea1ab17d42f784a4a1a7008c00c8134a1a318f4715476b811e1daa867c2991e3538ae31c88769c4b18547154e179c4a385a861c3c7078a3772860cdd7079e37522b4c5690bde1592844c4f320c9387600783a6825705fc0954d49a11238740be8d48a11305fc0bc8d3aa0eb05546cd4dbd8c2a36f2816c1dd1b4d409e01380190b2e16541c743dd869e0f72338c1fb0a6d04ae04f867102553db600a80071ed9386e18f8e1a9faf165429e437386e61bb43284fc18a3614c27dbc59d0c513da6092847a9e930d248164e5b9fae0b9a725c07100d633ec2a78cee90333e0415c48179c96206442384cd102d206625b84bb1031392e3ca878909661e4a715c07100da11742524e29843619e40a34e25819e0c8c0ec4e2181b6033c22985970899387e19290889c3713ac0b881a49c2f0ffc3144deb86360d123bec7a70ef9378627586289b87402c7b54dbd80e201bc38cc5210acd124e3078719092536de14890389b4f0a4478646438c86085a6d0c31d0625367e0ee8d9d8536085a6cac4f50901355e02580ef010934e621483b49a6f034c06885c29a6304140be816a9a5f02bc0598d1f863e3b1a5ebc1b5020e051a4a6c33b06820c42493c46706c217ea457c297043521ee0c7813890d306ec0a3486589d20f848134191832204e242ec42506c20f923f2c73d0d9114b636486d30c961d9c296861a8f5f1ebc3f2888d024a25323f2c121025223923d7c8af124e048c4fc477d8eea1e3c094877c8f4f1f943d381250f5d1f9609181210fc920fe18d8628905b0da428e85309053176c2ee90ce8953119426d83950951204e1b3857d0a61203e3128f68901b1894311880b834e069402980b2900f148429e48058e121cb2401c53f0a7a017483a48018e7a16323fcc377070a00d23f9c01d1f6d1f4602b80b68f9b147429987c990ca1cba3e3cf1700f51f16289844c8f7f1fe409487be8bcb179438984748ef71c4c2f247778b2a18a217ad0c50dce1ddc3e487f30f8e1ea43e2877b05be00a400d809501261f3409a812505d21b2436a82f50fa11f4e22b84e08fa31f4431e87d28fe70b1c3ef83210122025414382810c46167c2ce81f70c76201c42e8869105a181c16f851d0fe63d9436786c90e56192c29a845706c60db4240883e8fd314cc3f0c72b0d9d1f263bb86e70f92204c3efc3210122025416790c08f5b0b6c09082e88f3b0b6c17447878052006c09847778dce1ddc3c388008f230c8c04880930fd11e1e3c387e105b61e443d6812105d21b44389863d101e1e743d4880a8f6f13b4832479d812e1c3480e880c8f230c8c71081d521851dde86887768f07171c81b8f488eef097c37390c5019a0244014801b0056024c098877706860cec1a081d90f821e0c12087910f3a367469b877f1a6217fc27682271f8234e404d88288f3b00a400d813101220bec3db8d0f04c6370a3c8c24110091e0e06681d906820cec1a18029003604c412f8091012a00ac3c887df0f0604845eb8d0b1b76026c13388031b6213947e047918052006c0988091012a024c3ce8d570f6e342c13387908f6f1ea43bf47918f2236f46d882f1044e36da3cecd351bc238a471582f104ce38941138e1e8eef43143ce877704821eda3bbc7770052006c098809510f6369c6ca81571b8121ee3bb809510f637ac0a98e4a90f7053c0ae8dfc8f3b00a400d8131218a0244049887b048236846ce8d9f1a3e34bc0a7879c9b4300a400d813110f6035404882fb066635126cfc26304ca05fc70d82311c2d367604880931a06098c1328da10462367269ccd1f1a660bc469c4d57812202546ab817d1b75358e13282611ac5366631d88689a6f0244049826504c234da6a5cd4b04c6396a6a1c51d0a6521ee04a8d9f10f605ec0be8da690f7367c04880951a1605e46a147e989e207540d347b18a3a09042c742f585be0bd23d4c0970126139c865479190f6364419d8d988eff1ea43d8877f02521e423d8c12302421fa23d4c7770f5204943d842f58c2604f443d82f49b233644680817b1b2521ee6ca82fb1b2120263098efe8e1b116425884768dcf1b9c272887a8dcf43443df8809012e024c37384df09c2213427c845708be21143d284958c2604f42588123092a1c3423b50d18646025c04880290036024c27581a9219604d2867c477219b0ba4805c6d30e29388604880290036024c80581a09a63024404a80931a62387c1318e20a197117c270487b90a618e443d50c18b320a1a70cc73f0dc1) (ReplayFast.packedGroup 6 0xbbe0ad80e9007601c4036806100ee193c32886731e42197441b8d291b0235f46ac81030e9a1d5c1e782970c8a3cfc17790b708b60d44249430581b6033c1dd80af089a20cc038840319f909f614a9036815f20cc0c8815b01d200ec7dc8509106606440ad80e900e201bc0368023039205dc0bf80af1aa63524694817504f20c141848d6f2006356213cc071032220cc05784e502fe0eec13c87ed1ae60f2c6bf427980e22f1431440af82ee01c41dd80cf003202c4277840307f202bc13c8c4f108d09e603883cb18b6033c00c80b109de0eec42340af819e05dc00c80af02f2056c074803b00e201bc0368061004609e413e831d02ea38fc7118e2d1c76389c6f1834b1efe040c3228650906701c40358191191e20cc677483782fe20da322c08d03c2191241bc0e5013d20ce41984bf00d601c40368ca102a61e4c3ca8501094120ce08f807100da41bc41984a10a0220dc265884083f3009c00c84ed03f1323e647806b00e201b46508191198232f40a7806b00e233bc25c87a2998301ac038806d1942144c678848d19dd323e035807119de12cc25c884e991b153414880ed20720e9c00780151b4d211e314881781b6033c20390f5089d1dce038806f0c2a159a3b5c1770eb51d2e178874a8eb705547f880768e2b193c03b40a184ce02820cbc7150da60bb20c8c1970776009c0118019032213bc27884ed071a1d6c09b876a8eb7008c00c813700e201ac3ad8c8f0796372a3adc3c5077a32320c8c197032213e484f83bb01b6033c22683ff0eb6205c3b5c07100d632446ea83c11b991d6e0cb83bb01b6033c22684f321a5065e036875b19820f1c1e28e11077606443b5875b108e33041e083c7078a33fc66984f9213e3a7c6ee8e8b0fda065c3b98ed702aa395267fc06f1ce533063ad807100da3304674ce09079e3832660c1910ed61d6c42384f9077601c4674815902aa375462d8e4f032e330476b4ce98eb606443b5884709f2427c674848d0f2533a61dd80711baa316c0cb862919831fb467e4773882601840de84910ee6324e07582910e461bcc327800500ed211e27c909f108e0eec06d80cf089a0f9c037806d00c2008c00c8cc1078e1f3c6ee8e8b1ce638441f9840301d60a440de8eb119263632660c4f9213e211c1dd80db019e11341f3807100de01b40308023003237547428e091cde33f407581bd05220fcc2018ea11afe324e85b80390cb63f8404f48478776205a3adc76b032213e484f83bb108e205c1dd80db019e1134038806f00da01ac0308ce319de32946688413037a33e41df854d19d60fcc2018cf519021d6c0738db6908f0644038806b192633bc5d684f9108e065c1dd8cf9077e33ac3f686289927064427c8847032e0eec87587ed077643ac86e862890970f0c1e48ce8832f065c28b484780e201ac42347798c520d0428b476b80e201ac3b58779108f323c6498c908ef31dac861807121811dae0c88779108e13e484f83bb01b6033c038806f00da08c40cb851708a611342e985690ed60f1c1e28e731c223adc248854f10951dae038806f00da33f41f98cc1079e397c7278e091cde3aa43b58ea0998301c4037806d1d5a39847388e0d1ca23a8c3b5c41705361daa423c4f9213e0eec06d80cf00e201b403581970a2e114c2e98cc119de328465e848d0a1a211a660c06f00e215a427c909f00da01ac6608ca519a2392c248884a998301ac24583c3108e143466047798ef2064267eccfd1d320f3c74d4cfd87960f347534779877601c43bc90dd21da33ee3e78c7d98b60f2c62747cf87820f1c1e28e9e8ef313e41dd86290686145c71041918776436c86881910f9e0f041e2877918fa0eec1e083c50ef2334c1e38e9f0fda40123bcc7790a223a72676c1e11e1931f686d81910f9e0f1463e8197078e01bc0368e551ce6384474580e902aa06bc1488f1b066a3a52672c1fb05da1f8429b4c7d87760f041e28c7d19a743746284c7d878a0f1c1e083bb0c521fb474f47cfa1a206443e783bb00e201bc03685110a2631f47048e6f1c9e316c0748155035e3a9c1e68e990fda18a419f8e8505223c6c19a8e8e99070a5c79f4c7d83220f3c1e590d10f9e144c28883bb00e2394474d8c5f0fda18a463e83351d2131f603680711c1a06bc0aa80e900de433c73847ed81b6033c2009027089d1f3e0388ea5079e3aaa3d9c1bb1e35065e0118019032e04c23bcc027003211fc0fcc4ef0719064686890db19fa0eec06d80cf00e201ac874844f03f206441e183c919d2409c03580711752439a0c8c1f9019e0eec06d844f0a2201c403581910ef243b487a8c7d077a31ea3bcc0cf01b6113c03590dd21ea320a0c8c06f00d6334c0fc807100d61fb467983bb21ba033c06d844f204e3b54044851300da01ac0308ca71982123c0ab81af01ca06442e98cff053610542a787ce832301ac2898cc100da329c0ab8ce503221ecc66e82630ef11ece06c802504ad06460358513198201b4653848f063a0c940c88cb502f614043d947ed80e201ac3eaccf3077a33b23e7c6f321b2004c1d341f980e201ac67790f100d6144406783bb01b6113c5d690f51902009c00c838f19f2144487b8023003207e4192813083f301bc0358cd100e233bc2a68513197e0394044806d194a06bc3e790e50ba615a467d82310faa1fb414d8415198e))) (q (q (ReplayFast.packedGroup 6 0x1c241f640c381160234823408781a2034c12b803307c9013e3d186bd0f26188c0478089011a013c43387cb0b2a21640fd826d0d761c241f7836306da41ec41d404f8d7a1e8c3f7804f0f261f5c047808d0112356c07a808d011e02246ad808b1c5e1e4c1f38003018202d405981770316063c0258e491b7e33640ad81c6809f1fbc35e87a30fc61e4c3eb8335009e034412b825903ca0b54312808b011e02240438d3d061e0d1407b8238810f03bc11c404f8d7a1e4c3d187d7066a1fbc3f1859507ce0034061808f0112205c06d85651ace021c0f2820f04ae361c027805d055631fc6ba8d890d52152c78b45658112023c19a80db0ba20a7c6c38d8904ae152c01281f310c63ccc2138564810f022404780db0c4a021c6c3823900d6209c6c4854b083a218c2b4909507aa1f141a248278856209615580de902f0cd43c983e70166007c02580550ffb095c14f82388fdf1af43d187930fae0f9c312808b0112023421183e5006600841b0835b09b21fbc83b8d348fe3194c03d47ef8116022419a825b04ae034415482ab01660c4c6a08d3b1a6617cc3f5c54f0ad6218a3f3c08f0112023435c87070e7e09b41f7859303ee0d8c28c85408fc721c43eec63510e91f5e311808f011216742cc885b20821d1438483ef06c60db483d883c8f97219c2cc87d68f8707ec13647b382e20f023d1c63b0f2b18dc43c47938f2616542cd87a310551e4e3c988250b2e216c31b88608f27022404687930f2a1ecc2cb88670fb21ed682081fb20961d1a3d9c795011202343e581fb104e09b483190408f2b16642cf882a8f271e543c947a38c7620ba3cac089011a07ec13686b7058a1e543cdc5e105cd1e56046808903f609b435a873d20821adc39485330af221aa386c1250e191e4e31b87dd0b3e20c235ec6bd0f261fc22c8c08f011a17242c846bd8fde16543f590410e8a1c2404780890b2e1f8c1f785990f8602343a386bd0f2a14bc13647958b2a1fac3f790410e821ca428e85970fc614c4311836306da41ec3f347938c6e1ff23c7c0eb0c851e360ad803b20411e161a483a28f0303d405a46c184c21b023bec425055616f2321cf6d0c851de60f088ae8eeb0db4853476b82520db45ee475b8252229c26288b48eaf221c44284c51129191e27684828c8b183c302860b171916ee2bd85750afe2dda2dcc8d90ae6234a288cb3306da2bf2249c56d0af615e4567445b958e2b14560445580d603bc76e41458cf20512202c0ef20550f0622f84dc873714a401a435186a63faa19ac1eb08a90c26278832521dd0c160f18222860716e406e85ba85df3dec0b64275896212dc25e8b20815f153c6ce404180da02bc0208275078a0f1c708427580da01ac65283c3194d084e279848483f30c0c13a4191835e03b437940db8112023c6aa4041808202bc1e383c1078a3a7c05780db032201040a8821305de07e41dd83c50782334c1e383050fda3b5472a811f0a12054401d830920de0cd43c2831f0ef90cd60d780e900460be43b581748613047c0d0877502fe05e469f42ef89f2124484f87928427036c057804103220544289909f0f2612440fcc0af078e0f1475a40db81b601040c881510f45036e31e88548083064402080af02a6123c038806d0f261284280879509961e8a020c191020602bc08f83bb00d607e41098cbf035e01041cd8399081a1e6c3c9814119ea389433a83090f1e19746758365008e1e3441b83f9190101060fc806b0322047c1098cbf175a01bc66880af0776036c06780610f020bc46738cf9077e33ac184830519ea32041a7804102fe0f9c3ba844d066a40ba109c1f900d62eb405783bb05de0d0410942ef80d6144c84f8cf709221e4a0fcc06b175a06441dd814f197e07e408f83410426145424382ee8427036c067844d1c423b1c0ec41f9877601ac0c8814f197e01ac5d687ed042607e4289877884271fb406d80cf1c2e1132020c0410112040c0d7883701ca197c32d86770c8e1c8c109813e860b1fb406d80cf0032100c2268f9d03f218a213cc1bd09220502057c0af106601c41a182791d0a0f3c7434279815e0644419830502060544038806f04f20f3c7388f4d0c9e19cc80f833b1d2109e60a8833b04f10c26013801907e641bc1c6430580e201b467442ef83aa1df213cc0eb00e201bc0368e091cde3a3c14887b284e70f3462740af906601c40578e5100e20f3c72742558376433a095c1af01d21d6a057c07100da02bc0d781b11c060cd405781af00da01c40d98e0b17e620cc0c8815b023e0eec0958ed50a2209e440b81ab0ee904ae036807102b603a401d83bb01b6033c22683e71c1a0f34703807708061944694865d106d02be419819102b603a401d83bb01b6033c057844d1c420f9c12a8273025613a4314412b823e0eec038806d0bfa187c86e8bf3189e2f140d5810302fe04ac1b487b484e7036c06783bb1c4211340388403080a31f43144255860a0eec06d80cf015e11341f388330322056c074803b00e209541e682731b01095618283bb01b6033c057844d07ce20cc0c8815b01d200ec038806f04aa354c139d097106d095618283bb01b6033c057844d07ce20cc0c8815b01d200ec03880770c9e1944340865d106e09546b983f305dd0956038825505f20c247e28d3a84ab0364037806b004a095413a82730471) (ReplayFast.packedGroup 6 0x2dec5c98a1d160225d41b6863902522f746a48b6a8ed718f431a8b6d16fa287c58189770ed63522285c24f00320c7428584e51a9217ac4b1c4dd061e258a1f5c70907d5258e04b82cf068a10640eb8f8d07c9249e298861908f5142e00c87fb08320f940188021026e258c6a0850b02521d0e4be863912c1142e1f2835504760f6c2858b5f15e22dcc28e903d06da1d046e7862f0c5637246e9830b0cd20c3c1af84dd0c3e295416d860d0e8611645a28615124d142e31c8b83161240f41b687411b9e1c44285847a9a83289431c8a0692c708ec1ed863d0c6a28244b18b61025240f43a082c50f3a295a138c6cb0f3908361068d4104e214fc1b087d6841b083401887d6841b148429f853d041a0d540f483e49a9313948284d418bae10643344d3f96be12ac5a64d3d8c2a158269dc35b08420f923fdc4eb02e21fea00cc019063a0b3c1fc82869a6b0c848244d3389e60fcc83d4cd986423362694c355090133fe08681308313062428b4cfd99fa18dc31a8b3a99fb2cf431d8b3e99ef33a4678cb710c6e18d45b74b7199d22dc431d8b7299d318e431f863d1729339e0188021026910ee21d80de99b30b1c145446788ce00d2647c615093d2f061b083550a792aee14f8bc0953f13042628aba912f07dc2a148758ec21b2c38782e90bc611da229c0fd08a521ce104854490b30b1c104828a88d304a4092889687c712d42658a9e849b00d417180d988d217ea00cc01910ea0364056832507c20f8c04b8c8f03a23ccc66c828b049a21cc0b7820710b1323e06c80ad064a13a470f8c8f034d036601280d904b9323e192816f19b2093414f8c8f10b1336612e80df03ca0182647c059051521ce274887283df411c0f78f6490eb13a40b888739d96137242dc39d0aa1006600c84e909ba17ac2748ee890b3097406c80348ff713742f59050803300640b384e907c208ec04b83db19a221643fd8841087a21d43fa885b1dd217f46698c8f0c6e18d4439897902522cea647ccd90c762e0c54b851d191d336654a8b3d12f60b7482381290dbe0b141744cd399a618dc31a8b8e99a73d9c5c9487397ca2f6c3188be890b30f8404b843d10b221be43786370c7621da437c8730c6a21ba668c43d1941330631a863b144532f651286371441328656686370c762892457cf63143d216621f88ae8033006442c4c8fa08e419c3704c8196c218d45af42c98aee2d6a00cc25102e60c7400c83f907c20f8c04b88550591222e0928129111531fe25f84c1158d065e0cb847a98fb27fc31a89fc8033006442c4bc18556175a42cc09707c21fec43a8858977707ac153825c90b31fec1638858976f18d44bd4acd944618d4510485986422162420c01d02e91fee068825d005e05d23fac10d026d1eae25f84c109562aca3d3c4b511c11d664ab863512a900661fc84e907c20f8c04b825f063a05cc18782510c520064164c8af006a03fc103828a80c30b24145401987ce006409b83f30fea2104038806f00d601843d587fb0f4e04a402087588ff72f945ed8bdd17aa2f7c5cc81bf008a0a6420980e30d411eae037806d17822ed45db8bbb02520bc43d547f58ff618d43fa48418c7a21023acc06f00da01ac3ac87ab174a2e841788b9a958b2c8431a8b22958325844e9c63512c5234e31a8a08915f093c06f4875855242c401180de90cf18d445b485b855616fa42cc1d90689211e300860713a520f625f84c113cd20ee26084c3116920de0738f309067358c6a5483180ce42d240bc0e91f8d204620e85068ffb06f477147eb81ce3c8a3aac0eb0ea9115604884548143010c05047cf8f9e33f23f3c1b902d91f6620a90ba8f7315bc566449588b212523d9c0ed0ed11d8e20887628ebb10343ae44ff837e13fa3acc0390eb11e4e27588168e93139c3d946bd855e42622e8c4eb2151143e078901083f3038c3a441c7855207e206dc2a71d8502e62cc8597010e02e406987cb016902e62cc8597010e0f943e58021016d021e04387ef0165013e3d186bd0f260f9c045808f0112023402781c70172143c6c28d5b1a7a174406d87d90b421f9c37080c310220c3c6b8862f10e9036e044808f0f26167406d45d18172143c044808f0b2a013c6c286bd0f46071c3c985cf07da1ff46c4450f81721af43d1804f038e1e4c1f386230ba2143c3ec85a10fce1a3c37080c3102220c43dc87eb0f9520c60458089030a04a408f883d083220ae1f2845f06aa12123f5c08b01120cd441580dd084a108412b825903e605c426e8d331a8234ec2f887ea90570f94019835f20ae096a287c59501721af43d1804f038e1e4c0478089011a143c6af85cf07da35843fec7030e7a410431588608a1f1af43d185d1038e1e4c1f3808f0112023419a85cf08320fb41f2870306b6143a3f7c01f0042159612b80dd07c9143e2b4873d10c6147c2c940c18a9e190a05cc6bd0f46013c3f780f5038e15943c983e70166014c02580b502ee02e400180c10116023c04687fd1cfe38bc66c8dbf031639240ad80770393195434d850f03911ff61f380b300aa012c00f83350ff9205e0b884de8fdf1af43d180f50f260f9c2e880b30fc700843ebc41907c91f2e31286230f8b05c435dc4dd0bf20c5a2e8c1c70acb1f5c3c940db90b6410406d8744838f1e4c0478089011a219c3e5859510b207ec13686bb01b7)) (q (ReplayFast.packedGroup 6 0x165405c85990f960fbc35d89a916722b8c4a88b27013618e458e844307162a9409988e906ce344235dc0190b32165c3e583eb0eb20fbc00c83eb07b61aec38b851d0f8a07ec400809b100a0d9c554882d8886142a400c59715c91f162cc89aa8e2f165459546bb87de0fac00c85970b2a16641ed863515ce2cb44d6809b03f6291416d8dbd05cd0fbe00c85990b2e1f2c1f5859501720f6c4c089eb13f624944ff89f90136147431c89f708860e2c4ef836707de35e4381862b10010fae00c8597017216641ed87cb07d6357c2cb86230d761c5c41687c5160618d4580482d8b2e16543118af716fa026c31c8d8716ba0d942218ac28e2f16644e2863513851aee2cb85950b3227bc50f8a0d130a026c1b68639140a110c1c581331162048c68843eb87b61aec38b882d07d600642cc85970f96165460a896b0c6a25a26b0d0cd08f5305641686bb0e2e006431183db0136361c1b28c150c6a35826b5c7210ded35862ca8dbe982b00642ca8b83105a0f6c00c86230d761c5c04d8d8706ca1654564863d08862d82416c0190b32165c3e5882d128f252431a8946905b1aec38b80190b2e16544168c1503f62f2c1b48d609ac711643254d618c6a165c6ad84431535305631a8af8905b04a42cb85950b322bec4168b08979704a46a990a6905b18f45798bcb105a110c54e4bcb8e5e1b4c6b14717803216642cb87cb0e2e249e491863512411dae3b5872c8e2f1c5c5e5836d00321aec1ed89270c6a04a42cc8d88924f006449386ba979700642cc8597133f268431a899e8e2f1c5c00c49278b2e16542cc892713951c5e2ca85990e2d1aee00c85990b2e1f2c3f783db0032188c31280b90b2a30546b58bcb06da147404d83ef0e0a1c0c38587290e7a1a4c3ba903d0b1a098411d86bb02ce06140918d61116d35ae50986351421358631582d31ad5305600c85991317262c31a89888f97188c04387ca9797165c5bdc9f30c6a27c242dc2db0c22192a1afc51f0b5a216a00cc01906be10f42854b6d8fc20bb200cc35f09d200642fe883e80330d7c2748019166a10f43a1c9d30e852cd618f81711add00661af801915772aec5c98639087a2daa55dc6350c7a10f45b6401980320d7c55d8b3516f62f2c0fd843d0252305431c8a5505b60bac367872b214e0da421c8abc982b29bc16d82eb0d9e1cac853836908722b6a5e5c43d1b391c36866870c96f710f46a54b358c6a18f459a812916f61b3c395882d087a10e455f4b7b8f3a10f452b4b35887a2d8255dcabb087a350255dc6350c7a10f4504482d8afa20b2402c3ef100a14d23e2c36d0136361a1afcabb0f8a0d7c3ac835f166a2ce431a8b36966b36141af8abb1a7600641ed8b3513fa2dec595851d135607ec18d89ab15ca026c3e28a430a160b6c27286291ac216343158bcb182a35d602a80b69ac31d0416282e696f70d7c1ed80191a762aec59f8b358a1618d418d84e513fe26b45968a450c5214740fd82db0c0e17b42f385e905ce0c4436786c9064e1cac39f86d505e614cc2c682110a96168c2b58b3486bf2aec3e2835f16f6357e4bb863512e92dee6c2801915761f141af87ef07b62dec490894712d20fae0fd836d0eea0fac3964b7b8f8a18d4491894912d624e40fd82db14a31f243ba481385b60b9a3f7c92d0c6a24aa3e2c4eb063e1f121afcd8500320d7c457812907b6204c58089c301361fbc31c8b7b03f60db46c383ef09ca1c1452882c51abd1fbe09487ee902704a431a8b030fdf2df41b68d6086bf36143f78abb00320f6c6ba8d8d1b6e18e440984e51b92026c1af8b5e9b9318e4578481380322aec3f78db71b1a0f6c6ba81291026026c1af8d8706ca36fe6a58443158d204e69d83db15f214740fd883f0bce17a451d82db05d61b3c39f8d7d0b1a204c57e4dbda0e61b3a6dbcd8d07b6006455d87ef1aea2c2404d835f170536764e58639136d363600c8abb0fde0f6c6ba899f025226ec1b68d8993260b6c80382e89b0f04a41f787050e161c443498479209a115c0b384dc9aeb04a431e8635124e35d404d835f16c213946c3435f83f60db41af4d8782520c6c52f86bb0f3a059c82786d09aeb2bec28e8d630d9e1cfc6ba49278c6a04a44de89a10a3a0db44ca879d0d9e1b443958713124d2d0625784c116811fbe3f78d8597821f5a6c0c4e5107d35f628f85ad0b191fbe3f7801907b628444f889890a3a0db404d83ef0e061cf46bac58d1ae7168c8354d7181360fba469c63d11a5204e2d185608fdf00641ed85650a3a18f431a898b13e6282404d836d07de1c143948813088627a22b2c6351425021e2b287ef010e0c7c0b88135035135be26e85eb0c51359e0fd809b04d9274e31e89d29ac327146b0809b20e21b3a6b0c9c51ac229a26b1c9a1147a35860fd8d5f85b60baa6adcaf10c722c226a5cb830c722d7a55dc01908320f9401987fb9576095a2b2c02f00621592106c0550161006618e80190ff608346a54d5985e63df43ce4d558fc20baa6a9c72d0e5e1b4c3898a1d05d5352e167896385060a1c02a89629a930b2c562c209050528762f1847892c703d4058476b8e2611ea1afc775100a0fba106c019041a093c18e841907ca0d7c28584e512c5142e56286390c7a2cfa128c63916d50836285801904a20832285c0190ff6142c20c83e5006200841aa81370ed6) (ReplayFast.packedGroup 6 0x28c0d34d2f8c6a2a5258bc4f10c51101e19880de8157101c05584c7095a23ea203cb1711de12ec55540ab956a12c446d4025810e13c40ea843f063e05c401281a70bda02ac2038d2e9cff12f44754e6f9cfe39bc26384b115653a8e59d891709622d5244ccea3098a132444c4ea39332134444d49a9805226a244ecea3095e132444e4ea3934612f444d4b118c7623aa557cb11098a12bc5574b11954a12e45884e958c2a158a73fcb1511da12ec5544e6f91b212b447c4e25935626c425888a29c3f3d6c2524dc98c02181c5364d638ade15e450b4d5582e21382678c087063e117c0b88af7006633c268fc60916a533c6278874920fa1382640c9bf03f628625b8c4350892428a593c51d0b19291e2b88b88903b010440e49fb8ec2186a427c2db1c9d0ff604384f1063e00942f683fd1a3e213c31445d186da1742427c08703aa05c4224880c87fb00942f6808709e20c7c42785ed0bf2021c278831f03aa18a418f817107fa13824d4c01b026a357a427c5a10c511e4e4e381fb14410f8656d863715ad00960128171010e0754278831f15ee069c00f9076814b182c3068a4a804b0c7c0b8831306620c7c6e4808702e22bdc052802501be0f8428187928ba30da454d41a989ea120a043c0871c3e06a464045059a7636320d4c63d03510b6626788e483e712d458641a9810e387c6a5408784a206a404384f50ba207cc16c85f90eb218d443289b885c73a5417341a98ba207cc50385f9010e13d44db82d90a3a07ec4f58741109e214c18f817120b639bc270850507b606a42c689a90b460b8a043c759010e17440f985ed05b218d42858b711372347c0fd8a5115e521de0fd8d55214d174631e85d085c70b8c17085f70be604bc01a87c9875e15822e8c5d110ee021a2e8c1f30bf239ba0d4c4f5090a06a41fd882a83e717440f945dd8bba14ca392c4610f910e6e30a85fb0a4e0e6a0f9c251010e1c940f986350a1614b6264890483e7147404389fb0e4a07cc7378a4708ae18d4285852d14ad14a6294821f0acd27ee4fd8635164d17460f985d099d312f44824b278e4a28224fdca070e4b18f439248778c72117427a8a6f144a2e4c4e582db10cb14740fd82e70d9e1cac4fd85348bc31ca416282ed05ce047c2f08e7f09091c9639281f3863e37240b88ef515ee0c5c19a81f28e4b021c2e8c45f1cdd07d615882ad0ad1021e70f8d4b063e142c0438b6b136e281c28e81fb03ea17e42f685f705c233c468f8af10eea05c427584e10e4a0f6c69d873d135216342d18b2683eb021c503850b19e226dc0fd8b6b0a3a214c5b9831f02e2219418b8ef515ee2bc452a833503e61dd416d860d168a358c3924087810e36720f9c31f02e20c5c0f9803309d61744232850509c207d477e83e4810f142c04382d90bda1d641288ce903f6347c5288d5a810f18e443b8ce9063e37240b884eb06260c5c57b8331003e2194712808690cb0c7c0b8831715ee07cc19a8ef51b923bf468f81f50bd621947374e9d86da1dac3ba465b8dd6196a296c2db0c961794296875f05ce14bc30d4e5b85b6396a478c4c9095e23c268fc5971a3d3a6e22b89fa9d330b6c3864e958fc2429a3bdc77b08f13a4616d812505d11bee37d872c9d1f0b8c57b4e8b80b23f8a743c4f5201139fe1b185349ce714742c74e7183f609b47e182ec810f13ac0b8808709bd39be275817120b61eae3d584e087fb0ff40d34e4f83f61f3221dc6cb0cfd10b6216843a850b01c41424e4b89ea05c48654e4983f6204a71fc3651ac138ee0d281a71c5f014c09a4e2d824a3582712d0772062069a711c4cd1551388602b81a88e1b04943864e1f99ee13ac18f8d409c2f108c1f24e038c2a380a706c5210a81382e2ca90d69c0f16542a24e03875a159a6eac12511b1373e02882389b7f082c2a24b2396462a826dec4cb16352c8e26184c7157927de59184cb1555278659184cf11dd277e7bc8ed2907b20f44f38a07097e27f241ec9e1107a132c4ef49e193c213144fb4aa19206236425f88ec8f57108c28343e395421eac1f18dbc955b35bc18841f5804a07d412980de95432a845568dbe95432c2c59084b915412ab625784c51559372e1d985689b93024c0158af69b7f2af42568b449b7b2c542598aa89b6f1804303860314c936362b38561044216fa6c4c2310689361e2bf89e29afb133c25a84cb1199233e46784bd09a22ab2467c8cf097223c26b7c2e105c600d26afc093012206a2523c6050c0e291a6a0c5fd0eed34a61c38c1586aa0f92292c5fd05c214942fd47c98ace158c21483b28bbb17743e44bcb8b3241425bec7e1210d006600c845f09ce2df469487d696fb34cc00c4b6d89ce41ea5aec38709012c9e57b85f30ac12bde18b83130552095a573c5ff0b2e13cc41f49eb858a1ca417589eb0a691b3616d81210d9a0612571c63512592b0e2218758943f139c22f848120de0d5402d838e941b1494101853e940b165440349fb86c612024fcc21f0ad127be5b690a693d70d8c08f848493532dcc6be8b66930b047c837498189ce117c4a8c05d00b21212492c595178123a6165828a91630db45e548058c7a2d82400c12508ed1f2e56d87c58c722af23acc8d31a811c5e02e83908d770db483642519ede18d412843ef8136061a1f5c123116d02e62f385e90ac100661f580190b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1940d781cd0d321a5c34e86951eae3d1c3638ffb0802107465682491956025481f8c150b7e32c413e8cb684930224131828f04921c8c15d85a90b8a16fc65b4caf89da070428b8177027236441dd80e51d9e05ec2848f79196632540d781cd0d323d5c28083511ff632d46574c959bca32541e78de69967436465981551bc90cde19b8f58873313b428b84d709050ace0e084ed0a2e36441dd817f02f63b3c27682b30f6e120c1a884d71b46321c1e28da4856707042ff84ed1b220eec0bb841d067e0d1418d813902ee07042ff84ed1b220eec767817b083a0cfc1a2805b1dde0c843128509056638d41bd8cb50262378c29f83990a423b426f1c02f219a3aac1138ee7195e378c7198e370e96389a1ccc10102160e6271ac05b077610fe1c7803102610ace23e805b038217fc2768d9107763b3c0bb817b083a0cfc1a2831b064201041bc843f056604c265ace35078a0f0c65a4e3599660f1c72142b38776142401780290202042c08782b30733438c1cc815502ae32ca159c41d1dce3b442fd85530aae096c159439981ca02248718065035e073434c869b1eae19dc0a090eb091e0e6471c8e350526032a875cffb195d438e64a8de5078a378a19fc33f1eb318a420085d501fe113a6c8cd9100b605ec0728ecf0a1211bc7ac90e31ef243ac64a8de521b6195438e84d50c32379a875cd9100b605dc67f50e98a9a190a871c17719fe438a7accd9100b605dc767850908de33fc7ac50e7891e134a7acc1af0276016c0bd80e521c63d640e686991eae1c6c86d84d30912123c65790e587a60d42871c17b02ee04c408590d91eb143761a7840d0741436e01c8078a1b305840ab8c949eb303946598de5007206bc0aa8f590399364632381c101ca3b3c3db817f02f60264276850908c6145c26b8c871b4a00e40b080790caa1a6c871814b1b21305620c8c14a197246c31b89169f8705d46cbc01d2195322e6cb8fc31915434e36387b2a1a3017401a837b20e9433629c90748d5f077c13086ae9f1334346838f891a15432e018838e9f0700cc01882e51f051fae2c587eaa1830a3c15e50bb809a04d25adcb5b164a13045bb50b588420d6c1dc473b8a96367c355873b0b0542c681c83a1001f003c854c0151e19428e4d284e109ba150484fc3551c2d42662ca906a9f7f16647df50978a06106426d507d82521e722eec5d90bb92066075881900f541ee02e8fb3041d41e622380dea0eb017410750738a4e0ebc2b349a58bea137427083611c2d227e4d2889f0982226a712c9ab136e130c45149a5899e13244d2489d913a3892838cebb090141b61698e0b0bae151420f85c31a6e0abc11c805107ae0212833c31b154a0d12831c55d07b1409e28e872b0e7e409c299506187f241e23c7c2910f1d416e818841b093d3c7604980fd1e393e2e0318f8aa0af03e40358f10902f14340d988168cdf00ec3374fe5837a3f926cbc15b02aa365a1e0c4e70781413e0fb8238a09705546fb504981d601ea81bc65500f140be0b382fe9e7310540ee8f389eb33d6403c4efb89ea3bea715ce2b10a940ae16e864aa04f39cc0fb823b050540462cc82cf0bad403e2ca88078702201a42cc32110b1040e0a781029aab13ac6aa50078b3a21ca801c59b20c1028607380a09e9b13947a642058b3a0812785c10b02950cb60d8832c8487090c785475b82461d6a79cc54f1e7202ba081c1af02050b36353865500ee001c10b42bf859a0afc06f4ff9809a021258ec53d141a1fe2557c1291ed52a9607e8f5c953f2abc2808a9f154a132c58e4ff185160a2415f825c80c3028c03044098122025c2044fe18126025c2704fcf8f9e43ca7b7c3b10b6a34f258bc5f10be604720f4c1e909ee3df20f4c595141a17f47b7832504120b2c6a485450a7e0a2c04a85f70bde148c02b80a3162e403c0f480231d5903be07780b29f8f148c1bd853c9f8b151429f852307193dbe2ca85fd1cde3dba7e1c15b029e32727d3c595071236fa737c323162d02ae73786350155347e3008d1e9f3b156c2fd4f8d864607548174f6f9ede3df62ca85fd1df53dbe2ca8f6f0c4e0b4c64980d103a23dee19983449edf16542fe8f3f010d3db60d581a7021a426a7b3c05b02693d8e0688ff884d309041344f4d8a0242023f2c7e50b1d3cfe18f8b169e630e745ac4f258da63c8e3b3861a9ceb140428b40d98c2a036272ec093012a0c5a72cc5950a7d393604b8e4c9ad3396473a8d6904ca3972159c2b301bd396672c826104ce357272ccd4d04c6396278bc3e50a46200a77ec29f04b1372e74a8dca9deb3c9426f4ee3924a0f9276ac24105f93b4e0f2825a9c9b0d5401a4c919bde36bc83a8c908207040c0a048c38982230a6f7ccbf194a056c6f74cbf829e054465f4e3d9c9a33ac7418dcd1f9e38f2765c63513ed347e3228d1e9d8f10f483b4ec38562170a75bc42707693ad675a89ca9afb090413641e983d211320b7c4eb08da05bc6be8ea79c2e13826bec4eb1d4e13741f2816f03d1233e6be88ce9d6b2e4c1208a969d63015c7d34e23933626dc25f89aa9927113420f85d68bb7019c64944758bb611d2591cb231542388c5904ead89ea3aec01a812d090527de7588ead13ed3ac656d8b3f097e2dca756c4c509822afa755c10f022217ea052c60101493a9e27584da944f0b7416d8a269d4b) (ReplayFast.packedGroup 6 0x357c3bf4901898213244804cb396562cec2b68b32995f17f46558125122e15b44854b5b999632d408f85fd0bfe0eac06f90791d7a03f465787af16b632cc44a8955098625825adc56f198e2d6c666c4c9121d332e65a85fd0bd2179c2ff85eb075a15842b384a5093e0abc2158f5b218a007401880df01060f64216839296b717f42ff85730af22d6a663c5fd0bfe331c664c5730af22c92663c5fd0bfe32de594856f16610eae2f385eb0756107424f47bf823e187c31085ff1abe1efc4224cb58bce17ac0368071094932ce2ff8cb30ada2cec0948a20996717fc5998129143132c683c85c0995f187c3108d5f035603d406f4cad8bfe18645008b15024a23e2479c4c911e532ae4888125143132a62db8aa491c316dc2eb48898bfe22ac444812911c1329e247848d18b9329616e8ca384820c0264fc5ff064a405264eceab0069326e0f8825696bb007c7f44a1589e62d724ecc98313b2090450a4c9985263dd264ac6230c4a069a643cf911efd24762ff84e70c5122463118627050d223627a907081df012c077488380aa41da43ec7b709da1fb602d84808fd70ca416f82fc8f2f10ac34b478b8b36151234ec3f900a641da34cc4f50909198604a82ab15491906310861f034916e631b891a88df2d4c48884b11665086614c821886e7153414c8f3c867f1854294907300690ace0ed825681831054060427d807e0d2c1f4837304ef038c03d41cf855609720e5c41b076d05ae1b3853081b7345c6d2817b1b5d0316018814a813b070427685090bfe026476782b320de145c64a80db02d60c8c2d4862909b203140b4809d067211bc0e7409d81ca3b3c8378c9501b613b4159816b038217fc19186290a2e02642d484d9018a05a40218401083a14241a2833f0baa0eec1c082770b42097c04e86610d36072c0d881af193d09de0aa827c818b07041918d890382145c20e805b01ca142419c8227039e190412f859904ee16e40e580c5035e1a5c34c8039106d1a6664d8ca30fd632a234bc2b10b7d16e613b825f039e039434b865d0b720274147829100723332320c53b080241d4019838f088616822dcc69d0d8e073c0728f9a84fb058419c807b1c0a19540d8827c82d741bc23e805b09da04c4086816b09c1073e0e7816102aa38020e7c1cf193905ae0e080e51d9e41bc64a80db09da145c02d82b30a12136465981ad039604c434b81010d0605aa0b4c16902c2412a237c0e51f763dd433080c504fb1a6c0e541cf82ae338a0b4ccc702ae326206dc1c101ca3b3c159906f192a14240e786990d2e197460a879708de16e444681690bfe13b428b841d0d2a3d5c41f813901b6047c774827d110621f443f82dd05d61b2444886db0482411c7f78cdb19ae0f0c66e427d82d213b42ff8ee920de223441f805b026200bc12d4249805e04c2083c4ed0bfe401206dc83f0086027c1f380db01fe0b4c22740db8086027412f8fbb01121e2c6558c87195a338466f80db020e0d3c3208cce82d322342dc846f0f2e305428482b301ca073c34b865d0d0632540e084ed20de145c20e8ecf0bfe18942008f59068a329417c8331123a09247dd878b02d209f23c5ce01193a0f146ff42498802107402d87ed089e0be434180e50f1640ec12481691bee32641e28df4923b016c29d843e8f17197404c828120461e2c04e891d123e248c01c85a719951fb63f684010b2a40fc016838e994b13b423e88d5827213823c5c0991ad21e2c46a49f99e0e113a46accc9078a3982446c4ed038241bc28b85ff0f2e10741918f590c52203c2008c1508fa22342cc844f01a2355419948938c6a2432446c4ed20de1e5c19185ff0c521fb42008791025a016c446853b1fd24342446c4ed038241bc28b85ff0f2e10741918f590c52203c23e8c151d9e3554442c3330f430ab411c479f8c6a1e6631d89188f170f0c1e790e119bd16e63cb81c109da16e428b47898c6a18ec4bd471b820e0502237c797038213b428b846f0b7314041a8446f8b7211bc07285090566073c34c8f5721b61e5c34b865d038213b48378517083a047c76783630bfe22143c48323114e18a47ac880f0c76235c224909511aa321c4f745b98f2e2362237c0e50a120acc0e786991eae436c3cb871b192a07048378ecf09da145c20e805b0a1217fc23788d1110a1e2c3c4838706f60c8c75686290b2a329c46b844f0b72408c4fc4797982a142415980e5039e1a647ab8c9520de016c767808907760dd41c083d321b611bc28481cf0d321c6c1dd8ca708861a7436386a51e861a5444687910f2e1e843cf89091d5a3af40ed828d194a13542b78217121e0af411082c1199d1e5e3c8832308de14241dd8ca7038213b4222851711261e643cb8ead1d7a0a3465284d50ae6241c160821f0ad23b741a24ca5994a33bc67a81af081a1c8a449c5790ada135467790dd19e9223644688930af22252653cca719f2439c6794c1587e63052655c04300ed32567bc906e990f010c7dd90df013916a619181a687333ee40e743378f6e13b4241846302950aee0e084ed0a2d0ace0e0817b02fe36441dd82b30f6e0d4415d83991b4a0f146d142bb85660704767817b02fe0e6464342b385663b3c0bb817b1b220eec0e084ed0bfe145c20e8337195e0be441f833104fb0924086805b026109267bc83bb0fda03942848c951966)) (q (ReplayFast.packedGroup 6 0x2dac25f8b369c6b38940e641df83be38ce07c8c7283bf077c0fb855d1a26346c2a380e101a600f41e3807b1b56194468a80ff0d3e343413081ff12760d541f983e49c4f0ce46874e2582aa388e7ad8d009c0b0a3c1308c869bff0eec07080fd01f234146398d1702c201fa6fac0fd1a0937ce2a58d1a9bcf08d46834013802600540a08679042d1bde37a86f71dc23c3c0a08de58022085a6f1c2f902ee05d26eac5130a0d0a5e14882971a1a3e8c6854db38a9a346a6d7c03d1b5536962478d16867b0cf468742b984c20ae26b5c5491a2224ec1df90911ad6160a6d1c5490b160f7c6cec48b1a2d33b60468cec9b27153c20a8f430d4a0e8400a80ae9b233054688430b9dba096606d8d1a838f171c2a581c7011a022c0068d0b1a063bb418782a904be09620e3c29100ce3c348168f2f03b60784683825f1a16071c8468ef906162bda610c54b0f8e3082210c42100e2152c84a8d0b03c2320c7768f2104c2193c6838d3b07e63444354823518e51f1e001800d0f8d358e68090a11e35357e37b86571f3e42421e1cd170786346a6aacc731a4b0f1468b485d882a347476e885d0882408a67accf51a0a3d6c0898d03036e0cec6874cf5835a33ce8148d0299df02bc6894ce3a0be0bfa591cecb1645338626484cf1631337e53e84c315053356285875902521d0a24dc497093607b2666c15902be05846c94ccb81d23d52663cd9d198b18d465ec63d137132be657826504c23492657cd2104c637ca44fc89f1c49329e1f588ee98f303b47a74c6198e2317c2a78c2487f7015c2fe85ff07f504de02d813687f70d541fd4c278bfa17fc00f8fb298430a6c331428998f20a225f9cbf318b62f7c6538126925b24b42a5854d18c124b66138549184121261fc8d3a8a2b015c65744698a2a3d021f5c46907d624b241ccc7701bd20d608c81748fff03e47fc47c18c0e396a3d4c7a9095e130442447a9906a12d441c477f88b212bc23b46e78dce18d43ff40db8f52036a0d0c091012613d42d440db997a1b9c04880290036024c09a81a10f821b9c30c8093197a024400d8029026a06843bf80da998713b48344c79803600ac63c4cbd867622b263cc2cb041d31de06b809701263bd2615c26504c636ca588c59f1d912a9e2f985f70ac12a8604d83f094a7184c09e90c693eb165483648598b3a216244dc89b13ea31d41308c7893eb098c1328cc493af08bc2b3495584c2343249dcd070a5e3442498c4e509c1232e244814a9167025404988a8915b025404982f511530c6c18a48a78db60bfa44dcc771986099c66a488f8b3614f2444c63d0c76294a443c63513d107e67b981f8910318fc503487f8852400241dc6351445134e31a891888e315bc48742c39ac6282c2b98a0e824f049c161847308e204942698635024e0b0c2398471024a134c26084c5120a236c221879889a717fc47c84d30a122a8441d863f122d20ee62a85fd0bce17fc2f5843919521fcc70f44d39206432c22185fd0bfe10f41c58c5488e320ec2388c2b140e110c65e4471907613142648471114d049e2ff850b0bfe134c09388ef0bfe18d44764127824e047c0ae815f1f1a355c3adc1d517391d5e31a8aaa89a7110c2ff8cfc8997075428b447189a622b2093c8890bfe17f43d782c3024e11cc23884cb0eb604a444a87571102181c16d8ccb111e146c78985308eb7132c41d887f115a1d6c269c8b5088618ec45944cb89920494091892a824f17fc16185ed0c42132c09388a9139e054c0ae8bf9180e0cec8148313189a27fc19489d6899717fc443815302ba17fc49885ed0c422fe4603902906760c4c6268957065224ea093c9550bfe17f43d782c30242226c09388cb0996238c5d883cb18aa0e2c21e8b10824f0b0c2ff85fd0f5e2554090812711360eec5d8807d0caa1c7431e84d29297084411c489b8bfe188430e8237046a305c0fd889b0516355c2028439162122262ff8889154e13244a5812113e932d60ee8291042d0fee1fd8392995b0f64655c0f5080640d2654c3d318a931fe30e85d696b704a44a14aa7940217fc58a812912b523464b08129164120f665a85e70bd6416c06f47bf8bfe20f42fe8e2303f62cac63f8b5e858732b45ad861911a232d42fe85ff0c3a1efc55383c3079e0f245918435089210f41c58c4f174e0214010900d195632a416180de995f17f42ff8f9485870b0c2eb4cab8c3e39d2553c5ff155237544f34aa38bfa17fc66348d18bfa32ac55184c50992235c2bc88d0954717f42ff8aa309a215f44724aa38bfa17fc5518579154d32ae2fe85ff195632bc663cb2b167615ec5544caf824a30aa655c5fd1216245c2bd88d8985722d426389e696b732b42fe8ccb05b22d6c6158caf195530ae2fe85ff19652d6e5ad828d19960b642f686210c3a110c16185d705560ac41578311199a30ac6238cc7098604945034c47920618e448d4c2b983a30ac0f08c4507a63b3c6238ba502be00ec8094ccd8bfe11cc2854cc78bfe290c59f832914f90b662fe82d90992331c2218ccd120e33762b98908998f132426088ff0ade23f216cc5fd0bfe331c2218cdb0ade0b6458c4cdb9636133c4734caf995e28442b68a2099af22d40fd890a92ab17fc4fe88ed0242255247fc4c1099223fa667c955024a24aa666ccc70af215bc6664b5b96b6047c30f86210bfe) (ReplayFast.packedGroup 6 0x8a468e82af1a12138c1558d0b03c2077c6d9821689c7032c1148d1d0226340c1588d0f0556342c17d81b90202138c3514319819608a468e82af1a120aac68581e10562343c0898d0303be151c3788689042d08a606582291a1a0a7c1508d0b1a121acc35183190a8e320a18cc6b30d46032c1148d0d0542342414f8d0b03c233bc06582291a1a0a8468481131a060a8c687829f1a160bec08a831901ba00c41dc8ef31a32346c318854b151d1ace0898d03019608a468682a31a1e0a7c68582fb03720404271c68302d908a62718d09045231cc03181131a06032c5eb81b90116077c11086b30cd61b1c5eb871f92aa346a114c1131a06032c2718d09055a343c1538d0b05f62f5c35782291a0d138e5eb81b90226340c04584e31a32105c38f8c731be62f5c49d4d3997ae153c49dd02d1bcd1c7e0dc84ff0d0f1ba468d44ff9ad6346a271c4e3082a344c24e814c89c7019c5eb81b90226340c04581df0cd61b1c2718d0f09fe31cc0ff8d050f66157e2e38d1a89ff06e403381131a06022c0ef8f450196037401884ff1a2634946c944ff893a0ee41d985470776198a271cbd7038f071c68d41b98196037406881131a06077c01180290176031c0dc81ad036e34646828d0f1dba07fc1568d1d18e634241168d1307873494060422d8842346a065c0230052138c06f8df50786344c2af8d1d0052008c01880cb082e346424e8feb1d7a2042065c1131a0606b41168d0900ce044c681808b03be00a401184e301be0384065868709fe343c08085bf86660be40b643c38abe3474014802309c6037c070822d1a12044c68181df0a9e10541e1455f8052008c27180df09fe343c08b811500622ed476185bf0a8e405c689855f1a2a11041f2455f8052008c27180df01c208b468481131a06077c20683c39ade0f0c85844e38226045c20e841909c513fe27f86870226340c1938115005e157c378c1b702020bec0b6442587ca13a426e439f884a0e7a362c49d073d13fe0188115022e13fc32a81131a0606dc04581df045a34240338649019600a4011840b01be1bc468c86c50d4e0c9c0178fad1a1a0af42e285c10a8e320c2af46f1976a104c68990171bfe34e2324c023005203847ae44ff845a342401180291a3a192407080df0836107420c8d131a3234546ce84fe8abf157c68544ffa17a24ec27f46499a3a044c68181b7045a3424033808b03be192435980cb1e8a1c7c7a1814d09121bc4689854f1b4342a41d346f18912127427f8d188d6704540898417082a104468c8d131a2a3bcc85a46498a8e34740898d03036e0c9c1168d09022a077c017855f1a16078417d86490496162c68a8ced022a044c01880230052102c20b841507ca3464689842d1de63faa324c1010d661a1c0b6455f84ba368412b422d822e04540178bb5044608b468985578aae157c2fd422d976a045c08a802f0446155468e85470226340c0ef8649045a31cc20a8101005e106420e8d151a32346c1a783c70742368c3788d0b0d061f9c17c825c845b347420a8069072e022c0ff822d1a0a343468d81ad01da19ac719c6c712a91926011802901be38cc014802301be03845da8117022a00bc11185551a3a10542a381131a06022c0ef8e5b1a4a192272dc0290046037c6b7c1ad1be921fe6d28140904b03f407c8d0518e605541e3807e85ab008c01480f91f5d077e72d81df1a3a0a54686887f1a35077e20f8e5b051a008c014802f01be35bc12e8d0b051e343416a81df10490b5616a85bc9adf00a414680231cb600c400e8bb51ade11b42e185558aaa3e7272dc0231a120a5e14d8d1d083e0a5a212c4252171390e19d8d049c730a947ae407981d2058403c4e378d563c8437c864f0742002403e422d845a15a2714c0f9010905161788145043136be0ff8d0502ae345a6b5c29b1841321e8508c7297af03b40758d0503fe31ca4aac2951e9524ee38f86f4874b12441d246e9879e345a2d8cc731a1e0a4c07482271a0e321c12f82611a1607ac12b442180e2036c06f9095051a0ab41518d0b1a1234340f08bd7042e03ac35586e90b62162c2108d14873f10a41dc4305878e032405e828d00de036c1a7893b0a8e3ae411183051a1600bc683828f007a343403d864f0dde0e7c244814b1a02124407f8edd1a3124ee05e8dab007a089c683487f81b602f414680ff1f421d4420f84191a26347468a8549045a31cc1128daf1a0d20961128d068f0b0abc21485bc8e7734441a48d6a86e70abc43f41ff845e345c39d8d091a36036c07b806b1d9e34441e4841f03fe344c1a487851a1642541558d0f2062400468c8d0108260bc41b947859a12346c0ff8d130a9a1cec7678d110792036c0358aa50562343c4128c831a021aac37c878509120532412c2f11f4a1aac37c848f0f0907fe1ea8d090e76209468581e11a363b3c07b90af010a341c49d8021006e34e42a38c830d461a7c0ff823712a91cee7678d1b1a1234746888e291a2e0f2411a873a9c53346c2e38da7846e343239dcd0712761cea412c42901ee01ac04a882497af036c2a6854b1a263f5468e421b837601941788bd71e8a3d4c352801104352f5e005800d1c512a7e04681e11b4d16be14682a10546342468781e105e2086c33c8bd6897f347420a84170822344c68c8d151a2e0eb469d90890a0227dc2d78a9f15a6))) (q (q (ReplayFast.packedGroup 6 0x3c420dcc22b1a1904762a382228237046c68480671a0206f408c8d130922077c1158d0d17ae08bc113811d18e6341c01e807b0cb20c647c586f90a8e387208ec22f1aa9046e08d8d0d0232344c0dc8d1d0a9e047408c8d1300ce3404080829f0546342c68782f104523f9208ec0671a02071c16a811c838f046468981b91a3a153c0338d01037a12440ef800e8373046c68680671a0206f408c8d130922077c08082a50c92050c7a981b905e20cf46824143815e340c017808d0286342a0dcc11b1a1a0a9432480671a0206f408c8d130922077c08086f302aa08dc639411b80ce34040de81191a26124408d8c7303fe34146468d1a82db153c007411b97ae019c68081bd0232344c24880af1a06077c017800f0a9e347408d808d1a160aac0a1c17304b9046e0338d0103be06f408c8d130922040485086f2801f40e400783a6815f046468980671a0201940ef808b036a046c68480af1a1a06e45eb85470286346424884130cda1be46d041438286343c01480230372046c0338167162e0464689816d081a345442e856682db050c68780af1a1a05b45eb80671a0206d4045806503be040433286830b7d050e0578d0d023634240338d0105e2050a057c0af1a3a008c01482a51f3202bc20f8d1c837302bc68e841f015e34740b68029004634dc06f414382da2f5c08d8d090286019c68080230052102c06f80f901fa31cc3a58d0482db02bc68e811b1a12019c68081b503be040415882ab1a1e342c17d81b902d902be08d8d0900ce34040da81191a26077c2a78415015e0e7c6868bd7038e0bc433d8d0e873f02bc08c8d13023634242a780671a020a7c6858da50b5d02be08c8d13023634242a780671a0202bc5eb811d1a1a0b561788e26815f04646898415023634242a780671a0206d4045806503be19ac3368f0f0df2071c16a8d0d1a7202bc6398015000e0e9c09e8f0885ab019c680811b1a1204646898415036a077c04580650cd63c3c2a782311b3e341a0e3c1191a2610540338d01036a077c045811b1a12153c795411d8232344c0338d010202008c01480e101be107420c8d190ffa345208dc02f023604745eb8d0d0542088a08ec11b038e019c68081b50116046468981df023a34741178d1b18e615247c2411d823600bc08e41c78232344c01784151a3a047615782228237059c03381190236059c08e82ad038e019c68081b50232344c08080230052107c5528d1b01be341441280f90c9e31cc339815510fd071e08c80670c92046a08ec11d1a35050e08c8d1300ce340404581b50202077c6d28f52823b059c08c80671a02008c014811b055e047420580df01fa03fc07c8d051a1a31cc0a0c1550b610476033811902ce046c15786490a8e019c68081b50116046468981df045e3e14639411b962e2a9c2b085f5023904660338d0100ca077c5da839f0cf20504684855d1a3a346c08c8d03011606d408d866b0d8e08ac4aa8d0c82370e7c0a08d090442008c01480e11f5d046608c811b0aad05060a180671a020bc40a08d0f035e390a0a0c0671a02050c1788d0f02820ce4686414180ce34040a182f11a1e0b546398679073e151c0ef810100622f5c0e38429067634140aa82cd1dc2050424483b307761f1c33141c797ae19e40338d0102860bc468781c71a3919ee15182a91a1a342c5eb8cec85ab050c0338d010d0e019c68081ff1a0a06bc33c839f05aa151c1518221055234346848d0b17ae2a7a33cc67918e6050c0338d010cf61a1e68782f10d0b08bc684467b8cf231cc205839f0062008c01480f901be0ac425f8ecc8cf3019c8508679017e1a1c03f46798062102c08080c700ce34043278673028212241d981431a2e346c2468d190c62343433c84450a0d19e632b86c70c9e3c8405f840b073e19e4684855d12aa347233cc39f0a8e050c0338d0100460bc46418d0f212a342a318c0671a02008c0148630873f019c68081010062106c1dc83b509120f5463990a1073e031c05f81411e32138a1cfc03108360ed41ea8c7307a6344401f806721420eec1dc84891a0204041cf8d19037a0504770865500f90e7e20d814300ce34040118029073e3434318cff701fe343c7d082f11a110e7e018841b076a0f546398d1b00ce3404011802917ae0e7c0d781bb1a0a343c07e8edd084234721cfc03108360ed41dd83b90912019c68081df02020e7c0a086f31dc2000c81b439f80ce428218cc1df1d72342c0468f8a842b0c646804143883600741cf81431c5231ca0a1c2151a1a2f5c018839f0766019c68b90a102863b8432a8fe71a350e7e03383bb073e3b8432a83d518e6085468690a117ae01fa271c3d32142346c79d8d10873f019c6808031176a138c687839f018e06bc0da8d051a0607fc08c811b18e6050c1dc901701fa08b468e414380ce340408084892142050a1cfc0671a0204041cf44e380ce340408081bb073f04fc18ccdaf190d08560338d01020200c410a82a505420a8c14f8d1d1a12343c68583191a36152c3bc8f0f07aa19ec63990a1203d0c661d983b50912151c43482298cf21de210ac0290ea10786850807e83731a1435281e101970bc410a406783be040401881131a06022c06581b90452347415282b105560abc6868d0f1a1634245eb82fb00ce0c642718d130d8a34641cf8d150fce103c78f44e38196) (ReplayFast.packedGroup 6 0x2f5c0a08c731a36171c0378d071e9e051c2c586c31a2a3d5c60a86a91a2101be00981911a3601bc0a08c73055e34745eb8221072a344c4aa83c70d8e357a037c1e3002605046398191054e342c1578d1d01ba035403780231a2a162c08c86a91a22017401a83531a260f1c2a48221159506460d681911a2506b6037841b04b2037a0c8c14118e634940378d1b00262f5c0a08c7301b6037c20f8d1d1c66357a0a3c28f0571004e0098d0c8287349432140138026346a09fce251a09004e06d8013027e342403781430836344c2a48146827f004c06d854b0a9a347468982a50509004e09f8339028231cc0378d0900da004c6878299017504fe0c88d1d01b6050463981ad1a1206f479980df1a1604fc6418f210c9e07740a086e918e506b606d814118e6008c7d081ff1a26089468381ad03bd07fe15080db0ea1077e0a08c73007a36ac20c8d1483bb01fc0a290a0837b0a6c06d814118e6037420581bd038e1d4468941c7878e190a0dec14118e6008c0d6cf5b0025064606d8064828305046d3414780ca34720a0c2351a36050468e80db00d603e40a3841b01be341c3428d1b0b8e0a345eb81ff1a0a152c0ee82171dda1a9413086c31a161ecc1548d0e8283346c06d806b01f2051c20d80df17ae0ad401182af05560ac46848d0b1a1e08d46838f890d5e0504121414781f2346c06d81ff1a0a01ac68981470322347420f80df055e0aac1588d091a16343c64186a50d861b046f341919a26346c2e382351d9e1cea0a3c0f91a36036c035854d0a92342468e82af1eb9050e07f8fa0817b381468540bb9a0206ec6b1401381b62f5c6868073027e1d446898d011b4a428468080db17ae3434039813f0ea2344c1e380bf017602f40a18d191f5a01bc684854d00261bdc1d04143a142340406d8bd71a1a01cc09f87511a260f1c05f814702860e94037854d1a11051e1e386f50df23b8432c8279000a01f209fcc7317ae343405f8023054a0a8414f8d1d1a12342c2a58c830d561be409f8d13078e1f6471b84890296428209fcc73027e05160118f5a827f34048508bd71a1a0a8468482a31a1e0bc41528d1d0a960a7c6858c831e42193c3538ee10176051409f8489000a01f41dd83cd06a234420a1c0e101b62f5c6868e391a3a1d4406f8d130832046c1a78d1482370f1c848411980de195c36380db01be3e841578d0d1a3a04065eb8954815f346c06d83d31a2231cc03180710046342414b80af1a2a040468e80651a1a1aa43278f210236343c08c8d050cc2342c7d2814185e2388a08ccbd700c6008c0d881191ac6346424e814a8237346c06d807100ca34345eb841b05622a9406f8ebd1a0a111c08c8d191fbe0eb44084119836642da080c0af1a2a01c46848c7307a6344468d80db0776106c208810101be038407e84ff1a0a06bc0d68cf31a01040668d8d090a9610441a58c7301a2108468781011a160a7c6868bd709fe06ec67a8d008203320c35186ff0ec502be68483d31a2202bc68e810102320b0468641199a3631cc5eb86a91c66195a080cd1b01b601c408040af86b601c468d80db015e04062168d3a815f31cc68d83d31a22036c03880651a1a1aa43278f211eae2f5c15882ab1a1e342c0468c831f4a151c1788d010d8a34644188c73017e031c0648d1b01b6008c20b8d1d015e089c68481010562343c7ad8d628203346c06d8071082e347405f83d31a2200fc1dd807b0caa1a6c0638d17154a34140b0850d039902be0388065083608e4157855d1961019607f8e3880533414639815500ca00a46868e27017e031c0378067a19e3422032c25900ca0a947d640298052055405f80c7004601bc0388d091a261d2c20680411a1e345403f865509b20ccc34d90931a060be471a850900cd01966828c731a1a019468480af18e600a40a040af9a0a31cc0328d09081600a45da80af0a0e040426c8d15081a344c2ae849b0445040601490931a063f7403340af9a0a31cc0aa813b1d7a40fc68b8fdf0aba156c68990c3091e233423284a480cb00a40aa80bf018e0324011874b1a1e0ccc17c80652126340c0338509207e38d47ef869b0a8e0b32033c0c70816141c24482ef0e99019620580df176a0c3426c8d15081a344c0328507092e405c69b4065a07e3f7c26b901680530abc1588d090e96343a011c1191a2602bc6818023082610340e38d18804702bc68180671a02077c08080230052046c68c825d028e019468e81430856037c07e8fb501f234146868c7302aa0642007cdb3001d019608c8d1300ca34242a7811b1a32051c0de825d00ce34040ef80230052003c0d790311a09051e12e80651a12046c68c80af1a06019c68081df0202136468a808f028e08a468e82b11a1e06ec7cb4229828e02bc681811b1a32136468a825d00ca342408c8d1300ce34040ef854f04360f7c687858b0552342a0a3c0dd04ba046c68c80671a02040405d8bd71a1a18c4152829f028e347468586750dfe0b52032c11b1a3208a41538d0b055e347404681df054234345eb80671a0201941568d0f037619b438082d5815e340c08c8d1309b21d7468a425d8232344c0338da51a0108a608d8d19037a046468980671a02008c0149031083a341406f81af01f231cc0aa8da5023634640578d0300ce34040ef81010de6023c0e3c4d91a2906f6011802901c2)) (q (ReplayFast.packedGroup 6 0x4661b685308203149c3e440fb875a1c62067c031004204c2057c275015e13242678b0a818323fc66d40bd812e108c06f40bb92f2048451040af84ea2d1413a84c3162901c6038890311da12ac47c407180e223c4471407189821e9a037c5fd1f6d01b6191831b02e9019e22e8a14805304a46e1847a804f09043f5402399ee0c8c3bb40158afa14da009c31f0bfe4052006c59d0412435a005c17f193100261918344800f0fe43f19076800b116c3dc849315ad000e001800b1a12001468782930371001600482d1001634240a28d01028231cc0038d0502aa000c064800901c2343414a828f000a34746858d131a363ae418285471a2a3d246c8400b800600240678296800b000c1478d0b052a34741488ebf1a11000e00480fd000605040058d151a0a004c68981451a0231cc00a8d09000a193c3398f21015e3b7c1ca84890a8e37943a6400b828a34040a08411081e002a002cd05002a34240a28d01028231cc0aa80090006004c68980e100ee003427180051a223b441a8854709120b34770874c802b0514680814118e6055400a8d0d0006004c689800901c2008c68381e30d7a346c68e81011a2e1b0c1e78fca80470514680814118e6055400a8d0d001203847bf80bd0cae1b1c00a8d0d0006004c689800901c23afc38f8d1c8027051468080090282105420980fd001734740148d188007004c0338002800f03f400440038016000c6848007002a343400480e1028231cc0318f09006e00fc01e80231a21001e046808b1a16340c1878bba800705140a08c732142002c0a28d01001203840138d0d0006195432b833b0d361b1c68282bd035e3ef2001c00901c20504639807700ce000c00340678012051468081af1be9001e0138d0d028a340400480e101a6050463980630e463d1478485db0c9e1a94003848900fe085c1dd839d0a8e0edc68940278672002a00ac0ff0011002e0a28d01001203840a08c731a1e06ec0058d0d01f634140aa80670372002e00480e1028231cc03181451a02343c0dd800b1e8a19dc3918695004e34241788014804f05146808d0f0376050463980630012038400587230c9e00346888027006e00f4011cd0703c6002406880cf019a050463980230446151c01a8e4d06a6345468987711a35009e0a28d011a1e06ec0a08c7300c60024070800b0046009c784400d828231cc01f806c8017343c0a28d01000600340058d0700da193c79080cb044e3422036c00901c20504639802300ee009e07e813e801700246878df5028231cc0458d03011e34540058003028a34040dd800901c2008c0aa90211efe05dc327865502ea136437286730d360be468c874d1c6a13ec1974015828a34040dd800901c205046398063004603f407f8d051a1a3c9c1968d031bc6332a009c1450429003e1a983b28013003c0048d1300e2004c00a8d09052205046398bd700c6106c0138d1b01b6037c1558d0b011a01b47a28ced1eae151c3548ed11a2101b601380091a2601c420d8d1b01b6037c158806c804f346c0138d151a3a0024689841b001e004c00a8d09052205046398bd700c610843c1806d9a1e106c0dd81bf0362340468c8d05093a3752013cd1d001e00246898013002a3424148814118e62f5c0138d0f00da42d41ca83bb1a3602ec610849d037e3462036c0150012344c0098d1d004e343c6848291028231cc5eb80230a8e01b41d6814b017501b600a80091a26004c68e80271a1e003c6848291028231cc5eb8edf0912086c680849d1a2e34640df8d1b079e3082013c0091a26106c0078141045a31ca007c0091a2601c400980151a120a440a08c7317ae102c0a280bb2142343c84a8d0b001e009c68e8ed11a2200fc03b864f1a363c842a58c82804f00246898071001e34742088d150816004c00a8d0905222f5c0a08c73028a02ec68790951a16151c25f8c831dbe3c8432784e2801f003c68c8013002a34241488bd7028231cc0a280bb1a1e002468980710615003e00980151a120a445eb814118e6051405d8d0f0012344c0388417081e347468a82b11e690026011800f018e009c4658008801f00546848db300260a440a08c7317ae050a004c02700da003c20680091a29003e00980151a120a445eb800e801305046398f351a4a004c00a8d09052205046398bd70182347468d82ab0a9a342c64186ab1e421be432783a300124122013c397002600546848291028231cc5eb8d01004e151c0378d1d1a36107c06d83c7038e104c68c80290a26369408c8d0f1dba141c86a877282330bc410c86a71e423b843278869000a4122037c14118e6004c00a8d0905222f5c1e140279a02004c00a8d09052205046398bd700c6009c68e854f082a05b44318f0d1e561c8c003813d0e29009e6808013002a3424148814118e62f5c68d854d078e218c3c787710eda345468c8029004e342c6418f210c9e0782013c6610efa009c40d84391c2d00560c8801300de0abc68e855f051a0abc68e82a71a160ab4687811917ae06b400a86bf218100560468bd7028231cc03186ad0dd61bf439185b3037e06dc1958d191a06092c26c80150ec634520d6c2af1a3a0a9c685814118e62f5c20a8d1307a6346c68886a90cae1b1c8604119828231cc5eb83bb0b16345460a8d11007e01ec32b86c70abe4302037c191054e342c1578d1d0026) (ReplayFast.packedGroup 6 0xccc1589010813b18d404e416388ba0a8c3db409d90360f844118a7310723dc44a2809d0d1a058c55a468d897a236a04ec945013a058e3db882b0926047c431868d058a1e744f4409d928a2ad40c8906f16da236c08f8f0b00b6217409e867f02c6027421e80b71a55218e0c0809d0309217636587ad13d120e67b88aab159220e442ac4c911b520e64a28aab13d200a41b68831887a2a722ddc5010b7520ae0b38f4c9047208c412c6351ee1208e1f08823103618d45398ac9104a0c9c16f832309e22b5446d81d513d21ba455a87b70926047c1b1887705fa2672374c2df027a202486486d7023e1ba2411c3e1103618d4411482784760e7a411ca731556236c4118327104b0b4c40e482385be27a474c8125156a0ba47a686c902ce229a40ec1d500110f8685583e0903718d451a48058c6a2b22293c5271c2d07c60f8825a8dd70b9c367873f0dd640423fec3db07d91fe628e86df0dc21ca435c873f0a6a1f0c1f4859285ab0f6c16a47e786c636523f1c5ff1df51f6617e8086896f18f455c424b838a12dc12547c98a32163a3e3c0cf0fad1ee6068901a8f4f05a43d38e4502b237a23d3c16919711e6e16e8e4e8f1f29c43be8f508f170bbc1a24785943e392a3c1cf83071d1df64f381fb13351de6168876c860b075c06f404180820c12318c0410c6111b6020846c849b0104126449b8082126a05ec041017906e602081b8873701041cd421980820862032c04100c91dde0208fd08ee7010482a4771808220e23b6c0411f551dae020888c867f010419f4661808219823b1c04115590afe02082be8ebb0104552474d80823c7209fc041027d1d2e02090668e77010472644078082101a38fc0411d591c6e0208b70885b010421647198082425238ac041207d1c0602090308dff010476e41d38082074a06fc04101bd1bf60208ebc806b010401a46f780823aea37ac30907491bce15483a48de31c4c3bf46eb8b462c9a35dc6bb13f51ba636e902f03491b1631e8a308d7f04547ad46bd8c7a2ada359c0b70fa2014c24245d195521744563454b96b62aa214bc2970a950de61bc82788d5f02c40ca81311fa604ca1a4c3491e711aae2cb85da8233132409181188d4f026c137404180821a9c31a882310de1a9c31e844310a91a9e715881d088621ba352c4e7090d1a8e44d8d6902b20772254c50109511a5650e82e88d130c9405686878b3e0a2a342c1d11d491a0e02d8e208cf718d4542452582461dfa126c5fd0a4a0932182c5ff1d5611f418246798c6a201233bc4651dbd19d631a89228cdf026c001466d936e18d44dc466b8c6a2b5a1efc31d062102be30283de80e302bc03846658c6e2dfa331c6350c762c1a236c46d08d600d232cc3210689193672b8e510a9e391a324c4d1097223da321c4af1cfd18c604a882680030a4407580011031180654c8ae106d22bd22edc5ff1fb516fe18d8310803300641ae44bf897e3b6a035c06b009a32722ddc465094516ce0018dc104c637122d8c97d0c6e25e22d7cb550c6e2d622d3cc2b000516965c68b950ada2e0a2afcb3f09862dca2abc9bf138e15b44dd4555807603a40ad8076852f12244678abd096e236214ac297052904661b6876b0231152e46788f9156613345a24527819e20aa27dc62509f505ae2b8851b02d513fe50a85f5200513ee16585d7064a18940e7c209039e21ca271c0a11e6e1932102c2090596381c2eb81cf840a32ac0e744d982ae3212265c3eb194e255c09089fe897f3adc86a449b8402081c01a44979dee04da1dac55d076a110c2e0449388ba420a247c32719c5119e2338ccf024604844fe446791da225409488b488b706243db40bb8176245a21dcb6f09862cea210d00b05d510561b2802883133d34280818882eb05d427043fd8c7e2c121efc6070c0229321eec63916b10f0e052861314dd032e14c80ca876f03ac03f43a789ca425a0b7c02f02dd01861918060874b14ac1fe43a3881a0f72080c61502010e862ae8784873f0b3c7df4277807209da1cbc61520e50dfe20c90608633166418c435d89ce414a058c19501610d4622e887c867b13b4243432d86423fc20b7c01d02dd0cae0758daa82a7054c65f4319864223a2187c59d1a910c362758b3486170d4c1ae8484860b016478141b5836a1c6a17ec599193d0bbe193880885cb1ae413742d582ce1382166c2df10110ae627884ca8553167c82842a393be420a150c5991dd10a7e2ff90848537167419082c715890a5e14b8b890b5a2e3a14bc5a70b562e1214acb8d172a16945c941cf85160a0418e81ce850b16641048e0b0cd2352213cc4f3090107760ee8caf1a450976252810b1c3d096609e82f6849704f40b64223855a088a121c45d20ca120402d838f00620d4c70f422d8652265a114c1fb0e4e1b2c3cd853284370d8c08f88768433074c00441ed8ab615540f682e4842b13ac2d482b103ff05c419941e388563b0a0f0c37f0f15077e02d8ce70721077604c8caf1be2099c6fd41c781e202d20dec129032d0416082866e8377069c02981a48373044423341af8b1e386417e41ad8cd23b0c18841918642166448e40b181e2014c058416d8242058c21d879c828b18f45794005800a16ec0a2857d0aee2dd20a2c5bb16fe14ac2dd8a468287165c76041418b32081c474413f963a283482a87f91b7d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd21b7c5770afe28a4520893514c20b74094843d1c7e28e2164c825002e15dc5538017059207b42bb857f002e07a441142c98aee005c164834d8c7a280a164c01703da15dc2bf82c9104642642d1863d16362d8c54089b312ba090401481290f3a0d8c3678fd70e7e1f22164c63d149d07b631e82c8802f005c00681ec81e303c414341ed802e0e340f6823fa156166404e831d053e209200bc38d002e42aa11ec4e1023e059c0c2422592ae41ba00bc017044a116a0e1c831132e41ba084c7b7019e233200bc38d013a005c1d28804802f0e3422d81ed013a2b9c40d85ff09da20fc2e28635009e2b244a2899d104221fc56a8a9d05b639240fd851d0136236c17186cf0da21f04366812106de0d3435c8691021239c40c3826f047a08fc0e182bd0d8e005a22dc825071b0e340068868871b18640f6883508b60e3447f85ff09da20fc2d084970a421d246788e4b0a0617cc282445b871a15fc31a8a2303da15fc1c6883511fe125c2be8f77134e116c31a81d5064613b46698a95123227245ab8241027a1ba419380091b120b4477e90d7101a40a46fe445b89da116a526c0f313b70ccc40e49a78afe0e3449dc63514d9125e0f6857f071a20d447f8635194229b44bd89c9160e026c24b8918923b026c6ae48ff83da21a4437c52115ad21a61c6886e906b0e3467b46eb915e261c4ed802714450e36375838d0b3240442da844911c10e361c6800d0dd520c60b9846c8dd720c437582259c1607b42ca8a05106a08942db8a4d123920d62ff859509da20fc22d48318dd607b42ca883106362472418c6eb1c1607b42908ad7140a165441882250b6a2a92418c1e903da14845028615127634a422e84e709c220d447f43af8f6e23341d7825c8dd720c419181ed09ea18d42be838d03aa21fc52f886905a60b6c21e881d064e1bac5a788090dd21b5c54586cb05d2047c70d48318c6a15f40f6838d10fe25ac52f843d124621a424bc6cd02ce11b6276845f078213842818526871b15f433c41ed83da0e3467e446982ce02642d443eb8266000a1c6c61907190e5e7588f8c871b07b4855838d03ee07b441885210afe328431a8397157a24621cbc36306ca223c583438d83da42ac41881ed0afe38341b18ca10c6a29b416d8d61024a2462112c5d7044a0e320f6c1ed0eae18640f688311c1628140fb836303d218d44a281bd13d10e36872856883db0fac4188e0b140a01740f485950bfa07b441f90990b6a0ffc234838d1dee125c76782271eb60e5c0558635192223ba0f6c831140a305484c85b71c1616545068a0500ba036c0f485fd08da269c77b81ed155d0fae418800d098a20c47058a0503d216542fe8abf107e426416985b50b6e32ac1ff846920863bdc24b82351eb618d41f58c910b66229255fc831140a07a42ca8c15157e10f477b835715f713940ba4abf90622814262836303d2295a557d0990b6e382c502805d134e3bdc0ba8627071a0d4c2b485b50b6e174c2348f7a94af18d431e875913a600a4542487d8c6a18f452b46f1955e04a437886d090df15f42bf8f76906320c431a886f10fe21a42648125157e036c2bc857d15b240442da85b70c7a238c43e48318c6a21bc43f861910d204944188abf94be2b2416d857f0c7a0ba45c08b610da21c4c7b4843d06ca2bea418c869024a18642bc857d15b22b544ce81fb0c7a3a744188abe9617134426288e495d3075404349a781b623ca4ccc9990aee269a32cc2bf03ae196256bc387111d2b461c084ed158927964f285731b0d27964f28577142d2b1606d8541158a1202565d0830a822b16230846315712af609284c9032d24062ce8ee891d7240458f84cf11d52ae6105820300691a3680e83a707c915062a085450bea1a3206ec0d101ba114255bc4e720112ab626084af15d12a9e2628dbc954b141c771835c841b08341434a1583a60d1247ac38720fe285225fc523097d23ce220842f01bd1f163e288f31619239e47a8b0f097a239a47ac4c9095e23d2164c57d05912a7e0e9823891fb23f426088e495330dd438f4a7389ca18a2538c6351461293606d862520d6107c4714a478cf215bc51ac6350c7a2da2518cac90aee2de250ec63515a1277e1e0842312ad26de0928a12932f1fb409849818d4a3f0c1e0495788be139c46a493b8b6a0ec42b048e181b6074c47080de924725ac4de809b15f523fe2ff845f0bf523c6219844701bd23a626d861f0bf507ce0f98b1891c7112406f47ed8fda120a466c351071e124a465cecf0471229e02e8dce911b134455a487f93d215f4509487d96c215f455f486f955615f45964869921a15f446d485d90ba2d1c26788fa90bb12d4674476388be1d8a41cc6351715208e31e8b648f8b12f425788e48f1f17d42b1477d8c763dda3b1c5ff1302079a23bc63512d5108622c8129084211da375c61504851a3631184808a97101c3b142a387c2027456d8a3305461f1453882df15b60ca43068ac70a9613b40c8845b11b2266c559813d13ce431c724454b92860b7c1948aa913ce152c346899b0efa0bac36486db1fda0904569468d89ca0c842cc86290bd6279c16f832920fa1b2436d8f5f1fda059c11d84e1073e0f6c0fb86eb15a50a8e04e8adb0f8a0f8404e8ac715b629c44f381d509e20c8c519832905461e3c0b385a903763b1a151c1d51a6a) (ReplayFast.packedGroup 6 0x4a404d86d10d221c4c0c2877f02ce3d345ab41bd8c7606f40118017094310dc67b41bd837a17fc19f80230f02168431a8619194233dc66989c9170225ec58384ed107e07ec04d8a951a9a09047698d5c837b008c19f8017037a10dc20a41bd8c6a18646508cfd13922e044bd8b0706da07ec0de433f894218ec0118017082a12bc19082c7067e18d425bc8390ade2e0219fc431088a036c1d6833f191e144c1a284070d2e3ca42b444af8c76008c30c8321058e328449d82db0c6a2d5c4bd8919027a1eb40b686c903821b543c544a1a00e32ac42c4415804633da1c2cb29095e2d2a1a6c6050c0e292219fc5f10bea3632187c0db0be214a437b4163875a0cfa011c02302c60c9400b830f088e0d32187c2cb0b3200341048873061e3ae41eb8238869b005c2218a47004616641a64141864a02a40a04163802e111c00b8433002e008c221859906420d340b141f3849e037a0b1c0db070a404209fcb4103e5008e00b8443002e058c20a859501b6008c09f816f806205ba011c163082a17f427b8022892f22f42648a3e882b005c2218414818303042b7845a88db34ec60a83d882c7005c2218162832f2cb4264890c82c7058c00b8415032e0e0406d8ac50c4e111c84c8433070b3b0c1c24163832e18d40b1846c88ef05cc747446d826618f451a875913a6142c57989b9111615bc04d86790006220c4fa445b99c223f220ac197148d0e160ec8a1486ef34ec2504197802e110c0cb42c989ea0dba0cbc0170592065c27a836f201e18d404384f50c7a21f43ac867904a22a144dc81fb0a3a09040f787c102ce115c3d583c086df18541d6845d04ba419212dc5691a76096a164c2c90886005a164c197010e058c16480db047e16541a6c8e10b6a41aa164c6350c7a1d64285867915e626e448281fb06da2af212dc4db0be21e3a11fc0d101a607441998218847b177c29a4197832e382c00b8a0506ee0e141b180db0866403c22390990b6e110c821823d0c32295c285423d8636152a0cbc1971586005a0cbc197002e110c4e941cf8c7a24ca0cbc23f05b6065c0b18017088618d431e867904a22bcc4dc851d013607ec72487c105c61b3c368845706c61ae4383873f0d221f0c0e7858d07b6139c11e86a4847f005c221887c839f162c1f64197832e20b400b4197802e2b0c0cb8163047e073c23b82db0c6a25245288976847f065c23b81fb0ce9073e31a8938832f073c12d81290c7a058c00b86190c6a065c164836d047d0b262218af284b704a400b861905b63584297823f888619e20e7c163039e1864094863514be29a474e8a3c839f18d44ca81fb14bd058e21c801681f7185407d40298a02058a00bc1cf2156005c0e78886802f00a40f480168053096c1c6825b039e08fc014425b839e18d4164825b13390b2631a81cf1289096e12d82c9069a00a40e7836f0c6a026c23681670d9a236a1b7c635039e2a721a6c1cf10490b260e7825b0052005c2ca8fc701b626344978a2f1f4e283404d80b7006a0b2445c81210006043423642c9839e1b1212dc0170b2a23d40144017802e15bc2824017802e28740e7c029002e15f42bb81cf13ca282c0f4857d0aee282c1c68577125215f45058fa7059202dc30c8577130627b404d857d14161654506834d08b6276412d8d5c869b15dc1a642c98aee10f41a641cf8afe073c2bb8017107107b62cd88f4839f0dbc0f6838d039d07b600b81cf059207b42bb84150c6a2e1a20ac017082a18d44b84415887a005c31a89c115fe244c04d87ad08b627d43678a8f03ee1ae46be41ed8aee18d453241cf802e15f4538402983da42ac0f68029039e20941928599002e07a404e8f3f059617b42eb84350359073e0f68029039e0e342cc8017013a0c74165843d0bae34dc21a8669041b083414141cf805216640f68017096e15bc16581cf0d7907b601480170afa15fc2bb81ed16ea285c5308b310bfa167410482db098a15141b18823040a39bc4b64205825235820f6c029002e07b41028599002e0b2c2eb84351d862072102c5990aee15f424b8415040a2c9224bc5990aee15f41028a0a882b166410284c50aee15f452c82db082907b624b81e9002e07b224bc01703da00a41c6c5990409073e0e7901080530e34855801700520e3424b8a1d0ade116c282c01714e1125e412838d8c3215dc2be8029002e0e3450589e508b615dc51a438d802e0e342bf857710710e362bb857d0052005c164838d09e20c7c6a0863516f10e361c682c90aee15f4014801708b62c921c6c2c90aee15f40148017071a0b6c20a845b8b2a17f406d82d306363b5c2248435080e0d1220ac5770afa25940948d61087a0d94300438d926a263c52c81290bfa165441f84ef026628e43c0866e859315dc00b8a34805300a404e8017059222bc4f289e312fe27344ea82410a3e165416f906b0b4606bc19489e8859300a485582c9005207a404e42c9805242ac014875700520b2421e87810c6a26744a28a9d0252026c1f540298c3200a42bb80170c6a286a014c5770afe005c014883906df005c31a81e90afa28c2014c5770afe005c41c801705920dbc2bb857d00522c944cc8a7b129e2cbc84c82411d8a10f45708781123900a631a82db087a0e342ca84351e2e10544b880290de20d9480e8aea882b24f453a81291c7d0e364b28a87082a)) (q (ReplayFast.packedGroup 6 0x14c357488d8e4e2284114888c914327cc50d816b13d122364e0888d1339223e36587ac911b05ac4d048298c6a20a459647358c6a27ca0e1c35f08be139c0e145518c6a132a254c4c509a50df61b685370e5e1b4c409873505d90d7e22f837d06be154425441198a1604644e94841a0763252345c63b1b921a2a35dc6dd0886210448c447586da11d435d452589a23c92264c8a5132a26844d684c9111d048e52f8b2d121a25ac49181970c0e186c3b0870f024614945a7487586da0d9c55548558992142a415c0f9192520a64b584d31425202e2628cfc8dd70ac41a246dd8dba12f425c88da8dbb223447d4697897e3962333c5f50cce1a62324c7910df90f96112906f16da0d541f2459d83aa13c4191880a8a0b18d431d8ca119fa134c4bd44a986be1a9214dc4e5095106260c4829b13ea222214dc189105618ec49d4189831227d467b4189853617f427889010d2e20ac14d859d0572140441481890dd614120c4c2b90a0206242a086488d2f1a5c36e46eb88be1a6442a8f8c8dbb005c41586070c360a6c19181d50b3a20a427887610c761b7437586dd0d961e7408f81a502ce34bc7af9047172209044e44855a17e0344526482b8d7a0a6a34bc29b064a1a5a414c08703aa13c41918171192a06ec83b459d8bfa39ba269c129105221d430d42718c7633f41f08ca1098a09c2202c4e51ce90b9617286ce86bf033c1f2429b86be167466c829b001a0b1c202435f93ea0d7c00b863b1b92330467e82710992134a138c6350c3625ec5368761025209c239ac1291271198e67e84c507c10d7e4fa863b06be150431a83e109a224621afccf70cc6005c31d8dc90c361d84365845f00521504276835f1c1a428c3e8908f10562edc04d86351a5a29b45ab813d12310d7e0148dc90ec21d9439a885512b225ec4a0896d06be25ca42ac6cb0c6a328453687ad0f3d192631d8649156212f446b41f983f23ff2415c987123e26443d688a08f3318d43cc84c91055062627581890a09105620a8855155520ae31d8b3c8233046426485d90d751a2e31d863519fa23d41d7c4c91231048e091868b105606121b7c36f075d23f627284dc91ef0db44d748f58c762cf435d8662908312f45ab40b7908202da477c63b15dd09ee02a827a9187133c46148c589922312255c4ab15e1239e69f8b2a91bb2374525860f14c52376308861316a5235607f844c895712ac576463f92f218fc4b043fd87fa2bc2467cb2106da2bc2466c5c704d122f67988ada91770334042413991aa385c09c84dc8aa315446cb8afa8a830e042a045d18b4a1742425c84b160922e629a90a70a362e12459cb2b09862d7a0dcc0350372042c251489b991636a465d81511bd922662d38db0912f296c2b98a58911f181c35d488b8c06181c31d8a60895f12bc7514853843e08e2398c1dd02a2226a2a8d09f130114ce28d85510e6214ca2d2c5a510a62caa443ccb71675214e1b2836915f116961b3836915c912de25b85a48afb15b448b44b38afa12ca426c13d16a915fe7498e770b163a5a2bec57f0afa2422422c56d137d12de25b85730af22de23d4c7a9108a214c255884c90ff036c47848738c7a2412296c63d0a5921a66ad86350289217631c8b668abf157c48d443b8876245a425c36d167520f631a885c9073124c1a988cc906b26ec2bd89c690633de4251482d8a2e03fc2ea841d089d1f3e3e48f008f173f3c3e7884b0f15208e44c89ab098e228a410c0310721150e24086230a85206e537863914a920164028ac68b83107c2e0474b8e9629aa259c9170af6242a14bc297119e12ca407c4ed1dd11d463a8841f0ad1203672a8cf902aa38423eac05b07211f2e41287ca87eb0fd43eb407781d60af47c080768f9318ec31a89c88f8303440ec47ab81d207323c5c7cf0fa91dfe20e8516899b18dc58444b38efe133425988f88eff240c25d8b448eaf0e1c225474b8c6e29ba3a4c63717251bce1c08aca8de3117c337835509c11ba628c88968d8b148444745df8bbe11e2144c599012a024414446bd888607a2144c289050d1a5e2ce85fd1bc112d656f84b515b914c628e85310d0b3a6c3254675870e1a92337c45f1d4e0f02333c12f025a1dca1d7c61508ba0eba25fc521097d191e27b86f28c0b0c8434243c38c0a0f0a321c6791a95189e034866689f722cc3a5428589f60a121ccc0e9073118061e390e8820b057c082446f91ce11ba2bbc0fd1079152e30382db1e0a186a14fc599053d14a61b48367146e237409e8adc87cb255c1f2813913bd141631d84ae8943016c1c94415898a13444774377919e191c05542cd86520b3200bc63b002d06f616f8ca2804740a41bb4017882a008c49d80170046128428281bd09ea18d4294836f096d14a631a8023123218d40118b57002e10c422281d5064618d421b84f50046036c3f185a1058e203c1938407152a1ba45114505802e06f425084f507022b1214cc299042d128620a81bd0942140415c44a1804633f4011863519422d5c2508a6c84f709ec84544c1969615bc5a8437d96da0df422f83a7044a0dd41f2447188e22422257c6431626132447b44a19d32246224bc4970982133c45d4405880a429219fca5b0ade29820dec023002e12840de833f004633dc5688016867f18ec19f802319ee18d46508cfd139229b44bd8b0720fa) (ReplayFast.packedGroup 6 0x228a296c7890b6114a61c086670a79068e2fe81a2841b154423340f181e2083227bc49b050112b656784ad1665134e09985511bb913362668b04899f110c3324207852a133c14a8b9515b628945ac8b8d167e2a5c5c982070c8a15d422c82dd0a3e1cca267cd1f0c6e271c5aa8a2117122e3c59d8a930a3e090422c82dd20661d4a264c467026616ca0d1c4f7034512f64b58a1302522cb216bc2d7030d12e64ba8129166d12d6599812912dd11d64d58129124111a64408a2088c7000c2d382671b750c2e067830a882b0a4441b44099242048445142ff8d9e1b2435c86db04de11a417f43a5952e18dc549437d908a271a1bcc213025e0e0c34c436b898e3da21a6ca210ada286213bc0551f61096e42e8b8c840f22f45c640a9955a12d2040c2410ff23292016c01b005a0e44204405f8152081c0408383025e017a109ca990ed504ae7b98276815b14b44f0409d802e02b42ff80150256096c04e84011cdd0276056812b042602b412d8493002a17fc0958647086e14ac04e834d06f23faa1a6c4370ffe1e2a12dc015015a04ac19186ab19ed084e22f8212815b02b467b80ad002a04ac2cb84f7064610e47658c6b0c5108a60858e3a815b005409584f7045202b42cf81d506463db466c4229869a04ac11484370cc508a61a68229069a3302114c25b0ec208a43e4434d887a04aa12dc6350c36181c23a8994847f230c4628a78825704ac67b80150f220dac163881d047e096c37e82ad02de2db41ba8ecf093608e211fc36b058e04ac11f834d002a2074198863521560c8c27881d506ee1e4482b863b1232134440643779ef240a40d2436b802a04ac29585a10fc6096a1a6c2b90029096e095868a847f0054095881d1f5227e2095c12b03220054095823f0fb20df211fc01505a620743c8823f06621c5415c423f8c6a04ac00a844305a620743c8823f066600a41bb82ad015e1b7430d8761209e1c9c3658d4314d2204c457412b802a0c8c12d8599059e04ac80885a30c6a21cc43e86071ec2409c3b2834c82570054295832304b60b3c221881d071604ac37a8331028317b438d412b802a0b3c40e81d5088614240a0852b06460a240bb809d047e02148088fc906122fe46038c5517620dac095434d90aa186a12dc25b08860d3212dc01504b6021c1bec63509a632f4231825084b714ac1c5801505a613c43c8881d0c6a10541d2809d047e3ea42ce902901be0ac4156837d04b6140474f85291c210df66db888d082a27ea138cd330449005600b801504e20df42cf83210bb600521bec4b904e20df400a84bd09922b9c31d863d1112213c4da44c986fa12f425c8463198912f631a84b909a50b5616a903c8973005413885ff0972167c40744b9897209c41be8635002a18ec25e8ae714da213c4e444bd897a0b6c727843d0f9112f64ca879b145912e6668801488c7393c31e8a2686fb0054231859f04e213cc2ff8ee884e30df425c8cf704e212e631a8015087a12f421c89f688f307dc413437d86fa3302231c46319a511d60fd85dc86fb0df446942718c76372400a843704e1118e1be834d869a234a1bec43d00290d3631a8cbd03f60d321b7c173006900562958014853f18f44774015802e0a7c00a811903ee0dbc16d86350f9a2c0a1b7c63514790a7e39a8015802e00520a2c0591fc604c200ac635028a046400a829f03ee0d3643e82db0f9a094214fc34d09920d341b78321053d0dbe08c81f706de0b6c40987cd0d9e2714395867106ce110c56a436f94d2350c39786d305da0484460434d823207dc1be8a4505b61f3459c40158c6a005426941cf8fda083a00ac36f0c760d3400a846313d1005608c81f706ce00543958765108e186c25c84d1039e286a1a6c11903ee288c22189e910ea0d3400a872d0e561c4c3b284750c36181c4e7436f8c760dbc231c44310750dbe08c81f70c06421c39587650c3627a426888b6869b27a426289fe839f0dbc4554145802e18d45718145023207dc1a681cf05b61f3431e895e869b04640fb893905b60b9c08c84ed03ee1b3c395853706c6420c243846300b204c20a2c11903ee274c49c88130c761b3c395853706da21d4221895282470db423c41198246062433c834d0c32048c67b81190322048c31a814502460d3431a84cf0c7a1d0c4dc809b03f61e046a744cf9412133c45b434d802e18d41a681230e8618f448281210a9621f2269c63d141112f63a184d30a15046600b8118887f08ec2c785a32021046609181890c86048c31a8145023221ca1a6c7590247005c0c48531087e0dbc09185bb0c760d34484865916961b4c25e8f2286df13b41b745bb824610fc264c63b107618d426445318c76048c0c485bb107618d45c084c989da37242648b9114da1b3c36482db0e5614c22ddc1230f3216ea32cc90912ce283c3d68a5a8b77048c445861b0ec21b2c31a863b09932464511897b0f5a29b221fc12303121e64345882886ef0214767804d0d490c1645683050689070e24187ed087e1202091c01709ca048c2cc844303223ba409985eb0bce31ac27283770b761404814908082470b4c0c48781038604cc31a84cb024636d46e3800304ce13221dac2af0769149e27386f088c3139c33743c389120f0a1bcc46106f1108e2118526819b033432c442988ca1a321dac42907691fe60fd87f88d5f))) (q (q (ReplayFast.packedGroup 6 0xb0c0928985110e332465941f983f2243c48384798af202da12ec45d04b911de16d8d5882230e1c33a84ff00b20442232c63906810ff64638635119104460888486853f0a7c1fe44558bfe203a03cc3cb00f10c1e3018306887f338445944118776208a1b7d0ab0062209214ec2090a6e0622142c6370c8909a6808841f0509081e254850a83df234c50341b78b2a081a0bec45d06f1011e0fd851d05ba09047b281ef05c61b3c36480470d721cfc36d87c304d2163c2c98fed01ce05f41f4829d082206dc796435785ba07ec7b286cf0d921cfc36d87b10c5a3b521a0c67b15050aa62b680b685370b6c529879c84a7228c4c481251355082e12989928273026c09c41d390ce22d2089c4ef055101b61c084ed1986016408840318886165421e8357053624c42fe8a73022600c4036411389ca165421e83570536136c28189311fc2407435e83b3141a074c2eb8715055e082c0898341003a3bdc7e282350f150d06506843f114e00d2105cfa706de0f92089c595087a13941ab8fe10536136c28181d30e2a175c157901d089224c484786bd02260d041058ecf215e1512105c23904161fd40a988d8853716545e0829a887f151429e852315710d5e22f8356822717f42ca8a730646044a14dc43d0fad044e22a8a05087e005c21e81890b2a139429e85f50bde148c4d28fe11572044c221829b0156134a22ac43d031214e421f859508ca110c22a44658bfa16546c044559dee0d5c4018afa887f17f42ca8a73063610f41f2443b9012125a1efc8af0b5a28921a0c3410b2a17f476b43078c12183c5ac42cb805e11da144c5ed060e18a2053c0a709d210f463b859709d220fc2f685bf066223ca129c5db14b9093e31085ed062d029e05385970ff6094c30040a78b2e13a418e86291a820a2412782cb0bda0c741448597050e0f7c053842f080d093e12788f28843182c22c877a87d710f4865439f88ce0faa1c6cd57041d0c062fe890085cb0c6c127833106290b0e1618454848f03ac123803d0d610b7e0388c6a835f090416f81ae85ab180c32d42718cfa1be47f9426f8556037a03cc03f00f1096e08590ba843706cc3d541f983f2337448541f98ade15f20e2c017016d04460998131022212020dec8eb087506b65f38628831b05440fc40b7816e19ac0c69011083e3b0a0c6c0b70cd640445c285a30cd602dc4888d350b320b3c50c81bd151a0c84531818d12de0e343d68b770d9e147439f858f047603c427d843d0f81063620f881d0cc206b418a85ed031906f63338b89038a02dc1c681bc838b07145c642078a5207a20e2c85d037a1af433741bd8cd628645bb8b85037a2ccc0e287410a3a298c16f80b7040e086c0fb843f073d086e53182df05c610e4288420796ee02dc56783692022168c17184791ce5071650c82c50d1106f63358191016d04e609087ad038a0b5a05bc25b05ca298c50c82db016e2ddc64081bd027219c457e41bd970a02dc5bb8c81137e298c50c82db09da081c21b821b037a2a345738005052a0c0c30b87631cd1086e3db821b0925081e4df82e512de2bf404d84ed016e2ddc5c2851d1902298c50c82db0052117c5a986b313d61adc30b8d6704de1d8c15a8911029a04f4657413987ce2ccc25a851105d6354c36885350e26177a05bc2e505aa02dc13882d5151a2e144df8241027202dc21b843d040d04e65318a1905b60b944b78f4d02ce0c0448886df058a1eb205bc2d509ca2864172896f137e2bf404d866b07ca12d42108f4d203a119405b89250272000a210cb3314c6286416d82e512de2d4c46e845908862b3c2568365084217940fb85191cb10b56272831b05a90b961728a188cf30b7c01383290dbe1b6440442e584b619c433c868b16a62ddc6408a6305b6096c0ea89bf122204f472486c90daa202419382e5103a40a4118823702d237a2345c67916ee320412d868b0d1a2ccc34486cf0e5622e2344c68914c51a3612d8b770d16298c16d89bf0f6e047c43b8b848d170d8c24985108d133a44488467984b613c419182d59a8219aa0dec9bf0482286416d845f0a3a32044f586df0e820b540de418d810e34d40c68bca8ce32e3421e866f8c6e2e22172c81d03aa13c419181a5023e069c079809903760ad433789bf016615445bb81fb05ca0bb2337c2c7103919ae5c486678c6e2e32331c7af013a119a32dc6110c1229ba32cc2db14b9027e32d809e88c7107406f4455869a2842124c73108c6226200fc01f0491085622a821488eb29ac04e8a5a843311d44c441d18432074406f464789e2075440e908d0b5119163358ad88b4f1b2c38785a6835f0ca40d745a785d2178c40044c384821f947b54497956a18d4559401b803622ea18fc5a7092e290c2618a54847f0ca411f8cdf063d157e056855e8c3318d44ee832913a108b631a822d132512ae2558ae489b3104c26c431f92360ca4463420f8356069c08690ba83cb083c2788ed3063e35040f2805900aa3e32300c09511e5083e0438ed283cb079410745dd86da1dd40fb9011073e0c642d1823b013239cc82c83f08bb707ec4e845bb83f63ffa2a8c5fd0aa116c61d6861504b9169e24b88be89b303ac148860082a7324466684d902a6057464b44d9999a136464445a1803a20822a8c59b1d8107860f081888a9713fc0c44537858e0824344453199ae) (ReplayFast.packedGroup 6 0x16f4638858b1b3221b2119c231182d07ce02d8f9483cb182c1948efe819b0794402809d019907961b780cd95b60a144f380cd133607cc119880503f6098c3e58171014e09942e8838b0dea07941274265814e1e12131c2a3046707cc2758f7c83e707cc4a180cd133620140fd8a330546029c54d809b10261b3c36486b90daa359c3e5823b026a0b6c366816711523d34193843a819b279c0668269054507ce01887ca819b2b4c134880503e62a6c2cc80cd03220c3455485d112861774094872d0e5e1c4c369869483e710f43e540cd819a14043e540cd864203342f683e10b3229cc40840cd87c2207c4088503019a112420340cd863a0c4406681f2842f039c13382b683e3131428540a9815212aa0e6c09b05ad072638b8390833b0a943754009801222b43bc419990fa206a079c27b01e642fc2a241738b2a14fc01882331055013e0278626822f013c7c540c9809e1c8a063c6f5010d01960328568818b131c71640bf8c7a09b204cc1250b4d022e045826504ce30a2045cc0904c6302a003c08b018a3bac00340558c420d12029ce3b0265001e207825f000e318c74480991b06024407a80531f92376474980bf1ca6198473e82611cc6015444181990a1e3f3205fc40f017e031c0648f9302b615543c68e410c9e19540bb86e50d3640940e682f909fa0cba029c25f0132360c07a8c6300a6067204cc25f04ce098c73190451cf9001e063811718d630f412f8007182a2f241338099208a304a08bc413081e072427c811706be34ea08bc40b06b6045c2fc90290849045e2a985590bf6045c24c814a818b105c04584f9081e3abc12f8007018a3a046c7826504c6399c1188e8c818b13e420584170826103c75780c51d520d6c85983f520521372062c0c518da05ca062c5f10c2a423c062842482e7097c19a878f04be0cd410b817303e1085e1ad83610ad505ce21281731eb5022e20b8e13081e383c2098e0900e6102c12f8217094e022c7004217817e032412f84f90a8e15642ae8399007637e41ca82b300f6193c7908c83042e0aac6fe42b3877619da10bcc83042e0acc6fe439597ea128c76f83bb00f6193c7908c83072a37f21ccc25f1b361a7469583991c02098c1338dfd208a37da1ccc09700c90e561558c9a857f3a2c84d408b857e37f413182611a5637dc02a808a81cb056c0724099813235a41318e7916da1aa43278681072a16cc085909a872b34c48148e3086bf0e5421c8302857f411419a82388393097c7508e85039235fc13382631cbe411473d41c984be001a0d9c5c50a8e05fe00b858681cb03940bf81b303921552154c84d08e906f60fc81bd01820aa421f426d83de289c26941d38f8a2d3209acc47003300dc1f584e50b72245c01880190a620644150844308ce04cc1c580818ba22f7200cc5b9122e00c448584e503a600dc44a83eb11be245445888ed08be0d7c00c8423098224c201bc26d006e0fc408f890b07d6237c48a81d30f4a117c1d3813502ce05c41fe808111460afc247881c826b00dc22f83eb0a4e365201bc1d509e200dc04c85a912160fac46f88ed06da0fc4673811f122a14740e9817112360ff416e8421085223e201bc3f107d6339c250890b11be23b41b681d502ee14240b78e2f217604d46a38c7b006e0e621f8c915121614741f588df1f1a02642358455093623b41b683fd03aa246c20283eb11be23b40e988f908b2182c815870307e1126e0c890ca88d70c8c27881d5034a059c48a890b07d6237c0e988a30102386c1fe445583aa386a1fcc8cd0985011e027804684db00c486541e583ca3032135c9f11256026c4c4414186362bda061c08d16da04ca047c7c10e010236099838700b204c4099810d019e1182027c08f011a013a047c7a3009e1f74018804f0c6a023a046c09d011a013a047c63d10ad023631a886081170fe483b40898fae11ac47e404f89f6030c3de886b0282217c018887108aa1f6c02788430fee022c044808d209a1a3c35c873f0b2209aa027c0c30f7a11543ed886b09f6050442f85fd009e022c0478089011a13b441f87f7102a329437086b90e0e1cfc24d826d0dd2164a22ac14110be17f402784fb064229ca0a0c04f10d613ec820874509fe1f6c0a08455108513fe28887f68283030c3de808b01121a4482687f6818721ac3fb852909fe13ec27883230a46217c82087470dc6030c40a833110f218dc43881410541148e29184fa8a531f6c43584fb0fee144442f852380621e544384511811202343da44ff89f6207416387db10f213ec40e82b5011e022404682d310e209ac35a873d20ba21aa27dc8790c72214224dc363011e022404687c310be35c41c3882e87670cc43e08dea843b40a41d9417d80520bf467b412d89ce41945b68383025a04c40868ff50a4d04b617e8cf70f6e2db41ba86490f2204b4163849b02fa3b3c10e823889af027432144d385ce07ba204c4091311029605283c316b1130626b87ed19fe120a189c4070625097622b87e6822b097408a436b86ca0daa1c8c38b0722015c34343b386361afc18b425d819e04cc75b845d1061045612e813281b3045406c428185162104140430b86160eca25ac281177608e2256c03119a512a631d883d0c6a1aea19fc4ad0af212a419f44ad895a225c09e8b48895b15bc2b98897095304f4260449783f2)) (q (ReplayFast.packedGroup 6 0xf1c5cc4095973e14bc5d3408b80a6022c5df8bb904c22ef2034c2af0b81010e2fe80530c4218741538283002e155c14a8c4318320984619402b808a014c11c400b8016010c2188cf6801731ac5d88043008a00ac00583bb00a6310460b83d918be03ac01e807b0c9e1bbc86e8c1518c9002e0158bb100860eec005804500a60f4c6208c17009203ac03d864f0ca23c8432e8cb5184a02546188247074201a4638858b18c9025660b80531882188430e81eb0e3203f407a8c0705162f348468fbb02f62fea034c053188211b442483e701422f32015cbb100860eec005804500a6187c310861d0a8e00ac1e98ca918820124075807b0ca21bb403490b5077231940108347012a06b4239837107ce0fa45e680f520ee1c6414140958bfe339a034c0430776011401583d300922ec40298c4101d601ec328869f0c9e19cc35685470016122430f86210c3a049c0d68c1700a6310419382391d72088c7bc8c3103b62fe4130828f048a05640da8ce303f900ae02180450a8e002c1ec80530472088c156802b085a309a02ec5e90bce17b42f58419083a23a2021c0451762305c635800f02bd002e0228c171762025462f803d00ba02540218c6b0776151c02985e90bce039c6208c4d0ace02e4075829300160abc03d806901fa193c63786ef017a437463240e7812a0f640214069837e085a021c095008a03340958c6b019a011402985fd0bfe057c5d18ba517520a4c03483bd174e0e2c1f9840307ce2eac5cb840d0086039c13386a1036206fc5ce8ed9175d057e06680530bfa18842ff861d07960f146278c390716100c1458bc504ce1042095cb9f181e0f14609409580ba011404a4105819a17fc0f887be812b2ec4635800f19520eb404a8c17007a014c62080eb077601ec32a871d0ca21974626861f0c4218742848437025608a40d6847302be135408c817720423eec0828c07179a062c5fd42298452144c7858c6f091a2fe2114c05300a904ae029861f0c42187409381ad025602c41a2412b982e014c62085fd0c4217fc30e828b179a099c05088f71345003e20d861f0c421874066824f001e09ec244805b024e06b202ec05d008a31bc62681bf1762305c01e805318820a4c0758c6b042e317c768824f060604aa10bc3c50826045a0fcc05301d6037461c80b1091605460938bd88257014c5d88c41182e31346378c7101d600f414981bf082e045a071c12b0141037602980eb01c62efa02ec61f0bd63f8420e804500a601740248c551762310460b80eb01ba03f476c851308a20eec1f3807b0ca2197437680a1179a0dfc632834b06e2187c310861d18d611cc35781ac81bb014c6208bb1008a305c075805d18aa012460381510cae1b1c06e823882a301ec03c823681bb014c6208c4d05261b0410b8c31179a0a9c07a8462809308a45d38049173d0176768804500a62ec46208c17189a317c075803d00163b6438085130776037403d83e7080619445e6865d0141002e5d8803d00a63104149861f0bfa18842ff861d180e06c402e840d18ca0fec1aa83f3179a128400581ac80bb2ec40298c4101d609cc08b4045808a017413d82270bce17a42b38151016e0c0c0aec92d18c1054602282270bce17a402e827b0ace005c1818c5f184a31c42a790ac808b011415140d58a9a02da04bcbdf0a9a2f52022c04501aa099402985fd0bfe2eb461e8c5101d61aa432b86c7012e2f8c11382bf1846097c14882b6812f17f424b83ad029a2fd40a880970269011606a82650bfa17fc1ec81f9054a2e9c0228b99024e198c0ae875b04e901160298ba30bfa17fc113909b057e04cc5d0810b04be05dc1488b9b02ae2e740ca8b97008a20da152c1f90776014c2fe85ff02b20b5c113909b057e042c12f8bef17da0a4415242d783f205840af8159179e2f4419d814d17b617f41d6849d17ca18bc25b41f98bfa17fc0fc8135075a02743e242b380a617f42ff8c3717b211cc0af88e5013a04d2152c2a50d863d5c1db86a902b22fc2152c0eb056d035613283bb00a6187c2fe86210bfe18741518ca91762310401f80eb01aa06b41138c250522412432b86c71f360afa06acc6b024e12245d8815f0bfe0352151c3d904cb033413282631761099615180cd079a0992151c0cd174e093c62842858bfa17fc1aa83f3072509ee2fe85ff07a63e52139c3c518d509b65d8826587922eb2131c237049f0f3c1e58c54846f3144119c3cd18d508a601f803d1819056e0ad82731751056e1df83c7174d035e09f88e681ab12bc31d813480a717f42ff8343046e035402981330cc62f445cc816117c5014e1a1823701aa014c0ad8b9d01ae423c11440d7846e056c1a18b9d01aa014c32080d704532e6c0ab8bac82b70d0c06a805302b608a406b8beb02b23012114c61f0c422f440d28151211e2faa0adc34301aa014c30f862102aa056c11481a5211e2f3a114c34301aa05840aa805317ea035e30f86210bfe423c11440d5826a17f404bc09d112502562ff82de80a708ac02985e90bce025c2f68621012a1de204bc3b10acd025672e82f480a70b4c2fe809500a603540024053812e187c2fe86210bfe187419c8343189a301c1638233045608dc1058c25176204d4178815b17f206b4085902900a503561d58778812f17f4169809d0ef9025604a809701aa035c06d8c3118ca) (ReplayFast.packedGroup 6 0x1e463587a90eee175a03cc0810015001e00580530c3a175c00380790562025443f8ca8812b179c2f584a30872110c2fe85ff010231ac637809517f10206029861d0bae0ac443f40798bce17ac00384a300160f4c03c802b18a101e600580070bce17ac2518439088617f42ff807918d6035c054836d0a1501e6005804907a6001c03c85e70bd6128c21c844300a617f42ff808117de30f404ac48d01ae02a41b6809d16290206024800b000e179c2f584a30776187c35486570e4206cc85a84da80f317140298c3f17ee31a46298c4b0526056401f8076800f002c029861d0bae0f4c22380490b8a01e40038c3f18a631bc62580eb0526194c3544079a18a3f22003c00b0b8a0124223844300a618742eb807907a610cc0038c45186a2ffc62680eb0d52076406d865703a21b1c14682bc800f002c2e28049088e110c029861d0bae01e409d83bb037e020401f8095187a03ac1498819000e045a04ac00b00a618742eb8443088e01242e2861f0bda18842ff8095180e31040ec86610abe26a44a68c31047e0dcc3aa8c24812b012401f800b00a618742eb83d30872110c22383bb0bda17fc06d809517fa19841b9855f056625346148c1b047e02c406e8fd8812b00fc0df85c501d60a4c35481170cae1c840d985fd0bfe157c06084fd119e1622040c3d300a617b42ff8ca9186e314460080db0cc20dcc2af894d185a307c11f875480f30f4c1dd805301d201e46548c3718a2036c0b08fc900fe3114869865680f3014c03c8c3d18d6036c3548fc90cae434c62440798a1a058403c86550d36086a034c5ff07c612240934061855e23c202ec2670319012600585e70bd601245d684a3005501265d6804580a62e8c00586210bfe18740158489024e2e640858e2f21362e5c1458b9f04ce227c208803d88860332015c5ff00e2110c05540218c620a0a00ac635002a12f2005c0530bfa17fc022800b00c200f41ec802117462eb404a82390056418c1d68bb30b8e0e145bf402b808a014c005803d00422e8c04a82390bfa005c5bf85c700d22eca010c00b00c200f41ec804500a617f42ff802b187a302c61b852f0472012400b8b7f00420ea40de8017016e014c2fe84b7076a16ac621402180a6302c297841b077617f431085ff0c3a42d41dc80d71876008421b844504fa2efc75c8283016501261ec80db0bfa17fc1d682210dfa035a015c04500a608e401580610776011401e804901d6002c03d86570e420f6402e854720c602042e38c1918ae14bc00b858481030eb42a383bb01b617fc2c38b4304421bf202ec0610776011401e804901d6002c03d86570d8e2554005801700c200f41ec804500ba3ae42fe8b7f00a6188430e82830f260e8460c405d8b96002a021c56d08f100ae03083bb008a00f402480eb001601ec32b87210d8e0f646098c510a5e00ac021805d0b8e0e84636405d828e3ae461740438776151c83185830b8e31b201ec043182a318c03083bb00862eb40298c3d008a304c01e90490c9e1bbc1e98c5b0056002c1a7832b0236151c0348c6c80870114005806107a600ac02180db00a6017404080a1184e038c05e80e917fa1c040fc8c3e81c7014c310861d008a039c7588283001601841e98cad02ee03d42fe85ff01421fcc613808100ba00ac02183bb01b617a42f380fd007a412407186550d3604642318c5d17e6205c60190010cc210c42b081bc823305dc07a81951806205c2318c5c81fb0f4c02185ff181e038c01d8f6717a5039e0508c2701020174022800b00c20f4c015804301ba02f40738c0f177200e407140e78c3a014c310828b0bfa17fc3f98c2700860eec01e90490ca219740718bc504ce3eec0bb8137023208645ef40e3823a0caa05ec045001600ac02180531872302c01e811d1b550286022800b00c20f4c015804301b610b2040c05d00c20eec022805301020f9c1f98403182230ec0718bc681030174022800b00c20f4c01580430776036c02985fd0bfe020407a83fb00ae31646088c3b072600f482483470c9e1bbc08d8c67083e037a040c5fd0bfe1fcc02e8045001601841e9802b00860eec04081370232305430e80530c420a2c2ff8c1118762f1c5f082670431020606e805302ee02046088c3b178e40647b98fba8103187c2fe86210bfe0d5414284a101010176022800b00c20f4c01580430c3e17f431085ff00ba2eac1aa83fb07e60a1425080a101031a0c3a681aa808717a42f382af0ac2010a02ec00b00ba036c04080f501bd02060408c2700c20f4c5d48045173e014c5d1802b07762e5c05081771f76197c7a1811d21b902865cf805317462e5c133861d0c420a2c2fe85ff0fe604dc08c82191731020603083d317520d3c02e8045173e014c5d1802b0776002c1f38403172e028432f8f43212243745d98547055e16f2030c00b0bfa001402280530472087c06685ff017a112c1c5878b0836113c03081190cc604cc04040bd808a014c00585fd0472001406684b30bce18842ff861d0bd6039c20f855d02b616840ef84031c3e02f414580ab029a198c6f7839708a5039e00585fd000a033402280530bd2179c310861d0ac2005c55180e7098e0a2c5d68515046d039e066800b008a014c2fe8aa3106a131c6098bad187a099c11b84031791018602985fd0c3a03d403086470116005c41a40bd97be)))) (q (q (q (ReplayFast.packedGroup 6 0x158a008c0070089003e00380530c3a175c5fa8053187a001c63685fd0bce17ac63585c7002a316c25280b90a9202dc19f84708017152405b4007800208d4007800107aa002c00d81270022003c003800100a617f431085ff0c3a04d425889fd1656020c60b803903f60084129401b98d600460038001003600ac11780108057006c00085e90bce275c0058127091217f401584968037003c00ac3d50001002e00780070002002c11783d50023308c63585e90bce316c2b380d480170004029861f0c4217fc30e800b05160044099820f002a2274330808a802b003c000861f0c4217fc04190bb005e04cc4d48ce7009a1874029828b0bce06e437f86310116207444f40118c3a014c310800b0516003c00380010c3e17f42f485ff035a004444f889d045e110c70185568017001c09a800f000217f42f485ff045e006c00a802d00162f4c2978b2b087e12c422181d31c060c0a005c00100960244007861f0bce17fc67381330d5e42ec017800b0372145c038402d8002003c30f86210bfe18740d686af04b6301c0ab8bf880373b3c00040158002003c2ff8bdd0d5e096c600815717e100460298bd317b2099c001400f802a001c00080530c3e18842ff82351aae0e34233800f045e232c0084015800e000402986210bfe187407b82351dca021400d8d5700a20a2c008825301160aac3ae40118c3a014c310828b0c3e17f40d68bd317b22f74001852f04ce26ea003c0070382004431a85ff000201cc2fe809d002a2cb44868a1314be04940b2867f0d963a4200ac0010bfa179c2ff85eb013a2c2c3e28f150199004631a85ff0bfa004404e81968023014c310861d0002001c11a80f70c620a0c2fe8c3d182630bc130809d1379001e2ff8007002218d400584ca8023187c310861d0022003c00b81ac8023001c005c00100a6085402a4007800e002c00a85ff0002187c31085eb041e00440c784dc802b002c2ff80010c3e18841c6800b0c3e188408f81a5000e0eec08f80010bfa179c2ff85eb07aa0f5c24f809d211e04fc5fa8bf3180a31a462884910206104c138400b800e00042f385eb0016003c1ea849f002a00b201ccc6f18d6317c2458126802b17fc2fe8014805b17fc0388be280232f8c2fe85ff013a116a007c5ff0265002e00385ff019a07c400087ff0bfa17fc3318be2800f187c28b40018002002c007861f0bd610e423684e080030004049800f000e002c029861d0bae111c1558462800300442f485e7005a159c0008ba9174200fc5d840018c4217b4005800f002217a42f3802d0ace001c30e808103c60c44215809307761714029861f0bfa17fc01c8447088610e4231828d0a0e122411c907b04be0a1c43d8049103200ec5ea81ad012e0002024c05302a230f201cc0070c4217b4005800f002217a42f3802d0ace02040f183110072024c029844708c60a340248c391882306c01fc54d038900e601d803f00722f7443d8bc2809303ac005800f077617143f8404580a631fa016c00f0016110c2238007083a014c30f861d0ee20abc2eb401180a600440038427001e002c30f85ff0c3a175c2218447005a013c5d68b9b174a01145d082f1063d01160088bb101b6002c007805300b900460038427001e0eec00585c500a6187c30e802d088e110c1e985d7008a013c0088c45186e2fc465480eb02b2036c12a807f183e195c15786c70e021ecc6004011805a003c1e9804500a601245f781590c3e001c213800b088e110c30e85d7009e30d401f83bb00fa193c3398f2100c2306c80f80110195018600780531882036c005805d8c3a01842eb4049807e187c00384270016003c223844300a618742eb804f077603ac024807a809f0ac43b840498cae1b1c075802d001e0f4c0228049009e3e3c005404f8016014c30e800f0bae0abc22380070526313406d8462809300fc00585c500922fb460e8159052601da024c6c701d6002c2e282910579011600580530c3a175c0078447000e17146288c3d18d61aa407580db0cae1bfc3638769189100b6003849d001e002c2218810801f003c0248045001610f4027400f805a0334007804480930124016400f879e003a024c5ff164501160168049008a2e6a024c0cd027601241368ba6809300b400585fd0bce17fc2f5838b087a0f8c03484a503e62e62016cbad000e014c2fe85ff005a012461e8c51071614541a98eb307ce2f243ea871717ea2f8c02e8c12809308cc066402d819a17f42ff802d0091013e06685fd0bfe01261c58cfa805b033467d8c5b0bfa17fc2d083e70016014c30f85eb187a0fcc20180eb18c62f2401c80a702ea0e8c0bb809e800f187c2fe85ff0bd6012400380cd005a33ec1c583f309b500b600380cd0092002c2fe85ff005a10f41c58262805b001c066804904c6018c02780070092002c2e280530c3e17f431085ff0c3a0e2c201835321ca0f9c01687d50e2e072403c810517922f8c27180e5051a15dc6024079982601a45e94063800e03340248053187a0f3c620404f98d2001c0668049079e31ba003c00b0bd6179c003849f005601e4003800b08720eec024806300a617f42ff8c69187a312462d80eb052606fc20980c90c9e0f6463587f309b201ec0278c23007612447b38149179d02060298c7f001501e62f585e7000e127c2ff800b088610cc22380530c3a) (ReplayFast.packedGroup 6 0x541be4105802a0d32081c015074903f600a879281ef005426440ed802a212a075c0150ba102ee00a80ba81d3005414a40e7802a3ad2072c0150f75038e00a858081bb00545aa40d9802a292a06bc01514fd035600a8b4481a3005450040cb802a2b92064c0151475031e00a8aec818b005458240c3802a2bc2060c01512f102fe00a89dc817b00544e840b9802a290a059c015135502c600a89c6815f00544e540ad802a2dba055c01514a902a600a8b94814f005458440a3802a2d62050c01516e5027e00a8a6e813b005459f4097802a29da04ac0151525020e00a8a2a8103005453e4079802a289203bc015132501b600a8a6a80c7005449f405f802a25f2027c015136100f600a89368003334c00083210b320204128400180022aec66940018002013c1f2801500022a444e188af007a00640fd804f04a23d9436887130d9e1cac59b84b919a6001421e8b00809f094400a805f009e2e3c19188af138600f400c81fb00022a4427881d51eca3d4417f8167056a069c0dd881d087a3c1c059405f802a000404a404f802a1d2201ec015009e12b45b54001802a013c5b5803d12ea334c0188001003100f600a804f16d6299c4e1803d0a8e334c00a8b930c1a22bc18d85c5006201dc00c8135160207ec724812101361b3c36886cd1ce21ae4348816704761a9c0c3831501da0c9c8608477213a1b0a01ec015009e2dac53388af0636270c05b8cd3006201dc00c8b011c921b3c395816b0079013e00a8639172500b62b880cc8057005474c874a802f16bc00ac02b002e0054027829d005a2ba404381a10de5013e016804f002a00ac0f0806d19ed013e00a8017005600c416990990b2a1f640168433100e0ecc2e14017805600b400b82f50de602740274017805a135c00b802b00730e0455b4017815e00b426b80170952186c3b086cb03c207dc05f402b80be00ac31a80ac806f16dc478402b802a018c01c81f7006e181c40986d30ece00aa031c87d00bf18d400b805f002a00c401b863b007229b46e481f710261b4c3b383af0c35017e00a803119f900e60f08038802b027400a84d7009f110c3be40379942027401b88d2807713bc02a403780621592019c365019900be29386a4805300a4278830080531e440ea84f100360b1c40e8029006e017c3bf8213088a1c64017803320de11840c784f6806f00dc27882c7103a00ec06881ff0c0900ee03c801b089d00a619184f103aa0b1c40e801b0052020c02782810146113c01bc4f103aa1dfa014c1d5064613c41638029009e207414080a30f222214218840680530ae4117823508860c8c27881d5058e20741bb801b0f2e3b3c1dd87910dfa0f540fa802902de42ea014c1d5005200dc00c80b7052a00ec02184971096374a01dc03b0c9a053c70a4029802e18d404e803b165a26dc486401980522e0c332864300c62cac00c8a8914220b742218135019a031421e85a480c7190c00c8b8316da08941f984cf143d0066321809f17061994272806308be00a405386b3137625a457c809b0052006450880970005027e5c18b2b0c6e2dfc0538135088603342e88a110cb2031204bc029012d02662cb804c8053352c5c1807d0052165c33240299422297416d813515f2133c06680291d220ba44c28b2a8053297416d81d50d921b4436a871306d62cac22f8029074e2d34177800880332e0c267813312d22e0c00c811f1422033452e82db0f3a1b2436a8029169a12ec09e81e5101205b4544832703820c6c1a282d30cc9025e4b4811f025241bc595405d8b3e13bc02e409594ce2a441948b92812307ec176404f864a013c7b640018002031a045c0010f05021600080d8810700041504081800229ca03fc001105901f60008e6e80f7000437a407980020c22035c00100d501de000814280e700041cd407180023e0a034c0011f0d018e0008bca80c30004802405d80023ba202ac001107d014e00085d4809f000413f404d800218a2025c61304b1012621b843919ed00fe5ca8a97144a2e0c4e5803f17250116500812112b500fe28e8f6b0d9e1ae416e81fb07f2393a01dcdd11b72375c6da83491bbd00b601680cd0072005c0fb86350c7632846e48a6d102614943cf4039802a00e419181a3031100e600a854b002e00b4066880b0a0900b600a80cd006200b40f480170eb2081c4e9402d802a00b4104854a805b00540f6801503d218f44fa8277006207bc3a18635120a2bcc4dc81210136030c0014021800225440f34015819a027400a8021161618d452f890d165a181c04c87610057005c30d4021813a033401084d11125008626b809d002a18d452f890d0efa0b6c303801705a6186c3b0875f0d961b543ce87ad023e25ac3db881d05de2d3a00dc0011621005604e8564802315d4066400f86ce00f2005c3690199001e0008112800b0db411e8122800317ac30e85ff0c42179c30f8001000e003c00283d50172002c0028001000e0f5405c800f0bfe11bc117815c80171224252812704b62fa45ef81ad05b2002a002c00100223b3c00380010bfa17a42f3800500021ffc066800f000e187c2f485e70c42187462a81ad077a049c62f8489002a072a007c00700a618742eb800f000e00042fe85e90bce17fc635825b17c608bc2b18496801f001c00085fd0bd2179c007801118d600160028015845e)) (q (ReplayFast.packedGroup 6 0x2ac07f838700261ee401040518406214a010c0d30a420dec1c083050c4a435c11390231b9500260098007070e0e04055800d1d621484227841b083e15a469e8335029a04d4767822b044e1a8c3e74007982a002400c800702ae0f4c055801d07ae004c1b180210032055c276830f0906012406d81450262042c028813509da1e9c0b4808f02d618dc29687cf0bc2044c053405180323284020c1fb0f9d00861e98375003a111402480ab01b61c7c10f856903aa0c8c0a482b9033a02e2004c01d00520064003815707a602ac00e83d706c632ac04e8445086213b418780090905001e0038013015600740548049018a0f4c00c84ed06c60c3c5668483023e008405880fd0082030455085e10e0901062a3815f0e6e3c8400c80db05920de406e81db012204d4305806d0d920b6c09e86d505ee0a644044021803a00a4009801d09da02ac1e9830f09062b34222843107ae00641b18cab0013047c06d82c7026200044f7810d021e07dc0a784b4800f001c00980090039001e0098acd00320d8c00380fd00da0b6c1718000800f100c200800704023362003c01d080610040098019000e2b341b1809505ba000417181f70659007667b80138026008400e805100b6010403880d3086a052c09a81d902a501c6055802100824394038822101b6238c020881108be305406a40418042117427387ec804302b40558021020a185403980410a42022a020c0ad0042041403980ab0c2a022c08280ab1ede02b401080730c2a17142a380db0a5600c41bd8e0b001a038c7b18f41089a235455c8ed30e720ccc07080f90d8601040428227026a226c15e90c105220a4c73540738156185422e80db00e60dec290824c80e7117405580db1b2e2d741c7873b00e604042e784e705121382082c0ab015a0084082803109da439418780130385041605590e5061e00840568811020a02b400980ab0a42382c06d909902e6054409a814d011a054a097c31b059504166cb8b5d0e76035627384da8187051c06a402181561004220842f11c1004e010801280e315a42e988a6804304bc837401381b606dc27a80ad01560084110821f0dee004c2f986150ab61c7c1aa800105fa3ac40e7825705a6053409a8ecf00e2276c14b83330d4615fc11680ae80e30c8c3ec871b0b7d004e05580210442036c0db80ad00e2004c479838e8027004c08040718156008410f80db21ca1c7c00983590ac1004e2e7801300e1008605680ab004217c42fa845d0e49008606d81b709ea02b4061841b06a64394773817d1d9e008454f40c3815615a42e787e2815b02ac1c183d3061e111c219844301b6139c2418c1509c2136c0868507017208840b140ab815a04140b780ab096d02b605580b7020a028403c801b015e02b4016838703d2029c02f809f027204d2056c079003602bc1b180490702029c00c81fb0b761cb439787090da62a840b8805e815702dc08283630c7202ac02483810186006402180ad032207bc33681fb0b761cb439787090da62a8456081718fb201d417340ab8c7202dc0828363002200b4056838703de07a40618269158219b45508705058a27d40fb8813015505be1c08756820b0d8c0b783d708860e04082817082271c1455041058032041416d8043016e04d424b8175022604b401482c70002037406087ad0d9227bc36a81f71296012a0bac0910fc216ea0b8c16f0702110c00c804300d905be0168031070e3054004c4ed08be138426d841d0a261304227800902e23c1a016c0b7005a00620b6cb7b0062003c00c416b826a02743c0813b02d6034403c8165194218bc221815b1b1505ae04e8cd102762dec650803108860064041810902d5059604e81651942262c3f78031087a110c00c8b7b0276020c550870b0d26061c0c1820d02ce0f020b5c119041a04cc3e881c71b59059665080310032171404e8cd102762dec03c898b0fde1b9c22184350f0211240418aa10e0a1c0c39487110db61cf415d8c7d071635b46bc84070c5602fc05e8d7b0f623d7c3f585d302f2359463c800482c300ec05f415f877605fa066c3d10199057626380cc82b712ec0664159873a03320abc57b019905467b1875c829f0c6c189408f8a26023a0a4c0290b3903de01483968173024c231409d8036328204bc09d01720ca4040408386ce0332034c341010601a404b40f181ee09dc6558e0680eb0b7416d808280d3184416d801903f6000428d81350272204c171806306da00dc040404d96f607ec4cf40378d9e1b24395864b04ba14d2017c3e707b6255c017401b8b320c8400d80290fbe0b3c808843d12c610d4224826e8037064401b8321059e09a42cc8135164603c40bb801b009a03ac1c5807500d2067c0c98d571c7901d61678e83019a097c18c8d77046a089c6758e6d00ea1052078c03703222c8c19082690b320834099804d01e237341ff838a81e3033400c83690a15005631c8014806f10e4808803706420b3c2cc84331d8634d40a4866901e10526190804d0336198444840378fbe00dc8084015802a234200cc015003100fe00a803e828f00541ee4045802a01120a1c0150aad04fe00a863e827700541354137802a102209ac015026904ae00a82a8814b00540524129802a082a093c01508d1047600a8252823700541ef4119802a0e7a05bc015016d045e00a84cc8227) (ReplayFast.packedGroup 6 0x1394281850100de029400c851d0f3a1b3c36486d10e7e1b54325869108ae00fc2968327068a0c140e0818102ce138417283db02060bec81e40258036011200ec01d0012009401880190086000401581fb13de012400780c88093002401280310032010c01580910d92007400081fb13de0d8c02483c30a3a0b6c325845708b2003c84180ca8057009409a801d0086000402483c30062006428e800d001201dc16d879d0d921b54325880908ae1164272832701662074211802a809707ec3f480908093010c012803100320074004850101b2031c02782db001e21da023c44301d5009e06c804f0146009c06b4043808614040684043826a009405e800100f2262c0188019008619e403d80be808712240a68135017a04f400e802502da13e400487ef0276125463e84ed0f02108c0018d2708fa00ae26084e0804b32840128047026a003400e804500121e74364876f0056010c6f583270daa0b6c404832709f21e5c02440438f3a1b4434881c1022e1f3c1f7852c807f010c40480a2805700243ce86cf0e0e1b2408b87cf0a5a040c04d86cd09ca14040b3803f014600ac67e845f0ffa1382023c025001a04d4023804505b620743cb832709f200243ce86c90ede1b54024c0490a02028a024c60d0c6618dc17980e901ba08442908e94808f2074193800905360112012cca1004a011c19883270032007427c81350012012408b87cf03f6024436786c90da21cac3b78713000a33f4324808302ea339429a80b702ae14642ec80a900da18cc02185a3107234f2024c0250636006400e800d026a002408b87cf0a5a07ec048809b0da239c4348823b030e061410e81670f020c5c00185f30bee0b843c380cf028a01ac0ee815518e9011e0128019003a0034004881d1bd6070465081170f9e14b40e68090804b006400e800d0012011c01280490c3201e2024c0350d9e1b4408b87cf0a5a040c35c86910136359c17d8184804b003400e804705ea00640048ca1006a009436786d1022e1f3c29686b90d22026c6b381fb030e1a9c280804903821e046a28145106501263e7852d022e026c09a8f07016a1bfc0018f79028a34846a885c90255011e004881d064e3c1c0a48167194200966718102803b0024277801d064600a401280990346004201ec43702ad0076006813500ba00f431285970b360064000801d00f202bc054809f05b6393c0248156803b140400e800900860c9c2898344808718dc650829b01b900fe36a82cd0c6e037201eccd100760174280800900ea13bc09a843d0022044467e870d002d00d603a82e880671f3c04d811680430574019847a803b18dc036400d801a08ac19c88ad05821d443bc4011803200fc65080010f9e0d5c081400d858e0b4c00e8035002200343e74011816e13bc0108437002100361698117058e007401a800d01e60b4c01e807d0232026c2964035803a003401e859b05a600d465080b705aa010c05b80010a3e0b4c074862300121e7416d86cf0d92192c39f84570b1a0f6c02384da806b0b4c09a8acd19fa01b474c80dd0a0200d201ec0db016e0b4c00484ed15a2004456680a90c120004074851f00da1e7416d86cf0d92192c39f84570b1a0f6c26d85030ef1008616982c701622b3405b800900aa025400080e90a3e130a00ec00d003a041c2cd862509da08c41a1854100fd007616980e9000202dc006801d004200f4023c0b70002147c16980e900120b54022879d05b61b3c364864b0e7e16341ed84e50a061f4c0498778808b01b4021c637013d00f628f801d058e0b4c15a80090e9e1f3c2618103063615442e68035858e0b4c3e782d10572031429680b501360462010c6cb0042002416986370f3a01b2010c0090f3a027a00ec2d31941003605b82c705a600640068ca1058e0b4c004801c801b003400c80b70012050c161817506c6117c841400d803202dc004800d0042050c161804302ea10dc07640218012328400c801d8f9e07ec5be8090801b0064016800d001633f2006c019194233943e74009801a0024106400d823e0754191800d003a0d12006c327023e07542788323034a00a47c69029026a00340778152801b047c09a80290012047400681d509e20c8c0d281670aa2009400c8ca103f604947a88080803b3e340ea84f10efe03d43c8876c801b13c41918053023e3e34014843d01de220c21a84490f2220743d080de8013047c09a800903aa0072004c135001200c400d80350f02006408f87b709da10d42218137008a0084185815b001e003405b802d02b23f0437d80cc801b002409a801b023e1edc006856905a608bc113814d066a092201ac43d001100865bd8121128d007627684871d9e0cdc0a94009823e0cf407b80bb001204d2006c5b70b6a00340eb833b115a037a006c11f08861edc2768135001a3e341918d57034a423c0a9400d826a0074090800c803b00042d180310032006c27680791316004c05f85cf00a9004e28e81af017900363f7801b124e03940188019000207ec023806315ce251c00782e305b600f2004c63700f2048402f40078156004c00e800707060e2402d805706a20064872815701ba2b3409a8009042201b416d8f8d0096030444786d68013036c03288a6800f001c1c38013015600341c087b906f6036c00480ff01f2014401a8021025e0cca010c01d0702))) (q (q (ReplayFast.packedGroup 5 0x46008801f003200c40c88025002600240144031803a0024225401189e6004420090088023007c279801900aa004400d843d005300a46634011802233da017c75919ee07ec015c01b198d00a63ac800100ea393a012c135003e006400e80290e86009409087588053007c00e8108804b331c3ac802510d1007e014801d08ba00ac019801f03d20234240401f80ce00c400f80330a761f8a00fc033011a00cc01c8d751de2016408f8493003e04c40868141005d00e61048033801a3de400e8696805f04fc42c8127006a1b3c663829f0e0e026c01783ec80634024015c01d08ba13d423f802b0a8617bc2908114805700ac085847f0c46016429e90c50ee500ae00e84bf005613b467b402b88fe3f5a00ec039003a00a62739064803b007422e85b0803b007409680b7001204d4663875908ba00a40908742805300640ba836309ce120200ec12d003202dc28d845d00263a1c0d48363023e002400e8023800202f44c58079017e046c0d7401d82ea331a00bc51f016d004e0078009010d003e014801b19ed003667b8009801a0044000803f0046005c09a8009002600c400c800f0f3a1b4434887130056007402681fb0166110c010401d8062006402389ee801f00c400c80c90252003a009c011007e008c00b8033002200fc0068023003a04d400981670d9a0112009c4e50112137a006c00d0023000400b8011131601e465080310b2e35cc00c801302c1004600e84ef000200fc0118017026a0024021879d05b61b2436d843d00921f3c00883f7009e005c09a803f0002007400480430f3a1b3c39f843d0f9e008c27780490076166c00c851d0082012c593803d015218ac73281451bb5013e00b8135007e000400e800900861e7421e87cf004613bc02486c905b60f6c01d859b00321474025803d01521834325845709b500ee000800900861e7421e87cf0d921b6c16d801180760044081843710de1b1476a809706c60574102404980121e743648001016e147c42d84570d9e1cfc074858d07b6136a021c09f0c6e10f4036400d807e00740068079017a05ac0b281c1064e0ca46f580be807f007415c402581063392011c0170012249c3f78023128e00042968031003207ec007c00f13dd008e21e852c802f005c014801b0a59005e04e8009002e1e74012401780460f9c00b80290da21a44015c4ed003a00241e0845f02ce136c43187c70909005e00b80238036017408b401787ce04d400e809d0642006c004803f09ca01bc00c802b19fa115c2f1870d09b613740118016807f1e74022402b8da21c4c0918cfc803b007404e8135001a007401282db00520c8400d80090002) (ReplayFast.packedGroup 4 0x160018009001a06446638005002a003400180090017001c2ca8d8510220d72002c0150012000c0068191000e02dc18380010a3e0064002800f004607ec0348075006e3d92002c0b70012000c0058019000e0c1c000802f0eb2005c2d68013003202dc0168004802f0024008c759026a00240084015801a10e400181ed005a00645738191001202dc000851f004601d47278cc68027000c273845f130a12041b1838102ea0062008c003000e028c050805f0496027a005c003000e030a002c1590a65000e004850b0022000c0928134800700243ac800d0012000c00780350da21c4c2858135000a21a421c8013002a11ea002c0090006003c03a800d0a1604d438680350d921b6c00d86d10e2600040138021000a00644fa9099044e168c07d8017003900160178004800704cc0048cd5001a000c2cb801b0012331c285875909d2015403080350da21c4c09a801308f610e4005801913ea3b4c078401388720572001c20d001a006c004850b0eb221a400f80031aea066416d89f50026006200fccc70e86026c434401d80021b3c39f858f198e039c1208464802b002c0f48018801f003c0434013805e004c002c36d05d6354c36887130009004e00a84ca802300243ac400780221174009800704f1004e00e801f002200b430a84e70485)) (q (ReplayFast.packedGroup 1 0xac00580010332006431c81ef05b6139c22f8864800f003c00184f5000e0294005801900021474015875903f605c403a86c90d0a0b8a005c00b0005) (ReplayFast.packedGroup 0 0x48cf7000200142cb906b0b6e000c57382f511e5000600380110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28662 : (runProg 6 (evenMask 217) (s28662,get4 s28662 0) p28662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h109 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4316 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R (R Z5388 u90 90) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1962 104),Z6318,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),(R Z7244 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4736 u76 76) u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1123,Z5567,Z1123,Z1123⟩,⟨(R Z2183 u108 108),(R Z6727 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3441,(R Z7684 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z387,(R Z4886 u76 76),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5748 u117 117) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2428 109),Z6884,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3670⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5198 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1752,(R Z5861 u127 127),Z1752,Z1752⟩,⟨(R Z2688 u20 20),(R Z7020 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4509 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R (R Z5415 u90 90) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2016 71),Z6422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),Z7309,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z270,(R Z4781 u76 76),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5665,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u108 108),Z6757,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3498,(R Z7819 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z452,(R Z4935 u124 124),Z452,Z452⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5772 u124 124),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2535 121),Z6903,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨Z699,(R Z5267 u127 127),Z699,Z699⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨(R Z2821 u117 117),Z7057,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4582 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5468 u91 91),Z1032,Z1032⟩,⟨(R u104 Z2072 104),(R Z6526 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3317,(R Z7384 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4812 u76 76) u91 91) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5693,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2254,(R Z6791 u116 116),Z2254,Z2254⟩,Z3546⟩,⟨⟨Z515,Z4999,Z515,Z515⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5796,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R Z2610 u116 116),Z6931,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3805⟩,⟨⟨Z758,(R Z5306 u127 127),Z758,Z758⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨(R Z2876 u127 127),(R Z7114 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4691 u127 127),Z88,Z88⟩,⟨Z1077,(R Z5500 u91 91),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R Z7550 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z334,(R Z4859 u76 76),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5712,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6833,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3594⟩,⟨⟨Z564,(R Z5040 u124 124),Z564,Z564⟩,⟨(R u65 Z1704 65),(R Z5842 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z6981,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5356 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1899 109),Z6146,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2946 57),Z7176,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4364 u91 91) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R Z5402 u90 90) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨(R u57 Z3029 57),(R Z7274 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4742 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5575 u124 124),Z1127,Z1127⟩,⟨Z2189,Z6733,Z2189,Z2189⟩,⟨Z3447,(R Z7719 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z405 1),(R Z4891 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1481,(R (R Z5752 u124 124) u127 127),Z1481,Z1481⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,Z3677⟩,⟨⟨Z679,(R (R Z5206 u90 90) u124 124),Z679,Z679⟩,⟨Z1758,(R Z5866 u124 124),Z1758,Z1758⟩,⟨(R Z2692 u20 20),Z7026,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4540 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R Z5426 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z6450,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7332,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4789 u76 76) u90 90),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5670 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2241,Z6763,Z2241,Z2241⟩,⟨Z3505,(R Z7829 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z4947 u90 90),Z459,Z459⟩,⟨Z1566,Z5776,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6910,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨Z703,(R Z5273 u117 117),Z703,Z703⟩,⟨Z1793,Z6002,Z1793,Z1793⟩,⟨Z2828,Z7071,Z2828,Z2828⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5475 u91 91),Z1047,Z1047⟩,⟨(R u104 Z2076 104),(R Z6586 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4825 u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),(R Z5697 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,(R Z6804 u116 116),Z2258,Z2258⟩,Z3563⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5011 u127 127),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u1 Z1663 1),Z5802,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6939,Z2619,Z2619⟩,Z3818⟩,⟨⟨Z780,(R Z5311 u127 127),Z780,Z780⟩,⟨Z1832,(R Z6086 u108 108),Z1832,Z1832⟩,⟨(R u64 Z2887 64),Z7137,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5505 u91 91) u117 117) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z6690 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,(R Z7566 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4864 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5718,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6856,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3613⟩,⟨⟨Z620,(R Z5045 u124 124),Z620,Z620⟩,⟨Z1726,(R Z5846 u127 127),Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R Z6988 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R (R Z5362 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z6166,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7188,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4411,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5406 u90 90) u124 124),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R (R Z7288 u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5582 u117 117) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6744 u108 108),Z2207,Z2207⟩,⟨Z3456,(R Z7780 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4896 u76 76) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),(R Z5757 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u104 Z2482 104),Z6893,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3710⟩,⟨⟨Z684,(R Z5219 u91 91),Z684,Z684⟩,⟨Z1762,(R (R Z5870 u117 117) u127 127),Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),Z7037,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4551 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5447 u91 91),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u104 Z2061 104),(R Z6486 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3231,(R Z7339 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z295,(R (R (R Z4795 u76 76) u90 90) u117 117),Z295,Z295⟩,⟨(R u71 Z1175 71),Z5677,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z6773,Z2246,Z2246⟩,⟨Z3521,(R (R Z7838 u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4956 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u96 Z1581 96),Z5780,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6918,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5283 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1808,(R Z6022 u116 116),Z1808,Z1808⟩,⟨Z2848,Z7083,Z2848,Z2848⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4667 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,(R (R Z5490 u91 91) u117 117),Z1054,Z1054⟩,⟨(R u104 Z2080 104),(R Z6614 u108 108),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3352,(R Z7472 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R Z4843 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5701 u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2262,(R Z6814 u108 108),Z2262,Z2262⟩,Z3569⟩,⟨⟨Z548,(R Z5017 u117 117),Z548,Z548⟩,⟨(R u1 Z1678 1),Z5808,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2634,Z6958,Z2634,Z2634⟩,Z3830⟩,⟨⟨(R u96 Z798 96),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1839 u40 40),Z6110,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2908,(R Z7150 u116 116),Z2908,Z2908⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4723 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5530 u124 124),Z1103,Z1103⟩,⟨Z2140,(R Z6710 u116 116),Z2140,Z2140⟩,⟨Z3415,(R Z7616 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z362 71),(R Z4869 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5736 u124 124),Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨(R u109 Z635 109),(R Z5050 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1734,(R Z5851 u127 127),Z1734,Z1734⟩,⟨Z2669,Z7003,Z2669,Z2669⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R (R Z5371 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6202,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7203,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4486,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5410 u90 90) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6398,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u64 Z3088 64),Z7295,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z247,(R Z4772 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5658,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z6750,Z2230,Z2230⟩,⟨Z3471,(R Z7799 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4902 u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),Z5768,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3722⟩,⟨⟨Z692,Z5248,Z692,Z692⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u126 Z2813 126),Z7044,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5459 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2068 104),Z6506,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7366 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4801 u76 76) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),Z5688,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6779,Z2250,Z2250⟩,Z3531⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4965 u91 91) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5785 u117 117) u127 127),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2596,Z6923,Z2596,Z2596⟩,Z3795⟩,⟨⟨(R u7 Z720 7),(R Z5297 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z6046,Z1817,Z1817⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7105 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4679 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R Z5494 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2086 57),Z6630,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z7508 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4847 u76 76) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5706 u127 127),Z1235,Z1235⟩,⟨(R u109 Z2336 109),Z6823,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3575⟩,⟨⟨Z555,Z5026,Z555,Z555⟩,⟨(R u65 Z1695 65),(R (R Z5816 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6975,Z2656,Z2656⟩,Z3839⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5335 u90 90),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6126,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),(R Z7159 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4243⟩⟩,⟨⟨⟨Z163,(R (R Z4731 u124 124) u127 127),Z163,Z163⟩,⟨Z1110,Z5544,Z1110,Z1110⟩,⟨(R (R Z2161 u46 46) u58 58),Z6720,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,(R Z7663 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4874 u76 76) u124 124),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1447,(R Z5741 u124 124),Z1447,Z1447⟩,⟨Z2401,(R (R Z6879 u108 108) u116 116),Z2401,Z2401⟩,Z3651⟩,⟨⟨Z653,(R Z5054 u124 124),Z653,Z653⟩,⟨Z1743,(R Z5856 u127 127),Z1743,Z1743⟩,⟨Z2677,Z7013,Z2677,Z2677⟩,(R Z3982 u76 76)⟩,⟨⟨Z869,(R Z5376 u90 90),Z869,Z869⟩,⟨(R u104 Z1954 104),(R Z6226 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),(R Z7223 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4308 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4328 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z5398 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1963 104),Z6322,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4737 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1124,(R Z5570 u124 124),Z1124,Z1124⟩,⟨(R Z2185 u108 108),(R Z6729 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3443,(R Z7708 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4887 u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R (R Z5749 u117 117) u127 127),Z1475,Z1475⟩,⟨(R u109 Z2429 109),Z6885,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3671⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5203 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1753,(R (R Z5862 u124 124) u127 127),Z1753,Z1753⟩,⟨(R Z2689 u20 20),(R Z7023 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4510 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z5416 u90 90) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),(R Z6434 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3207 126),Z7313,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,(R (R Z4782 u76 76) u124 124),Z287,Z287⟩,⟨(R u71 Z1163 71),Z5666,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2238 u108 108),Z6758,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z453,(R Z4936 u127 127),Z453,Z453⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5773 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨Z700,Z5268,Z700,Z700⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨Z2825,Z7061,Z2825,Z2825⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4583 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5471 u91 91) u124 124),Z1038,Z1038⟩,⟨(R u104 Z2073 104),Z6530,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3318,(R (R Z7393 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),(R Z4816 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1215 84),(R Z5694 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2255,Z6794,Z2255,Z2255⟩,Z3547⟩,⟨⟨Z517,(R Z5000 u124 124),Z517,Z517⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5799,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,Z3806⟩,⟨⟨Z769,(R (R Z5308 u117 117) u124 124),Z769,Z769⟩,⟨Z1826,Z6070,Z1826,Z1826⟩,⟨(R (R Z2877 u117 117) u127 127),Z7119,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4703 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5501 u91 91) u124 124),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z6658 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,(R Z7553 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4861 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5713 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6835 u108 108),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3596⟩,⟨⟨(R Z569 u28 28),(R Z5041 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6983,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5358 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1902 109),(R Z6154 u108 108),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2947 57),Z7181,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4384,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z5403 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z7275,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4744 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5576 u127 127),Z1128,Z1128⟩,⟨Z2194,Z6737,Z2194,Z2194⟩,⟨Z3452,(R (R Z7728 u108 108) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4892 u76 76) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,Z5754,Z1484,Z1484⟩,⟨(R u64 Z2460 64),Z6889,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3679⟩,⟨⟨Z680,(R (R Z5207 u90 90) u127 127),Z680,Z680⟩,⟨Z1759,(R Z5867 u127 127),Z1759,Z1759⟩,⟨Z2735,(R Z7031 u108 108),Z2735,Z2735⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5429 u91 91) u124 124),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2023 71),Z6458,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3219 64),Z7334,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z291,(R (R Z4790 u76 76) u90 90),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z5671 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6767,Z2243,Z2243⟩,⟨Z3506,(R Z7830 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z462,(R (R Z4950 u90 90) u124 124),Z462,Z462⟩,⟨Z1569,(R Z5777 u124 124),Z1569,Z1569⟩,⟨Z2560,(R Z6913 u108 108),Z2560,Z2560⟩,Z3780⟩,⟨⟨Z704,(R Z5275 u124 124),Z704,Z704⟩,⟨Z1796,Z6006,Z1796,Z1796⟩,⟨Z2830,Z7073,Z2830,Z2830⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z5479 u91 91) u124 124),Z1049,Z1049⟩,⟨(R u104 Z2077 104),Z6590,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3325,(R Z7430 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z317 7),(R Z4839 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),(R Z5698 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2259,Z6805,Z2259,Z2259⟩,Z3564⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5012,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),Z5804,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6950,Z2620,Z2620⟩,Z3823⟩,⟨⟨(R Z782 u32 32),(R (R Z5312 u124 124) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R u64 Z2896 64),Z7145,(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4715 u117 117) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5506 u91 91) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6694 u108 108) u116 116),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3388,Z7569,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z4865 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5720,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6859 u108 108),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3620⟩,⟨⟨(R Z621 u45 45),(R Z5046 u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1728,(R (R Z5848 u117 117) u124 124),Z1728,Z1728⟩,⟨Z2665,Z6989,Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5363 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6174,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7190,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R (R Z5407 u90 90) u127 127),Z928,Z928⟩,⟨(R u7 Z1995 7),(R Z6386 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7289 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4748 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5584 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z6746 u116 116),Z2210,Z2210⟩,⟨Z3458,(R Z7783 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4897 u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u125 125),Z5758,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u104 Z2489 104),Z6894,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3713⟩,⟨⟨Z687,(R (R Z5220 u91 91) u124 124),Z687,Z687⟩,⟨Z1763,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z7038,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4554,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R (R Z5452 u91 91) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2062 104),Z6490,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3237 u61 61),Z7346,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z296,(R (R Z4796 u76 76) u90 90),Z296,Z296⟩,⟨Z1177,(R Z5678 u124 124),Z1177,Z1177⟩,⟨Z2247,(R Z6775 u108 108),Z2247,Z2247⟩,⟨Z3522,(R Z7839 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4959 u91 91),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5781 u124 124),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6919,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u7 Z714 7),Z5293,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1813,Z6026,Z1813,Z1813⟩,⟨Z2849,Z7084,Z2849,Z2849⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4668 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5491 u91 91),Z1060,Z1060⟩,⟨(R u104 Z2081 104),Z6618,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3353,(R Z7475 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R Z4844 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z5703 u117 117) u124 124),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2264,(R Z6816 u116 116),Z2264,Z2264⟩,Z3570⟩,⟨⟨Z550,Z5018,Z550,Z550⟩,⟨(R u65 Z1689 65),(R Z5809 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6964,Z2651,Z2651⟩,Z3833⟩,⟨⟨Z799,(R (R (R Z5326 u90 90) u91 91) u127 127),Z799,Z799⟩,⟨(R u104 Z1845 104),Z6114,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2914 104),Z7151,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4228⟩⟩,⟨⟨⟨Z141,(R Z4726 u127 127),Z141,Z141⟩,⟨Z1104,(R Z5531 u127 127),Z1104,Z1104⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨Z3422,(R (R Z7628 u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z4870 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5737 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6867 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R u109 Z644 109),(R Z5051 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1735,(R (R Z5852 u124 124) u127 127),Z1735,Z1735⟩,⟨Z2671,Z7009,Z2671,Z2671⟩,Z3939⟩,⟨⟨(R u65 Z856 65),(R (R Z5372 u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1951 104),Z6206,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2957 121),Z7204,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5411 u90 90) u127 127),Z943,Z943⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6406,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3095 u28 28) u58 58),Z7296,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨Z267,(R Z4774 u76 76),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5661 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,Z6752,Z2232,Z2232⟩,⟨Z3472,(R Z7801 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5769,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2509 57),(R Z6899 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨Z693,(R Z5256 u124 124),Z693,Z693⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R u126 Z2815 126),(R Z7049 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4575 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5462 u91 91) u124 124),Z1023,Z1023⟩,⟨(R u104 Z2069 104),Z6510,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7370,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4803 u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1206 u32 32),(R Z5689 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2251,Z6782,Z2251,Z2251⟩,Z3533⟩,⟨⟨Z493,Z4969,Z493,Z493⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5786 u124 124),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2605,Z6925,Z2605,Z2605⟩,Z3799⟩,⟨⟨(R u7 Z722 7),(R Z5301 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),Z7107,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R Z5496 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2097 57),(R Z6638 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4848 u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R Z5707 u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6825 u108 108),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3589⟩,⟨⟨Z557,(R Z5027 u124 124),Z557,Z557⟩,⟨(R u65 Z1698 65),Z5838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6976,Z2657,Z2657⟩,Z3840⟩,⟨⟨Z811,(R Z5337 u90 90),Z811,Z811⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7160,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4732 u124 124) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6723,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,(R Z7669 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4875 u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5742 u127 127),Z1461,Z1461⟩,⟨Z2407,(R Z6880 u108 108),Z2407,Z2407⟩,Z3658⟩,⟨⟨Z654,(R Z5055 u127 127),Z654,Z654⟩,⟨Z1746,(R (R Z5858 u117 117) u124 124),Z1746,Z1746⟩,⟨Z2678,Z7015,Z2678,Z2678⟩,(R Z3984 u76 76)⟩,⟨⟨Z882,(R (R Z5378 u90 90) u117 117),Z882,Z882⟩,⟨Z1957,(R Z6286 u116 116),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z7227,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4356 u91 91) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5399 u90 90) u117 117),Z897,Z897⟩,⟨(R u104 Z1965 104),(R Z6334 u108 108),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),(R Z7261 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4739 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1125,(R Z5571 u127 127),Z1125,Z1125⟩,⟨Z2187,Z6731,Z2187,Z2187⟩,⟨Z3445,(R Z7714 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4888 u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R Z5750 u124 124),Z1476,Z1476⟩,⟨(R u109 Z2438 109),Z6886,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3674⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5204 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,(R (R Z5864 u117 117) u124 124),Z1754,Z1754⟩,⟨(R Z2690 u20 20),Z7024,(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),(R Z6442 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),Z7320,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z288,(R (R Z4783 u76 76) u127 127),Z288,Z288⟩,⟨(R u71 Z1165 71),(R Z5668 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2239 u108 108),(R Z6760 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3501,(R Z7827 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z456,(R Z4942 u90 90),Z456,Z456⟩,⟨(R u126 Z1546 126),Z5774,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6906,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨Z701,Z5270,Z701,Z701⟩,⟨Z1790,Z5994,Z1790,Z1790⟩,⟨Z2826,(R Z7064 u108 108),Z2826,Z2826⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4584 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5472 u91 91) u127 127),Z1044,Z1044⟩,⟨(R u104 Z2074 104),Z6570,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3319,(R Z7407 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R Z4819 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1217 96),Z5695,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2256,Z6795,Z2256,Z2256⟩,Z3548⟩,⟨⟨Z518,(R Z5001 u127 127),Z518,Z518⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5800 u124 124),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2612 u116 116),Z6937,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3808⟩,⟨⟨Z771,(R (R Z5309 u117 117) u127 127),Z771,Z771⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨Z2878,(R Z7124 u108 108),Z2878,Z2878⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5502 u91 91) u127 127),Z1082,Z1082⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6666 u116 116),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3384,Z7554,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R Z4862 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5715 u124 124),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6837 u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3606⟩,⟨⟨(R Z572 u28 28),Z5042,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1723,Z5844,Z1723,Z1723⟩,⟨(R Z2662 u116 116),Z6984,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5360 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z6158,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7184 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4388,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5404 u90 90) u117 117),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z7276 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5579 u124 124),Z1129,Z1129⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨Z3454,(R Z7729 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4893 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z5755,Z1485,Z1485⟩,⟨Z2461,Z6890,Z2461,Z2461⟩,Z3707⟩,⟨⟨Z682,(R Z5210 u91 91),Z682,Z682⟩,⟨Z1760,(R (R Z5868 u124 124) u127 127),Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7032 u108 108) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4544,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),(R (R Z5430 u91 91) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2057 104),Z6462,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u64 Z3220 64),Z7336,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z293,(R (R Z4792 u76 76) u90 90),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5673,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6768,Z2244,Z2244⟩,⟨Z3517,(R Z7832 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z473,(R (R Z4951 u90 90) u127 127),Z473,Z473⟩,⟨(R Z1574 u32 32),(R Z5778 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2563,(R Z6915 u116 116),Z2563,Z2563⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R Z5276 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1799,(R Z6014 u108 108),Z1799,Z1799⟩,⟨Z2836,Z7074,Z2836,Z2836⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4616 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1050,(R (R Z5480 u91 91) u127 127),Z1050,Z1050⟩,⟨(R u104 Z2078 104),(R Z6594 u116 116),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3326,(R Z7464 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),(R Z4840 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1222 96),Z5699,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2260,Z6806,Z2260,Z2260⟩,Z3566⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5015,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u1 Z1668 1),(R Z5805 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,(R Z6955 u108 108),Z2623,Z2623⟩,Z3825⟩,⟨⟨(R Z783 u32 32),(R (R Z5315 u90 90) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1834,(R Z6094 u116 116),Z1834,Z1834⟩,⟨(R (R Z2901 u40 40) u54 54),(R Z7148 u108 108),(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4716 u117 117) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5507 u91 91) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6698 u108 108),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3390,(R Z7608 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4866 u76 76) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5723 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R Z6861 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3633⟩,⟨⟨(R Z625 u45 45),Z5048,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1729,(R (R Z5849 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2667,Z7001,Z2667,Z2667⟩,Z3875⟩,⟨⟨(R u65 Z851 65),(R Z5368 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6182,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7191,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4415 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5408 u90 90) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),Z6390,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),(R Z7292 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4749 u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5585 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6748,Z2212,Z2212⟩,⟨Z3469,(R (R Z7792 u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u125 125),(R Z5759 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u104 Z2495 104),Z6895,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3715⟩,⟨⟨Z689,(R (R Z5221 u91 91) u127 127),Z689,Z689⟩,⟨Z1764,(R (R Z5872 u124 124) u127 127),Z1764,Z1764⟩,⟨(R u126 Z2809 126),Z7041,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4556,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5453 u91 91) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u104 Z2064 104),Z6498,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7349 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z297,(R (R (R Z4797 u76 76) u90 90) u124 124),Z297,Z297⟩,⟨Z1182,(R Z5679 u127 127),Z1182,Z1182⟩,⟨Z2248,(R Z6777 u116 116),Z2248,Z2248⟩,⟨Z3527,(R (R Z7849 u108 108) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4961 u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z5782 u127 127),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6920,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z716 7),Z5295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨Z2857,(R Z7093 u116 116),Z2857,Z2857⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4670 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5492 u91 91) u124 124),Z1070,Z1070⟩,⟨(R u104 Z2082 104),(R Z6622 u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3355,(R (R Z7484 u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4845 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),(R (R Z5704 u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2268,Z6818,Z2268,Z2268⟩,Z3572⟩,⟨⟨Z551,(R Z5019 u124 124),Z551,Z551⟩,⟨(R u65 Z1692 65),(R Z5814 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6965,Z2652,Z2652⟩,Z3835⟩,⟨⟨(R u96 Z800 96),(R Z5328 u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u104 Z1851 104),Z6118,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2920 104),(R Z7154 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4234⟩⟩,⟨⟨⟨Z156,(R Z4727 u127 127),Z156,Z156⟩,⟨Z1107,Z5537,Z1107,Z1107⟩,⟨(R (R Z2157 u46 46) u58 58),Z6717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3424,(R Z7639 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4871 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1364 u28 28),Z5738,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6870 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R Z646 u79 79),(R (R Z5052 u117 117) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1740,Z5854,Z1740,Z1740⟩,⟨Z2672,Z7010,Z2672,Z2672⟩,(R Z3974 u76 76)⟩,⟨⟨Z859,(R Z5373 u90 90),Z859,Z859⟩,⟨(R u104 Z1952 104),(R Z6218 u108 108),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2961 121),Z7208,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4506 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6414,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3204 126),Z7300,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R Z4775 u76 76),Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5662 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z3473,(R Z7812 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z436,(R Z4933 u117 117),Z436,Z436⟩,⟨(R u126 Z1535 126),(R Z5770 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩,⟨⟨Z695,(R Z5257 u127 127),Z695,Z695⟩,⟨Z1773,Z5970,Z1773,Z1773⟩,⟨(R u126 Z2816 126),Z7054,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z5463 u91 91) u127 127),Z1027,Z1027⟩,⟨(R u104 Z2070 104),(R Z6518 u108 108),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7373 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4806 u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5691 u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2252,Z6786,Z2252,Z2252⟩,Z3534⟩,⟨⟨Z503,Z4974,Z503,Z503⟩,⟨(R u96 Z1640 96),(R Z5787 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2607 u116 116),Z6926,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3800⟩,⟨⟨(R u7 Z723 7),(R Z5302 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨(R Z2874 u117 117),Z7109,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R (R Z5497 u91 91) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2112 121),Z6642,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,(R Z7518 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R Z4849 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5708,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6827 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3591⟩,⟨⟨Z559,Z5037,Z559,Z559⟩,⟨(R u65 Z1700 65),(R Z5839 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6978 u108 108),Z2658,Z2658⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R (R Z5338 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u45 45),Z6138,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2941 57),(R (R Z7168 u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4734 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,(R Z5549 u124 124),Z1119,Z1119⟩,⟨Z2171,Z6724,Z2171,Z2171⟩,⟨Z3430,(R Z7674 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4883 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5745 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2409,(R Z6881 u116 116),Z2409,Z2409⟩,Z3661⟩,⟨⟨Z657,(R (R Z5056 u124 124) u127 127),Z657,Z657⟩,⟨Z1749,(R (R Z5859 u117 117) u127 127),Z1749,Z1749⟩,⟨Z2680,Z7016,Z2680,Z2680⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R Z885 u20 20),(R (R Z5380 u90 90) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1960,Z6306,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7234 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4360 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R (R Z5401 u90 90) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1966 104),(R Z6342 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,(R Z4741 u76 76),Z194,Z194⟩,⟨Z1126,Z5572,Z1126,Z1126⟩,⟨(R Z2188 u108 108),Z6732,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3446,(R Z7716 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R Z4889 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,(R Z5751 u127 127),Z1479,Z1479⟩,⟨(R (R Z2452 u79 79) u127 127),Z6887,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3675⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5205 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,(R (R Z5865 u117 117) u127 127),Z1755,Z1755⟩,⟨(R Z2691 u20 20),(R Z7025 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4539 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5424 u91 91),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2021 71),Z6446,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3209 126),Z7325,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z289,(R (R Z4787 u76 76) u90 90),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5669,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2240 u108 108),(R Z6762 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3503,(R (R Z7828 u108 108) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z457,(R Z4946 u90 90),Z457,Z457⟩,⟨Z1553,(R Z5775 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z702,Z5272,Z702,Z702⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨Z2827,Z7070,Z2827,Z2827⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5474 u91 91),Z1046,Z1046⟩,⟨(R u104 Z2075 104),Z6574,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3321,(R Z7421 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4824 u76 76) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5696 u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2257,(R Z6802 u108 108),Z2257,Z2257⟩,Z3550⟩,⟨⟨Z519,(R Z5010 u124 124),Z519,Z519⟩,⟨Z1659,(R Z5801 u127 127),Z1659,Z1659⟩,⟨Z2613,Z6938,Z2613,Z2613⟩,Z3809⟩,⟨⟨(R Z779 u32 32),(R Z5310 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨Z2885,(R Z7126 u116 116),Z2885,Z2885⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,(R Z7563 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z4863 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5716 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6852 u108 108),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3611⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨Z1724,(R Z5845 u124 124),Z1724,Z1724⟩,⟨(R Z2663 u116 116),Z6986,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R (R Z5361 u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z6162 u116 116),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z7186 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4396,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R Z5405 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7279 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5580 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6741,Z2198,Z2198⟩,⟨Z3455,(R Z7778 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z421 65),(R Z4895 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z5756,Z1487,Z1487⟩,⟨(R u64 Z2464 64),Z6892,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3708⟩,⟨⟨Z683,(R Z5217 u91 91),Z683,Z683⟩,⟨Z1761,(R (R Z5869 u117 117) u124 124),Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7033 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4547 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5443 u91 91),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u104 Z2059 104),(R Z6478 u108 108),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 Z3221 64),Z7337,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z294,(R (R Z4793 u76 76) u90 90),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5676 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6772,Z2245,Z2245⟩,⟨Z3519,(R Z7837 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z484,(R Z4954 u91 91),Z484,Z484⟩,⟨(R Z1577 u32 32),(R Z5779 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2576,Z6917,Z2576,Z2576⟩,Z3783⟩,⟨⟨(R u7 Z710 7),Z5279,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z6018,Z1805,Z1805⟩,⟨Z2839,(R Z7078 u108 108),Z2839,Z2839⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4666 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z5489 u91 91),Z1051,Z1051⟩,⟨(R u104 Z2079 104),Z6602,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3351,(R Z7470 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4842 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1223 96),(R Z5700 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2261,Z6807,Z2261,Z2261⟩,Z3568⟩,⟨⟨Z547,Z5016,Z547,Z547⟩,⟨(R u1 Z1672 1),(R Z5806 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6957 u116 116),Z2632,Z2632⟩,Z3827⟩,⟨⟨(R Z784 u32 32),(R (R Z5317 u90 90) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1838,Z6102,Z1838,Z1838⟩,⟨(R u104 Z2907 104),Z7149,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4218⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4722 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5508 u91 91) u124 124) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,(R Z6702 u116 116),Z2136,Z2136⟩,⟨Z3413,(R Z7614 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4867 u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z5735,Z1355,Z1355⟩,⟨(R u126 Z2388 126),(R Z6865 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨(R u109 Z632 109),(R Z5049 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1731,(R Z5850 u124 124),Z1731,Z1731⟩,⟨Z2668,Z7002,Z2668,Z2668⟩,Z3880⟩,⟨⟨(R u65 Z853 65),(R (R Z5369 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6190,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7198 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4478,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5409 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6394 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),Z7293,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4750 u76 76) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5586 u124 124) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,Z6749,Z2226,Z2226⟩,⟨Z3470,(R Z7793 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4901 u76 76) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),(R Z5760 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6897 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3716⟩,⟨⟨Z690,(R Z5233 u124 124),Z690,Z690⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u126 Z2812 126),Z7042,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5454 u91 91),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u104 Z2067 104),Z6502,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7363,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z298,(R (R (R Z4798 u76 76) u90 90) u127 127),Z298,Z298⟩,⟨(R (R Z1203 u20 20) u32 32),Z5687,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2249,Z6778,Z2249,Z2249⟩,⟨Z3530,(R (R Z7851 u108 108) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4964 u91 91) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 Z1634 96),(R (R Z5784 u117 117) u124 124),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6921,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3793⟩,⟨⟨(R u7 Z719 7),(R Z5296 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,Z6034,Z1816,Z1816⟩,⟨Z2858,Z7095,Z2858,Z2858⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4671 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R Z5493 u91 91) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨Z3357,(R Z7488 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),(R Z4846 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1228 96),(R Z5705 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u109 Z2334 109),Z6822,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3574⟩,⟨⟨Z553,(R Z5020 u127 127),Z553,Z553⟩,⟨(R u65 Z1694 65),(R Z5815 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6971,Z2655,Z2655⟩,Z3837⟩,⟨⟨(R u96 Z804 96),(R Z5330 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u104 Z1857 104),Z6122,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7156 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4730 u124 124) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1109,(R Z5540 u124 124),Z1109,Z1109⟩,⟨(R (R Z2159 u46 46) u58 58),Z6719,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3425,(R Z7656 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R Z4873 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R Z5739 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6878 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨Z652,(R (R Z5053 u117 117) u127 127),Z652,Z652⟩,⟨Z1741,(R Z5855 u124 124),Z1741,Z1741⟩,⟨Z2674,(R Z7012 u108 108),Z2674,Z2674⟩,(R Z3976 u76 76)⟩,⟨⟨Z864,(R Z5375 u90 90),Z864,Z864⟩,⟨(R u104 Z1953 104),Z6222,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2962 121),(R Z7211 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4307 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4508 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6418,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3205 126),Z7308,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,(R Z4777 u76 76),Z269,Z269⟩,⟨(R u71 Z1158 71),Z5663,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2236 u108 108),Z6755,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3489,(R (R Z7813 u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z440,Z4934,Z440,Z440⟩,⟨(R u126 Z1536 126),Z5771,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),Z6901,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754⟩,⟨⟨Z696,(R Z5266 u124 124),Z696,Z696⟩,⟨Z1787,Z5974,Z1787,Z1787⟩,⟨(R u126 Z2818 126),Z7056,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4037 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4580,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z5466 u91 91),Z1030,Z1030⟩,⟨(R u104 Z2071 104),Z6522,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7377,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1210 96),(R Z5692 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2253,(R Z6789 u108 108),Z2253,Z2253⟩,Z3545⟩,⟨⟨Z514,(R Z4977 u124 124),Z514,Z514⟩,⟨(R u96 (R u92 Z1643 92) 96),(R (R Z5788 u124 124) u127 127),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R Z2608 u116 116),(R Z6928 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3801⟩,⟨⟨(R u7 Z725 7),(R Z5305 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R (R Z2875 u117 117) u127 127),Z7112,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4687 u124 124),Z87,Z87⟩,⟨Z1076,(R (R Z5498 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6646 u116 116),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3375,(R Z7548 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4857 u76 76) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),Z5710,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6832,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3593⟩,⟨⟨Z561,(R Z5038 u117 117),Z561,Z561⟩,⟨(R u65 Z1703 65),(R Z5841 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6979,Z2659,Z2659⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R Z5353 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u45 45),Z6142,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2945 57),(R Z7172 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4735 u76 76) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1121,(R Z5557 u124 124),Z1121,Z1121⟩,⟨Z2180,Z6725,Z2180,Z2180⟩,⟨Z3433,Z7675,Z3433,Z3433⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4884 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5746 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2427 u45 45),(R Z6883 u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3663⟩,⟨⟨Z663,(R Z5196 u90 90),Z663,Z663⟩,⟨Z1750,(R Z5860 u124 124),Z1750,Z1750⟩,⟨Z2683,(R Z7018 u108 108),Z2683,Z2683⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5381 u90 90) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1961 104),Z6314,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7241,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4312 u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28662 ok28662)
