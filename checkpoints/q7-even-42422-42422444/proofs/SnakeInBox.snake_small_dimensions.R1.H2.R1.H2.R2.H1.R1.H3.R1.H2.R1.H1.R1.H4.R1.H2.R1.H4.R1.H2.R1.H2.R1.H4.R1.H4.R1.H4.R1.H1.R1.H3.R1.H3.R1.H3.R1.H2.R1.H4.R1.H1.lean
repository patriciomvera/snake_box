import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s40544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 8191327234213792120864) (lf 155653)) (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 981902372551442496) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 6051162634893771505672) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3441003) (lf 7231952430489609371686) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 7896161321232462676012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101532535098123517960) (lf 1053954471447314508) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789404901) (lf 8781442887394336833544) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10537312389) (lf 1080963973643681803) (lf 8781532985775163473976) (lf 10537312389)) (node (lf 11745452199) (lf 981883683269722164) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1130511267736879112) (lf 14698586323) (lf 14698586323)) (node (lf 16175145137) (lf 7231862344203410636812) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888187405) (lf 1080987063388209163) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 8855491097756464660534) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 1130496976098770982) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 7231952420594004721684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8560054952304818077732) (lf 1335443)) (node (lf 125905692565637) (lf 1026906485403975708) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 1080987063388209216) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 8559955857719852957704) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 647199) (lf 3187075) (lf 8560181054193896308774) (lf 647199)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 1035944470984310868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 129207851638955) (lf 7969876220142187741192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12282224787) (lf 102263910547514) (lf 8781541996272953114686) (lf 12282224787)) (node (lf 97318457409680) (lf 8264979114614571089974) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 7231889365801174908940) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 8117288054694580748428) (lf 774704902110019612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1531963) (lf 1035930175722291258) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1130514568553513002) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7305631313796454940698) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 126456052375714) (lf 7822239236948668891180) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377182341) (lf 1035944469373550664) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118569510) (lf 6789140484234552836104) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288604689) (lf 1053928081825431563) (lf 8560199070791429079082) (lf 3288604689)) (node (lf 95119232770189) (lf 918833285130879028) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8855446081551400173658) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 6493920523659648335884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563844233) (lf 131948912050187) (lf 8781695136252470034526) (lf 14563844233)) (node (lf 12282388627) (lf 100064014368822) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 1130496975293464602) (lf 14564384967) (lf 14564384967)) (node (lf 16577667257) (lf 7305793435686459179020) (lf 16577667257) (lf 16577667257))) (node (node (lf 1302683) (lf 7822239228152575868956) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029082) (lf 8634112156672061128762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 1130522266074546232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 6125057710773940551712) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106507) (lf 3211615) (lf 8560262117887677497380) (lf 106507)) (node (lf 3825508361) (lf 981879282807078956) (lf 3825508361) (lf 3825508361)) (node (lf 126458200121538) (lf 1080990361923141704) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394278) (lf 7969741112153366380552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161191059) (lf 98965375156276) (lf 7969885249331675054128) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 98964502806580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173905) (lf 1035953267077333092) (lf 15101173905) (lf 15101173905)) (node (lf 132507192058031) (lf 7231817308207136849932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008792731) (lf 1080976068271767563) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 8412679167994082541622) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549287205854937160) (lf 1130511269347491872) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 137454792966332) (lf 6789122476433113088020) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 15100813471) (lf 918820090991345692) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705583) (lf 963882476215304256) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321437) (lf 1130514570432561222) (lf 15101321437) (lf 15101321437)) (node (lf 3506477) (lf 7305739403486046912544) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 7231871364596804927524) (lf 155659)) (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 1053959967663112256) (lf 4362477601) (lf 4362477601)) (node (lf 8634112179769926238370) (lf 6789032397843495747592) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 3244399) (lf 8191183122324250886182) (lf 112711552966797)) (node (lf 102815948431523) (lf 8265105209906579554348) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 8855401042256591503444) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582820) (lf 7453313342881852227592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14295408773) (lf 102258876825611) (lf 8560181064089500958776) (lf 14295408773)) (node (lf 16040452263) (lf 8855446060660679245876) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191093036038052151308) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 1080989262411497483) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322663) (lf 918836583665762362) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733439179) (lf 1130511269750145062) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 7231979442191768993812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3162443) (lf 7305703376888051138596) (lf 1089541)) (node (lf 1026915284114751620) (lf 1053928083168247836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 1080989262411497536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040484) (lf 7969687068957837836296) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1302673) (lf 85771235328007) (lf 8560289140584953397286) (lf 1302673)) (node (lf 26941055082509) (lf 819754092523339828) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8486484176279750525014) (lf 1679437) (lf 1679437)) (node (lf 9224435015574619766954) (lf 8560181037701221892104) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1515669) (lf 116553870213131) (lf 8781623061066245931070) (lf 1515669)) (node (lf 131953275011216) (lf 8855274924974350483510) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510330671253) (lf 1130534357749841932) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 8560054939110678544396) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615890572) (lf 8412490002516081475612) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814563866) (lf 8043699252721969889338) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305045) (lf 1130534359763107882) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7969741122048971030554) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 3825524773) (lf 8486322023603420708908) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276495052932) (lf 1008923970718318664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 7453223270889304653832) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187981) (lf 810742494416699403) (lf 7453313364872084783152) (lf 1187981)) (node (lf 103915728511141) (lf 1008905279020466228) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 8855473103149164445786) (lf 13758931085) (lf 13758931085)) (node (lf 62129856929871) (lf 7305577262904345001996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14564139169) (lf 112155286896651) (lf 14564139169) (lf 14564139169)) (node (lf 1482805) (lf 100064014434358) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1130511268944838682) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510550200) (lf 8191264172823892541452) (lf 16510550200) (lf 16510550200))) (node (node (lf 1826975) (lf 8486322014807327686684) (lf 1826975) (lf 1826975)) (node (lf 12685107381) (lf 1080966173606936634) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 1130511271360757822) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 6494001599448057430048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3514795) (lf 6494019617145101828134) (lf 1155211)) (node (lf 7046897713) (lf 1053936877918748716) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 131949851967560) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 6494019600652427411464) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 1026919680415924276) (lf 8560289146082511536176) (lf 12013756563)) (node (lf 4228259887) (lf 8412670159695316156468) (lf 4228259887) (lf 4228259887)) (node (lf 15034056848) (lf 1053968765098475622) (lf 15034056848) (lf 15034056848)) (node (lf 131957436268718) (lf 8781343810401557757964) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 120409073885339) (lf 1080980466318344203) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130531060557086752) (lf 14564384981) (lf 14564384981)) (node (lf 69826438225983) (lf 7969714097152671875092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008894837821505680) (lf 1008892084880932892) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251527134608588390430) (lf 1035940071326974016) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304993) (lf 1130534361642156102) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 8560118000500578123808) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8191102056431446442020) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 8265123215508996046876) (lf 3557072901) (lf 3557072901)) (node (lf 5033746499) (lf 1026940568519524416) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 8559919828922833928200) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7969849215037097885734) (lf 7527046286980976582794)) (node (lf 129204361715875) (lf 8486484153190006341676) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 8781478916191355863048) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117110136348821) (lf 963872580610506763) (lf 8560289150480558047288) (lf 117110136348821)) (node (lf 4362477615) (lf 1053941277307781172) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 1130488178260787212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 7010510422517748121612) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 126452293746699) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737953558581) (lf 1008908577555349562) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066907) (lf 1130525563401519142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 1368103) (lf 810742495758942252) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 126452293746752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 6789122469836043321352) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 819740903416971292) (lf 7010555475006696325162) (lf 1433759)) (node (lf 1351106279510458380) (lf 8412535051706494795828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 8634085150467459645526) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 8560262102494514708488) (lf 15906726093) (lf 15906726093))) (node (node (lf 1777825) (lf 123151745286151) (lf 8560181070686570725444) (lf 1777825)) (node (lf 3557187603) (lf 954863182198341686) (lf 3557187603) (lf 3557187603)) (node (lf 990909030104334484) (lf 1130504671472320532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 7453277316283856453644) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 810733699129049116) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 963872583295090746) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7231952423892539605018) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3227993) (lf 8560172045895129923620) (lf 73735)) (node (lf 3288653833) (lf 837764093523214380) (lf 3288653833) (lf 3288653833)) (node (lf 56630687899719) (lf 1053962166686400584) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 8781388844198808289288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 1026915279751708683) (lf 8781478938181588418608) (lf 11879587985)) (node (lf 130304007577741) (lf 1080962874132135988) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 8486529217773582450784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324327) (lf 8559955859918876213260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50029859676187) (lf 131948912115723) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387137825643986964) (lf 918834387998048310) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 1130525562596212762) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 6125012668180596998164) (lf 2056411) (lf 2056411))) (node (node (lf 53330676293661) (lf 7527109337371195686940) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 119852807815232) (lf 12685058205) (lf 12685058205)) (node (lf 123160269373654) (lf 1130525565012131902) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162411) (lf 8560036935707285307424) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3457381) (lf 7231916401692590342182) (lf 1155085)) (node (lf 10920940896786177097736) (lf 1026915279751938092) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729259986953) (lf 981896877409255500) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 6789194527430081380360) (lf 7047274597) (lf 7047274597))) (node (node (lf 10182836931262867980292) (lf 98964502642699) (lf 7969849224932702535736) (lf 10182836931262867980292)) (node (lf 7449468971) (lf 8043744285419708792884) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 7010483400919983849484) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043492070650799079562) (lf 1053962166686400519) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93696104730989123407855654) (lf 8412724203990356328502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 1130500274499485732) (lf 15101272277) (lf 15101272277)) (node (lf 925793) (lf 8191093040436098662420) (lf 925793) (lf 925793))) (node (node (lf 2886000675) (lf 1080949679992602652) (lf 2886000675) (lf 2886000675)) (node (lf 860289795624386718) (lf 963886874261880896) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 1130531064315183192) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7969849211738563002400) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 7010528450110397169700) (lf 1597573)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 119855223881792) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 6493920521460625080328) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385041) (lf 3506547) (lf 7969876236634862157862) (lf 385041)) (node (lf 8633859947400709554314) (lf 1008900882987483180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 8486529211176512684116) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245323) (lf 8191210127429340741640) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1761427) (lf 1035930178205564986) (lf 8560172060188781084734) (lf 1761427)) (node (lf 7583834161) (lf 7527109351664846848054) (lf 7583834161) (lf 7583834161)) (node (lf 1531272257522516036) (lf 1130496974353940492) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056371) (lf 8560036924712169029644) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638221) (lf 131949851967499) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639157) (lf 1080966172667019322) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 1130504672948715562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 127005338427555) (lf 810742499382820908) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377182403) (lf 1008918473160097864) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8560009900915381501960) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 85771235688476) (lf 8560081977201117233194) (lf 2214731789)) (node (lf 103915728511147) (lf 837768491032854580) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906480331) (lf 1035945570495938646) (lf 15906480331) (lf 15906480331)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805747849) (lf 126450682822667) (lf 8191327255104513048646) (lf 10805747849)) (node (lf 12148170915) (lf 1026920777310011446) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 7305739392490930634764) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829787) (lf 8412526031313100505116) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 981886981804605498) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1130531061630828592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 8560117997202043240474) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899020805) (lf 3473755) (lf 8781541981979301953572) (lf 4899020805)) (node (lf 7046750217) (lf 94562832351276) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821735768159698950) (lf 123153758814280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7010510420318724866056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 8560145030894435418160) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 981883680853655604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1053965466563592288) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 6272586616372495335436) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85231410240267290920763402) (lf 1008918473160097803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916265447589) (lf 8486457137089800208438) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 1130494776672829472) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 7305604288900155785236) (lf 2056381) (lf 2056381))) (node (node (lf 10625756967207516225552) (lf 8633913981795782049820) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244535) (lf 128649974579264) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177982622) (lf 1130522266879852612) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326251) (lf 7969786161343779700768) (lf 3326251) (lf 3326251)))) (node (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 8191147093527231856678) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 8265060173910305767468) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 8486529206778466173004) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 7453277314084833198088) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147925139) (lf 954863182198259723) (lf 7453367412465659838520) (lf 12147925139)) (node (lf 11879702699) (lf 963869284760207412) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 6125057699778824273932) (lf 16175194289) (lf 16175194289))) (node (node (lf 1286173) (lf 119855223881739) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 8486529194683838267446) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1130514568150859812) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8191102047635353419796) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 85770363273244) (lf 12013838499) (lf 12013838499)) (node (lf 105015575691422) (lf 1035944469373550656) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772459235) (lf 1130534363923857512) (lf 15772459235) (lf 15772459235)) (node (lf 3473719) (lf 8560172043696106668064) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 8781695102167609573408) (lf 286725)) (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 4362592305) (lf 1008923970718318656) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3457387) (lf 7305739406784581795878) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1080976069211586636) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 7010591485112017682440) (lf 15638257893) (lf 15638257893))) (node (node (lf 12147990677) (lf 100064014286859) (lf 7453376419664914595896) (lf 12147990677)) (node (lf 12819226795) (lf 8412724202890844700724) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1130512367248523272) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 7305649320498383061004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279039888305635348) (lf 123153758814219) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819292339) (lf 1053942376819408950) (lf 12819292339) (lf 12819292339)) (node (lf 12765570287405265141786) (lf 1130500274633703462) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 7305739396888977145876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3342663) (lf 6789194542823244169252) (lf 1597587)) (node (lf 125906229436549) (lf 8634112140179386712092) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 123153758814272) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 5903651732698609958920) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3219847) (lf 7969903258232626429990) (lf 647215)) (node (lf 26941055131685) (lf 1035922480751755308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173263995018) (lf 8855491114249139077204) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9224444023324234498250) (lf 8191237149027105013768) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 117659959279762) (lf 4832362507) (lf 7969903271426765963326) (lf 117659959279762)) (node (lf 131953275027628) (lf 8412553067204515938358) (lf 131953275027628) (lf 131953275027628)) (node (lf 117112149942421) (lf 1130514566540247052) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 774704902646890524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576050203) (lf 1053944574500208698) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 1130522265135022122) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 8781478931584518651940) (lf 13221568645)) (node (lf 126456052433063) (lf 7896026213243641315372) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964839618) (lf 1053958868151468104) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 7010501413119470108680) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9731940489) (lf 1080949679992307723) (lf 7010591507102250238000) (lf 9731940489)) (node (lf 130303739125925) (lf 954862082686713908) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1008926171754922074) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999))) (node (node (lf 14564139157) (lf 131950724382784) (lf 14564139157) (lf 14564139157)) (node (lf 12550824099) (lf 1008906378532159542) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1130500273828397082) (lf 122609976631495) (lf 122609976631495)) (node (lf 15638143161) (lf 8191237151226128269324) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819095707) (lf 7896026204447548293148) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150619963546) (lf 8855473085556978401338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1130525564609478712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 6493992592248802672672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 221195) (lf 3277151) (lf 8781623046772594769956) (lf 221195)) (node (lf 7046897701) (lf 1008900880973955116) (lf 7046897701) (lf 7046897701)) (node (lf 15436792007) (lf 126452293746760) (lf 15436792007) (lf 15436792007)) (node (lf 8781695141208057757862) (lf 8191102041038283653128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269907) (lf 98960878764043) (lf 8560181059691454447664) (lf 1269907)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 8855491123045232099428) (lf 16174915729) (lf 16174915729)) (node (lf 131407411994799) (lf 7305604284502109274124) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 112158642372619) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 8486466144289054965814) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549291054346977352) (lf 1130512368859136032) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8523735135) (lf 7010483405318030360596) (lf 8523735135) (lf 8523735135))) (node (node (lf 10805813393) (lf 954848888547180572) (lf 10805813393) (lf 10805813393)) (node (lf 69823216672799) (lf 981896874993221696) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 7453313356075991760928) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 7305658340891777351716) (lf 286739)) (node (lf 3557072931) (lf 8486466129995403804700) (lf 3557072931) (lf 3557072931)) (node (lf 1597507) (lf 1080981565829988416) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 8560118003799113007142) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 8412679162496524402732) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 963886876946251860) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 7969822176946659196936) (lf 1925227) (lf 1925227))) (node (node (lf 14295670933) (lf 102263910039610) (lf 8781541992974418231352) (lf 14295670933)) (node (lf 16040583343) (lf 1008905281033994292) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 8560027917512914272268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397517) (lf 125352782102539) (lf 88521223397517) (lf 88521223397517)) (node (lf 16577454263) (lf 954865381221597242) (lf 16577454263) (lf 16577454263)) (node (lf 121510733439131) (lf 1130512369261789222) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 8560145015501272629268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3195211) (lf 7453277329477995986980) (lf 872488965)) (node (lf 1026919682161262724) (lf 1080949680932519964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55530505183301) (lf 125352782102592) (lf 55530505183301) (lf 55530505183301)) (node (lf 1044961022799544484) (lf 6051252706886319079432) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1433745) (lf 774704907143184412) (lf 8781650069469870669862) (lf 1433745)) (node (lf 11068262641749675245580) (lf 819754093060210740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 981902374967394390) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 8781541966586139164680) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1777813) (lf 117653516058631) (lf 8560289153779092930622) (lf 1777813)) (node (lf 1466419) (lf 837769594705231926) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 1130488178797658132) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798679) (lf 6789194529629104635916) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 918836587021303866) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 1130504673351368752) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8560036932408750424090) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7453367401470543560740) (lf 11074183301)) (node (lf 2617548809) (lf 8855256905078282829868) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 1053959967663112264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 7969732104954111623176) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715081) (lf 837764098019508268) (lf 7969822198936891752496) (lf 10805715081)) (node (lf 97318390243469) (lf 1026919677798383668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 1035947769519194202) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 7453151215494289850380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14564139145) (lf 116553870278663) (lf 14564139145) (lf 14564139145)) (node (lf 1387139475112869924) (lf 7896125297933001785398) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038151) (lf 1130512368456482842) (lf 14967038151) (lf 14967038151)) (node (lf 135255501242552) (lf 8560199054298754662412) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14966841503) (lf 819740902544556060) (lf 14966841503) (lf 14966841503)) (node (lf 12685107373) (lf 112155286896704) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 1130512370872401982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408169) (lf 6789149504627947126816) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1269899) (lf 3375461) (lf 6789167522324991524902) (lf 1269899)) (node (lf 7046832137) (lf 1080958476085624876) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 6789167505832317108232) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 1035926879670681652) (lf 8781695110963702595632) (lf 14161240211)) (node (lf 7449485359) (lf 8486457135990288580660) (lf 7449485359) (lf 7449485359)) (node (lf 16107798672) (lf 1080990362862747750) (lf 16107798672) (lf 16107798672)) (node (lf 131957436235950) (lf 6051252709085342334988) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 120409073901723) (lf 116556688949259) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930791) (lf 8486484158687564480566) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272279) (lf 1130534359092019232) (lf 15101272279) (lf 15101272279)) (node (lf 1040497) (lf 7010501419716539875348) (lf 1040497) (lf 1040497))) (node (node (lf 1335331) (lf 1026906483658850332) (lf 1335331) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 1053954470104891456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272225) (lf 1130522267282505802) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 8781478929385495396384) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8560036937906308562980) (lf 1138821)) (node (lf 6778429477) (lf 8486484144393913319452) (lf 6778429477) (lf 6778429477)) (node (lf 13356277955) (lf 1035947767908483136) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 5682263782215928414216) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 8191210143922015158310) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 981879285223211052) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385855918090) (lf 8486511196778003169364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 7231979435594699227144) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136283269) (lf 981886982677020730) (lf 8781695115361749106744) (lf 117110136283269)) (node (lf 4362477613) (lf 1080962875072053300) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1130491476795719692) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186381) (lf 126453166358630) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825655861) (lf 1026922976333267002) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 1130531060959739942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7969885233938512265236) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 8781442902787499622436) (lf 1409392645)) (node (lf 6912663591) (lf 7822230229749414133804) (lf 6912663591) (lf 6912663591)) (node (lf 97926681079912863791333380) (lf 1080992560946430016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 7231844327605877866504) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95668115996810) (lf 837755296490422283) (lf 7305703380186586021930) (lf 95668115996810)) (node (lf 1351104630041640972) (lf 8486322028001467220020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 182524098150412) (lf 8855446079352376918102) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906726061) (lf 8560289124092278980616) (lf 15906726061) (lf 15906726061))) (node (node (lf 1515657) (lf 123151745286155) (lf 8191327254005001420868) (lf 1515657)) (node (lf 3959873587) (lf 963870381587300406) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 1130507970007253012) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023639) (lf 7969786150348663422988) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 7822230220953321111580) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648939) (lf 8265123232001670463546) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 7305739400187512029210) (lf 3326235) (lf 3326235)))) (node (node (node (lf 319495) (lf 3277145) (lf 7969885242734605287460) (lf 319495)) (node (lf 7046832167) (lf 8043618180232095678508) (lf 7046832167) (lf 7046832167)) (node (lf 98530627489893313900199942) (lf 119855223881800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 6272640657369000624136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1319057) (lf 1026915282369413164) (lf 7231979457584931782704) (lf 1319057)) (node (lf 103915460010125) (lf 98964502741044) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1026943868799320160) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 8781316788803793485836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 50029725442067) (lf 8456306699) (lf 50029725442067) (lf 50029725442067)) (node (lf 1387139475112755220) (lf 7896161326730020814902) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777753) (lf 1130531060154433562) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 6789095454835348815892) (lf 2056379) (lf 2056379))) (node (node (lf 10625612834976808796176) (lf 8043618171436002656284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12684992669) (lf 123151745351744) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973726) (lf 1130531062570352702) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195179) (lf 6789167519026456641568) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217707533) (lf 3506533) (lf 7305703377987562766374) (lf 42334217707533)) (node (lf 10920940896786848202760) (lf 1035922479140896812) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745221) (lf 8412724216084984234060) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 7010555456314998652936) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981046450943836164) (lf 837769595577647158) (lf 8191210153817619808312) (lf 10182981046450943836164)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1130491476527284232) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 7231844329804901122060) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618172539944263818) (lf 1053962166686400523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11437512784544570728498) (lf 8486511180285328752694) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 15101272277) (lf 1130504672546062372) (lf 15101272277) (lf 15101272277)) (node (lf 925761) (lf 8560027921910960783380) (lf 925761) (lf 925761))) (node (node (lf 3422871587) (lf 85770363207708) (lf 3422871587) (lf 3422871587)) (node (lf 105015844192430) (lf 981901273039798336) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 1130534362850115672) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8560145022098342395936) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7305676355290286866468) (lf 1204363)) (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1026943867054456896) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 6789068426640514777096) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 647185) (lf 3539315) (lf 8191237165519779430438) (lf 647185)) (node (lf 8633913991695816810634) (lf 8486529189186280128556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 1026937271729553492) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 8560145008904202862600) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1499295) (lf 1053944576715079738) (lf 7969885257028256448574) (lf 1499295)) (node (lf 91882494649641645491191824) (lf 7822257256844736544822) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522515988) (lf 1130500272888872972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 8781397853597086302220) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 6641602571436743295004) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416639157) (lf 102263037624378) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 7453313358275015016484) (lf 4630814725)) (node (lf 127005875298467) (lf 6863008545114027376684) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 1035940071326974024) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 6125057697579801018376) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 7010591503803715354666) (lf 3288473613)) (node (lf 97318390292621) (lf 8264979113515059462196) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 1053959969005453398) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416458901) (lf 126453166161984) (lf 8560262136579375169606) (lf 12416458901)) (node (lf 12148170899) (lf 1035927976698970166) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1130491477735243802) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8560117989505461846028) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319071) (lf 810733703289798684) (lf 1319071) (lf 1319071)) (node (lf 105015911211163) (lf 8486511182484352008250) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1130534360165761072) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 7969849208440028119066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899086345) (lf 3490139) (lf 8191264186018032074788) (lf 4899086345)) (node (lf 3825606693) (lf 918828887084367916) (lf 3825606693) (lf 3825606693)) (node (lf 127008023044291) (lf 1053967664244621384) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7231871349203642138632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220755) (lf 94566456066059) (lf 7305793455477668479024) (lf 1220755)) (node (lf 8707655931444491223180) (lf 1008905279020531764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1080987064327864416) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 6493947545257412608012) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590831888008332066826) (lf 1026932871938015243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 8634031089679745056822) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 1130496975696117792) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 7969687075554907602964) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516209168) (lf 8855274910680699322396) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956091) (lf 131948912115776) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1130525565414785092) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8560081971703559094304) (lf 3375405) (lf 3375405)))) (node (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8412634126500250615852) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532535098123534404) (lf 8634103159368411021388) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584161893) (lf 7969786148149640167432) (lf 7584161893) (lf 7584161893))) (node (node (lf 14295408787) (lf 1008906378532012043) (lf 7969876246530466807864) (lf 14295408787)) (node (lf 11879702695) (lf 8265123228703135580212) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1130500272620437512) (lf 6107586627) (lf 6107586627)) (node (lf 16175177961) (lf 6272631652368769122316) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143888236565) (lf 119856096591962) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 8634103147273783115830) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 8560036929110215540756) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 918820094346887196) (lf 15235063971) (lf 15235063971)) (node (lf 860289795624386718) (lf 1053958868151468096) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7969885240535582031904) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 6494001601647080685604) (lf 548869)) (node (lf 15235113123) (lf 954848891365916700) (lf 15235113123) (lf 15235113123)) (node (lf 4362592289) (lf 1026938369496236096) (lf 4362592289) (lf 4362592289)) (node (lf 15772442819) (lf 6272523563778688778248) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 3506539) (lf 7453313359374526644262) (lf 95118293049477)) (node (lf 102816082665643) (lf 8486457131592242069548) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174317131) (lf 8412679184486756958292) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175145191) (lf 7231952413996934955016) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295474325) (lf 100064887291958) (lf 7969885253729721565240) (lf 14295474325)) (node (lf 16040452267) (lf 8486511179185817124916) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7453223273088327909388) (lf 811091) (lf 811091))) (node (node (lf 1279039888305635340) (lf 1035953267949748324) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12282388647) (lf 1080963974583681078) (lf 12282388647) (lf 12282388647)) (node (lf 122610379350219) (lf 1130504672680280102) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 8191183112428646236180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3457353) (lf 7010555471708161441828) (lf 1597603)) (node (lf 810742502000967812) (lf 8855473069064303984668) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 1035953265466703936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 6125012661583527231496) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 8191327237512327004198) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1053936879261270060) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 1053958869493825620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234498218) (lf 8560172030501967134728) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1319061) (lf 112155286831115) (lf 8191327250706466537534) (lf 1319061)) (node (lf 1080961229026328720) (lf 8486340043499488362550) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510599237829) (lf 1130525561656688652) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800679) (lf 7453250294686092181516) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414157133615939724) (lf 7822194192156302082076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629418) (lf 1080966172667084858) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 1130525563669954602) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 7969732114849716273178) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 1035927981531652258) (lf 8264961094718503436332) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954875284410613892) (lf 116556688949320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 7231862342004387381256) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715085) (lf 85770362912779) (lf 7231952435987167510576) (lf 10805715085)) (node (lf 103915460059277) (lf 963869282075672628) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 1026940570264436826) (lf 14832738501) (lf 14832738501)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416458889) (lf 8456241163) (lf 12416458889) (lf 12416458889)) (node (lf 12550824083) (lf 1035927976699035702) (lf 12550824083) (lf 12550824083)) (node (lf 14967038163) (lf 1130504671874973722) (lf 14967038163) (lf 14967038163)) (node (lf 16510681304) (lf 7969885229540465754124) (lf 16510681304) (lf 16510681304))) (node (node (lf 14966579355) (lf 8264961085922410414108) (lf 14966579355) (lf 14966579355)) (node (lf 9224218816401005428890) (lf 1035930177333149754) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424395685918) (lf 1130531062167699512) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 7969732118148251156512) (lf 3277089) (lf 3277089)))) (node (node (node (lf 352267) (lf 3318163) (lf 8560289139485441769508) (lf 352267)) (node (lf 7046733833) (lf 1026915279751872556) (lf 7046733833) (lf 7046733833)) (node (lf 126458200121538) (lf 1080992560946430024) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 8560036922513145774088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1466515) (lf 918833285130780683) (lf 7969903263730184568880) (lf 1466515)) (node (lf 3288719403) (lf 918833288486420532) (lf 3288719403) (lf 3288719403)) (node (lf 16175079569) (lf 1053967665586847844) (lf 16175079569) (lf 16175079569)) (node (lf 131957436268774) (lf 7453178237092054122508) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 102814874558611) (lf 1026937269984591883) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 8634040096878999814198) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509781) (lf 1130514567882424352) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523735103) (lf 7231844334202947633172) (lf 8523735103) (lf 8523735103))) (node (node (lf 15100813469) (lf 963856087936139292) (lf 15100813469) (lf 15100813469)) (node (lf 96111964126363120197550110) (lf 1008918473160097856) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321377) (lf 1130525565549002822) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 7969822190140798730272) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3326271) (lf 7453232293481722200100) (lf 548883)) (node (lf 3557138469) (lf 8855401011470265925660) (lf 3557138469) (lf 3557138469)) (node (lf 4765294659) (lf 117656200593472) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 7453115184498247565320) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 8781478932684030279718) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 8855401020266358947884) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979607107) (lf 8265123246295321624660) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 8191183105831576469512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339626117) (lf 102259413696523) (lf 8560199078488010473528) (lf 99516339626117)) (node (lf 8781505959783715651750) (lf 1026919679543509044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 6494001588452941152268) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638235) (lf 125353654730852) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651925158) (lf 963872580610555962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1130514568285077542) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 7969786163542802956324) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 6715425585324827770924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1053968763756265536) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 6125039683181291503624) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1302667) (lf 810733698323546123) (lf 8781695105466144456742) (lf 1302667)) (node (lf 1351106279510458404) (lf 8043600170231632674868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 182524098199620) (lf 8412724221582542372950) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177963) (lf 7969903241739952013320) (lf 16175177963) (lf 16175177963))) (node (node (lf 1319049) (lf 117653516058635) (lf 8781695118660283990078) (lf 1319049)) (node (lf 3691421747) (lf 100060390490166) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 1130491477332590612) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559987) (lf 8265096210403906191418) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101304989) (lf 1130507971886301232) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 7046750245) (lf 819749698637578284) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276964839556) (lf 117656200593480) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805324288167) (lf 8191093033839028895752) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456905) (lf 94562295316491) (lf 8191183127821809025072) (lf 11879456905)) (node (lf 130304007577765) (lf 1035926877187342388) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 1053962168028708954) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 7969660049559096819724) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 972878685320413320) (lf 126453166161992) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1387139475112869908) (lf 8265060179407863906358) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577716439) (lf 1130514567479771162) (lf 16577716439) (lf 16577716439)) (node (lf 15571026104) (lf 8781695091172493295628) (lf 15571026104) (lf 15571026104))) (node (node (lf 1318945) (lf 837755296893321244) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 116553870278720) (lf 12685107357) (lf 12685107357)) (node (lf 123710025162911) (lf 1130514569895690302) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457321) (lf 7010510433512864399392) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1400971) (lf 3391845) (lf 6789194543922755797030) (lf 1400971)) (node (lf 7046897673) (lf 94566456229932) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745223) (lf 954875279644983372) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 7453250292487068925960) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 1053941275965161483) (lf 7231979461982978293816) (lf 1220629)) (node (lf 3154468903) (lf 8634031088580233429044) (lf 3154468903) (lf 3154468903)) (node (lf 131956429389968) (lf 1080992561886003306) (lf 131956429389968) (lf 131956429389968)) (node (lf 131407344877742) (lf 6125039685380314759180) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 120409073868947) (lf 117656200593419) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 8634058111277509328950) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272279) (lf 1130494776941264932) (lf 15101272279) (lf 15101272279)) (node (lf 1040481) (lf 7231862348601457147924) (lf 1040481) (lf 1040481))) (node (node (lf 2617548835) (lf 1035913683047809052) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 1080976068271767616) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714764448) (lf 1130525565817438282) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473717) (lf 7231979448788838760480) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8781397866791225835556) (lf 1204357)) (node (lf 55528894341157) (lf 8634058096983858167836) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1053962166686400576) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 5903624711100845686792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 139275) (lf 3391859) (lf 8560145025396877279270) (lf 139275)) (node (lf 129205167022243) (lf 8412724198492798189612) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 7305766411889671651336) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7822230220957683957892) (lf 1026922976333217803) (lf 7305793463174249873470) (lf 7822230220957683957892)) (node (lf 7583703085) (lf 837769590544482358) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369429) (lf 1130493675819008012) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 7969741114352389636108) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230797) (lf 1080992560946429963) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543159) (lf 1035930175722225722) (lf 4362543159) (lf 4362543159)) (node (lf 120410684874907) (lf 1130534359494672422) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8191327227616722354196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 7010591500505180471332) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 128651317035072) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 7305631303900850290696) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 85766202163207) (lf 7453277332776530870314) (lf 1187857)) (node (lf 1351106279510409228) (lf 8855256909476329340980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758980293) (lf 1008923972731666518) (lf 13758980293) (lf 13758980293)) (node (lf 16175177957) (lf 8781695088973470040072) (lf 16175177957) (lf 16175177957))) (node (node (lf 1777801) (lf 125351036977163) (lf 8560262135479863541828) (lf 1777801)) (node (lf 12282405043) (lf 981884780365217846) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 8560081960708442816524) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 7896017197248293535772) (lf 6375596059) (lf 6375596059)) (node (lf 103916399648923) (lf 8486484160886587736122) (lf 103916399648923) (lf 103916399648923)) (node (lf 8265136760400524181660) (lf 1130522265537675312) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375389) (lf 7969822186842263846938) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3359067) (lf 8191246171619522560036) (lf 581639)) (node (lf 3825524745) (lf 8633913990591875072044) (lf 3825524745) (lf 3825524745)) (node (lf 98531217785703672605851654) (lf 1035951066443415624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1450129) (lf 1035922481624170540) (lf 7305766433879904206896) (lf 1450129)) (node (lf 130303739076749) (lf 918833285130944564) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 6051225687487578062860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 50031738724379) (lf 954875276826345483) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 8265096208204882935862) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 7010456383720266088468) (lf 2056429) (lf 2056429))) (node (node (lf 10625756950164884652048) (lf 8264979100320919928860) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 851282596235411612) (lf 125351037042752) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123160269373598) (lf 1130534361105285182) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244331) (lf 7969759139746015428640) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 7453277330577507614758) (lf 42334217805837)) (node (lf 10920940896786848186376) (lf 94566456295468) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933166948361) (lf 8634085144969901506636) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161895) (lf 7231916385199915925512) (lf 7584161895) (lf 7584161895))) (node (node (lf 10182981059645553156100) (lf 100059853537291) (lf 8560145035292481929272) (lf 10182981059645553156100)) (node (lf 7449468967) (lf 8634040095779488186420) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 16175194345) (lf 7305631306099873546252) (lf 16175194345) (lf 16175194345))) (node (node (lf 8043618171440365453450) (lf 1053962168901124186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11437512781245968695334) (lf 8855446061760190873654) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1777877) (lf 1130507971080994852) (lf 1777877) (lf 1777877)) (node (lf 794689) (lf 6494001592850987663380) (lf 794689) (lf 794689))) (node (node (lf 11208532131) (lf 954848888547246108) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192414) (lf 1008922871206674496) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 1130531064717836382) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 7305793446681575456800) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 7453250307880231714852) (lf 1335435)) (node (lf 99517413499013) (lf 8855446047466539712540) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 1035951066443415616) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7969660047360073564168) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 3252619) (lf 7969885243834116915238) (lf 385031)) (node (lf 8633913990596238000266) (lf 8855464070661142249516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 8634112170965712289876) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 8781505937789120135176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1761439) (lf 1080966172666970123) (lf 8191246185913173721150) (lf 1761439)) (node (lf 132503030849709) (lf 7896044233139708969014) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 1130507969470382092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 6789167508031340363788) (lf 1859763) (lf 1859763))) (node (node (lf 103914386137229) (lf 6715389547731715719196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515703) (lf 981886979388538938) (lf 1515703) (lf 1515703)) (node (lf 9224362949183415074970) (lf 1130511270018580522) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7969822192339821985828) (lf 9463472261)) (node (lf 100067236438178) (lf 819749694476828716) (lf 100067236438178) (lf 100067236438178)) (node (lf 117111747289221) (lf 112158642372680) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 6272631650169745866760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731785) (lf 1026906486276390940) (lf 8560118005998136262698) (lf 2214731785)) (node (lf 130304007577771) (lf 837768495193604148) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849541) (lf 1080981566769725526) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563942549) (lf 128649974513675) (lf 8560289158177139441734) (lf 14563942549)) (node (lf 12550856883) (lf 1053942375476887606) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1130493676758532122) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798361) (lf 7453340366678639755276) (lf 16577798361) (lf 16577798361))) (node (node (lf 12819112095) (lf 6863008536317934354460) (lf 12819112095) (lf 12819112095)) (node (lf 102816351084699) (lf 1008908579568877626) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 1130507972423172152) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 7969885237237047148570) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 8560199067492894195748) (lf 9740205138888510980100)) (node (lf 3288637449) (lf 954857684640202796) (lf 3288637449) (lf 3288637449)) (node (lf 14362927298) (lf 125352782102600) (lf 14362927298) (lf 14362927298)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 837768490630152203) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 1035926877187407924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 8634112179761805312100) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 6789095450437302304780) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590957989897477251082) (lf 1035940073810214988) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103915996881045) (lf 954863185017077814) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 1130500274231050272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941693) (lf 6051252713483388846100) (lf 1941693) (lf 1941693))) (node (node (lf 10805829789) (lf 837755301054070812) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956087) (lf 8456306752) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1130531062973005892) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 7010591498306157215776) (lf 3440941) (lf 3440941)))) (node (node (node (lf 81000834017453136398098442) (lf 3539303) (lf 8781442903887011250214) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 8486421102795223040044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532526851584983048) (lf 1026932873683042380) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047258185) (lf 8191147077034557440008) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339626131) (lf 1026920777309929483) (lf 8191237175415384080440) (lf 99516339626131)) (node (lf 12819243183) (lf 8634058110177997701172) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 1130504670667014152) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856689) (lf 6789140486433576091660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236557) (lf 1026943867054456843) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308727) (lf 1026920779055136822) (lf 12819308727) (lf 12819308727)) (node (lf 1558297154224275530) (lf 1130531060825522212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 7969786154746709934100) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 7896161312436369653788) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228145) (lf 1080980466318344256) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 8560181050895361425440) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 6789149506826970382372) (lf 155655)) (node (lf 8338730055520019054755) (lf 8043744272225569259548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737953509409) (lf 1035945568885194816) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772442787) (lf 6493884492663606050824) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 3539307) (lf 7969822193439333613606) (lf 112710479093893)) (node (lf 129204361732267) (lf 954857687458938924) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 8634040113371674230868) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175145189) (lf 7305739390291907379208) (lf 16175145189) (lf 16175145189))) (node (node (lf 12147925125) (lf 102258876825607) (lf 8191246182614638837816) (lf 12147925125)) (node (lf 12819226791) (lf 8634085131775761973300) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1130522262853320712) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7969732107153134878732) (lf 811059) (lf 811059))) (node (node (lf 1279038238836817932) (lf 1053967664244621323) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292327) (lf 102259413745722) (lf 12819292327) (lf 12819292327)) (node (lf 122610379350171) (lf 1130507971215212582) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 873787397950750852) (lf 3490121) (lf 7231916400593078714404) (lf 873787397950750852)) (node (lf 1026919682631049378) (lf 1035913684658733084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1053967664244621376) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 6789095448238279049224) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187979) (lf 3383707) (lf 8560262118987189125158) (lf 1187979)) (node (lf 24741897609229) (lf 1080958477025542188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173196812426) (lf 1080980467258097748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 7969885227341442498568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220745) (lf 116553870213127) (lf 8560262132181328658494) (lf 1220745)) (node (lf 131953275027600) (lf 8633913996089433210934) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311307415701) (lf 1130531059214909452) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 7969759128750899150860) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414155484147122316) (lf 7895981168451274506268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629402) (lf 102263037689914) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 1130531061228175402) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 6789149501329412243482) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 8560145024297365651492) (lf 11074117765)) (node (lf 3288653861) (lf 8412535047308448284716) (lf 3288653861) (lf 3288653861)) (node (lf 1026932878448541828) (lf 981902372551442504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 7305649318299359805448) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 85771236130844) (lf 7305739412282139934768) (lf 11879456909)) (node (lf 130303739125901) (lf 981883680853590068) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906480325) (lf 8634112174264247173210) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 7231790286609372577804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563942537) (lf 9329164352) (lf 14563942537) (lf 14563942537)) (node (lf 6863008549520194945170) (lf 1053942375476953142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134471) (lf 1130507970409906202) (lf 14430134471) (lf 14430134471)) (node (lf 16510681272) (lf 8560181039900245147660) (lf 16510681272) (lf 16510681272))) (node (node (lf 1564831) (lf 8412535038512355262492) (lf 1564831) (lf 1564831)) (node (lf 9224227823600260169882) (lf 1053944575842664506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658223678075989245982) (lf 1130534360702631992) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 8560027928508030550048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3342687) (lf 8781695104366632828964) (lf 614411)) (node (lf 3825606665) (lf 1035922479140831276) (lf 3825606665) (lf 3825606665)) (node (lf 48933166964805) (lf 128651317035080) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 8781397851398063046664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1728659) (lf 1026919677798285323) (lf 8560262124484747264048) (lf 1728659)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 16107962572) (lf 1080989263351119972) (lf 16107962572) (lf 16107962572)) (node (lf 1080995317913796782) (lf 7969687071156861091852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120407060603027) (lf 1053958868151468043) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 963870384271835190) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384981) (lf 1130525562998865952) (lf 14564384981) (lf 14564384981)) (node (lf 8523604031) (lf 7305631310497920057364) (lf 8523604031) (lf 8523604031))) (node (node (lf 123705863938193) (lf 981870486714056732) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856825886) (lf 1026932871938015296) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 1130531063107223622) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 8191183119025716002848) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7969741127546529169444) (lf 548899)) (node (lf 6778363941) (lf 963856090620674076) (lf 6778363941) (lf 6778363941)) (node (lf 5033730115) (lf 1008926169741606976) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 7969624018563054534664) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7305766428382346068006) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 963864886713696300) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 981901275455766612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 8560117987306438590472) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 8781623057767711047736) (lf 117108525670533)) (node (lf 1450033) (lf 1035926878798266420) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 6789149493632830849036) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 1053968765970890854) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515577) (lf 981886979388473402) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 1130522264866586662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8191237155624174780436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 8191147092427720228900) (lf 2483101701)) (node (lf 1026919682631049348) (lf 810742495222071340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55531042086981) (lf 1080990361923141696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070777794724) (lf 6493974564656153624584) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433739) (lf 810733704162213916) (lf 6789194546121779052586) (lf 1433739)) (node (lf 11068262641749675245580) (lf 8264961099116549947444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 182524098199564) (lf 8486511197877514797142) (lf 182524098199564) (lf 182524098199564)) (node (lf 15906726117) (lf 8191327221019652587528) (lf 15906726117) (lf 15906726117))) (node (node (lf 1515681) (lf 119852807749643) (lf 7969885260326791331908) (lf 1515681)) (node (lf 3959857203) (lf 918834384642506806) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 1130500273425743892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986667575) (lf 7305703363693911605260) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128799) (lf 774704906270769180) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 954865384040333370) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 1130511270421233712) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7969786158045244817434) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 8191237164420267802660) (lf 13221798021)) (node (lf 3825606695) (lf 837764092986343468) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 1008926169741606984) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8560027915313891016712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187977) (lf 918828887084204043) (lf 8560118009296671146032) (lf 1187977)) (node (lf 103915728511117) (lf 1053941275965259828) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1080983765792981082) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 8191020978444014092300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 128649974579211) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 8633995060882726027318) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16577650887) (lf 1130522264061280282) (lf 16577650887) (lf 16577650887)) (node (lf 2056427) (lf 6051225691885624573972) (lf 2056427) (lf 2056427))) (node (node (lf 35736342749213) (lf 837755297430192156) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058221) (lf 117653516124224) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099679) (lf 1130522266477199422) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522857) (lf 7969741125347505913888) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1663115) (lf 3424613) (lf 7010555472807673069606) (lf 1663115)) (node (lf 10920940896786848202788) (lf 918828887084433452) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166964745) (lf 963882478899740748) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 7969759126551875895304) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801187861) (lf 1080962874132037643) (lf 7305766438277950718008) (lf 46732801187861)) (node (lf 4228243499) (lf 954862085505450036) (lf 4228243499) (lf 4228243499)) (node (lf 16107962512) (lf 1130480481410842632) (lf 16107962512) (lf 16107962512)) (node (lf 1974385) (lf 6789122472035066576908) (lf 1974385) (lf 1974385))) (node (node (lf 6862900449933387776138) (lf 1035947770391609434) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 65425170161703) (lf 981884782781349942) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777879) (lf 1130496975964553252) (lf 1777879) (lf 1777879)) (node (lf 1040449) (lf 7969732111551181389844) (lf 1040449) (lf 1040449))) (node (node (lf 2885984291) (lf 1053928081825726492) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309471) (lf 112158642372672) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7305766425083811184672) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 6789167521225479897124) (lf 1335429)) (node (lf 99517413499043) (lf 981870489130188828) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1080983764853276736) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 6124985639985762959368) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 253969) (lf 3424627) (lf 7305793449980110340134) (lf 253969)) (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 1008922873220038740) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 7969849198544423469064) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1499283) (lf 1026922978950807610) (lf 7969876249829001691198) (lf 1499283)) (node (lf 62126769446957) (lf 837769591081353270) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 8191102043237306908684) (lf 2056403) (lf 2056403))) (node (node (lf 88521223348365) (lf 128651317035019) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 1053944574500143162) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 6051252716781923729434) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 7231952429390097743908) (lf 4630618117)) (node (lf 100617059360931) (lf 8486313016404165951532) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907840311491) (lf 131949851967552) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 7969714090555602108424) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 85766202163211) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 97318390292645) (lf 819754096684089396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 1026938371241181270) (lf 14832738507) (lf 14832738507)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933))) (node (node (lf 1777849) (lf 125353654517824) (lf 8781695121958818873412) (lf 1777849)) (node (lf 12550840499) (lf 1008906378532094006) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1130525562193559572) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 8264952078723155656732) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 8634058113476532584506) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8191183115727181119514) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8560181053094384680996) (lf 1122313)) (node (lf 7046897703) (lf 837764097147093036) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821735768226848774) (lf 1053965465221333064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 6789149491433807593480) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 7969849220534656024624) (lf 1204243)) (node (lf 6936768500368374268044) (lf 954862082686779444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1035951068054077536) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 6125012663782550487052) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50031738740763) (lf 981896874993221643) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 8412670160794827784246) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 1130493677161185312) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056413) (lf 7231817312605183361044) (lf 2056413) (lf 2056413))) (node (node (lf 87046201075363972919820304) (lf 8412553052910864777244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1564735) (lf 126450682888256) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 1130512371275055172) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867)))) (node (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 7969786164642314584102) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1008918475173527628) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 7305703361494888349704) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537312403) (lf 100064886784054) (lf 7305793459875714990136) (lf 10537312403)) (node (lf 7449600047) (lf 8855401024664405458996) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 7969714092754625363980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043618172539877081226) (lf 1080983764853276683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11437512784544503578662) (lf 1008906380545622070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843417) (lf 1130512369127571492) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 981870486714122268) (lf 11476967587) (lf 11476967587)) (node (lf 105015844126878) (lf 1026937269984591936) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504023779) (lf 1130534363252768862) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7969876233336327274528) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 7969759141945038684196) (lf 1597579)) (node (lf 125906229502117) (lf 1008892086894460956) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 1053965465221333056) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 8191020976244990836744) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 385055) (lf 3449251) (lf 8191246172719034187814) (lf 385055)) (node (lf 8633913991695749628042) (lf 1026915281496997932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981896882577490058) (lf 8855473099850629562452) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407411765419) (lf 7305793433487435923464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1761463) (lf 102263037575179) (lf 8560181067388035842110) (lf 1761463)) (node (lf 132503030833297) (lf 8043618185729653817398) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 1130511268005314572) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 6936696433977169445004) (lf 6862963500321660567580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1515701) (lf 1008908577555415098) (lf 1515701) (lf 1515701)) (node (lf 9224371956382669815962) (lf 1130512369530224682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 7231844337501482516506) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 8191183121224739258404) (lf 10000343173)) (node (lf 126455515504802) (lf 819749695013699628) (lf 126455515504802) (lf 126455515504802)) (node (lf 125907840311429) (lf 1008922871206674504) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 6493992579054663139336) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473609) (lf 1035913685531148316) (lf 7969849217236121141290) (lf 3288473609)) (node (lf 103915460059301) (lf 98960878862388) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 8486511200076538052698) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416360585) (lf 128652189450304) (lf 8781650087062056714310) (lf 12416360585)) (node (lf 12282388643) (lf 1080963973643763766) (lf 12282388643) (lf 12282388643)) (node (lf 14967054551) (lf 1130494776270176282) (lf 14967054551) (lf 14967054551)) (node (lf 16577798329) (lf 7969849200743446724620) (lf 16577798329) (lf 16577798329))) (node (node (lf 14966595743) (lf 819740898383806492) (lf 14966595743) (lf 14966595743)) (node (lf 9224227824150620029098) (lf 1026922978078392378) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1130514569493037112) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8191327230915257237530) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9664798852) (lf 3162463) (lf 8191327236412815376420) (lf 9664798852)) (node (lf 7046832165) (lf 963864884029161516) (lf 7046832165) (lf 7046832165)) (node (lf 15436669122) (lf 1053968763756265544) (lf 15436669122) (lf 15436669122)) (node (lf 9076870068535266394310) (lf 7453232278088559411208) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013707411) (lf 98960341893131) (lf 8191237171017337569328) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 1080962874132201524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079629) (lf 8855473108646722584676) (lf 16175079629) (lf 16175079629)) (node (lf 132507192090799) (lf 7010456379322219577356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85232590957989897410068490) (lf 1053954470104891403) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846777897163571364) (lf 8265105215404137693238) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549291054346977364) (lf 1130507970812559392) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1810621) (lf 6125039689778361270292) (lf 1810621) (lf 1810621))) (node (node (lf 123705863954589) (lf 85766739329052) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705591) (lf 954875276826345536) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 1130534361507938372) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 7231952427191074488352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95118293082253) (lf 3359083) (lf 7010591501604692099110) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 918828890439909420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527523827993837576) (lf 1035940072937799756) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7584161865) (lf 8560081958509419560968) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136283283) (lf 1026920779927552054) (lf 8560172056890246201400) (lf 117110136283283)) (node (lf 16040468655) (lf 8855419039062914973748) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1130507969201946632) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 7010501415318493364236) (lf 16175177905) (lf 16175177905))) (node (node (lf 15944730714125) (lf 1053965465221333003) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639143) (lf 1035927978309894198) (lf 12416639143) (lf 12416639143)) (node (lf 1558297154224275482) (lf 1130534359360454692) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228129) (lf 116556688949312) (lf 35738356228129) (lf 35738356228129)) (node (lf 15772475619) (lf 5903588682303826657288) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 7969903254934091546656) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p40544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c3fe88a70fce0e7c3b78b11069608241098ce50c521a1c96b52e58eea336296cc74f25b12db63a983f30ea21c343a7838f072a2e0c5b687490ade15dc5b285d10b7e3742971c79f01494b861178d46907b229441e52df865e0d3296dc32f074d4b563a7875325b64b548bd52dd8e9e1d4c5cb92db8e9e4b6c1ec83df18694b6e3a78b8307b62cf296cc76f17054b5e3b98ceca5ab0f7459352d3865e0d2a968cdcd09ae3752967c06b0e9e1d4c14e829b004202c48f7422f838208ba966c33307be0e9a92ac0c524a94b2e3a7830b0dea1ba23d2c7a511461e12922cd410d1a35326b9d2511ae6093c12d82671ada491467b4d73a4a2484c6c2824704a235cc67e9245a48a49728b5d16b19e14ab626c84d525594b263a981c706fa0fea941c0c325054b1e06e921ea41302a405692089a5b34b49638d0f02f63442963c18102fa34aa696cd2d1a7605fc68952c58e9e1bb2961c32f25554b0613f92b7814a48ec3e947d191421f4294fd2b7253e346295fc4db09ae4a8c9268d22a57b1d443a78da12336367a95dc7510e9e128c95184a9005601e211ac1f10c7208d295cc24704a233d295bc2a9054a35ba95ac7c30f0f22743c352b38ea21d3c682919b1a054ac63468d8ca55f1d443a784d709b64ab66c6919b1b154aae1a591d1074d4aa645387fca54f18d431c8de6a54b02fc05d921519dd4a8e3a8874f00de466c25184bb1a414a860a28cf8a53f0a8c68a47e98fd20d2a94ecd8d0c7237823c7c8a30f1d4a6e90a8d16a5331d443a78d3f1a9a18e48cd8d4aa52f34849378d24a52b184490bc70b242e21aa949c76319994a46064928f808e022a946c12d19f14a2e45187d2a51306b40be9287814a01e4942c79711421e32941c069007a022a940c7530e9e2f143638bc0a4ff1d643ab812d245949f63ac8757007a00fc0d3527b89ae136c6f0477b8ef649e63cd80a4a4ef227440e527580a601546c552739b6249c631c841108b1485603487510e9e4852937c75124d549b6010829ea4d7152c2ec52698ea21d3c26b84db24cf36cc8cd8db0a4cb1a34208857b092908be035822ea4c7466c6f252619a96466c6a6525f8082459a18dc31b01494976020805ea4b71d448b2525980de02ca6e2c38707e51dfe3bf8cfd04d2342a3f2c05f19f51dfe133826b1b890c6e3cf831b0efe1f9292bc06300ca350292ac069032e4822906c0a5241a1e0a3d7c88b0f5d494e1c383faa4a30e1c1fa524f86060fda926c03d22cd492e1288dbaa493228c3d5522385fa488a923c1c707ed49163a991f8a4870b84920c1f7053d48fe4508818a47b1eac91dc8a30f3148e60de92378ea648d617e83f6a463071c91852338f7e0752918d21307ea0e1c6ca8dc7049e488417e8dbaa45f029490687bea45b049c0d1522b860e0fda914c03d00bd489e3a9875102e701ac0b9520ba41605f40348d28a44b1d4c0de83f6a447071c910c75307ed487e0e191eea43b1f0490dc8a30f4948663808324a42f229c44952158976128a907c06f094d08be3a98751241d089e1138017045d484e3a9837d07e54846035920f81c605da906c8a10f2d482e0bc817b02fa34e46949209808a022a903c7510e9e136426a92059bd2466c6f75203a3fe35fa8fbd1f700bd480618391ff83ea08f28fec1f5047d47ee3a9805f23f302a405583f6a3ef1d5438a8041008618b28fac019004a08928f9c04322cd47c60668324a3df1d4c3a887fb80d605da1fac75307e70fd405883f28f031e043fd51d1a3a21ff28f6c5670e9147ae0ff82010e4147a60aa8182a3cf22943f451e581a607a28f1c72b08a214e28f0c33506c1477e8c78026953b0c6454e51dd879a040c8ed47f3914e1fca8edc33723b30e7c1b051d789fe15a48eac5b123a7041429651d1914e1f9a8e7c4f50a354736196823306e1472e27280b2912f225c38551c98f6e20fe44f883e90ab215445387b4a38f2a7c3b78a64a38b0d840258228a387216c4348804a38320ec8dfc8a710a946f63428744a377034419048478a7220ec4538846a3731d4c1e083c306860a628dbd1b30e4146d63db87eb913e1faa8d9c021004618228d8c5b30102079c0d251af86060a5a8d6c301053146ae39483dd06e146a62ab91a789e614628d2c015004611128d1c1f903ee46628d0c3c1233201b40fb83030531467e0fb82bf052d467620d849ea33701bc20d84a6878b1d4c1e583c4a3331d4c1e25197815217522e9c1c90a96174a404c8a11011465622f873708b9464e22f86438c86192c390519187920cdc1af518f83f207ec390518d8e6617428c5c0e10a2146260df85d2a30f1cc43a551858046105c20c811506ae1c828c1c57922ca45aa42fc8a110bd460653683cb173545fe2f284eea2fb02c40f4517b8e9e1d4c5e351798d1245de3988748a2eb033402f517381f2085c013517185fe1baa24fc06f093d45be2f48760a2db17843b0516b9a0a15ec684516380de10548b151698826117a8b3c0cf00bd45960df85e50ba9458e25a849e8447088c10d8026a2c31afc38b915f8b660f4c3b0515d8b661d82436c8a510d9456e2d58760a2b312242c051578e2245561ce91538aee1d228a8c0eb02e1453e184823ca29b140c2828026a2970ccc1ec83a4a29307f41808244a28f13e42be51438ab2450a8a2c233072a09ba8a1c45108f5) (q (ReplayFast.packedGroup 6 0x49829a9c0bf0df235729a5cdb90c8e36c29a3c74f01623454374825104b24cf437a8db8a67f1d443a784d509b237348cd8dca9a2b071c68a9335a66a0bd417b8d86a66b36541798dd49a2b4d2c0dd81c7039202c4056874f0ea634546ca8d6b1baa37dc99a8da9053e07dc1258d7ea66b08bc6aa80630356014490380a50f32228c3e987ab015202b43a8874f074607c413e82a1241605640ae80010af637bc25184a9251235c690a8d289a2b4d2c0e381c9045e1d443a78d151b2237446a88d711b4a0e8c99a84d709b6498e9318deca66b35c46d281f1045e354403181ab015a01443a8874f014a1e643cd88a3113a1f4c40e82830d1a37b48cd84a71bca102c20a8639262b4c546ed4d71816202b43a78753053e07dc1258d7a9a2b4d2c0dd81c7035601443a884dd1a2a4cd49a38063014a1e6c44e881d26a635c46ac8d871b1a360c3b4933e9ae302c4128824b1ae14cfe200933ea68f08bc97a53359a2a08bc9a392f59a7e09446a14d1589ba4d2c11781ab015a01443a8874f1a2a2bd469f92f524ae350492280a50d1a466c253879b2532352c2058415113a352440e9314a5eb08bc6abd2f5049634f268ac1bb268e34546ac824b1aad345626e934b0356014403180a50f36227440e934726a61e7444588630f2e22843c681bb038e08bc05880ad0e9e1d4c9aa935b26be1da468a857b1b420a6c97f82a1266a348a9afc063016202b43a787531b360a6c97f82a1266a347268ac1bb035602a438a870d0b8e170c29a85db1a2a367c9aec46309de1c043304d15845e02c43ac87570ea24bfc97a81a5142e05f41258d14a6b71d643ab87511b0e36346c087690af64bfc0d28d1702fa285a9aac4dd269606ac0288063014a1e6c44e881d268e4d4c3ce888b10c6071c38a870d089e19a49aa8d871b1a4d663b4857b0bbe170a9aac4dd0356014403180a50f2e22843c680b1015a1d3c3a9863926aa0a6c97f92f50542092c99a8d14a6ab1d446cd8da10ed215ec6655353816202b402887510e9e1d4c24184a7004a102c20a829f1b3a36049a892bca68f13749a581ab00a2018c052879d1116202c3cd889d103a1e5c450878d0376071c05687510e9e4d1c8cd84a3094e12a42058415242a4d4c9ab93551a4205f495d535780c6362468b803102fa01e29aac06300a218e422a805908d64a2468f535380a235646b18d6126a318e498a534783561d443a79349269e4d1c6e6534f8ed20e8c20283e6a6931d443a787532692357a9a6c68d176d4d2e0dd81c7039208bc05887510e9e1d4c05e80bf016e34ec6af8d671ad6357468992ff242a356c9a4cd6507461a342bd8bb6a68f15ec949c68d25254c363a8874f09ae136c98653458d1a366a452c1bf0396357a44ac8a5112a1c2a9a1c2a104f92c7e3a88753163e0f641ee8bb8a6831d443a98b3518320f7c5c7533f8af6306299ec0b126771d3c583533987460f9299bc4c909d14cd6015817d00ed4cce6d492f51afd4cc63768dbaa65f01940308067265b3464995d2151b414ca65838d96a64f0bbc1728daca64b1dd40ea532381621d3c26984d71bca37dc990c65b0dd94c7e3468deca63b0144018847700b94ab63a8874f25594c6e17b8da8a6334bdc6b79317816247fa901c3690162480a6bec25d04d635f298ac46b08a94c4e318823ea62302c43a786490dd94c3e26e9206963f1d443a98b6f07b62c7a986cd652336358a6abcd5b25ea355a96ac2a10641490696a8b96a4770044052923b0eed1f5e43287d69ae31d3c3a98d711b2e01b49205309a612355297ac1f725e94c2e2538d78a6130e8c6d45307894e36ca982c1f705b94c0e17c8d809047203c41153018dee0c9a97fc0690e9e1d4c15d829aa50b4a1405252fd83ee089297dc799014948f61d180a5247a056297ccd97074636b297bc06d1a554bd63a7875300da0adc14e49d787b6275a979c051016e01dc02e92f18f0e1e42974c3a304f94b66032827c96db2db405247e9914a1fa2552d1ef01ba06a2534caa50ede29a26a2c2f9053d2c46588876f159d34ae3a7875325b12bd611787fc8fff22943ff47fd95ea34ac3fe812719e11ff657a8d2b0ffa350c13381291a891ff657a8d2b0ffa488e01f91748ffb33c491187fca48f0bf492347fda5d2354c57a8d2b0ffa1c6438680d525e204a41c647958fae21943ca52f185f64bbe3808326a5db031c1658320a5d7193c23152e98ffa09b412c8d4506fe34fa57acaf5073a1ff2973d25d1a792bf63b58c3495eb03b43ac87570e9e351457a839715fa04c40d189ef0aea03bc5fd528f80d2031c165928e95fb1c343a44af581da1c643ac83610ea21d3c57e8b110e1a1d242b7857715ea17442df8d50a5b307f4180829ea5570bec11e522f8fda1f3644887cca2f748bc0eb4b6d91161e723fec7fd25aa4b72583c6f90dd124fe17d91fe8ffb1d3c3a987fd22f61dbc5cb47fd8e9e1ff459e87fd0e9e1d4c1998b6d25b208241f9893f071e2c1c9558ace960f0e7c49fcd470e9e24fc3ac87510e321d4c6de8b0725ce0d8296cc7fd0eb21c6496c83650ea21d3c3a983f3127e351c973c0f9020605d296ccb6d0ffa1c543aa874f0ea60fcc5678d750426309c31486870ed630ca583c70d0e9e0e3c1c987490aee1db45834b6d8ffa1d3c61a47fd8e2a1d543a7875307e62db46de92d90666) (ReplayFast.packedGroup 6 0x347c1f2822f1a2a4bdc92b81ab016202b402887510e9e34c40de81bf26364b746bd8d37014a1e743cf888b10ca202c44688a507d2466c99183a31aea37b43b483e707d60da43b982430c621b6a6bac3a30e9e1d4c6ba53239bee15ec90243e9a5ee35ec1d187510e9e37a46f2857b0ed237841f584a706d20fa2698c1c91a61499697b8d9f1ad2499296ed2dd05de0bc46e58d691ba94b7697b8d9b1b3e35a46b05265a57a135c6d452099ac2499269ac1791ac605ec0be8d351a424a3c90492dd1aed4c560be92a29a6334541f28d1f1a6e4bdc6bd822f24ae06ac02881c726360e8c17780a51a621e6445187ab0fa6056400593149a6f02c43a8874f26764c3c6f293230ff934c60bc8d1525ee347c6bd81c726360bbc1d1822f24ae06ac02887510e9e02943cc879d1146222c3e9880b114a34c46f28df71ace466c0bd817d1bda34dc692868d24120a841404d31a6360bbc1d187510e9e15ec902876907ce34c46b1919b269134c63ab875302f60ffc0e88bbd0bda04dc0958d30a40b1d443a79204a6371d443a78dcb1ba2466c2bd8dcc9af74af42bd8da49a3f08bc68a92f724ae06ac02888a51af6347c6aa8d4126360bc405252659b360bc46ea4d1f9a3e35ec452822f1a2a4bdc92b81ab00a2071c8e28d9b1baa0bc40528799114620ac99892651b994cc61178d1525ee495c6bd81ab00a2347c4528dd51b360bc405280b1015a1d443a784a7240e10546e453218ed20faa98dcd7b114a345411780b1015a1d443a79311094e481c20a8d48a63312a425152dd83de4d0a68fc22f1a2a4bdc92b8d7b035601444528d61014a1e7444588631a3e4c4498c8da91b4206ec96e8d5aa633229468f9311045e345497b92571af606ac0288d61014a1e6445187d307464c6498ac27d05424c5298cc8a51a2a113c1f280a9016207ac38a870d047e4bbc32f531587ca4c4e05480b106414c4668a92f7045e4c2e57a92451aa94c1e3468494a5bb07249ac8da4a4c31d443b4857b142d3586177931a9a3f35ec452822f1a2a4bdc92b81ab016202b402887510e9e128c25384b5242a12a468f8da91b3a0bdc90380a49a3f35ec1178d1525ee495c0d580b100a20bbc05292071a92347c015928903763582903c79b113a2074205802500a211ac9898454a4073524018846b00b935ee45284db09b207246fb48a5a67a0f923bfc8a51ba206f46b343e587ca1dfc0e38dac8eff345497b83e51b2e08bc6a180b10eb21d5c3a983a30efe49a46dd93111ad236e46d8847109b2134c6db8db3037e48546ae81a51a36273e0be89ce8eff345497b83e51b2e08bc6a183a301621d443a787530efe36c48cd8db31ad236ec6bac68d0eca2f1a6b4c74f2641123617783a3001a003c0af848d05051dfe1178d1525ee495c1f28d9705de06ac02880a50f36227440e80ad0ea21d3c3bf8db908e235a422a840b08224c1a6b4c0b10e9e18c431993308eff1e74445880b045e0f946a18d15035602c405693111b761dfc0e48db68eff4bdc6cb82ef07461d443a787530ed22ee41f5857b06d236cc25383e9804a08f21f2c1bb07ca345498883e904d635a21f2c3e91a2a49443bf92611a2a4bdc9288d7d07d208bc92b81ab00a21d3c3a983e51aea02940dd879b1a76356c44e83a317362e5c40e868d1af535d626b8d7487cb08bc68a92f724ae06ac0288d6b261206fc6fb9207014a1e74445880b07ca097490152619a2a0fa492884030efd35ee6ba80ad00a21d443a787690da235ec0df8d652336129c6b1840b082a11542358d609af702b402887510e9e37b48cd84a71bca102c20a93149aeb1d443a7930d09ba136c0df92628ffb466c6f6477f8376357a367c76f19990fa66bd831907d11b261bf823c87d31dfc68a874f01621ba492887591af60c5497b8d7d045e1d543a986cf07d235546d4931705b207d468a80b104ce08f41bf8dc687d3345405880ad0ea21d3c12e83e9047a4c6496e802503ea1a3498543e9845e345497b92570356014436480a50f3a222c405879711421efc3a8874f06d20fa41f286c70ffa30540aa81d28d9f345412e82671ae91b263a786c90d9e30d26bdcd150e9e02c43bf86e924a24bdc3a98d7b062630dc5cc8c3304f636a46cd876926b535ee68a92f70e9e02c43bf86e924a235f411781ab00a235ec92b874f0ea60c6c61b8b9918661b4c9848dd49af7101c2008d1504ba35d23bfc22f1a2a4bdc92b81ab016201443ac87550dde49843bf92510e0635f46bd82a105b20b740fa9215047e193c93d831b0802471293dd27b1bd2134c6f751c5839237426bdc25d1a2a072405891c51af54d863cb80a4a6bf48546e6535b839236929aac26b1b4d4d1e1358dd2a62f10041d18a4ea4c3073468a92f7045e02c43ac87570ea21d543a7931709ba135426c9261240e4af437693110cb637846f3921522c64a8c0d282dd1bae05f4152847713454c5e377822f1a2a4bdc92b81ab016201443aa877f24a21c0c6be80a50f3a222c405825d04ce35d4200831b054247146bf8d3d1ade1da41d183e6a38b1d6438c81f5047e08f4340837f238a089a6bad3171ae91dfe68a93110efd4c5e98b8dbc9afb4c9c1748d9a8eff345402b8d7d0efe4c5e1bf93169a2b02c43a78d150dd24d1c9aa8d8304d61bd46c953558e9e02c45838d14a4c31d443a784d509b2))) (q (ReplayFast.packedGroup 6 0x1f46bd92f72456366a6bdc07d1af64b2418182f91b0e09446d652c99af635e403787510e9e1d4c9c052078e9e1b1c365928102aa288a6ead2311ba935ee03e8d811b3635ec03e8d9b05fa4dd26bdc2552592366203ecd7900de2e7c98781b500c601443ac87510eaa1d3c90382e30946129c25480250032102c20a807d25ee0bec6bd8d9d1b2e00c423580bf1a3e0294038879705ba22843c6881300f610cc94f860b045101f66bc806f0ea21d3c90384a7004a0b8c3a9936505f20a7403e934fa42a4de203ec2a1173e1c343a787511af2466c38a866900de128c98781b5029e1d643ab87530e2e4da43b4921500fa2f1c5e286c51792137c5de85b917621544098812b034a34b44ee407d80c60144052879711421e343a7806f0ea2128c254815500fa4aec68b8d1b0c724d3a9b4d24b1b294d965cf8da926d202dc68f52079af201bc5cf930f036a018c02887510e9e4e149b292f71af6358405291631b3a481c253538580de0f949c1c0b501654d965cf83d7266a1d3c3a88d7900de4c3c0da806300a21d4c052879711421e349b2936927030a7c01284a6a6ff00ac03d53698ed22e7c9878063036a0f5c99a8051014a1e5c450878d0e1a1d3c3a88d7923361c54334806f0ea635ec6c08639178a055468f802b263201e29b2c06f00c61d443a787531b520a6c14f82a1004a07dc2528d7f095212ec017807b1a5135e62bd8d7926ca373418382fd26dd4d962bd93651b4235e41718b9f1bde4c3c0da806300a20e8c3b4936905f636cc05f80a50f3a222c405840307cd4da65cf857b1bde1da49b28da1074635e4171930f036a018c0288d8d26da029405e8d6526fe0dac9b4537f87ae1c643868753165604bc1c6536d8af636343b483a3036a1e74445880b26fe0faa9b2cd790af60be46d980af1a564db29a7c0a50f3e219444686f10db535e65cf857b1bde4c3c0da806307ca01446bc8da105e24d946e6936b014a1e74445880b269d4dae05e80bf26d635929b2cda10ea60e8c3b48921016603549b2535b9bde1c54386875326b535e62bd8d78a6b719a494e8bc4a69f0f943a9935b05e206d43a983a30ed24d3c49083e71aca02cc06884031b6535e63a7875300da35e29bfd34f06d635949b4c12f1b7d35e6695829f1b1a07dc1258d78a6531d3c6eed35f0dd12e7e5cf8ddd05fe0c246db8df584a236426eecb9f0e9e1ba437c86f51b6e09ac6fa4b9fa6d20c2417f82e3015e15ec0da932900c61d443a793712336128c90a84b5094e102c9bc937f0dea137c5cf8ddd1bae11dc6f34ddd88e211ac6ee537f8e9e1b94318877b26fb362c9bdc2511b611dee02884d90ef64dda9bcc0bf016e346a9bbc051103a11542358d8904a236ba9bacd9726e709446c0537186120bfc9b7cdb326db09446c653698af60f943a7875326d21ba49af935a973f1d4c5d385bb173d4dae91c8db2a6d315ec99483e50e9e1ba437c86f526864da49af936787ca1d3c37486f926864d940598db30eb21d543a99366a6d34d5468a536780d2348c16e82a511954d966d98da10eb21d543a980d3019235949b1cd2305ba4c5e1529316a6bf1d443a79362a6871d643aa874f0ea601b414d829f016607dc9a1534980020172994d32926be0c2c9a48dd0a6bf0f943a9934907ee3742994c15502ae018c028932926be0b8c17f830b060a4c546cd933f1b5a02dc01582a5250a01da9afc3e50ea21d3c374935f26c701bc9a984a2a6bf4ca42bd83e50ea64d6e1fb8dcca6930f943ac87550e9e1d4c1d193491b494d6618583f687f71c54386874f0ea60c2c96583fb0dda0e1c332535389c602ca994c3e50eb21d543a7875307464ca46bd934980da0c1414d829f03ee1ba405986f926870324170533d8ea601b43a78305053e00943a884a6a6530e8c2bd815502ae018c1f280510ea21d3c22784d92652034c9888da11a3e01bc25180b7005602cc254807905c64a12994c4d9089e15ec03180510ea21d3c9888da11ab6347c03784a3017a00ac254928905c60ba499453118e2a1c343a7806d1a560c143bfc6e90dda1bd433243e58e9e02c411783e5017e02dc3bf8d431a2248545839310a6631d3c3748d690df236c23bfc1bb0efd4cae90a8d24a62b374468e857b26bd347e6d28d190af64caa68ac6f91b2d1dfe1f280b7017a345497b87510e9e356c68992151aca347c6b5868d262a0f5c3bf857b18a3016c628531587ca02f405b8d13242a345497b8d5b1a3e35ac9a481c91acd347e1f280bd01621d3c9a986e887cb345411780b10ea21d3c68f83e51a96466c6b4931087cb06ec1f252dda5263732905c7690b8634de3ba8c189a670e8c0af43e583920f92452cd63262a49ea1f4c00500b90f9668f8d1501620f940e392dc87cb229468a83e51a3e34dc1f4822f25ee495c0d58051014a071c3ce888b10c61e64451882b0fa61eac92b81ab01521d443a78d3302ba056c0068d350746372c6ea919b260e373269ac79d1116218c3cc88a31056366c95e8da51b52123c3b484a90b86176c2744d33835602a405687510e9e05e4698920b1a6a372c6af919b02f605f46e68d331a3a1a3402284930952023269ac7510e9e1d4c1d18d3517722edc8cd931f8ed24c7a905cd6b1baa482c1d182a102be002c13e4d318ea2366c6ad8da51b521da42e181d118311e863d080a487d3) (q (ReplayFast.packedGroup 6 0x144052879b113a20743cc88a30fa61eac03e83e50ea212349b283090bb24ccc2ea4df1a6a24dbc5cf82ef00c606cc02880a50f36227440e879911461f4c3d5827707ae01f41f287510e9e12346c485d90baa0c3429a845308b211c423786310dca178c37a8df0a6a32e7c1d1935105f64d949b38deea6cb2e7c177806303660144052879b113a20743cc88a30fa61eac03e848d1b114d4622787150e1a1d3c9a88def26bf0bfc37486ed0dee19929a8cb9f05de018c0d98051014a1e6c44e881d0f32228c3e987ab00fa0f943a8848d1b1217642ea82ff266714d422985e3249711bc6f94d8987ca01443a8874f0bb2175429a845308b211bc31886ed0bc637ca5cfc1b300fa018c3a8874f0ea6492c037919b094e00945cf8d611a564cf414f82f926fa136c9b44d6180de1d443a784a7082a0f94241814f0eb21d5c95e8d9d09b611ac6d492152652459468c81a505fe356c0be8d970802277a5cfc75107ca176429a806f0e9e129c20a840b004a466c1eb80510ea62e7c695933d053e4cd417c80a50f36227440e936926fa0144229845908d618e46c44b9f8ea20f94037874f094e102c2418051257a2e7c40e889d0f36029417193291ac1492e03e83e5160e4ccc92582f7036601f403183e500a202943cd889d103a4d4497b8da126be4d5e97b8411173f0f9402887510bb2175429a845308de2e7a9a8d24b00fa4d5c9b2935100fa4dd49bbc3e524de362a9bac3e524de4dea9a8c2f703664dbc0318051014a1e6c44e881d07ca1d4420893510bb2175429a845308de363e2f18d8ea6a3104402880a50f36227440e83e50ea24d429b2c06d07ca0be4964535785ee018c0d98051014a1e6c44e881d07ca36846c0935726bf49bc6cf535787ca01443a8841126a318e49a7c4590a6a1762925c07d160e492a999d26f24f5492e6d4806d1a56365468a924aa62b49bc6f44ddb8bc6175268acda900da34ac6ca824b26652c1e0d9806300a21d3c6ed92f7061235a43748d9f262a2c1c40e889d0f3602941748d149bb70f941f3929b1bb64cae9379315890e4c446cf4487889e134c243529b85d20bcc6c14ddb87ca0f9c0d9806300a202943cd889d103a2c1c937937c9af30c149a14b078ea20f942ec85350baa01443a78b0708221164229863108de1bb41828b9f8bc6368a583c44f090f4c446d043e78e9e0bfc583407d973e01f41f3848707d237441f287531af24c521f4cddb00c606cc1f44ddb816e4caa1f4cdf705e21d3c3a8919b1bca136c0378051014a1e5c450878d07d236dc90a8d7b1a490fa63a787512336376c6fb8de509b60bc402880a50f2e22843c1879b113a207494d8df71bca136c0288d910c720fa422a448780fa0f9c6d2806f1a5636449a784869bb71d3c3a8919b1bca11ac8b18ddaa69f0f9417c938087cf2e7c03e8df71bda0f9c05e80bf016e359c6db8d252472374491b8da50d1a0e8c3a7875300b62e8a98ccd911bee1c54386874f0ea6379433492ff8c722f0291bc2f925fd0f9e03e8ded07ca1d4c1f38dd1246e4c569158d90a46f01f46bcc4870ef70f9491b43e7973e01f46fb83e725ee35d46d243e7973e01f46fb84d700c606cc02882f7014a1e6445187d31b220f9c6d2868d074607c414143e780fa36445cf8df709ae018c0d9805105ee02941f3848784a236da1f3c06d0f32228c3bb879711421e3403e806300a21d3c3a982f925fe0a6c14f8d25054207ac015937f00ee121c0a9801080fb2e7c6bc807d0ef60f9c98c80b724a24c5298cc07d173e35e43bd83e71baa0bc4037930f036a018c02887510e9e02943cb88a10f1a4c649288dad1af64c5298ccd790ef64a6e1f283eb85f64e021f3c1b500c60e8c98c82fb269e01bc3a8874f2632129c20a840b004a0bec177827723364c3c02887590eaa1d4c052929b0f361e743cf8769113a222c432881d101622341f583e7242a0b7452b93570db64d4418b8db0a6af0da43188240a6a3014436d8455062e11ac6d7531980de0f949c182ef04ee1d3c3a8919b261e0f9402887590eaa1d4c052879d1116202c9b2929b0ed20f9c90a916326be0b745e48a57062e36bc5d3846b1b614a6e98782ef00a202943cb88a10f1a36ec03787510e9e35c46bdc2a526324dfa3bdc07d1af22e7c9ab8d7b0ef602dc98a82fd269d1dee5cf8d7900fa4d5c6bd8dd500de1d443a784a7082a102c171919b261e06d40318051014a1e6c44e881d25360bf49be877b0c72360c90982671b094a6e5cf8dd500a24c6c6c393511b9135ee03787510e9e129c20a840b05c61c348cd87150cd209dc98781b500c601443a983d707460c346bd80a5016e4a8c6b88769178a18e494d4d7b85c61c3438a8669036a1d3c3a9879d1116202c6bd876907d62f145e386c5179208cc6c586330e02364a6bdc79d1116202c3cd889d103a1c3438a8669261e01446ca8de91bbe35ec23585bf08a54d5e6bc83e526ae4e049a7535780fa2e7c9ba8dd505e21d3c3a88d79233601bc98781b500c60f9402880a50f2e1e6c450889d0f1a4e149be921522c6128c25384a9081602cc9bb80d30c724d5c6ac5385a6ca35e29c0c06f25914dd65cf870d0e9e1d446bc919b0e2a19a403e83e50ea60e8c9ba8769178a2f1c362935f17914dd69b4936580de0f94964c0d5016535ee3a98bc504660faa03ec3e50ea6) (ReplayFast.packedGroup 6 0x92c0bc817d1aee4a3c69041538ea20f942ec85350baa01449b285e32496054a246c00507ca1d443a983e7091a36446ca876901aa2ee44bd80b307464c0a246c1b300c601441f39335014a1e744458863000a1d443a787531b9e113c8cd848d26ba0e8c5db931f17714d761f2935d26f736949b7c0d525254d760d983e7000a1c5438687690efe170c29a85db01aa4d72902c17d24c112360d9806300a202943cc88a310561f4c3d580050ea21d4c68a920501aa0e8c0f8848d091e244c0ae827d095201d40bc82a1012234a26e7c00507ca1d4438a870d0e9e1d4c3348ddd26de18e46638bb519960e8c3b486c71b4a373c66453758ed21dfc665845118a54dbe00287510ea637dc68a936987464d263b38bb8a677228c415529380da0be4059522180de128a903d34902bd37763a887150e1a1d3c3a98de51bd219a43b48ccb1772333436283a3199e367c6e7c2f90e9e1d4c036829b063f0c7c0594d71a526366a3bfc7690b8d054e227845308ae102c2089281253a37ba03ecd1d246e366a002c3e50ea601f40a98005017a02fc4d19235173d00163a8807d07ca17643bf8004974b1efc0ec477f823e0fd21fdc30b07ca4882002c00500fa0f940a98151a4de372a002c07d0ea20f942ec85350baa054c031805102a21dfc1fd8dd524a2136c6d68dcf13460bac23781ad014a1e5c3cd88a1113a1e0c40e805d000a114a1fdc44f07ca054c3a783090dda19241fd93471b591dfe0a8815300fa018c02887510efe375426d8d8f1ae2207444e879b014a06b45cf916504a235624d1c751240d1dfe227875100fa0f942ea81530e9e1dfc99d84d3134611bc6f58dcf061637724d1c44f02a21dfc99d84d300fa1d440a9814f0eb21d5c3aa8ba506160c146d68dcd1b3648548b28d1d05ba06946af817d054a268a5d2c44f17491dfe38a870d0e9e0b8c3bf533b889e01f43a883e50baa054c38a870d0e9e4cec2378dcf06161dfa6e7c5e31b9d4cee0a8844f00fa1d441f285d90a6a018c028933b014a1e6c44e881d08a6102c208928126dd4cee0a9807d0ea206b45d2830b240f45946af4ba58e2a1c343a7877e82a3113c3a8807d07ca17640a9806300a21d4c0a883eb05f6496c5d28dd524f6481c178935f014a4cec9298dcca6bf1d4c0d692531abd4cee20882fb0a6a0f94028879b113a207422c8631047e007495dc0d51bbd481e97b875324a6366a5d2c2fb26750546227815300fa018c1f280511236375426d92071b1e207444e879b014a06b40a8925b1aca357c17e938082a3054c227891b1baa136c03183e5240e014403e8d8f103a22743cd80a502a2055c0d6881911421e340a787590eae1d443a7875309062e944ed8071005601e424489d922ca06926c7c4db089e1d441f285d90a6a17540288d8f08161044940929d1bd6115a940c7510e9e483a903c75305c60fdc99a4d8f89b61d441f285d90a6a1754028845308b211bc31c8d8e97871d4c9408bc29ae30bac17a8d8282a701f41f2875102a602f46b891651bcf49bc6b14d7180fa054c05e80b71ae201a405f8b9f13b60e8c05a83e51bbe48545d24ddf85f602ca6b8c75122ca344a5d2c44f0ea21c54386874f0ea6246c33491651aca35ac6ac868d25fd2e7e3a891651ab9276e3a891651ab648dc689499f9b5248dc694491b8e2a1c343a7935e82a701f41f287590ea21d543a78753173e09dc1d1891b090601bc8cd84a30baa054c5d2899f07d636c4951936926ea01c415292050da60b7452b499f80de1d443a7807d23360f942ea8277029e1d643ab87550ea6276c9998db1254601c4152916505ba358c0d2817d133d276e3a7806f0ea2128c8cd8483029e1d643ab87150e1a1d4c9028669254601c48b284df114a06944ed920713b92e960a9807d12362e7c1d184db139e35c2528c3092651273e03787510e9e129c20a83e50baa128c1d182770eb21d543a99333242a45942f184df05ba273c6ec8ba514a20c5c5c34dd988de11ac6ec49cf8eb21d5c0a781a50ea636bc68d8d5d08d6273a6b8c06f0ea21d3c03e84a7082a128c0a787590eae1d4c6ef84bb1ae211ac8b28d6b034a273a0a9c75100fa0f9448d85d50bb214d4037874f094e105420584a30952466c5cf82ef0366018c02880a50f2e1e6c450889d0f1a20746f38dd70062054c9bb83eb1b624a8c152807a82a7246c03787510e9e01f4253841523360f942ea840b0bb214d45cf82ef00c606cc02880a50f2e22843cd889d103a379c6eb80310f32228c3bb878d03e200440a992ba9bcf0144229846f08d6178c6ec491b973e01f41f28de71be2246c9a84d69861235a248dc07d173e379c6f883a309ae122c48d536986124da248dc74f0ea6246c1f2937b26664c529bdc3e524de4dd63a8874f0ea636c48b28d6326e310045cb53698e9e137c374533385fe4b226f8c3a3089e134c93d937126cd379e5cf807d07ca37c46f38d7526a1379e6f8807d26ca379c9995351a4de37826f3c74f061235a437693511b6219241358de6a6cb0f9498a535185f60c3c99853338ea201f41f285d50e1a1d3c9bb931526664d4437285e30dea1d129a8c25104b24d2a999c2ff07ca4cec98a4df1973e0e8c03e83e50ea21d4c6f88d750baa37ac3b28ba69bd711bc2f18dea9be32e7c1d18df1266637bc1849366a6672e7c17780630366)))) (q (q (ReplayFast.packedGroup 6 0xf943ac87570ea2134c26c877f1ba237342ea89a322ca48548b185e3034a34746ec817d13ed1dfe0ae84d909a6054400283a30efe273c6f8477f84ee1d643a887550ea637b490a82dd1a4a0a94529449382a236b41f5815d07ca124c6d88dd709aa49bc6db449382ba054426984d91b66273c6db43eb82ba05441f283eb261e121c24984db09ae34842e1c7510e9e498a249cda900da34ac1288d94890f49a46dd43eb82ba05441f28d791b360fac95e848309aa2c1c6d243eb89b2121c6b08da487d335e46cb415d87d605749288dce82bb0fac0a8800500c60f9402887510e9e36242e192f71afa02943cc88a30f561f4c415877f1a4e0fa40ae8dd51b96466c6e687fd0d1a4c1c249800d001e12a40ad827f02f20a841528d1d019202420aecd7d1b12018c3a8874f0ea60e8c5db891302be057400580d902f209f415082a505464a8c697896f0d1a4d4469943e99a4e1dfc6c4806300a20fac0a885c325ee35f40528799114620ac3cb88a10f1a00143a8874f07d237545488dcd00de48546bd8d1c87d3349c3bf8d8900c601441f581510b864bdc6be80a50f36227440e8799114620ac3e987ab000a0f943a8874f0ea60e8c5db8bb91226057c0ae800d001603640bc827d05420a941518d2f12de1b449a783e89a5f34e46948d7f0096376a693c3eb0b864bdc69382671b31349e2e192f71b36001458fc37f0f3f2c7c9a0477f9b12018c02883eb02a2170c97b8d7d014a1e6445187d30f561d3c184877f0f3e1bb432493468f3f0c24002806307ca1d443a787530746244c0af800b04fa0a9437680b30c9203241358d268eff0c2497b874f0dda19249aa45c39b120fac03180511ada4cd4052879911461eac3e98d8f0b8636e400293351b12018c3a8874f0ea60e8c5db815f001609f415292a304a24ac46ca45c387d636e46c78d8900c601446b69335014a1e7c432888d0f3a222c4318151000a0f946b88d951b1636049bb8d9126861dfc3b485c3015614d42ed8d2e9bb703240454d8f87d636e40028d6d0e1a1c5422786691b12018c0289335014a1e7444588630f36227440e87511ae236546c793751b2135c612883ea9adb36241f581511ae24c9c6b64db984a2361a6b8c3eb02a235c49b94d89836606b44d181529adb001403180510ea21d4c052879911461eac3e982511b0e0e8c489815f02ba002c0bc827d05420a941518d17252235b21f5c15107d649446c18255242636aa664c30326850fae0a8806300a236b40d983eb1b760bdc052879d0f3e222c4328863111a33246d88dad1b760bdc0d9800507ca36246db89750efe1da46cb85350b864d0c2ed80ab1a5f13bc37786db0c62118a664c1511b5a06cc031805107d636ec17b80a50f36227440e8799114620ac00283e50ea234bc97b8d97199225d423783e91bb636d2697cdbb1b1e34ba1f5c1511b5a06cc3a783eb25ee0c249988d970dd2332437a84711b710fae0a88dad0366001403183e500a21d443a9929b014a1e6445187ab07d636c46bc8d8925f24d246db43eb82a236b40d9800500c6113c9888d9725f233240af846f01b20faa6ebc7510e9e499a6e7c26704a2484c6c24d8987ca49ba6b8c3e51af134be227870d0e2a19a43a88dad1b0636ec6db8d158ed218e46654cc980c601440a89327014a1e6445187ab0f2e22843c18277000a4be490349759b5a25bc6dd43eb9b6a04ac6974151800a0f943a8874f061e054417d83eb199249949988d151baa0354059897b0da625d268ac00507ca3452664c2fb089e4e041f3927a87d7054417d83e507d606cc9af923924b6054a1f5c15105f60f943a983f707d6054417d92f7061e00141f293311aee35c468a8cc89aef375406a93811b9e02ca68ac7510ea635da664c7511b52366c3b480d512f602ca4b7c7510ea60e8c3b48bb887d7054417d83e50ea6494c0a882fb25ee001403183e500a21d441f39209014a1e643cd88a3113a20ac40e8dd71a2a33241f485d507d625bc6f584111522362268ac06300a2054497b82fb07ce4824052800507ca1d443a98d771a29375e6cd8dd527022a446e64d158f3a222c43180050ea2482c68a4dcf8ffa37326b8c2fb25ee00141f287510ea634cc2ec8d711aef0e8c48992c89ae3152c6cf4d338ea21d3c3a98de51b4a37dc8cd83a3269a37b2664c79b113a20743cc88a310561eac0a892f7000a018c1f280510ea20fa42ec853507d6114c4b7800d1a650fa600280631bee36941f48ded15231044983496f8f36227440e92f726ae36820a9c1b3036a37420a8c3e50ea648d40a980d5000a0f944b78dd107ce12340a8496f82a6035400283e50ea21d3c1f38dd5091a372c8cd8dcd0ffa02cc17c8d708ffb1d443a7806d268a25d2246cdd51b0e1d4438a870d0e9e1d4c22786390cd225bc6638bb5199602cc36382f91992366c18e827b1521054e00283e502a612341f387fd1a4349bc452c75107ca1754002814f0eb21d5c93d921522c645942f181a51bae22946f1847513ed1ff63a883e50baa00140a78753089e136c93d938122c6178c17c8dd926122e72246c7510e9e0f9c9878df709b6135c3fe8ddc82a706cc0318051091a0f9c99a80a50f36227440e81531b1e4ddc24681b300c601441f283e7266a02943cd889d103a054c6c7879711421efc3a885d50bb645949378d6303aa) (q (ReplayFast.packedGroup 6 0x1f491b817d034a284a0bbc15102ee246c6f7929d0e1a1c5433487590eae1d440dd81c91bda1da49ad8ccb074605546d08a27246e06920bbc70d02a2246c38a866901521c640e4817709ee04cc1c6879f0af636446e1836b07c91eae06685c3802e017a1f2c57b1bee4a9c1f24151a6de0542253c753139626f41ed89be82ef1c3438a8669000a1d4467b8d0d1a0645ac68a8d0882af4a1403d41518e2a1c343a7875302ee054498581b302a637346c38d9b1baa49bc34686691b96124c31c8157178105462e18d47094e05422e1c153094f49bc48d448d800a33fc22787510e9e4c6c02f803f007a49f46968a1487d726f41ee89cc87cb1d945bf417787ca0f9c98584a7025a0f941f3930b091a49bc22784a702ee1d443a785c31b9a357c98d8dd50d1a49fc1f58a1502fa34722e1d26f089e4c2c92b87ab1aea36346b285c300a64c3c4b7936d014a0fac05c8d228f570e8c937844f0ea21d4c6b5932324fe0fac4e9877b82fa34a2246c4a7025a1c3438a8669094e03343ac87570e9e1d4c3bd8dcd1b0e372c6ea848d0c721a345e08155245a288a3bdc70d0e2a19a43a8875307461dec6c68de11bde4d6c31c87691bda17645ca83dd023e2c923bdc3a30e1a1c5433480cd0ea21d3c3a9877b0bb214fc27b87ab0d1a2f049538d8b0c66364a3d5c70d0e2a19a43a98d951bd237cc6fc846d0c6e2e823bdc3a30e9e1d4c3bd868d178e1da498c477b8e1a1c5433480cd1bd237dc2bd84f70ea21d4c1d1896f176a365431b8df889ef1c048fb8688894f00143a887150e1a1d3c3a98cf719fe341468683a30d1a2edc8b5926f0cd24bfc68144a38af600143a8875326d233fa242c1331b850f960028cf9025a36841f38da909ae3604029800519f235040bb92571ab60f9405280b91a320fae01e917487cb36a426b8d8100a61d443cd889d103a0f9493785d91b3e14d420887fd08b10f963ce888b10c61e6445187ab1b52135c0028cf9019a36046cd8da50af634c40ad83eb001a34d20bbc17705de0bb46c341778fa6366a0aecd8d06d636fa002c75307ca001491583e50ea21d3c3a984a300de05dc0ae8484894708bc00283e50ea6493c00283e50ea64d644ba415d8ef60016002815d25c10dbe2698d691b9505760ae800507ca1d4425184f725ee0db4528836f035e05442ea822f0bca34ea1b7c74f0ea2466c037800507ca1d4c1b7800500a208bc6a192571aaa02fc26d80a50f2e22843c19281082a480a0bbc1770046129a251c4a309ee4bdc11789748f9310040e944f782ba08bc24244a3845e0574002874f1a86128c18486ed0c9209ac6a944a382ba121600292f486db4c9c6be8d9682bb001457a83e50ea21d3c3a983e706da351c6ea806b02ee008c0ae868d094e37320aec36d02ba0be46cd436d87ce0f941b692f705f61214489436d800a0f943a8874f0ea60db4452806f23360dbe2538d4b004605da1b6c3e7266a00141f280510ea21d3c3a9899f0bb214d4452848300de128c25384a9004a008c205841523de35246aa8d3f253200c423584db08b2206440d88211142228c43288130eee1f2421984311a8a001457a85f300a2495c6a081f1046a004412c824b06de0db427b9294933f1c341f38715089e19a499a800507ca01443a8874f02a2267c241806f094e008c205841523de35246aa8d51253211ac26d876908aa264440e889d0f36029405b92151a21267e1f3822f07ca4dbc4ba44858eb21d5c3a88753090925d6002930a9227001457a83e51aaa4e0492248a587ce08bc0028af51aaa34fc6ab92448ffb36a431c8d808fa70bcc6c0448580d6489c0bb80dd0166031c06881a887d348fc3c1415d800a0f943a8874f0ea6351c6cd806b24da05da0a8c1b7045e3542002c3e50ea21d3c0028151017a02fc0ae83e926f2357490a936b07f648c46648d970d1a31421fdc30b24490fa63bd815d82a202fc05e800507d20fec0ae8b9f12ea36da0aec00507d205741f2848505f635da0aec15d07f512161fd800502a202dc1f480bd0ea21d3c24289a31a3a37546e8921525b9124e6c38dd50ea21c54386874f0cd2372c31c8cc6890b0fec13b800502a20fa405e87510e9e1d4c1d18bb7090a113c8cd849312de1a3469991651ac9124e3a881510ea600141fd83a3017a0fa45dc8d6b22ca1d9c6fb44858ea61d4400283fb07460fa438a870d0cd22ed41f48751000a1d3c3a98bb717721b446ca8151017a35ac12a812f1b8d0fee0a880bf07d202f42428b9f1b5a36ec1fd8db6890b054405b807d02a202dc05e89db07d2267c1f2937b07f71da40a880050ea2016c62943eb8ea21c54386844f0c7219a4665876926f50fa60a880bf07ca0f9c1f48dad02bb0e8c0a880050ea21d4c02d8b9c82a305440ae83eb07f648c4928848704a24aba1fdc3fb07d705740a880050ea21d3c3a983eb090a4c3c243849307462edc5dc86d31bee45946b5877f88022e3a249c15d090a4c3c3a8874f25a237546e8919b09b62292242c3eb02ba0f942498d6906124ca42428dcb09a63732242c74f0dd20f9499480050ea21d4c1d19367176e244c24280b309c62ea2249c15d07ca1d443bf8493267e37449358dca89271dfc24983eb000a0f943a8875307461f4c8b28b8f0802379a3e9c7d31bea124a3e9c15d09260944956477f89260fac0ae8005029e) (ReplayFast.packedGroup 6 0x1b4a249c57b09260e8c4b786d31ad60ffc6e344938ea236a46ad8d990ed20ffc60c44878af62c7a0a8c005025a33c203ec07d02a234fc6a1800519e2033c12392e682ef00140968cfe82a3054403e8dad1b0e05dc1278dbc84fb0c143764177800a04cc67f41518ea205dc8b2815083af2e6461b83df167d05763a787530746124a0a8c17703ae01f400287190e1a05446828db31bde37b43b48145071a36fc0ae83fd168105460bb81d700fa001438c870d04fa1dfc0a88d091b2205141c68dc307fa0dac3f241518af604bc0a843e5800a33e48b5896f1a1109f60028d0d07ca37da0bbc1d700fa4a6c13e81771b1a36cc6b280530802030424381c91bd905de13e81c900fa00140bb87fd19f51b4e3a8874f0ea62e3c5cb857b0d1a37da13ec07d03ae4a6c0d98063000a1d4413e8d051b1a36cc6f78d6500a6100406084871bda1b4c03885d50fa61f14445879d257e0292369cdb31aca030403187590eae1d443a78d23034a05f44f989ef0baa1b4c2ed917a890f35946f781b300c61d443a9930f0ed2029460c8b9b0f2e055445087bf03a509f603e81d7000a121c0bb877b04fa493467947e58eca2d0213ed29b0366018c3a88401018209f46ca92af0baa1f4c3e2888b0f3a0294937927484fb030420081b300c61d4402987e509ae09f405247e580a6030420081b300c61d442ea87d30f8a222c3ce80a509a64c523e9c5db03b11dee2db929b0366018c3ac87570ea206942ea85d90bb614d43bd8d591ad64c346898053017602943cd889d24de20749388d628ef706cc031840101821f4c68b817d116a1dea3e9c1b300c6014c3bd817d1a52135c052879b252e22742088639103a11623bdc7510e9e1dea0bbc1d702ee493400287511a1a33cc8b58d0908021da460c41778eb21d5c0d281770fa61d643ab81a502ee35ac6b3857b24c2054409f8d2c8fa710043f287d31a4a202e0be876513e51f963a88df71a5215ec0be89e682ef00146868cf302ee3422243d29b000a33ec6c18d5d090e36ec3e98db7249a014c0d980630ea2346c05c80a50f36227440e85d90a6a49bc93947ab80da1d643aa874f0ea6490c14d448b8eda27ca242c0050e9e1d4c6868cf919e61a341d1937083af01f43a781d700da0c143a9829f03ee005c24280a90916017c3d5448b802e00143f244858eaa1d643a7806d060a1d4c14d829f03ee0b8424584850f57001495c8cf68917001467d8485818602ca0ebc07d03ae12140dd80051a0a02a46b29229091512160eb81bb03ae072424244a78eb21d5416e800519f2206467d448580fa129c24287d31b21075e03e80050e321c343a981d71a0a36cc6d083a30f5605141c68dbf02ba0ff458a47ab800a128e6828d65249a122e6d08db30eb21d543a9936283af075c245812d0ea2459400284a31a111dfe0028cfb07ca36da245c75122ca36942bd8151000a4a820ebc07d253606cc03187510e9e1d4c0eb8d811b0635641d184010182241c5cb8b8f091615ec0528d9104fb1e5c2ea88a10bb62e920ebc07d25361d4402984850baa17642ed827d0192075c1d1877f2452178c00287510e9e1d4c6798d0708022e5c5c78489171213246808b8724de119c681477f80fa014c242929b0ea217642ea85db04fa075c1d185e3000a33ec6ae8db50efe1eac1ff81331b551eae3a78753172e12245c484c909be36bc3728b8708e6119c9a541d78ea217542f185db0bb24a6c3a787531b2e356c6d1840101821dfc0eb8b9709122e2493784c91b3e36742338b868eff047c3cf41d78366018c0aa81d70f8a222c3ce932b014909f602981b300c61d643ab87550e9e1d4c16e81a50f560e8c0f8880b0efe208468982a50176295413e848b256d208640c83a30eb21d5c0d28753080227340938d2c903300143a98cf3262e33ba405c3a30ea6357468d817d13ba27341ee811f13791eae0d980630ea21d3c6cb8d191ab605f405d84010ef7075c4f789e70f8a122c5b644f78f3a0292242c05300fa4a6c0d980630e9e1d4c25384f70f560e8c3fe877b0af6359c20080c1172e122c052879d1116202c99c836b09091ff66db87d38af61dea3d5c0711a3e1dee099815089ef1d643ab87550ea60b740d284f707461dec3bf857b1ace4c5c692477f8ea21d4c5c78a5308020a94689477b8ea21d4c6ae8d1b1b6e05f42bd89d289ef1d446cb8d191ab636940be84010af6279a253c0050ea21d4c67c8cfb19e645ac1d1877e87cb15ec0a281518e321c341c6879e80fb1d3c3a98151015a02c403e83e726160a7c00b800522ce33c203ec151016202b4002874f0ea60f9467f807d094e366a03ec3e507ce37540a88dcd00fa1a3405481bb03921232253c7ab053d0f961f383e51bde001468281510eb21d5c0dd81c9023635946f6876909ee0e8c6d092371a460694099817d02ba129a27bc0051a0a1d4c595813302b9124e346924087cb0f9c03e844f02a202c4056874f0ea606ec0e483e524fe13dc00b803d053e124a27bc0a900bd124e3a8875309260e8c27b8d3312de274c3bd8d6a89ef1d3c3a9857b2646359c692868d02fa2762249cda91a32356c9028da487cb00143ac87571a1a45ac6848cf312de33e491b81a502ef4814677407d82a205dc6e68d87123637546e586390e1a1c5433487590eae1d440dd91c51abe15ec249868d1b36))) (q (ReplayFast.packedGroup 6 0x3c2294d058af21dfa681c38b07061c82680c5f90d5133fe3d3879099fb1ab43544cfb8a96118a67cc22f02b5229e06081810066229a1d2c32f0749229e15288a699ef4c940e9435586aa08aa3cbccf5018a1e5a67ac6fb0ec133ce209844499e300942234cefa31e08a2664d2c301e1331e414923298a3145c0794c15a34608925e3c30b0dd52f062098464977316bc3b04bb78efa1f9a16dc4cd011d0b5e16d875d05ad2ed602380c505a606640454ba986160fe25d2c623044d2e7e064808a973b104c2234b6d819213240474b1f88261122583c7d704fd2bd635982dc914f01dc3ca827e914706640cd87609143106420b87208ffb0b543fe489f8fe61f9a44ec0d309d11e5e277879709d5055e0308156913702e49444899809a461244bc10722e5224603292e8846b015411a488f80c24bca446c7532341222e030937e80bb014402e415980c6056203dc06100f509fe032827e82b7018c0ad415f80c6057a22ac05508a901de03080768923019c248445380aa114a22cc05508b1115e02a8456891f019c247407980c201e2141c06505051256033849485030194140486f913e225a425c89f10951fde44f87f690d3227c4374779913a1de2428c89d10a11e9e44e87a6905322849b04811914220a2403c811100d1fc640887f08fc720443f147cf90221f3a3dec8110f79216e434885a908721a4421483790d220da413c869104d1eee43487ba91072244441487b912221ea41ac89110692096448882490e32244438477d914e1df243fc8a710fd21de4538876901f203c4474867901e219a40bc80f102d2196432888c90c7222c43148539116214a3e2c88b0f891dde4518776902b228c40a470b91361c2a449c8990e151df6449870a80231df400847798ef200423bbc77700211f7e0d687de95231ccc8f64a558792476a529c06d2359294603691ae942b01b48cf4a13819e13ba4fbc0d322fd024e0348092811f01a404744a180de1282252c06f09491a963a786a4853f01b414f429780da0a5a14cc06d05310a6e036829a853b01b414e43c18ea60f022ccc7510b311aa63a786a88b371d442cd459d8ea216722cbc7510b2d0236034808c811701a4045409180d20242353c74f0d4d1aae3a786aa8d471d3c35143c78ea60f1a1e1c75307850efe3a983be93b701ac8a8417180d605c20b7c06b02dd05d603581748b3f1d442cf43e589060f92052c06d0149276600292b293a71cc48de49d1883611724e7c04122e926b60028d0c93470014684499f800a341a4bac0051a0925c60028d0292df0014680491b800a33f2489c00519f5241e0028cf8916b001467b48a5800a33d2417c00519e520ae0028cee90430014678481d800a33fa40cc0051a15202e26687608ffb0b4c3b047e5861602ca3efc06301b205ec0ac47d38c0a009a3d4c6b10ec11e76159879b8fda1e6644887de8f2f13348b741a18d761d820cfc1a10ebe067a3bfc5e523111dee31184468d9f17542eb85070b391b2606984ea894f093c12a8e7889470fd403e4487901e20ba1f2c753248e01f2117c8a10f5105de3678c1480fb08bc03e415380c202ec154803500ed054603581c5259102963a787531a8901f603e92f702a635349858d691a96134c208817702a24bdc92b8d471a7606bc6b48d4b00aa35041778d43018202943cd889d103a1e5c45087bf08020c240028cf107ca07d411f863103b204d422a84590ab2353a1f2cd43061234f4962825f0c92354a0bbc15300fa4bdc1f3930a82a70f940bb815287cb054c09684870746128c0a9807d25ee00143ac87510eaa1d4c67d83e50d922e3c18983fd14a633f416c81f5094d1b26002918287cb00143a88d0d22ca0f92253c3090d91128e0a983e7090e04b40028d051aea3432243c15300fa4bdc002928c86df06ec059415d804a112a0a9c07d25ee495c00287590eaa1d3c0a9815d19fe37346d68d9b06de375434680cf00be00fc020803d24fa0b6494f8d2d13590dbe6d68d5f018206b40028cff25ee0db43a783091ad20dbc6e58055082202943cd889d103a1ba437686f50c62374c22a846923e63722242ccc30ede303a0aec15300fa4bdc00284a300fa054c0ae8485090e129a369c1f50451129e06792f71b2e36a46ad84012452356c3ac8757034a202c68c448580fa054c0ae92f70e9e0c2406786e90dea1214243c3a322ce1d5c3a887550e9e1d4c01f803d24fa010c69684d113a6276424489d0890b365c6d3825f24ba35ba0aed2f7000a1d443a7875319f233ec67984a70746121420083091ad22e5c5c786e91a06122437a8b891a1613245c384691a01054e03e80050e2a1c3417d815307ce05742438cfe82bb0f9c0a9807d05f6001438a870d02ba121c68245c3802e459a0aec3e702a601f417d87150e1a0574243c0cd090e124c380865f0b8608fa249c0cd091b0bec1934487819a1d5c3aa805f0026006401e80432592117426885cd09d1057697b80051a1a35d467c415380fa4bdc92b80050ea21d3c0a9815d19fe37346cd8d5f1ba2033426a857b07ce3754904868d12e212346e58a911056228c3cc80a5017248a468e415d80fa4bdc002875302ba34146b28ded1b420e8c1f38def0ed22e6c1ff81331b7d057603e92f707ce124c2438df71b4a0dfc0ae4487a5ee121c249c4931ace36946e183a307fe) (q (ReplayFast.packedGroup 6 0x2c3ca40038f621ebc3eb87931122000c03b5331879a4572990c1b705ee4c823cac2e50f294cae2118720a653029c20a804d004d4c9e2c9919ca64b108c25053239106216298fc23f003a02ca42ac85503094c6e2818446a6331cd43448744a62f10b498ac5f30c1d46861cc91a0a62306f4905530f84260d3c3f687ef10e2210c30887050a354c363ae875b034a068c022808e942b17e46808a150d454c2e24d84d0a61312b4983c83710e537a63148627009e37a2981c33b01fe0d9297fc87f0d1d4be61e986bf01120b7297ac20f06260ad2979ce57210211ac84152f1a0d64214346908ca5df17cc3088991932221d2974c06900da4b9e35e821f05bd4b862ba8748a5bb42f479d82a5219d4b46346907ca58b02bc037806d0e1e1cc495652bf8e621d1a95ec01d04794ae61078f00a56f15ac93d52b391264ac64218518a55f1ad43b052ad8d521aac35686ea9ec31b743814f539ec23d4c0be8ec2a54f07340c15295a52a1fba951c611254321c43f6529f865a0d3294ec5a90aca373294dc6db10ca4b8a94ccf5d02fa3aea796c2a705463cb2939c0ad00de01ac9488f558bae166a778ceff054a4092474c20d041e23a2490c5f30c212416244868e918f19ec30848af80de01ac2d188ae917b0d34458c7f1108922be280859c915724147aa8921003602b409180af014e01a403683f111620ccc937838f026e3bc4399839f115e231c1b987f523ce0d2c1048213041a22f445582d7064e3e763438744918f1ca446348b1803602b409188b10ade49ec778c12f02523bc27b1c20f230924164908f9d120a0f6c47b4ef180d201ac76fcedf24e63d8c0bf8ef0a52f1ffc3fa4f9d87b20f7c4a34edf9dbe3e7294ac8430a354a46037806b251b141c2ce488b80560174978888aa51307940d2527f8252067a7aac01b015a3d54091927f250b04bc93d527f803602b47aa812300d201ac0cf812924f71ccc3a44f5580d201ac0958131033d2486490890a9dbf3d540c08edea4e705ec0be8ec4a4e305fc77b49218ede2482937c7330ade1d22936c3dd124149ae18081fd047d49a617d91fca4cf012404742038406081439052658e4208148cc52639bd60f4c046526180ce1354414525b84d648cc8455257820e0d9a929c1c3077605ba925c0d1248f06f405944bf8b5612fc3b052458e020c8a921c1bf0165490638084eaa47b0be415b923783ee0a5a919d2331cfe095483d523384d2093c1338e64a45b141c6d9522b8be61852913d20b016601ac8cc52258af6123a3cac2a500ee1e5496c52138d1a1242628c03918a1482e0368303016548268cd919d0d621a923d2c4750a2e1e9402e520785fa0fe23d2c7a501e548160278026a40707bc15392d8a3ef18048f6c7390e41476e31686bb0d7a024a8e2c2e503de0a8c13f51bd89b618cc22a51af8382038c09151ad8a7a118a8d0c33507a20d82528c3bb14a10ca639a839b0e910b4616880c7011d0c8e19480ab0645467e2d98089035146262bb874ca30b17c4308518389e6155428d517f90ee21aa8bdc5770b5a17b28bac39f02060d828b9c5a90a5545ae39a86870e8d454628385989bf303740b74df78e36189a6fac30307f137ce280852a942b0c1450a4df18ae237626f7c6ad0ec137b620d845e889b1ae43444443888600642264deb8192023a6f4c4150889379e3a28de58e1e18a26d0c6871b4126463f8834a927326443b789389bc71c743164de1906a12ba6eec6870c4d376e42c8835096137662d185010a59375e19b91989bab10bc25845838b7e160a6e9c5010a610ea61ed83a89ba313fc2974dcf8e3618a4313804f082e11126e6c4ff0a59372e19a83629b8f21fc3ed4dc3887618b26dfd1d125bd36f614683c49b771b1c3494db98bf21a8a6dbc5a50936165a6dac5a71b6705a42cc4db18bfa009a6d7c5fd0bf6009a6d6c70f0c590c7e18e831e9b570f2c3b04da982220d9218bc3170561369e07781869b4b1f8c1594da3851a1a926d0c5f90c51367e14683be87570cbc1d54d9d83ee0a626cdc06700c212ba6ccc06700ca36526cbc06300c207440c24d958be61a526c9c4f50b01364603384d71051363e00a82249b1b16942ce4d8b882611726c3c0490119360e1ad804b045534960698d249b03060403b4d7f8bfe1a8a6bec0bb095600dc03d4d7b8b5a06a26bcc03108d611541f4805c9aef35dc870847521b535de235846f21b935d601e808c9ae30704071816e9adf1afc2684d6d8b22276a6b5c0771a1207526b4c0cd1acf010c02f4d658a0e16842e485969ac7048c29f814c9ac3104c2a5845c9a031abc6804d5f82de05cc07585968fa7181c3e94d5d8c121c826adc5b10ec1356620f841d0e41355e03282ef2479354e265819b01193546450844485b70b4416d4d4f90ae15f26a4c4ad106e1fba6a3c33506bd351606a92ee9a4303546904d438826150422e4d3d838e02ca69dc2fd064134e602e8d35a5e201e2699c6b10d5134c6009805e9a5f17e43134d1d87ee0fe41e68d1c9a5b0bfc1904d2b81aa0c92694c6ff0ec1349e17892789a4b17940f44d2185fa4bba68fc3a3036605623cbc2cf0f2d347619e91989a270bf46894d1b83961f9268bc6eb0dd217fc3544d15881a114a689c1cb2591344606d81229a1b071c3f24d0b83aa01e4684c78f0f81341e4508448801f) (ReplayFast.packedGroup 6 0x3c94047803d12cf0974736496392c218343788693110e2544033806114a6259c055829903ee258c37e80c71e964eec1268f0492c7019c030897f0186258a4b3c60d110e1bc44a88a5312c21a4c35a89671b36089c4cb4d9b80c601840338ee5038a4a4a4cbc06100ce25fe78293bb048e3cc24b9c3050165259e52988870952023c00b803d008e0a6417c896380ce258c4b38e4904a240aa4b3c247049639e24b1d00d20ea097472f49618c1a1bc4443895109521d74031806100ca128491080250032108c20d859312c237ac76c496180c60184529829d053202ac1818305011e0f047748ee31dae1c4c4afc6390cd224e2349c88712a212a446c86930d81256e03080650f320834159469380ce01840328d9b106220e443f87e30d261a5415986c30bde17d410489390e621a0c3a2862b0cbe256629e8d8a92a3019c03086bd0d7225264c48d99110a20dc258842b12a1235e4ca86b911ad1bc630689490de21dac4cb49498d5e1acc306895910721f8c3b5894892b318346cd888692af1dac3b989449293018403288db131623b610a82b2919f085447682b28de3221c378806700ca233c6cc8dbb11b61af44c548cf910e1bc444088690ed6236c35e898b0be6231a378c06700c201943788693119e2212378c06100ca252437882b09293019c03088ed8fc2233e41b84ae910f019c03288ed0d5e1af435a86bb12be258446788871b76258a443c06100ca221c3f1895691db23b4030806512b61afc35b86b111a226244c3894912af0c54158494980ce01943ed887f1b76262a476c06100ca23b44a489570d6e1ac44ca88d91b3208546d2888692af2524030806512c2233c356821512be0acc6e38d9892931ae435f896091db23b44ac86b30d7e255c4af48ed91da0184032821505661f6c43f8d9912921ac44a74959919e1ac446b89579b3217cc4408869118d255619e838c918f084c46348ed91da255435986b1119d2556476867912ae1afc4aa895e92af235c4aacd990be6220443482130c2123b633c806300ce0184032821505661f743ed87eb10d246fc43f86110c2e36643828707085a16041a8877101da23b4358896712e637c44bf48ed92ae25546f8895891cb15c43a4460d8c1a501c477460d8d5a23b435a88e71b32221441b806700c21adc47284b10d72232403288870fc6502430682b2a8131ae446486b511ce1ab44768d99110221a42f9820f0c21501e3b588f0a80b0f241df4f638ce23d8aa01c2fb04855006338820f27ff09c48c293fd90da1f2a9fdc021002a08aa9fcc37904814fde0fa8240a7eb17e43578628a7e70cdc1e483c0a7e334440a653ef819202429f6c1cb0ba94fae0258114a76f10bc9155271a76e49c47d153e98b5214b29f3d3e518c61b1463353e58d961b1c62f4795819a0c9a075c0eb0f291f9606187e49aeb030c6ba53e383ee08a29f0c5010b314f7e0e28df8a7bb1c8445093db8c06009a9ecc64708bd294e0fe8a52a753188c0278229057e0b0c9e08761098a139a9b8d37104a24ea29ebc5930ba9378e1e78de2a7ab0e7c3a3499ba7aa266c10989a8a7ab083410789b8a7a716b49e8c3d327194f3e0e383f8a79b0a3416c53cb8092022a9e4c5b303514f1e0c58170a78b13d428c53a180664e829e1c59302e14f062f38760a77f178c2eb53bd844a18b29ddc06100ce3c4a9dcc5110e414ede0c0817b1dcd4ed625d808ca76712d48b193b19bb21112897c42d0aae44ba9d7c71b0d494eb628980f2a75722c48d453a9849640a29d3c181017201e29d2c03302fe03ca9d1c7a70f594e860c08d0a9f4300cc05c8fa0a73f189c9cec71b0a614e6e154807aa73317dc3135397879a05c29cac8450fe20d4a9c9d3931d0e11d487b539388de119c742539188da11cc74f5131a72244bc23c9130a72311d423b913aa26b11ac238846f22694e3e95086169d4b3aa42338ea4a71b1ae43b0538b904a12029c4c037054a055a9c3c3e512e9457635d915ca70b1fb43e68270a70717dc314536ba6d6399244dc0631135199e333824b04ba1c0483b4667a01e0944380902c8cc7199c3878662a6ff16bc6e64fa183024dfa77ad3831f4205fc77a5383830205ec7714e2389361a8a70ac3cd07ed384e208848e9bff084c9694dfd9bfa38546fd817d1c2537f66fe8dff02fe388a6fec18102f637f29c0c2150c2d4dfe03c8cff99fe03ca9bec6b70d5a12829b4c3cd26d14dee35a8626a6f317c430751e389e6478a9bbc6bd0ec14dd639a9373873a1d226bcc40d1af14dc6805825d20e54506123824b1cf526464c89184a27f0cb410985f1230a1cb490b513d873e08aa855c7350e91427e89e90a9213e18cc855513da28244f431a913ea28318dc31c9140a6db1cd43a3536b848e39fa8cfc3d3233d4da62d3816903454d9e1298e3ea6cb0f243b0515d87a245729b1ce2d04a638ba9b0c25904d63f229afc2b706414d762d387609c333dfc70c82591ee94d6e45892dea6b3094412590229bc71af410f8de306bd4d5e35e862ea6ab17dc332535184a2431a9a7c71b0e3e081a9a6c29f05320cf49a5c3cb07814d262d381a8a68f10342338452a68b16c429553438032007c012914d0a5d3f6e7ed82511fa14d0605586eca67f130499cc415093d1ec617580bb24f11e562c887fa800747ac11e400187460a9400181590002))))) (q (q (q (ReplayFast.packedGroup 6 0x16843b083b70b313cf6211841527793776023808c8b130f2c3a98f491e7a16243b0858d0786466438e8343067a3774a2e83f89bbb02a42508019082a023416f8ddd045551961b8889f253d518e43988750fe2210c9928350a8bb02ac18e84a105ba0064046534d8da22b32992c7090a393cb6064808c906f4edc98384b08b131624a2e93f88b133d2479e83cb0ea61d84a2e85890b1a4c9499e827709064e84a098d95110a20dca318f2d143e1dbc4f44f2d890609dca098d95110220fc3f580ef269a1a1439889d30e8e154c796534d81de120c13b94131b2a22043f5828928ca4d34a0e8b3707264a7aa0ec76f25d22dda9a6c289050a0cf49a683ef283951962118608a8c71dd43b68bef085e12b2992c68728c6515c15b93250c51518e2fb86810c4e518620a84a0a8bf17dc3408628a8bb16846d5545b8a1e05b42cc545984264612a2bc27d0e05507e342941ea8ab1d4c19e91f6a8a7106c2504f3d8b4e3cf2a28c4b71b55513e19e83ef077d51361df81c302e1512e3ba876d128951262d784b50a56140c280920e9b571d4c6d554478e6219a2a22c415288715d4295544185f20a7aa1fc023241d50ae058942aa87b0064115543b8e6e1542a1cc56b286f1ccc2a85435a3a20e92a19c51d2863210c439542f88461054313542d840a07dc314542b853e009490754298e361c3c2a854278382038c0b854258e12146aa11c6830bee507a9ccc6832731328e3a18e30993b3274651542181aa0c9aa0fc7310cbd50763a9872126961cd41fc4c9d8d963272a0dc7eb06a550661cb8393167d318636386d118c1327e36386d1193d505e01383450a17142c390541589ea364c8e0d1c10a3132be2df8caea82750443b7877519a55046615940f8eda306aa06cb9b0eda2e42a05c3ab23a24b4aa04d40917fe1dac5fe54098ede1dcc65354078d8a3282a02c4df27f34f9464bc76f0eea325a9f2cbf50eda2ffa9ebcbf10ede322a5fdcca50ede2fea34bc5f50da21a5a8bad3d70ee61dd48ba53d7a7ae1db43b58c20a7af30dc3b88c22a79b30349e1c76d18054e9e0fb862ca74b137c9d0d0b516161dbc564539b885a46a29cac7730eea2c229b0cac926b31dc456852d788ba19a257ecafd0ede4b5a632d3e518c92bf657e8c32a67b496c972c76f25c9496e92d8c1ea617154c3a452e987224a7a931c55b0aaa312a92dc76d1869492e21f9241844218b290cd219245b1dac3b98ad2a4332c4c3b78ad0a39306e405951a1977a1dbc5c8517b8ed61dcc611517599b61dbc610513581de147c8e48182a2634e5428f50c18cf24c5a643c559190d42d63ba876d15a540761828702a01b07f4180829e9fb71dc43b68775186d3d2e0dc81e89e93169479ec7511b553cb628d838f0e120d324c8c3050dd119b6336899080030ba40004efb80ae496a3bdc04f0ef535ae05c8d6a9ac707246b14d578366355a778c0b927413ba69b08fda9dc73cb477847b180c21ec273cc0bd03a9229e17288a68fcb01a43f24e6d8d664f326dcc0d9274936ce01a939a9b4b09549ac4da1a26a44c250ac75d1429366e2d2930a9b0307948bd4d6d81aa49026aac2fd2495354e06a92189a9b00cc6c0458389f2160a448c2ef112108d61788234911f00ac44741ff83fe4fe26a5c1c527ad35060e293c29a7f00cc9d34d2587a245d25d4c66d230925de0e58ba892d3032493149638b4e48b24b0c1bf1a49257e35a8da085b7032416d495b818a354a4a8c0630e9e1d440338d4d2336352c0328d4125ee34fc99e8d550e2a1c344af49498ea21d4c0ba80230e9e05cc90781c300f9236619b9404919f1abc6dc40eb838a03aa443c3cf25d11bc608191a08d2707146b6460d8d721ab435b84af244212844cb8019012512be46b8d9a85a30b4435686f10d5e2624306888700c2019c03286b3119e2362168c6f10c1a018c033806100ca0b443498951095e3d247928ee512c2252446c895b1006253c48e83bb1e7a1d9c4cc494980c2019c44386bd129125864a884af00c2019c35c86b50c1a25841138f0492c31ad435c8962895f183437882d1110e12a43ad8961095e23644ad87b91006253c48e8969118625dc4cb922092d3018c030818701de03b44b492210942140420a853092ef48842508025084236cc14e44af895e254403080650c1a1bc44b086b5044e258c77d44af8c1a1bc44b08693110e12a43ae875b0eaa019c030806514a61bcc67a84af094220c420d866310fe24e42fa869492a3183437882d11b4a03243498951110e12a43ad806300ce499c048808f008a39e446c895b100621644a7891d1cda25dc2c08d9309e214c44b44e79910e1ad4254808f008e019c0328e7912c6407273cc4a9011e011c01e801714a60a6417c896300ce40ac7248251201939b60b4859a9b4b183437880c9110e12a44b08d9b811e006425049978eba1d6c4bfc16912cf166438f919892c7084c10688d092c31a4c4a8c951110d1a4e443806700c20194349494f80c601941d548d781560a6401284a085a31bc4306888700ce018403282d10d27265446b86b5130e085415987e1106e12c4215894e85a31834378888712a21a4c35a896112c6089c033806500c23c9444384a9203a259c37e82d1218200f41328e6c92cf0194033901d00c23c944438951095242d44bf80c312cd25fe030806500ce) (q (ReplayFast.packedGroup 6 0x29b435c8775153226a62bb89d291031adca29848313522204217848326123e32440c6b70d7229f453f9471110221a478d8a6e93531adc35a86b914f62a7c4d48a9b01de51c4440883f14e210a48d4851f0a3a2a2c2a984f1286d20ce6d88de10b121ae435b89970c1a120ca0d8ae5085e4ae44d88075096220cc41f8f6ca57310bc35b86b50d721dbc4dd8075044e110c95c4ae58d6e2b92a0dc6b528d536c66d88de18b121ae4a3649978eb651744cb4db18b12120c6f086b515962b4c5668db128e137866f0876f161d3786241858928361ad435c85f50d1e2204434946b0ede3782a0dceff0d6e1ad435c946b0ede2b94587842f08862b84113866f041e0c4c82886fd204d4a562799294a80b08cc22890729b6322044348f628ecf18bc314843f1b6116262c494050ecd44d6196834a8efb4a841a945898ece162489a877d28ea02061e685a502d225fc2cc871b0e3e22341e0862d09820694040931091271c74446477d8ece137c03787530ece1694a2d9135092e120c9d0933d0ec203bc343941d11261db43be85070e6645443a383b5071e1c842fe85f7004e307421f94710c5e2204104941a8efb1db45e98687279a4c1c27987270aae2cdc28d832d107621143be87f128fd224ea0e8687274203bca3d8c230d0e4f3498384f323062d044228843065a1cbc3f8889328ff0d442f782090c51507634393a128f65072a3ec56f0e8950763b7877518b203bc65a930709e6155c94a941ca8f715bca3cc7330e8951de94a929ea60f0e748b54f9d8e663e7289ac7670b4a44d4983947589be51cea12848b13d150963b78775143d4c1e3a981e3879a1d82040c08103c6069289ac767226a4c1a953c7bb254d4c1e26f933ca3031fac41f942506a144d62c48767274a169489a932b209e460410a84df01de50e41a8832d16821db459b504f8ede1dd4827821509be1dd43b780ef260e5072995c5f301de4cac8c082150e6a519c26f94398fda21c4915842d287251be3b68bd2a8cf0d4c1a8838f0e121d243a385530cd6146ca188610a8731fb4438922b269b10b45ee51818ea60e843b091810eda137c531532b8ede1dd482784df042a0e5c1a993078fda21c4915842d18b144d626f9412a09f137c54c4f8f8d0a1d1a7b6cabf085a274c8d4856f15893dae38f83c69e3719bc98b4f098d0a3c061ce87469bc3378451c4effa69a2b4a6f0cf63161d31d619683910695296e1968391042a0d2a46bc4b1260e185241bc42f00ea20e23b3c8d712fe20dc3b3887f940a1dbc4f147678b1251cc41b887f14b61dbc46b897f0b121d4c9fc8a5d17be2fdc2d084a100ea08543b0802500321084049822d0b323c241d887671dfd296e41b858911ae21fc4bf8c6d150e326c03a8215193631b4250802500321054049822d1e0228a62158c4490ff2bbc3b78ac2906f235c4bf883710fe27be514876f13dd21fe2c494730b12235c4bf883714b621fc63a4d49842a10bc98493b690ff120c4fd8d490ede27ac2f98215085e4edc250886b004a006420a887f045a413c3b1868e9a9327eca298a2113e60854217877509424edc50f80250032108420a8873045a50e4824904f1086283c27985370a3127ee4fd876f13c131d64d7876f1341296e4dd876f136125fe2d383cd12fd20de2c494730b1220dc58880ef02f2120c52d8a6900ea31d43b7933d184e1684217883898eb339421788390b424cf2639c5a10ec1296e2c48c7514b631ec64085a11ed530e6210932a906f1624a39883694f308cc78d4837a8de03bc46b94530b12120c6a48de10eda3db43af85a10b1a0f0c8cc83d706561c4c38e833d14f201d441b8b710e520e4c1a687ed0fce220c3f9947106e2334411886850cc929e63b68c7314f208543f68871245610b461c4f6da8de37843b78d49090603bc0bc8f6d00ea20dc41c842917a93db63b78be71ed70854a2d85890ea61d8425080250032108408a822d0b323dc41d887671ed537866a484830b12235ca3780ef1eda1d7c2c6919906560cf47c78075106e2df41c9834d1bc21fb27c7cc7d28ce08543f688711f1248aa7b6cd4909061624a3780ef02f2516c7b68075106e20e42148c5c9edb31f410a84a1004a006420a8115045a3db47c4c42d18793526241858911ae51bc0778a5b1f121d7c2d0858d23320cac19e8d490eda2a545228393069a1fb44388f8d84264eda6a4ca9f149a10bc1c98d489f131624a378a5b01de05e47c6876f14ca10bc7c44d499a920d327c4d45b0ea61d8425080190842105408a85991f1e0ec43b38f889f1b516c2c48a5b01de05e4a298753153e1d842178a6d0eea2a6425080190842105408a859928723e347c7814f07622a3c29b8f89080a44d241cc0ef096220cc41c883f0f7a14746d384f1029e166252dca7f0ede296a41bc215085e20daa37c58928de51ce2508f3d804a006479e54718bea1b44347546f8b1205e4a29848328d617cc572842f28da01d42588833106221a443f860f0d1e1b0c9f784a10886108c7a08f43283e18cc3b18b0ea8db28e43b78a2e95cb2b943b78ac0a8d72b2c3b78b0ca8d30354190545d895e0f340b481a5024a069a63acc750eda32025a6c7f106a129e6a33876d169a517453c546794fe2d44a2ec215065a0d42639cc730eda31f27a4cb0d0eda2c0a46bc58911ae1d4c250842109d2) (ReplayFast.packedGroup 6 0x125ca5d945a90df0cb4397886ea61f19ec98754cf904e21caa66c5671b99532e1098a38a57f19ac95f54c9885a31b2784c7311e11531e39a839b1f1d1df62b393171b9a109c076877ca98704142ba852ca8bb1adc3b04db582d20f346da871f2332530ca2e54c5811e04940d252658ea649946f0545d8b4e05a4a2e859a9b6b05a41e68db52987522c2eb54c1842a4e04a5fc2b3297b1f8c43a54bb8202021c0d352ff8b4e05a41e69481111a077497f859b09860692a5ccc7525422482a5bc21525dd52d6216930ca96719f453454b18bea1cb43629323846618f2347d3230d1d52be0128510a61b4c34a4c54ad8cde4612a55c215226952a62b389d2a93b19f45e64837891210bc9e294151082053c4418837233152362d881110a660d9402788a1088d506e1078a609f131d4c6f0919900423e228dccd5908c93e2601285110405305621793c5112750c430b408181023db4a0d83cd0ea64cf48ba93f9255e169c24284f523724ef424491dd2742224c0a7915910ae21643f588831f1250542a98c149f1345d4213949317d63e22449d1dd22ea1a1c35a83cd291a224a60ac9d31f1230545bb53bd97ca1dbc63b51b9a60e45d2660c77319810206a0d93f923ba3db404087750eda235e99e88d717de52745ee48338612000a257c627009e0892040c3cd02d252342d38081291620cc446871f068616742508019082a031409284af277920ce41991b8a94f114489d54a58a121c82a4ad21b103552468df857ea61b215c41f93c491030cb41068880a37305a43a983cd0b4e4abc04091b9067a1cd46f09495002e12bc062813b0e8d37d63898746837b223405481bd261922368cc8df5078120ce1ce83cd02d2506c04085a7067a1cd4419861f095e1d2409e888c982b0cb462d88809127224c60a8628a3731aec1e68893087e5224a4844af879a522c3a981a5261a01a405591b91a3a12bc36754a387f246e2419d19907820c0c419408182d2169c040859aa94307dca1c488d879a2232a2fc6b528bd527e35a862e982b013c60a549d89ea12242ad84290a32526e256883510812236a46888d1bc218b400b875b0189526627a857e818b068c0d380c5011d20ce4198299292f005c0128444a92b52344468628a3db17dc8f6549398ee10a462c5491879a523435d86270c5210dc8d19466a91f10dc316548d8e3a17f46f0548b815a4bfaa44c0a709dd521ea2d83bea90b081c14780b2a9071174331548180d600746f0547fa8fe2c042dc8af8a8ff16f42dd8af0a8e30f041e1806d28b551b6035806d0785519e1e6945b004e05946f0545b86860d14013545180d601a40d35445a41e1342a21c4d1019213baa1cc2f9053150de3b98b36a43b48740ea541d8ea60d0c2fe8720a8370f343a985b10ec21ad47b684e6a7fb122425653a78d061d2a9a6c683257d4cc638885210e894cae106834a9127189c449862ea62f13fc2b3852aa613117433252ff8162072c8dc4f6d8d7621fa529c735067a0f341df8a531ed93206672842f190125fe21186268103169c4bf945d0d76020295cc753004e0d0c9ee4f4389fe3d0a958c0450115413e35c8daa9f1b4a848c244b189623e348279220a3532ddc2dc8b66a09f16bc907842128893e3625885010b463e34a2284a09f1b12c425a85a30a02510a7c4c76f28e230727b6c39d12a93d0e2b394368dc31a1437086631e7b0bec3814f1b8e72180c3904de1a3320f0418182989b6316fc6564d958e3a0efa6a4c0ed030d34de20a8c7b809a111a62dc20d15312fae35a85f70d02189a5eacbef00ea29b2576c7370e411df63be922a95d30cf41f683be95cb013c02585308c1b1ad479e4589a7fa09ba258c60d096216249fc4a718ea60cf439a8720906720cc14c4a6f867a0f1a534c9b3262927be216931713674ac443949978ebe16b40b891988c1b183425886b72441235e69b8cc2906717f49d3460d89621624419860d10fe51ca440c393069521fe3a99330906720cc2588589267920ce43f84b110663cf490748338c1a21fc41980ef11021dbc3b684df2826298c2f9821528720d44a33832d0e6a2cda440c60d10fe20cc25b84df282622049958215209e4d34537488194da1dd454c487f896251449104839818a022a419d3a50c1920c639987208c1b12c4910458989be4882258c83317f6162435c86b7132e20cc43f84b10b1220cc241860d0be620c410a883900ea235c2158c450ede2f3241cc6b718da1dbc5ef48318d722a1c3b78a5c8c1b1ad464d876f17ed12c62c486b90d6e265c41986b50c1a120c5198ae315da26cc5778ae900ea17cc2218ad7085612c47a188310ec64bfa41bc2771b2920ce2c486b70d72120c4cb883313de1adc3ad8b11110220e441b8c8113f71dbc5f548398d6e1ad43ad8c7b00ea20e42148c5a91031ae45344833890620cc44089fb1a92162435c86b7132e1ad45388a7f94421dbc4f548bd917a147a538c9fb106622042c486b50eb6120c03a8839085229c453dc76f17a929c62c4875b106622044fd848300ea20e421486b518b927ee2c486b90d6e265c4fd88331102162435b86b514e229ec10a8a6f085a1dbc35b8bca94f71dbc5f34a718d6e1ad463e82151f1229be0779463245522062c486b90d6e265c419888114de1db43b786b91352298a537c58910661ae435b89971102))) (q (ReplayFast.packedGroup 6 0x2f1c91386f700fe0b72087c10f0aa64dd404084df037912e625c8760837b06f40efc1df0ede0dee3b58a6a83bf2a9c3b98a6c837b06f4087837b15fa154c04087330e8a19ac95b838f12c6486410a94b712421c2443591bf29760cac04085ad03be053c2bf85b703ca17b21bdc1bd021e2bf42a9837b06561c4c3a287490cd60e3ca5b921886f702041e685ad0ea61d840ef92ff2381081639b8660837b1d4c04085ad079a1d840de84cd020606a20f3d38f069505de8d781a2821f05dc04085ad13f629a40bb91d702ee02040878a9903ce27ec0f280810b5a17b4a4585d883cf02041e6850102d237840128ade821f05dc04085ad021e1c7ca61410f81020f342d687530ec21b044fd886902ee2bdc113810f14a60fbc1f691b115fe02041e685ad0ea61d84360810f14a60fb41f791b10e6a1d240f385d901020f344058204821f020494e84ff021e0dec98c4aff8bb217b257bc081079a16b43a987610d8205dc57b84c7262d2bde0408177079a16b43a9876113f61b040ef880b02d205842ec4adf8b5a12842ce4aad815602a41fc437b879a52043a98db483bf02042d683cd0ea622340ef837a901716b440581890bd929a638f91d293f702042b981769367405c821868d207521a60bb89b301022a641e6833702221d4c43493e90e2252324d9c177079a044404085ad0ea61d84360880b10d315cc040480b898e14ca1bdc80b034905de1bd8176901716b440544c38aee1d121bdc37b01020f342d687530ec21b042bb871310d10dee54c84c315fa02042b5896315320cdc38987450cd60caca049219155a13d456f8a6906f610b441bc76f14e9130e2618a9915f9130e0408a99067a0cdc389832b106e130c4d984f513f62b7c1bd94db0ede2a9a56fc4f5042a20fc21694db15b331a43b78bda936726cc556caad29a60dea556c215155a10b45db838f22a52ab6629876f17a1130e1e685ad0ea61d8438f81690b3a130c94449fb89ea17cc4fd8af715be2ad4397926493f71dcca6c8abe936717cc5788aff155a2b64279872f242e430241bca99281105de0bb88371365258e2e48962936702042d6856b079a1d4c3b086c10e6621a667a8744906f20dc0bb483fa8364f121bdca6114d6296427a94d8840b52041e08de123320dec1029484906f02043a983cd0b5a4adc3b081e5099a04a49e441bd83ca02020bbcf89010206f40a78169106e05dc5fd89b310d213d42df857f10ae20fc9e2842f13f526ce27a8c81292121a63b78c08906f06f40b483cd23ba26cc43493d7106e48ac6374869837a053c1e684f917c616fc43488370afe215c41f93c5085a1dbc5e548698b7e13e42bf88570ede21a452e8ac3293a08544904be389f206f40a783cd22ae20dca598c3c936726cc8ac8caa93672f8c6388a93191e2c0421784f3042a26ca915c76f17c145663b78c0097c745643b78be2a2b31dbc5f95157950e31b4107915910ae21a4514922a837b02041e685ad0ea61d841e08de1233206f4102915714e1522e1e681612915519ea5e82b4a5ff0f340b492ff07820fb41f791b0a38305842ec8d809f131d4c1e680810b5a517457e94d50ea60f3404085ad28ba535c27a8f890e62536c8e0876f17b6519c61751c198d2519c6754f89a9ae13d42bc80810ea60f342d6945d1f12053ca6d94dd0ede302c5ed85bf085a47042bf54dd98d252ce21694b2a9b71dcc3b58bdd29b310b433c8a68a9af1d4c1e680810b5a5174a0454d58ea60f3404085ad28ba535452983ed07de46c4a5d54d581020f342d687530ec24bfca2e94bba976534e3b794d18ee6333aa5dcc1929471dac60b51b1879a52040408169236202ca97acf63297a4bd25d4d2171751524628c883b237e15fc2db8d8094b71cbca518a5aa8cf10b43378a68a7b7138405953738b6214b25dbcbb70695417639b872120b718049ed504b886a14c2815c02504513e3e384857e9b6b47dc78d946698b746fca4c4a998d6e21fa46bc7311f1d21be394872f19691df6458851c8dfb52443f340c5842a532a040c0812826020446b94c523ba1bf4062933d090a4e84109886f0b621df2437d3bd22ea4cf49fc844309ea10bc244922b10d646fc2be85b7096210bc244822720951bf68ee94c511ae02041e6875310de16c43b086c11b6a4cf49de84850ba24e8424484b1044e40ac3b78a9918b61bf462c502b9806308c10985bf20b52ede950922a8dfb0c4c33e902b0dfa4172437d1dd298a235c1e68db5267a4fe49de848509ea1224437833d0e6a20dc2a9937290df17cc9d08485176e1dbc6018b370b7e21ba5dbcbb71845506ea18922a91af02041e687530eda1dd446b85b10ec2506c3608db518322fbc99e8a6d09124774569821529761df6548838f0ef952ee3b6877514da2b4c10a8c19279a17442dc84b1044e416aa0dc8d70b620f343a994ba91af1dd43b694c527f2534446b4be397c63004a0d842f09e626ce4d993b6a9a336d4a62c3cd0ea616cca5dd45d22e936d60628db49a9f13dc43185c090df21bc6a74bb799862a642f98b77196a2edc58541bd879a06f25dbc215065a13e43978bb718e9528e1968bb6a523021c9e45265885a4aca062c963079a141c0b4873324ca0cf42d385cf0ea61b3c94894a301560f3428381690e6649942d392912976128400c94c5018952ee2d38169079a) (q (ReplayFast.packedGroup 6 0x96c83d4f9fa062404c12790409ecf16bc2994f658856183a7afc0d30bd93bce2b887449dc33b840bf817b1de53b8677081811f3d3d467a88ec89ddf3bbc75e4f5b88ba006402f4f599d9a3d6c0be8f689eaf3d5c0be8f649ea33d9c0be8f589ddf3d440be8f5e9dbb3bbc0bd8edcab23008c0914d31802a017a523cd31156208345234d318426083c5164d09819e34c20edc0b9030234fc68481daa57b4af4059558f84a23c62017c02f00b9563618586e8ab17007c2235589805601da148c6e305221a92ac3c57902e156162b985ec8c8b1914390558392922082ac0c0d509d555fe20884d308a955f6015805caaf702a4275557981ce048aab9c0152ae555de19983a6aaeb07140b74ed980ca018c76c555d8c3a5572ab9c023088d55c60128023068e2282ab7c6bd0c4d55b61ca8393159155ae0e485d4aad327141198a1a860317dc341862883fb07f4180823caacf106c23255318d5e54c2ab2c49b1b19558e1848242aac303bc94f555f82160d9a0aec04f02ba08b2aaec04f0459556e2b387449beb1cd43a24de59bea0d7c3ae8de4aab3489c01380f906c1555e1e48364a6db0e6c9b6555587361d1aaa9c75126b955462e0815b24922182330c5ff0cc137966f28746aa9f013c40651c3a38615faaa6d47101c6009aaa5c57b1f4d552631c86352211551eaa38393072e2d02aa3cad3072a2ada01dc6b70d7e0c8a008c40f00760042aa2c5490a86080aaa1d1eb0481540e01680d902f602f40ad950300b90e060ff8465237200941c08240a68f13649a35541839602caa9fc06d060202caa9ec4d30822114aa9dc0d9035a056a69cc475095634e2a9cc5dd036239e2a9bc0e31a811e9601687a4aa6b033c2f184e8aa67032425d808d0032127aa98c5f90d494f862d193e0a3074a7c45891828cdb084c336552f8bfe368aa96c3d925b554ae1e683c0aa53395c31c8e86aa4f45fc31f552586660f641b84d9f8796367aa91cda3051a36526d1c6b31b45548611582292a3f0f3c19a839906c1546e399951aa9c31ab4a704be381122f8a81dc3d12075530e2d894c2a4971afc9254dc38d76370a3f2c1cb0fc939b61e58e6c9b6702ec6d94d9b8d62366a6a6c0b91a9953b62d094ec93f7169c4fd54ff8d7a53fa963c3c9258d37ce2d18df2a2ab1cd48aa551da9ce0202a8dc56b0e8954664368616aa2f03bc96f5515879e1d82a89c04d088954462b993e8aa1f02c4374550d80d201bc26853d780d601bc2ce4ea19b423a849eb8eb0aa1746ac93240c38186023aa84c5fb0872189a7b6cf6d21ae101c7f8400181760002a83c62f0c5217ec222550597ae1b445ec5239a47201f2a81d2490f09196632c8720aa03140428287fa894b129403e54ff8bfa086431454fda85a0a7aa7dc16701ee069aa7cc3410ff5529683f824b1d051cee39d94a4a9ef4184758824b214d53d616f82e1063a0a7aa79c10503ca15cc2f6819f01d614b2a78c27b055953be2e494ed031a17b2a76c5c922a153ae0258224a9d307946bd4d739ae6244aa73c753079a21a2a72c1051be1538e21c85030a61538636e86a48a171cdc28554df80d601b48cc4f1da15e405c1548f1c9e3f3b8c8588f1f05524062406c06f101942de0e583c0a03f1bb4799c0b10bad3c1e78390b71e660a9c8164f079e0e0a8c1548f269e0f3c1c152901e94770f741ed8a3a9eab4a347aa54dd814e02bc19054db87b22ada102c663040a27424fdc16713f5520e1029482954b1d8455281a4a9b30be417f86a4a9af4d04274522b8bf218a491594d5809e189a7b0c6b50d023d82a5ec31304e952de9a08d2c895f07dc14e41f98e3a07e425752c7866e0d82872c0ab09d1428e05484e89b1f00846c74eada1463ab412890e4901f06940d4806b243e0374963804d00fa203620a80268db31b64407880ca9670c0c14f549d8d1a09fa90fc0250042487c940d28100f95246210849ea91b011c6f5548b8ae614caa42ce8b21960944843548189be37aaa27c307047d50d618586eca8372e1c2148b88a7af11a4753416382c6166298cc73923561c8258bc3db162d4c0e016805c9e030834a054da59e0239046d29006a5ff08341375289841a4b4a932c73b0a1548ce314871d06bd03f607e8026a45717e435492fd0c51489e19c833b004d46ae19f922696db01245b64f01a3563c02913c341004d485e86c8e9b04a242528e9c309047d4706843903d04963a2a8d8d30306ca0ce40134eff967a1b4459d4acf9dfe2b3a8d5c25d048e395a8acc16303ba068a8abce8f219e094484550c18352069c0ee87faa077040c1b34fe58e3e0e3258ec3db07ba2c727c4d0f1219610047f24f6d87fa0ffc7ec4f01a0da36947384db597160f7c5984d1da46609b413482571ca9038606f80e10e413206359874f0ec12fee0df85d692cf259c83682591ce104f60d2813d034d2f8e2d98d6e97b71cd47804aff8b4e165a57bd2d307b650d256fc32f065a2c82534c2332355294e5c283d9179127ee287859892cf094c1358e56837b2aa41ef8ab8832b0f4c2fc86b3051a1a940ca81690b4e259c1e1830b039634720cacf6d0bf21acc14686a50d520f4c24f84150842189c0de89fb0dee1b7c6d582dd032a4f3c1e149fba2ea258e35983d30e9e21a62d6876090171f443df41bd851a0f4c359874f067a513c8fb83bf07da) (ReplayFast.packedGroup 6 0x49ac93482de8cc31cc436e86609ea33d44820908b04963a3a7a8cf5104b209347204f51a00e099472b4f0d9e1a404c1368e3a9e1b09841318e649deb0f140e183be9c0f3bd47868e0704a6380a786c25904d63c3277acf352b1e38424b3cd1d12ce455a15cc6ad0e9e0ae43b0916d1ea23bd43a24587838a161c0b94ee99dd24d8c71c51cb83f2089a8c6c24d04b239428afd15f1f820964715515f84ca09347164ef59dea15bc89ec5a51f2f428c2eb4e1987b60f7459043598baa49cc05942b9a2be1d143a386ad06b20ae438186dd073a571215cc5e30d5a0ae21acd15f0e8a1d1c0a585e30d5a0d6415cc6f901aa13a477a856f0936175c35382b926250d66356915f0e8a1d1c48583590bc63bd42b785d72146071424d95650e361aa415f922b044d263e70c898f1c4209447bd4e1781d205ba4c7c98f04a6385a485d36b227a242c7cb936b227a242c71f515f8e1e4b147a88f590392472a7aecf5d13f12c5e1ee8b16975f2d745d783d917fd2ec65d88b6707b2303289ed36b04be09941268e549f2f094c71d4f7595c21dbc55f4f5d8ede277a7acc6ad29b21b7c3814f518e661c448c685d721460714ab24f4f9e9e2f743ba8c589e9f1dbca374ef58aee15bc2e84eed9bd2110a2c2c4bd0b0a4ce2775c0172bb124162fa89049ca704441e885b128a138f61cc8dca99fb01bc0368cfc8a7316f429c4e25abe202bc3764d178d76345a6abd2711eb1345e2d7843b2a19264e009801d04551a3e034806d15e915f6244868f0af901ce039801f08be007c039845d0e6219aca3e498f84b209ac7ba498d8e621d124c2c6bf22bd2576389871d0cbd12ce03a84b2929b345c353491787ba3b7a039c91700e524ee94c8f4e92333bac7cb817f1eb9245e47580ad014e02bc95e8013003a0fe44558dd71c7a0c84112890b84b209ac1329004848b375c034801300da007416b8245045523fe944879b29e123ce19e94de80e701cc475c66b17b522fe036806b067a0f1245cc17f1dd901ce039866b117e3424afe806900d619ac3a28747028605240cf8dfd117123a677a8f50848b01a403686bd0489235605683f891a725344698e010546381a469c2a5054e38fa45fd5f1015e508c45f86b50dd122fe2fb87310cca47fc9c148b9917e19dc45c424587960b72116c5a10b3901ce6848073227a02bc056822d048a264c48c83f712760f6c39a80af002600743359555047e08ac72c824d1c850916116913d11fe18dc33880af015a00744c6891707ee24dc1ed823f1cb108b6039913d11fe02bc009806d003a01ac6eb833d078a08b412286370ce2234c474823f1c750916009801d1bae01b4035833d078a08b405780a7130a23ac46a8215047e0c849b38e3a80e744f447f95fd00e618dc4c9876f127501ce057801d048a02b4036806b1ca6389403986ed255a1c741fc8e59078e0e8c485926d11e501ce057801d048a01bc72f84d300d2380c0358e2500da394c02a80ad0cd657ec7338633131e1a9c35986b10e8a23544ae83f92bfe01d40398d571cb157fe0358e2501b204ac70b55fd8e2602bc056806d00d60fe41e388aaa55b02bc037806d255957ee729868d1ccd57e60be81d4a57f149c224513d8cd61cc495f8eab826e1d1271ec06d00d60f2c1e14dd780da01ac1e48dd6929b381471e82a91cd123fe47f866b0e621d1c1ce80af003a08f472e8013049a44f247fc94d0ce23aac0578013003a08fc72e824d0466391c47f839b04553aae3358747015e007496287350dda091475586351cb944f689e8e46929b261433e894cabef02bc37489d30dd91d9e35d8766a70b4e141a755f5804a008c1a355f38d76189a9cec5af08764e746e15575804614346c695750b2d0d16011828d068a34041e2816d093d57c6036806f1a01490635e8441248157be14683cb1cda57b616f80c7011957ae2fe82191b8557a61de8720ab8f4644963804b2b8d07ce05f805c83db07b40f9834aabcf084c5104a359606083c51a4a958426083454a55e58e0e0d2aaf1c21325851fa63f487f4abc31e0443e55df817a0172aeed23f1099576e027822b2bb3009422443e987d254f2aebc4bb2bab032427555d38f1e34faae8c5db09d9573e06484c91b0d57360f085cd0bd9572e0e585ecab931acc2ff86a4ab8f0a3414a8228a6471cb499155c5aac6500c38155c3873645aaae0d22f25fd56fe196872d04660e4c995863d2b7b21dc3f34d5b87a6356aaddc21307260cb497744218842163c9074cf1802e33c2adcc33906bd56de35e821f270556d635e8628ab6716bc21d852aaa17542c01350b7838a42daad8c507292156be119833306e14daead7936b1c9d56bead78251049640c2ad7d01304ba41ea1bdc37b14d956b602880bf05ca13daad5c75b0eba0692ad4c025003a005c1e69486ab4f1d442d18760ab4b16842d68170ab471d6c3af82dc818700f406155a1857a0c8aacfd281082a01f26e6c1291b99566e94e85a90aca5386026852a908f469c27988469f3717fca704eddab363b740bf8f9aab3b1b746bf559b83023b72accc18102f63b5aacbd0ef0c6e41fa7f2c7111fc92e566188b9507be2ceaacac3070479564e182829eaa4b1cb411995249f3f564caca8f9f219e091c8455595ab2a097c126906cab2b408c1299006ab27564c134826304ae4012ac9cf9f0492)))) (q (q (ReplayFast.packedGroup 6 0xc946fd80a31a1e09741338ebb1d860d5476381f30cbd0d56027862306aa481217ac03b064a37ec12e82672c4100ee76081211a623b4417a84551d7a1c042328d6d00760c8c1928dfb1a1e092c75d82c90ec1115617d864f263d0bd66988ed10e020bd42468ebc85eb34c476887011d920c946fd82f51d963afc763846b1d9234c4768870105ea3b2c75f8ec7081a190c76984db1d6e0c946fd805108aa49dc32c8b07064e3b1475c82f9017a194a75fc4b509d52c1e6988ed10e020c946fd8d0f04960c8c9628eba85eb3b2469886431da6136c76887011d6e0c946fd841105ea02f475c8b0708aa206c945832706460be41508ebf03e23422583c3251bf611bc27785eb1d990bd60338d310c863b4c17a8ec909b63b4438083251bf6014412a8659064e0c8c76182f905424d8c75f92e30d1a07c458351bd85f20c9a767c2f926bd3ade75b8ebd0c6234c476893011da618e47648ded0e0235b48b4832308ca35ba75bcd312c263b42698c3251bf60964132826d1d7a3aec761837f127d34868f5823e8f8f0bac93c469d82be0dfc9fb46639bda117c467841f0d121bec351465d8bf218b2329cebf035e581a321ced10ca6033c6fd86431d821bd432e96048cbf04dc76646539da2190c76081210ca6057a32ec0ab0c921baa32dc41327b1194e1848649263d190e76882ff1a89119627585ab09dd0a0e23891bc846b06c493040a388ca028c76982ff1d820c240afd58f1d79028e32d846501c63adc03180e701ca028c687865d1d820bec75e815f046a4d9c6fd82591da20a0c3218ec885073af402984db25f602f43318eb8846b057c3e384650cba3b0417d8ebd00a6038c75b82fd1d8a0be475f865b00c6028c32992fb05063b2411a836b26ce3b0ca288dfa8507008c22f415f81c63adc232865d1d820bf476282f91d7e0e8c17d8ebd03e2196c05180d700464a2c924828302be1a2c3468579241e3b2a32ed58f1d7a19746fd802101ca039c687826b04ce3b44761837f0482191632686448cbb11940558d308cb711940718eb7003606b40d98eb91d8a04b46aa83071bf65814760437d86fa2ab232cc2591a423b4232ac54d0bad11962328ebd0036048405992c9019e3b041288dfa8ca7137426d84d71d9e3b24765854b2acd124e14f934b0531119608b936e8683195432e872081470b8c010936b047a028c769936b1a1e0d0423280e70ca511969b582e3004208fa051c65926d60b8c01086c305e20bac75f8ec1014608fc6bf86ad2b41028e9b582e3004208f432c82f11d7e1a841758ec105ee3b1436184651d924dac051809905c60084687834107121c84287823f0c62197c32d84931bf5196e6bc960a88cb4daca4e960f068219649b580231a1e0bdc1778ed31d7e196c34e926508c952769b582e326df008411e4659a6d60b8c010823d26d6196476982f72c1d19669b582e30036008409080b30cb20a7c75f82e505de3b04762823f2c1a3aec1c3893e8cb3006c171936b004600540108d0f28b6039c11f86538ca619629b5cebd02424dba9b1cec5035e4daa249c0d500be124c9b18ebc89271c0424941f3881a136c233863108aa208c3c580312bbe3ae40f98ebd0cc6377eac78ec083e700c420684db08ce18c422a88230f16377c0f98ec09bbf119c01895df1d720bec6ef4663889e1b0c0968dfb01aa343c75e86630e02092c75d9245258b0b34164916f09dd377e0968dfb1a8a04bc768826d1d853426178949c864b033c09083251d8234246ef93671d790c9692f8ebb0266096c7614121864a37ec92f8ebb02424b1475e4325864a3b44058961b02425812b00c6f909dd2246101829e864b048412c8ebc847712d48514121835602a405881c7039206ec7628ecf1d72048408d824323fe3aec09981351d863b34b0f82630bba3b4c76884dd0ed2359c3278ec710c63b22090c0b11bf6588c768812123fa5872090d6231da237ec02881ab015202c431886490c9e19347698ec909b6071c0e081c903763b1475b8ecf1d720bdc3b48063017a35e497d92e31d8e4a2c43286db0dde048411e81fd03d63afc44882a1062a0c947604121815a343c11d9601070a04849028ebaac4737ec058826504da588675d8ec306fe47fab0fc0b1023604cc8ff82431d863aec32482631da1218e29b93470b8a218c40f561d9d760974b0dcd451d814efe0e593beac33071c0915617879e4782b0ac40f0921584e17d8d44a6030bfc98056118196359ab07c3871d895836b0680cf1bf5583632482651da14d8e0209362819b0334059560ba2c63b1ab04c1af05d220a2b03c06505de49e29b7c2e705da3b049b78ebeac0b094475e56039ab21172b00c26104963b0c1bf8ebca40b228490255ff879a35eaafec0ab0dd557660719252ab1f091c1288ebb24be37eaaaac4b528c151f635b8702a7930f349e45451817a4dae0978eb8a6cf273c9b1cebb258b04cc1248ec2a55b117c00c916685970b2c5b64f538a5a47546fc4edd9dba3d4a5cacb95178a0f645bf529996fa30ac1ec8bbe964b2c8c59c83df17252c8e1ee83db1645295e5ca83dd07b62c9251dca3b147a293c1ef8a6c947728ec52683d914ad49ce59b83df17213bd61e58ef49f13023416b41638b4e058a2bec4f90af93db67b68f88a4e3013c225488b816e222a936c045022949a60268114a2af) (q (ReplayFast.packedGroup 6 0xf8497d5269a34a49a2b2ec3df137d3e3e27f91728307060c3db87b50fd646fc7c7834ca6b74d6c8e754dba9b62af2b2dc0b900f54ef61ec9576a36f0f6c1ec89ca8d3b0f4c1e5869d1ae253b234ec75f07960f3c1e991b72c6a1ccc9fc9175274251cca0680ef1e9e1a74937838f25be1fb43f788711086596c28f851d0aa6156c38287451f3a4ef43358ebd2825596e7a784292cb2524e3b68bee8d3b1dbc3ba8c7729261a749b7c38f24dd1a7607791750e661a7496f85530fda1d147ce89d310e219aca09936f19ad59665f2842917a559464ef855b13d15036a0692e58ede1dd45de51b7a8f60f2c1e783d30ade4b9270bce17236e05ba972c75f25ca1a14b289174acaf0cbc6d452e5a4f60e3c3af96510a0e58cc6b8956525ca4e84b2b8bdd18462ffc5cd89f30ab61a748ba842d1f3a504ab2bc66b0eda4fe48ba933d281a30744f48f9d0bea03bcb2b9412a5cb4e843b7866b25ca4fe48ba8775284a3e7466b8bbd01de334c2fa96578426582ab2acad12b7630cab29c0bb02ad26e658189b903a22b2ab28c5c922a1593e1c7927a85e71dd461242ef85e60bbc835529982522a421a8c8b106a145466b89150964b2c9494c564d87b64b6ab25c7130e321c7c448564981ca5862b23d2eb0b39591607d8109004d57e60d695f8ac87034c1c25503835a540a932c03124c955d624b9574aa4b0e54a9255ad80ca56b2a77c5ad29dd043e305810e800306cc0004efb84a23bea709c4d31c25580606a96008cbf1afc32f46618d0a1982acec0d51a59412e2d7904a8523180c148555d83f65572abec0b72af94d1e29b9346aa7705eca9d518d83124632697c6af1a5d566e356959c9db3018476c54f589fe566a908c1c1242153ce2d4948aa75307dc9d452d78d7253d28acc73125ad203e3ac880e9e3716b4a7940c5869203124cbc5a1132d3bee1878efa989f169c8ac433f867e3c6a623cc4718a616f46275641844e08ac0fb95a2868337b44e8853b0682464ca4151df8096477aafcc0b92bf156261529588ac7f070c905563d8b26483ab1dc3050d3e3672b1cd4ed09d14a6e0db8769253558de387871d0e2a46e2a67c30704853d467a882e0a287533c8a156358ace58ce6e68a90aab71cccaad4d5b8d72356ab18c67d0e5e11442f882330c7d58be35f887eac5b1cb4ad7562b885a211ab14c1f72b25589e398942326aa4e0c18491feac4b1e6415a56238152175ab10d1550245587e2d4857122aa5876abc8d110a5947562b991d4ac371afc6d556138be24c8a31dc5f10cde18eab07c6770466428228fc0ef0a3d58360778182ac17184495094f8ac0f169435d8497086e1342b02c3992ab2041c8f055e197fe03bc4f955cd8d521a8c18286eaab4316bc29552c180ca4b02ac7c5eb11394afe02692beaacf363c9f54aed8bee2bb2a58c6752961555e14a8206aa431a1ca3354f9865e0d42a4ecf8d06a5519e35a8628906f20dc52c5451873e49ba9f6d06b074641fa1cdc39b1a8d4e5e1af87130e914dbe2f88ebca6d71ac443f465d8d5e19729b3c7cb04e14d8e839846720e14d7e10a886d23ce5794308531f88aa1c6cab24fc1873a49ba7a8c22704561ae49824e159ea23f024bbc30b03964c7c70a83f702d225dc08f85d89c2b38540d2531f8b4e16b49f6470b8be21cac38541e7865e079a6cdc5f908aa1aec32e8d9b008e0b045cf52ef8c92558a975c16f02ea07142cb41f389ae07ca56bc3d110d12b5603882a51e39214656a842f15ad21360779130813715744268851247e1f0c22980a101360752962c4d90bba14dc22995dd0ab9206e40d878508a6026c02e528b87b20f7c5ee45c189aa17742e0526588ea54e495a95dea4c303643d2522589aa4892923d5af2bc24c8a921c27d286a0efa8d8c3cf043e46c2909c0dd02e13cb60228f2ca31b03740dc8170a173011404650ada44e4a043905021963a2cca7e4c6a9267e0b7a7a8cf5104ae3c327e0cf511e1a09541248e4e9c471ac47114f3584263ae41a94e2f899633d2716cf351c5a38bc1258fc89c5b09741238e2c9e6b3f0c71582511f813ca6010801504513b4ea3386109da31acc14683cb05bd3b362d7945c9d971adc8ad495f8d0e1ab44af804f1a5d399e73390ad20ce092c75a4e67a31a399c13290149d93404412c8e4c9d8f1d3c6f74ec58dba54ba761c6df01653b061e7922706c93af6217860e9d770cd41cc810706c53ae695086129d6f1d7cae64dfb804e03e4a904ddfa1ea42f41d18fb89b53084c9774d31a72e0efa687c4bb244132a6037924285eb0bd479a8f0b05463ca2583cca90b7a32fa3e3c33d29f11e6e35c86bf09d51a76077935b0a3d197e3a885a52a291966155879b0695194e35e862c8c9b0f446d446438396175a246c6b3051a1aa222ac49b1a650e161859246864b03043e342f585ea42e4153903085eb0aa4152902083e7103c909415f8d6235fa090c2b70645028e19b9556807700ec06a8ec102be028c08f8ec1007602ac1928dfb23fe0bd2051c3251bf6028c090812303e63b041c28ebd06fe099c76143859bbe07ce06a803b8076057c01d83251bf607cc1358ed083e700ec68781f31d92193c975845f083e11549fb83850e7511561928dfb05eb097475d41f3864a37ec0f9803b04ba099c75d869d1d8507ce17a83091da602bc01d864d0472) (ReplayFast.packedGroup 6 0x1fbc8df87bb1086364c6d3851d090601c421384d12cb1060e34e83d31362215c1e5875f0306279c6098b8f2c6a2fcc07785df182217c410986712c15177e0c1869d28f61a1c5e2418383061d7cb1a803527f1060e4d8803507a60f3c1e589b728e61d7c07791cf107621148df87bd030605548f485df293126de4d8803507a60f2c2a9855b24f60e3cb288b8702aa157ca8b85dd18b61f9a0c1cfc10ade593c4e681831c3a22c48e749b1806a0f3c4d89361079e26c401a9394936300d434e83cf07a60f2c58489b1143a1dd44db4a1d879e0f4c1e5869d161226c401a8a1d0eea2aea50ec3cf07a60f2c34e8b09136200d40aa8a1c93632b1c4d8815515712c2642b80350d3a0f3c1e58b091a3e3b9c6608ac69dcf1dd468fcac915762c147e08aaf19234ef45fed2972a492c2601a869d079e0f2c3af8bbf2c6a3d245fe8ac915762c2457d4bfd8eea2b1c55f8ac30ab652d25dfc68728f52c2657384f50afe217440393bd1f822aba581d2e923a24ef242bc03510ae154c4f7c9d322e9215e58189ef10ae2efc01a875f1612324407680ef299a2fd4a3d868517f93246648832f1f8251ec59b866b0d0a1a0c6108c1b04260e4c98781e717ea109c98b4c91a8f615bc342927b071e4d6cb1a8bfd8ee22ff2584cbbf10ae2c0c4f7803516121dd4a3d81550d0a3f042b7927b071e4b7c3f392a9277a1dcc5ba4b09977e215c581815513de00d43af80ed01de53343ba8fc128f62d54341839107b2578c6484b03806a0f2ca0649ef806a0f3c1e589ef15761dd455c49ef806a0f3c4f78adb0eea2afa4f7cbbf10ae00d41e789ef16062c245654b03879e00d442b8bbf13de1dd45818b098d0651ea4f7c9ef0aa6274c9ca855313a64d824f7c15513de2b245848ac3085a4c34660c5bb15a52c26a54935893df1d7cb1a867d02aa1dd457384f5085a27bca0a8b110906566c3b98b08977f00d434e8bbf181e51ec3428bc58ee2305a5dfc0350d3a51ec3428775198128763ba8afa93775364a10485787a600d442b89bb28f61a144f0c773143926ee1e980350eea215e4f4947b0d0a1dc44f847f7962e2e9a202c0cb24b90e9e009958a842340f48658247210d060e07689cd157203bca668b8a806b047c10880350aa61a741e983cf07961d7c42b87f716564adc1c78b6f13962adc0aa83a725be060c3f792a70bd90e9e076929d1a3d060e2db8ab7065e272c5b78155256e0e3c96f81830fce4aa420283a68fef215c10880350aa61a741e983cf13c20f645df89bb16020554abb88010fee549458789d324312efe1ec92b7071e2f144e98f9d177e1fd4a928a27199633840aa95e2977f0f648f38bbf2bce31d25e2cbc51d6f1dcc5154bc587b20ccc95b838f2a362efc3fa952529a60554a9692c31002084c3f5834d2a2e03b494e8c9b0d0632825dfc33323ce1ffc1a6957701da055494e8eb693c3215c95b951b042200d42a983cf07962af45df8f9d13c12efe5df838f0cd6154c5d3821318ea1fb43e6887b1dce2f144e989e09dcf1cb411985f10c7e11bc1384eb7991e03bc5804d7f9aea0b5a5e4c23f24d60bec16b49e18ee62f2242bc76f0421213e0118019022908463af80350aa658cc10846fd81c2477a27dc4fb15a51736615876b1851084601a85530ebe08442e6455f82aa545c8da960c89fb1b8c6bf44fb8ed62b42108cfc10d3a0f2c2db80350aa614d41e983cf10ae593ca8d8211139a2ae45c78b8b1c3a03bc27a87ef108614743b58b9909be506a108c5db13c208445548b35166203bc0aa84f50dfa4b7a108c55307be3b9c5f989291586249c2af8155109e3adc96184fd09f6084410587769dcf1ca41ef8ee7158e03bc96f87e70fe656bc3b58c1313a6305a773c15509ea3ada4f0c66b1362278c3b589f109be1a1c4ef89e113d610a410981e690af2d044f98b9b15a630645ff95e109ea05542bf88570fd6593c94f4eb7a38655da70ecb152ac22ae268fcab7139603bc5ae43eb809e188c58f42c59dee0faa01ac56d24f6047c1e5869d07a6347c0b982c50ada38741678ee705923e9401a85db05420fcc7dd812f1f4606bc6b581291aad387608f856d07961a741e98d1f02e60b147d7964f1f6a1a74a3d8e1d026638a270ec3cf0ebe1d643ae825d04a23e947d487fd057e47fc18493f703ea02acae489d30c9e508c275822b0032013ca224d1f8ada3ada162c56d0589173694285ec858b49ec2b6875f058a0f8609785ec858b15b493d85db0ada17342f283e11a3e0b14094803b05a60b3c7b7825d1ef90b1634e83d307960364016811f0a9622ac1f982c502f602f470e87c30f821e1c924805d0fbe3bdc79f911b2b9e11ac88b4ef7a36e59744f942c580c63fec7f881b31dee01441e99533058a0b4c16795cf019202cc1718fff1faa3f147ec8ff7081e134c0f780bf247538760d6817b1cf1347e7b4856d0bca0f8470e80d907961f04924965f02f6047c09983f31c1e3a5c1628d1f1cdd3da62ed856d0bca0f8470e965f035a05ec0ea80c102663da2b2fc1331c6d3da670782cf1cf50f862b685db0d3a0f4c1e582a124f60f840be81ad1ad600cc0158e1d825204cc70e43e180e21794031814f0ada3f041f98ff1036604a46ab8f6901b200cc099854b1c6e3fec02880b7111e01dc235878d0f1e3fdc117916302b23ffc8db84d313e6))) (q (ReplayFast.packedGroup 6 0xf4c9bb547f886e57ca9aac5f726aa104c984547d887657ca57fcaff1ae1519e8f9814c89db02ac27651b1a29a474a07fc0ff2361474eb22951086a30d4428c4f3d89ca34f2578c23f23a63cf21a8c4f509e62bc438484f509e60d4450351e5a14647926eecddd05b907e638e81f89bef10ec6fb95b283f307e4314541d8b72335a10dc21b2c093e36039866b2a1210ec7c686270bfa59127d7c7531f5d08a601280190451506e0128296a82b14042d193dfac8e03742ce539fa70e35ca96bd36b004d0fb600b83ec87df1d7438143ed879e08741b2804525ad044e1f683ef016503fe08980fea72b16bc21e852d0a5610d4b22443d8b5e140c8a69645087a14ca300c6030c014dbe2eb81c50b39180638d86012c8a14b27c7d4f51f1d4daea70852ca6c31d6c3814f8f888e3e3a07fc0ff004d4c3e1e59522a0bb142482e528b8aca3e3a624cc470b7616fc62441a5811216cc0d2420583fa081258bc5ab261d1fde3fb8b2d0fee4a2c5c347f78fee0f6458b8b48a5bf0b748c780470455474696f8bd69ab7356c2d891d090ab21542c051d1879a47429aed14d0a59412e1e7955f06c2087410b871f209655628bec0ab22f94d6e19382d6a63716c4088864d1ede4fa4027931aa54f0f4c04490c0a3ab0f4c95340c785b20b7c06383268aff1c6c38f857e9e3716c478d91d5020a15cc0f28f6f0bda012426480eb03452ea62798ba8a6b301d442f5349873e4642992d2a10abd3df61078f63062621d43e78f7ca62f1a149ea530f8d7e5452986c7d31b45043eb0d936b021d4ace279872b0be24aca5d4c5f10e562ea2974c2671cb54b7e3ba8c54a587455459652a78d7e022416f4db7804252ba646c77317990d661ac871119190d66ab2816b1b6e126c2d286ad09be138c1ac8ec305261a9a942d5651b6e126c35683bb0d4e138c68d4d95851a36542465233a4660eecab252338d62126c22a86a70bfe2f1a6cdcdcf0b2d3236357923b2be217e49198c8d1b3548ee1e6935c991b115421f829507663232919c5a50f5146f62178bcc821b10d4ad040fd821a03f2068c0d123793a7e72d86391d3d47a62068430a3c3087c35e9232a21f44148438639221d1936088864d0e3e14b2852d05f1d5e092c85251d19d8e02028e7c6b30d49472603a82b4a27f19c489f51c38ce24de28dbc5a11d8d374e2d18dd2a2bf3bcc2b8871127d13f1e8af8fc71c72092c7e851b59dd20604703518b8af2127a864c57902b5068e0d18969033d400e992834c9fff21b48f395e5118d3fde1e980890d7e0b827f8c103258d3f167e290389fb3093c71f4fd5a072401c7e2c63920853eee35c95149f6b09747304faf87923b2a4aec295233120ce28089da8ccb1c7438987190e3e1994419895c9f4b0c0cb25435989c60d627d1d0230e8640b27c6c6bb087616bc9cf4bc58be219f45e24f7d8ce24512315c7450e1e18aa7b7c5b10a65051e06581471ace14ca7b4c753283a505a54ac6b50d0e15d46f340e181c2148c8ef489f913e0dd244ac5fd03ea18a22f7c32f23ce4b4c44a82090bde519a51ad47d09d124ee54a8a349233246449d4a11942228242df8a1e9ecb1a348644afb80d6472248cc919030205ec76a400182fa000255dd47f15762bea7a4c03f22cd3cfead889d09e4b0a8c77e4ef7806a0b8228fc449088a1aec9c143518a3e03bc1a84ee580c2019c772458f8b1e5242773c0ad1bae0fda769caa7062630da70ec3cb077d37fe032806100ce3c926d8c5a90a6534c68a685309a3f0f7c5cc473b8e76542a660d6450a5d32fe606876b181532363a8872118f3143c286802698eb1d5497b82dc98d71dbc65e4c5b83ea1b4c1158c3b879e0d825fed0031ffa18e47e84bb38b424adc2e483e0975b17e45a6c4fd2b99278e291918a8e17084c5a6870a93bf1cd41ce930b13be27b47848bb313e1277e39a839d1f8227945dd89e30e92277c3958451176627c48b589eb0cfa2eb421685f110822f16438882510f6184c23f824b0c7d2eee1ce873525c12ece3b8915513d12eb64f1856f13be4e6c4f244cf899e361a5c8c45111d12e3e0f882ed04fd2da6359860705161a9257ac3cb051a2bd25aacd31078d25ce0368972964302ac2754b0b987631ac2168c7896132d0c5b9845116bd277605484ee858b0b1477b89dc8abf17c4109855e95772c2c2df8af294d336c46694a1d8b7616e462649ff841e532a4f3c0430895278688995492115275696391e107e527360cf93492421271603282e524f126de917827493630a34a98485f8626083c769458781d64f7c2c3852c90af022435f94448d3b084c0c186711f19177e109867b03cd171633785f11ec915feb0186688abf19c43094183872e37fa01ac1830eea1a7401a83d30ebe0f2c42b9635030626c4150855f197e2ecc5088c8d072e545c3f387f32a4a3f045b4455f8ebe58d42af89d5175a2eec0778fc115be2c849b7834d0fce1fcc5348bbc8abf157c4ff8a1b09ea0cbc7e089c50e5a54943fa91e7112a31d42f785f104122864a9089e08abf05542af8c931f822d545fe952c8abf055429a84f501de4dbc2af9517039e1f9c3f791bf25521eec4218d930afe59346d3851d09aa12ac01b965b0b8a217c3c64183936200d434e83d307961d7c3ae81831722303c4f481552c6a2fd42ef936f2a2d177e07784f50fce) (q (ReplayFast.packedGroup 6 0x6827a0c42908a23d026aed18f1ab9549e39682330ce2549c7b155b984ee120c68050758d7202ac18e830320ea22f26e9c24127ee56e2698cdd31a61594606a84e8ac9b1144b0756478292052c82e47d39e521f4a42bc5b310ad589e3b98ce6a7bf12849ef560b8ae245d27abc0d31e953b867708f5700754f5e1459128a77322849dc4ec39d861a92939c01f0892543270cccfd0e364f5a1ecc3d91c3249caaf6d1990386484aae6c0b10532070aa19c3db07ba2ca275ec42f28663af2a7acd9d280f0efc1fc81c3877e070c8cc446da22a11b488b53e7a9ea4f9c749847122294f9e23b84691d2944863b78c1ca17706ecb0e508f8ed640863b98bdc9d3b408474e9626a0434454749846f222d3fbe0e493f09d3b11d42338e949c63449c234911a97133fbc86a840721dd2c6658c83df07ba2e2258ccb1907b62cba652c43f2b992e4616287f7163a2e4452b4c9f854a42ea64ecc790b3120c671896471fbd14262848830977b44b489084711d392ec66528c9f193918ce31a8633211d1096388870f08490f665de8c2307b22dda58ecbb120420f7c58e8b8c994b329ca038ca4960f2c1cb055129abda0b626dac77318552ebe5d78b1b9b6a0f6c1ee8b1a992716649f3859e98df324c6504c698ee61dbc6344b4b98de2d2c1ee8be0a2471dac59f50bfa24642fc34691288f531d3c3d456498ea231cab23c46b1fc1589e74b846b2235583624c8d328d8f1b143634c938eda324a583cb07199616e465c560b960e335a448c2d705c21acc4484f8f8d62526a752c7330e8d29de215842d14ed15962b2928b08263e3a72fc4991a01129e2538ea525e2099c72f539188b619927cdd4531f3637b28dac0d51a5213aa802c2fb00053a866fe846f11d122e645c8dfc9b43013c8024cb19d4236849c88cb0a0bb46d44c7450b8a164174013560980461122afdc5b10b66110a102c6dd2b3608147cd46ab8d561b0245cc919049622e2a7bd047212a092c74d4d1783fa4bbca984c65ab42345c8a64c6198c23192a71c5af09a1528672e84671cb518dea5086350c6e442aa50d0830c664232888d1111d66095485447d3a7c61f4aa4dc6eb0d490a5e1828296a28337a468047d38d4a1a9c03787d29f6b3ed48a08e4b04a240b27dad0771f6a403aa42c04d08913d96311900493fb401c78782a720d5129e253824f04a227f2253c4a7215e3d9486844a784aa129a9f3c4b709414b46a429263a4c6093c12a8e7aa4c7398413390769cd339a47305113a18e43142358e70a0eb132c16e502b9d624184a7b825d2556439a802d02b089135de6bb82511cd34264235909c9a5713142214c5985fa34aa624c2b72941311e133826104aa401250ecc49188e287462c44a7894e3a043468e68a0d300b4015803a9d4b41a4968907498c34f9c6304e5fabf6397a0ecc0bd03b132c66d08ea4992b10ec27344898912526a643d4e321f520ee43b883a98c331846344c57aa1e4cca625d10b211a18dc8894c43990e312c621855518ad321e64392630aae32c2643cc871929538e745846b22095116216889327354e763e5827498cb31946334ca39c72328c71b4d31a73a345c21d85af0d76538ca2280471a6257ac5cf5605a3ee57be82d9318856708241594177a3ae05da6e1cd17273a370c07d81091b5d1afe1e786bf110e087c6f1835f020e5732a47c06d00d2029c057832705b9519e94e94669d831c1428e46bf843e1afc1b28ec10e3a523a760c21f110e0d94760871d2495579e2fa86d1264546f621591bcabcb0fcc03e49fd9d123a443468e6a93eb27f4501845113e9578e9268d6905c110f668b95eb087a56caa33c5a90ae614ccaf1814728cd578e2b993e9029a14140f081229ba710ec6e955cd886e489a0bbc1772b930f3478d41778b5a07940828176ab63084c89a55afa44e0d7a4c0c9811b2e230a546c3131519562e18a8a5e81a33fdc06891d4a8830b7ca2082e0ab134394121557784662b32abac7510b423eeaab2c25121851106109820f145d03fe44386bd2a1253fc317844101fd557e230841d0a5534e605b8d38a4771d4c91d410f8b66043a5d9c56b1765394e05b95888ecf51fc3b341119ca604426cac3cb1b2931d63ac8c7493c7105c4f155518b4a55d2407c757101d51fe2fd947e9dcb018c7724fa587723e921c1c3832c9149f6aa8927c814b1d643aa82e1014a0b7aaa8c01512921d643ab87530ea200f401f90c08683106c1a04dfb9bf608aa923c72d248d505e3a994169a7300dc69c554d836a5542a96c6832c4d2b561878ad48b8306c42e0550181825822431c4d910c53d4ea808f52aa471accaf7401180ce0042a85d46d2a9948ae357922aa90f51b4a43457f8e2215faa7ad11f1d3611ac88c54e18e6e1c74a709226a82b1284a0a4ee7815e3b9aa70c45b0cd1532e4ca8d99131147868f096189f1b1aec7c64df78d7637da363c6c719c1478606d814c9ab71d4c6ad4f9982d61672777c3cf23c132be18f82b71de92e56258859a94af295c5ca48b99dde566445c8f98960f2c1c2dd8cae97572fbc1ec8baa81fb03f41b2529b8152048a6eec4dd253514e62798538917b377416c464d81de22f2088c5b10222538c326852d0a0a088aa5ad4151bb152be35f8bb8a93311b474a45318192573c0468531028656822dac4c50b6952463b78c28a6ef) (ReplayFast.packedGroup 6 0x1b2469986e90afe0e7495e565d802600742ba89d32cb91836306849eaacb559474156a788a25a929f0c2210432009a834d06900b94ce612b826d1cb131b6741907f04b243d2502ca05150e01d46365217a8b60f1a79cc3d523960f1a1b7c36f1e7239ca82ec6b512fe4fd415c8d2f267217e477692170e9e14049f0873501d133fe774905d131e381c0198cff1a99485e35a897f1a5e17e499c8eed05724f8490b91aead4b5a94b538ea904a63972b53c26b04a24282b52d0e31cee096483952178d6a25fc697874f0bf24fd499c8eed0a020ae49f0873301d31c848c780e92a9d25fe250955512fd41be2aa83d89ce7485c739826b04b241ba739ce7304a63962b51c05500ce134c93c444188822b2c1068a64ad431cc4b4fc6830e89081634282049b4b311c6d25685873e0d9a479c75311e65a1214dc081053556f67448e8d0af6389a71ac45f196138ce719846908ee38d2992cc1d216f1db461849b1a16e17620c1d325030518161e585f913620a349258605290e516c18592328def1bdc70a54b1a96256f494f548d8ce217c431f45498a92150c8c742d5808e25a4a4682d522d9562e399874aa347191c23149c581762712829c54b235d12e696391a3045512de25b84b89feb02c47fa5025a13a091c8294ff581520c9a166c2cd064526464c8904721b2097474d4991932239cc13290249ebb3b7c7ae4a8d951a562c605499184be09ac721460383fa501c18388d8840f0094301820713224562719cff508e238cab4ec32301aa1e6ab4dc75307e601f4241881d2cd627624d5c23313553b267648eb3a0ca3acc12590a8ad33501c17e88d8ac1307f4a0182d6ab9b0054b045093a1263a6412c912aa727428c0b785d70b3d3ce682e82c49e6f57340b88de0951b0c645464c87a726321a704cf391c1211ac79b569780a2015474352c189ba136c883524f9f06386c2358f80a46b118488241f1a1061364844405380a607c27a0d24f246a0b7254ec3131539351e6a292f897ab2ffc6188c0d13e62f745ea8f4117dd2b6e1e7821f1a8d0bb68aa8ada83e307c417692c0ad2b169425a8f54ad2749aca2783bead2314ac21c9644ad17525c2fe4a078b76281ab43d4ff004e08843b345fd8d7a17f410c862ca4831c6c920914cac6f16b4082843b2915585e41992132a21518e0458015008e1d9aa22c5f9293545ae0238838a1670a9c8594adb871e2b6c8b5917495b72b6ca094e7dac6e2f043134aa58b661aec55241a18b66068272ace5504c2096c73e4fd994423f6458650e98d9633927ecc0ef19352fd612790e8960b518c30b4af38886414256dd15515b528c6109820f14612b6e7ec838f15b6585c39a968695cf0e5c6114adb8e6a0e3c5dd91751e121d247e0855317ea2b9c5798adb072e2f4a579c42d288a2bcc5828bc5a73611443958bc4a88b10b41cb8c1d180640be2af943127352fd67a7902f27420e3c39a87470cd63f041cb8bf52d1140be5dd93f897eb084ca224ae795ce0e5c5fa4fd99fb22f6c3358bbb1f825a2c8178f4f27f25114b47c76f19695a369cd8bc5978a21027ecc38f1fb21cd41048dcb2d0f04ac3a44fd99fb22eec7e0838f0e6a1d1c33596872d173d3c3ba93f9288a5a263b68c0cad0f40bc1cb8adb15e65114573502f97a62fd4a228c029fb3182c22087751275395681782671c99311e72a8c471fb238ea72ac25b0492098472a4ae3885a2b8aa56c86d295931062168c40893312645f151438856450c2e254c9808e2e7a620c55b0e4a1144423c5bd108d28a651494c89617182c585842f1881538e5cf94e2ad0b0cf4b024ec38d5a3b0a98cc74f2631584e036806905b92f7e216842b17bd3cf627296131e795a0e05886eca3ab0a2c8ea5681a87a477aa97c70d0ec150f6012943c9e8f3c6431c8f46971f447c31c909495932b4c3b68ac88faf1f5c5c75233851a501a36fc6df26a5365624d848d1b2a1c6c91946e3851a54bc3719406940f16f4503567f804605c2aabc3432aad59f601a83d4accb5994a20457d8b7e15f2b3dc42f0a394c662ff9318ac271ab405883031d8531062158c40ac1b033c2754359abe20d62a93c5f12a4d56c63389612aaaf181caab4c658876319298dc3932b614a9e1c895b0975b1abc5d640ff843e03fa302c6052c190436281810c9c2f252470b52858b664a9a1acc74f06b1377617b8ddca097042c825411182224c6a919d2852465051e09c81468fd30cbc3f4962ca703127c24652a1a5424e02514c42f145159e62178616acef47cc09f8532abeb08043524ae1a99e242a062c0c515c130e6afa8c38aceb01ac037859aace7005c1204f9183023e42b32c0452cc959c62fc86af26721aa2af0d5e115a5596e2c786a2a96b4dc4b2d8e46a82b52d46ec8df3082a5052b37c23319411df6077877d2ac15896b1287ecacdb40f4745825d219512ce21384b29f930f2c1468fc8acd72c743fb845114ad548e3af82e09da3548c0248ed08e6f1cdca0b5669a06a41fc12390c2accf05340dd8122a2530a248945665a25242e4055829eacc70bf419340fd87a21c742fd85fd01f959863f98374a94b529481a4ec99d9209941268e62acbf3d64a34507784b241da347c0a7015e0c9c347535b80da01a405380af26b55976a44914c89db13b4a1045698ad23742b2dd3711cba091c73b56598b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac23a95df1b4a1e243e287850f1e1e1c028906d0156361414f8fa702fa06b469c8e5300f201dc0e992610f62421483584a9054210047bb84db0b1e48dc6ce907f0096420c1dc86a10d364f8c20d91930c4d0a7e3c2878f0f0607ec84080d520da033c72b805101923c3c015806101a63f2c05a829f2a0241fc07182df095642142c99537242205e472983bb20d50b7e03d8079054a05e4929906a853f02a405580a709b6135c8419085264e164c9ed919683f7035483682eb019e395c02880c91e1e00ac03080d31f9602d46c2829f2106136c16f908708de577c3c1923f2a0220a483f81b1035a42247d38da501c3033c069814d01c6029c07085350a9a1514229840b23bd038607180cf01a602a405393f107060e2c90288a103f6463c07085911b6d0b7e14f908309b6035483682eb019e395c02880c91e1e01840698fcb016a15bc1f392fb0f1e3694114c04f00563bec31182df04520a8403d8d4d09523ddc2938d7287cf034c7e581b12112178cb1142df888e4afc2548d3f1eed0a7e6c585411b1635840678e5701a63f2c843853501aa41b4175805101923c3c03080b52112177426e81b1198e353c0bc817d0af2509c7d341dd912a453a07ec0fd2a41069e2c48f62834b1d0c87041a18392175a0b3cc571fee58a497c4087810e10fc2684165844e0c8c818413d9ee638841258f7a81ef155c8f140538e2a492c35e80530c4e13243ac80f700be35a405587ab05b903de25a939f00f9014e3ab87510e9e1d4c06884a90542014c80680f704320adc31182c12966564c6b793350906466c92f89d924ea25bcac18913105626b426d80371b12594a07bc7590e321c5438687170d7a3774af184c905c212d49c340538e2a492c3ac80d10d7a014c16f84c923b5014e3ac87570ea21c54386874f01a21af4311950d01ee014c16e8d6f0e020f9c8cd80d524be26b44b880b32576560c48382fd116a19a440e863907462f0a029c6230ea2034425482a100a6485492f916500fa25bcac1890712ea268c1fd9251081e489491888b5105a1a343eb405381a20a84947921524be01f4ac18907122620bc4ba92cb035a03044d692510d1a135c02988b481ef1af43ab86232a1a03dc05480b1242a34f403e40f781621d6435e8d4505b9034635e83d3011203448cf81a501ba03dcb178985154a1c54407921f0162189c14f8d4681a316cc1e987a901a103de07b85f9249657c49f091d5004d03de21b849881a307940b2813d01ee430434380d081ef04f40f2816501ee5a1a0b2c5b307a61af40379613291248e469440f7827a077404485b307a61af407b81a702ca059c7a0885722c601f40d050c1811216cc1e9862327c253ec42b413d811216cc1e980232c0e06840ee87530e1a47bc860813d02761d229c8c1af10514e263a9942b23dd1b8e0ca86e2a653545c3f391bf2552364cadc83aa917b536445e4371865a0dc298cc28505b94c5e18a8881041a589297bc6151d83210c76052a5896a458c75f84e719e2110cab993291be1440605e8cc69bbb18b43aa87209ae7188c2214d27880a04e40a283669a2b0cdca034c75866e5a62582c0ef1609208629b8467268e207c42985629033164c24f46d980ca349a369c3871cad11a62bc85d088af345422b91010c7242021f2c57b2a990db617b84dd26421da436c4253803200943a99167262e094c1b695e5116a1d4438a870d0e9e1d4c00c8023004a120c8cd880d13b225bc23488190e021bd46b989ad0cd2207431c8a5686db1bbc3a8874f25ee0904aca92ab047a241c318881d00fa244c058830900ca120c91092a5135a276426f80550baa37744d142538032459c012825312360db41209595255601f4489825b269a2294aeb8c750da50db600c9167262e008c012836d270e0f9440689d912de119c06a84ef0aee267a1b6c01922ce094c48d88b5049e244a129d3170032459c011802504a64e1c1f2880d13b225bc234882084a700648b3836d262e1d4c48995e5116a00640118025090620344ec896f04a6208623388190e86267a1b6c01922ce1d443a78023004a4bdc9559595047a241c489836d103a01f40588309254a120c40691ef244226b44ec896f104212a402a84db2bae06cc9c4882aa62f00648b3875307ea1fdc40e5309803e4e442854d9598d2365272fc1cb241536566ca8ad89b7b1cc49d34d958ed62f72371c5f924960f2c6ca828d1b46397ca43945b178e36f477a86e313b64c627e4c7310d113b4635e85f9032a0a3432e8fc908aa3b4244fc32d0466227c44052bd8bee1a0c398930923fe0c2422e9422a2b34e644ac952c9d7708cc699c39111020c4cae04c4d9d76017a5e7c675062a08ccae08880953b0f7cb1648ff862613f2364c731262d15fe2bf8c4c840b17fc102457f8ede2f3a27ec20d11fd0c16556966284732a7495e4207840e15d44f742078afe34cc2d4948b0e2215d43a4839f071e14040f281e12c2e3bcc335915513a6140c27f871f0e36458c10393950d91081e2138cf1098e4f6c27e823922b2081c1828209044e0f14b4f96552d52339c6768b13297230dab54cdb50ee648640f38b9aacab1dbc3b5965518515a7eb2e876b0ede2cfab2ecb850ee62d0295ecc29062a2992699c5750e225a7a2bfc0af015a029c037806d09fe1c6c38b87112cba3bcc2b886850e92) (q (ReplayFast.packedGroup 6 0x421c8f98e5708de47cc72b8415096a00acae78f0f0202420cabe87890f8a214c0a985132a25054e0959087005607ec2ed855d0a6e036c09290891a823e9cafc8fca82030a4c0fd402fab9e3c3a015c02f210200ac78781971f96063c7d381ad033a07ec2d681790bb601ec6c281271cae00c405e81d50f861e1c98e805d211611d467a908709d613349e0402f80563c3c0cb8fcb031e3e9c0d6819d008a05e40fd8293005e00de8f98e56805f420c2ed8d85017a07543e187c50f0e00dc803802f04ba11bc836908705b64f0201bcb6d0992361416582c105aa41b483581f12b5900ae0158fa70322054c7e581011cae00dc84081fb1b0a0e2c84385272782131c221861f0c4a38521c5c06b016e05e42ed807b0526420c237957d0f0a1e243c787c503aa54e40d7908920fe58fc6898383a0d6394c8364293a56e362a015c1531f96040472b802b016e00dc840804d03f605e42ed807b2bf21f0c3e087870f1e55f403c84a90256421c23c846f2116420c27591690d022e720a9c1e503f5040601b853d210103ae84682eb20d900de01b80b70172054c72b403787ce00dc28f80a19f4e07ec2ed84752afa1e243e295f909b900de06d842702f207ec2ed807b1b0a07040c481911f9603ac8418467006e12a4255908524b2049c72b92652afa42243c1878922da164c91f87c50ff648840ea82930d32028457484570a6a344201bc0370d36147a075c1891f9601ac06d803702f207ec2ed807b1b0a1a8425480790f261f140ea81b1035e422483f854b20a60e0c1c58113020246e46ac80eb2bdd1a860c48fcb00d600dc0bc81fb0bb601ec35080790f1a1e4c40887c503aa02840d881af211241fc993963f1a36421497896148d4312ac8429453233a07ec03d8191236e13aa34dd57d016e34d232bcc070ce23012328c2e30165163e72b957d12ce38549478f0e8b134bb470a443fa1723c3a0fdc12b03f50b7e1ab93ea83f707ec93d81a083f7422493d908703f642040928fcb0bba0b7c41089d308c6420a16fc1fb210201ec2ee882121062744842840f09aa284c72b803108ea02f402e8a1d0f0615e4408848f095213a20fdc07b009a07ec841843f0256421c2c490890a6e0b7a2c4c1a1087f04ac29a81fb2106421c29e8e57087e132425a8f0f053e421229ec04d00f6017a29dcc610dca423216fc57f08de0b7a0fdc1fb009a2c7c0958dbd22d1147e0938e5689bb04947e54499abba15820fdc1fb087f01ec27442df80be395a0fdc07b1b0a04ac08681fb21060b7c0268523098e10ec6c5919509de2ee401a8cef00be0fee70a83b98e02369216fcd852b421c4438f84ff2c0507ee095810d210e0b7c84095a11be613fc0fd42df824a3f2c09590870a26132425a8f0f210a10440938e5708de0a7c96285350342422214fc46f04530fa4abe41fb88ba420c233857f0a6e1744844415382723f2a070c9932d0102d6a818fa6813f05f42bc92131f4d01ee05a8d8501aa032406980cf20da3c3c7e58e5700c200ac02881fb211a01ec12e805d200e03840ec8efb25a21bd404f908325e608a431193a90f1e41ac95282e5210a134c97d409f83f6423406a906d019e395c0648f0f00f63bec01580b500ba0764968856f234501ee0fd908d019e395c0698fcb01923c3c06a906d016a02ac0538d850f061e143c388110f1e027c07081d9210e0ee47bb829f211201ec0a9908108ee422c37a864727b237b4373840b210a1a2c25584d50921054e29391690826362c32d804d0cae194428f853b0df901ee72b80510056018484192f303e211c4293804d2a022714845907f20d601ec8038db302a612a40bc817d234a494c7d3407b9ae6188c25493e3054201ea14fce5703b2421c01585e3053e420c9798471009a422c37a84e7095236cc03d900705420a9431193e320d50a7e0ec908712b214f484091a308ee422a0ecc47508f211bc840908b0cb6420a070c1b1053e4224843847508de10dc840409f8f0a1e3c3c1923f0fa207ec84680cf1cae0324787802b01a63f2c06a906d016a36141fd81d9013e02840d881af035a422483f8fa712ee35c4aec80e32a6e0e8483582df210a480c25590072102038421bcd612105076606a906d01923c3c0678e5703f642343c2878f086e10fc3c487c501a63f2c4b384a90dea139c2ed840903b110fe4458db305420a94803963b20d510de842843f086e420a21fc3fb210e1e0c91f81fb211a033c72b805101923c3c03080d31f96035483680a909a654f4abf95010a6a14dc318907f21122f1c27285d6886f42143c2878f03f642340678e5701923c3c06a906d1df6196c37a9081086e2b621fdc0b501923c3c0698fcb053e0ee40958f7687731e243e2818119ed0a7e0d881af211241fc29f93be83f7033c72b80c91e1e00ac05a81fb07724bcc02e83b92106136c1fd908901aa41b417580cf1cae01440648f0f00c2034c7e580b50f060a7c41481ad1f4d0ee61dc908707f642242f1853d2c4510de18a8d7c87f7035483682eb019e395c02880c91e1e01840698fcb016a13740d892fb10521e3c3df83fb1eee06046a6831303a50fee1dc83e78256421a1dcc1fb2102035483682eb019e395c02880c91e1e00ac03080d31f9602d423a95df0f060ee484484dd036220a21dcc0b501aa033c0648f0f01a63f2c0fd90811cae) (ReplayFast.packedGroup 6 0x12a425d84b51e1e420423a869b02f206040bf8fcb1e963e9a141d08700563ddc72b8283096a3d9c26f908108ea145c6468ad88507395c015807b052e458c6ec82831d7d0a5e2ed908700563ddc016908108ea145c02e87830f1248fc42993470aba420c29a89d08507105403c937d1dda110c30e8e1483570fa402e40799cae0ee402885db00563ddc03d8d85009e188c03c870109be1bd437d906d02a2110c1d3844719e22e74846876105d6453420a908312d214b426d8f0f2776563c2f18fcb211206c40c0910080f3188c027802b00f2110c1d38cf1229a544203cc07b1d7e188c0158f77095213142648f0f00f205e40c0817f1f963e9c4fb81b91abe4b1cb0d822680f302dc0158f77005a01e43c987c5064a45e20aed007055241b403889fd00f60be496a4159896a33c2006c00d006d054626284e90b52110a006c02b1eee00cc03d869b2afa223c25487830f0a0a84404923f045e486c14b906d001a3e9c06c8db901e2144c1a4955d02ba34b4312802b1eee036403d838b247a312417c83a10d4649640d58158801b41b4150804f00e600ac7bb8151055a42341c58b9d21060a0c205800d275a49c21c5d08d0cd61874a989555210a0e2c8418413290645a21c5c41105050ab603d8d2c82a341b4150804f041200ac7bb827727c648f462481f714a20be4312861d074241fc0a8908907ce03c415687dd0fd644d4990838b21190f9e06b880d0d460e2e0e09332852f0a84027802b1eee00cc152906b25fa4f8c0fb8349258e189430e80f1052e0a7406b880d0d450e1620a93b123390e0e0968fca864b17ac1928fca83e303a425a800f2b1e3f2a074c1f1082a46546f689d1005601ec6c284b528a63cfc2ff80e91d7e13a4a2f929d088507c625a89d100f658e48ce41a380563ddc0bf80d90f061e14117878f02b600ac7bb817f00f606cc83f93111aaa0e0a0c8d42727924842007d08300f636140c881a31cae54d427584e92112003c787803d011e4f4c6ba41a38322420c0158f7700f6015c05e81a30f061e2491f87c5070a05e40c08f0f011a54ccae793ef0032164c84092f3094207c420684530a6a07046b891af24b20a341e58ae8870b01ec27483258bb6178c0ea81b12111068e05e802b1eee00b402b908300f60174979847109d61054845877b0771064684181cd00563ddc7d380d902f606b40c88e57005a02f40d187c30f821e1c924805d02b6073c97941a3839a420c0c88e57017a00ac7bb8fa7035a05ec67b41919f4e00ac03d953509d242242f381911e1e00f40d1808c83f700ac7bb817b01b2421c0fd8c511cae0bfe13c908085ab34fc78742cb80f649640158f770f5a1f7c165906d25260bf49f642cb80563ddc06c81ad0f5a056c2bc807b24b20a4c846819d20fe0c0c16590830836466c90485ff08bd0b2e0d6806300aa136c192429385fe0c2c836819d20fd09e620a8043276507ee0158f77017a54e49309089210235848b190830af211bca8141cf8af2458a0cec0c10f91003e26c85db00de00ac7bb807b00e200cc0ce8fcb0bd606e457d908705c614dc0e78097036e41fc18183851aaa038c835906d054a07ec03b817902de0e840968e5708de41a43c187d1247e003c96c41fba0d6421c01587910f1a49dc3e89347210210548b19555096a37643459531238a49c480341cfa10e0184037802b00f6073c05b80bb1cae41b499992931aaa423483f876910c6420420a91632aaa12d46ec953113cd073e29b84d900aa49e46a792770af24d1c8b19080833b018426c805500563ddc03d81b10172060466382e3038249620c8c02b1eee00cc03084d900aa176c06c81b502fe040484385eb1f9602e4afc8d6b198e1f0415082e32492056c3ef8579074209e424f941b20d504060158f7701b2136429b954d0af2458c840809fa68e525462840318a6e04d4843402b813e420c080812b03f6361401580310b524a2c295871102a71c7cb01403181b60404840812b210e049c72b847502a500ae04f908302024204095908703f6176c3c488530056117429a81271cae11d42b1402b8f0a20543c1809f21060404840812b210e00ac03d840b0836421409381251cae3f2c0288475017a06448458031217213ac6b68f0f0dea41b42558d39211a0bac5e581cf1b2100c6080908103f604ac0938e570062421c23a84a909be10cc3059178832f1c4c8a94191825619ac3a64153805607ec03d8d852afa3c3c95881532171028601895de813f07ec04f8101025637cc2899081210e119c01585db00f60494a138fcb1f4e049c72b8031017a01743c28789102a1f148f495f9095210fa04fc02b03f601ec6c2809f01423c3c95880db02a72c5c93640a1813e07ec080807109be16ac09590872102119c09380a11cae421426880b709a61ac46bc86310a75027e095908702024204233802b00f642e47878153210a12ac0938e571a7255f414f87830a6e204409290891c263f2c0e4809e82a701ec01590b91e1e0286095908702024204233802b024e395cabe8783247e4d1c8449537014104060959087005607ec2ed807b0202420c02a95cf1e1e01840a9908509a606440938e572afa02dc14f87830f1214d429b87c5211217940e48fcb1fde57e47d3806b1bf202cc08982e3272241fa0c8c101210604ac843846f006d054e08090830256))) (q (ReplayFast.packedGroup 6 0x4cca080c007211a002c83f81af001e4214033807b25f620a43c787bf001a48a4787400d835e00ac7bb81811a9a0674150959d20d9001e005907f035e003c842806700563ddc17b80072102040478780330172003401b815d80a2058a006c007210201c4843908902ba003472b415d82023c3c0158f770172001c840800b20fe0bdc0d79089001e42140338d612106015497d878f24be05746a64163a41a577a080c0072102422403d8d8516da573c26483d30f3645b42744007801641fc17b81af00e2421c007908500ce00ac7bb85170122395c0808007052e12ac7d04101801e42140338071210e002c83f81af05ee024472b802b1eee493478780b909560286ae992fa8123014423a80bd241a0282005c071039a00ac0a6802b1eee01c4843800b2102145c844800f210a01ec048908d0fca346c787806b09563e8406c8fa6812300ac7bb800b210200e484481cb00f6482c83581cd001e421417880911a2601ac0348fa7033e3b7478788a90956226a048c00f210a41ac346908100563ddc03d8d8520da497c80381ef238a229c3ec8f0f090e07cc25484e9013613aa005c037211201c4843800b001b11bc21b400b817a00ac7bb802d2112072c03d920b20d6577c3c2878f00163c3c0c080771ca60a844fe906d001a0bf46a9908a80171e1490d87830fa21e1c05e802b1eee00b402881cb00f6482c83583d7001e42140348b6d2b9e346caa08d13054205e484692f105c641b468486d90502471400581ad199101c6048908900e204040adc13525e5040684485e300f613a427784a90122003c842807121061044269802b1eee13142648f0f1a7e1e344088491026a003c6c28e5708e2422c38086f519ea3694978804f0c460afc9f14091a11200ac7bb807b0122040472b802d017a01743c2878f0bc613a425484c905a904061f38091855a024204bd24d1cad0246007908500e2420c26984110a7e42042f180910f0a00ac7bb803900ba02da048d33b001e421403d84e9095211a4247407180f601c2047d36f0ba101c62f184ef11ae46b2007c101012e3c3c0488fcb00563ddc0c0808f210200e4038800f095204d472b92f30d350406038854113a103a602880b7826a395a04bc4bb012d027e03181ad02f6440204dcd7527a6030a04bc0911f9601c403d800f13a215b42744091826201c2047c1f100e300ac0388f0f012200f404b808f210213041c2408f813e05e404b841b01363e9c0479089036a00ac7bb80d900e23c3c8438c510f4608bc0ad85790976127a04fc0711e1e024401e807b2769025e0388f0f012200f403d93b5011e42248439083012200ac7bb809b1f4e03640bc809f05fd0246047908901363e9c0388f0f210e120c03d8d851cae0a0c05f80bd20da3f2c25d8325210611bc0488179033606640808d292ba1024629b802b1eee573c840851709324d1a047c0711e1e12ec0158f7701363e9c06c80711e1e421c03d81a3210202dc048808f018605e400c8e5718a2498424f87a3012e15e467c40b780563ddc0d190810072026c7d380d900c601c4787908700f60a8405b8019007a011c24f84a11cae401c2bc868b00a211d4a818fcb19520b8c143906b03de09fc3ea87870ef201742068325210502de0d1908100563ddc04d8fa701b201c4787908700f602340bc8c510f4608bc0748fcb0336058c910857902b6025c3d280b681d300ac7bb908701363e9c06c8c510f4e072407441a380e23c3c03d92670b0a51846c3816387a6320205bc12d1cad026e0388f0f090601ec6c284bb016e422404d81791aea02349f78e570506006405f80bd094241b47e586b3059e45bc7a5409b834616546c2807b00e23c3c05b90890976421c04d8163037235d4ae78fcb1cae4994840409b834616346c2807b00e23c3c25d9259013602349f78015003205bc25083cb0d661d8204dc1a31b0a01ec0388f0f016e422425d908700de120c0c589fb1f9606c404d84a103d6395c05e828283d71a2c171803d0186009c150828703d62da4835827f10160a4a04dc5dd00563ddc205841508364204841851708ce14dc04d41a39b0a01ec0388f0f016e422425d908700563ddca99933f233a127c0c590812106102c7e5851708ce4b1205bc4bb0b26071440c8d0f2a6600640c9808f0d6645b42ea4071805601c405b8fcb04f242240d18fa70b2654dc90883cd1af6352a0d1c0b71f9609e4844802b1eee060484380d9035a072407487a718a207ec84087c122c6492486440e98f860b2a05bd08700de00ac7bb812d1cae02dc074908308de55f41de8fa702fe49840d181cf21010ef60968e57210e03a4841846f2afa1e244298483077a42240158f770b26458c3bf90810a6a0fa628b856081d3120c09683bd2112395c84380e91f4e164c2f285d281d302dc0158f7702fe4984074908087cf01ec6b3438b8dea423213cc483077a00ac7bb8033210e01ec6c280b9036206042ee8d0b03aa12a413c87c3210249dc9a3838b21050ef672b80b705050e2e20d91951bda2744a29919d09d613a479f85ff26fa3e6cb2494ed0b92168439083bd29de4542192c2ad1f9601ec6c284bb233a106c4e895d709d24df4b2488a3006a4fba156c0bd0172395c14bd24d1e1d0a0e1419084816b00ac7bb81bb038202d47e54283a10e395c03d828309d200ac7bb802d00f6) (q (ReplayFast.packedGroup 6 0xac7bb84c5098e35846a18547211200c42cb83eb012e13bc2ed916f01323e9c0c69426813303640bf83e4812f00441fd407189920124048405d801a362c6a1958a80634dfc94e889c8023001c1c1400d800e3f2c09680071f96420c72b800d08de04c4843400d80563ddc016801102f2003400790852106104402a80071f96019c6c282292a7a206c78788232436062c3c58fa72606036405f877701e241b410588a3200e011c16d4011801a001c7e5800f210a420c0158f77025a395c0989087053e11bc787953d2b9e207c840885307d100360038fcb0376420c29a800d210e14dc84485d72106003484385372112001c2f28fca801b001c0988fca80170eeca59400780e200340059081000e003c842802b1eee004478780b9095634fc3c680e904690046038800b0022420c0ad80308023004404b8070806300340158f770016420401c80070362003c84282ad2d4649dc3c3805d2a7a00c472b4097801e01ec6c2854108ba107400c8023006e0244265876103264bac6d5808a812300dc274808d12d221a201bc4cd0f3637aa008c01100e2003c842800b2102103c003802b1eee3e9c2bd953b0f66121c9128429006d00460158f770016420401c8007001e42140488fa701b205ec2bd801101e50246038800b2102001c0d8800f210a00ac7bb8d850122176c04d8f0f013202f40608e5720da00f416d93c1059e025a04cc09100e204d404c409b89563bc204cc0710bce176c006802b1eee002c8408039001e421400384d5036216dc0338e5700a2440493c81790f0e509c02e8d650b2e4bcc286845c812301ec04884ee812f064c941409180e200340158f770016420401c800f210a001c26a81b100ce026478780970122395c02892790f0e017498e92f3211615043428462812f02f404b409980e200340059081001e421400384d50362019c0158f77017212ac07480a0812304d4038c00d001e42140059081000e13540d881cd00ce00ac7bb807b1b0a421c28b80911cae01c47d3806b013215e40e080e3284e48447b783cd013611cc84580b3013a43945098e2f03210276843800b2102003c842802b1eee001c0388fa700ce13540d8800d0122395c04c8579284e48441e681cd249a35ea04dc007210e17742db81cd187e56942f64099a10e00ac7bb800f210a001c005908100e23e9c03384d5036200340488e57081e01ec6c2809b0b82218499d8098813707042db800f1b0a14d429b91af21061174231841d23ee515457f87c68133123c25484ab09d213ac04d8f0e80e303640bd857b18a200469d1953a801b01ec0088535001a395c0188f5b210500c60188006801b015c008853500164204007807b1b0a01c423b92f32116118c006864709d6192c846815f2c060bdc178907f1f4a41aa038c00b002214d41719081000e01ec038908308ba007c04e80b280e30264171800f210a13542278d790c6201c483680b50df21baa05ad08d0c6e1b34845800d15b1027600790850382552c05a4011813200ac7bb800b210200e400790850022395c04e80b721064bcc0d540b785c601ec2a0845d08c615fc00f84771a7a422c83f864705ee423204ec1cd00560532008c07120da0b8c0158f77002203647d3806b03824b22008c07120da273c803809d0132002c84080070362003c842802b1eee01ec05b906b05de0bc40f7907f211a004468696010f8a01ac03485db2b32075205bc07120da0b8c03680b7211a0bdc83f81c7259102de0079085000e13540158f77266658040e085db1f4e05ec1f2407180f60ba417282eb20fe41ac846806d1a19003638086f501d5002e006800b001e421400384d50362019c6c291f31cae01440388fa700d6070405b908b02c6421c0ae8579284e48441e681012202176ca6284e719ea1a1cafd416380a2003c842800709aa06c4033807b0bba1944880415d801a47cc72b80b7211601c47d380bd00a2002c0079085000e13540d880671a86420c0b1845102ba440497d92e30bb616f499d88651c2612a427386ef0dea1b6c8464163a3e601c47d3815d001e4214208800d23e6395c05b908b017a0144005800709aa06c403391012d464bec3d085db24ee4cec43384591c2612542e384a90da20e2c273415d83820406035807b0ca102de23c8471210e350c84140719cae02f40158f77005a0144005800f210a001c26a81b100ce15eca9d87af045e1e4c27b87bf05c6074c188906d1a8a51a42c482a100ee3c3a006c00d210e01c47d3806b038202dc0079085000e00ac7bb807b00a200b405e805d0f06194411a4071801a421c003800f210a00ac7bb857b006f540c05b402f8a6a362a006c00b000e06c40158f770bba00dc01695df256a39e2005c02b1eee05e40c0802e800f4224038800f210a001c269908309ae42342a58cfb2346461a003c007211a01c4843800b03b2395c00691f321010036003908d00e2421c005908908ce11cc841908b0a96468a005c007211a002c83f81af00e2421c844800f210a019c0158f7700f6040472b802d017a577c0ae87850f120ba4177878f0f8a41b44b9800d038a3c3c7d382bb02f649845b690808203001c846800b20fe422403d816303320404177819b839225ca0ccc07121120154841854b210e00ac7bb8d6108ba42049a185171295058e84480b901823c3c83680690392) (ReplayFast.packedGroup 6 0x257c343816d0d6a57c427285f90c4e4fd47ac8f6103221d7c2d685a10b52179c26781ab23fa4974a1381b4831b063423c846f223d06e61ad9268836b1d143898735073e49a42728f591e7a0f041b741ab8322179c3a641918d6a17e49fa874f1d8e41743548a15285a0afc9b28224831b526474d416d8e0241740b6418b82aa4ca20b6c6f9119d057e343951a800343d47dc8fe9217a433c0008f3a82bb011402380a282b718dc4f0411382b61adc2d2875126ca044c1138d8f06b205742588b950b2e05ac283930702450576089815b0ea2169435b936502da089c957815f02ba188c027822525fa137c0c585070b22190c79c418b8ea2463c2a6808e82bf137c2d287510226056c35b936502da089c957835923ea01bcb1e84210d0e089c8e5815f1e72190c5769435035505b62d2875103c5057e0fb815e82bb5324268411382260d64089815d02da044a0bec24b1f8905b635b86872a4218bc38d95551b1905760b6806b0d0e1d9a089c7510b4a1adc9b2815d0322062c0be8497096258f40c681130962108435b81b50e261cc4a6783c6836b000c802954306121a14381418d82b606343a885a50d6e4d940cdc4410ede06664ff8a9f041a2c32089ca6f09c6044a0c6c199031a1adc2d2875102ba06440be93650962125cb1e87610842056ca8e818b09be4d4c4b081b50dea1c0418683ad0bae1ccc39086852c6a18248d98017022a066a0dad47b0bad06ae689870283372464a394199897605f20c6c15d03221d440be85a50d6e4d940e484b082fb05740c585a5031a138c058816b02fa55042cd418b8d6e16940c5418d8d6e169426f9353033206343a88f55076a1a14370873128f6580a0ccc4df0ea2169435b8f5503320ed43b041998b4a1adc0ad815d0322137c3a8935303323d54a8e819b0dea1c04a2e83b1061a06ac1209543002e14045cf8d0709a106ae26f85a51eaa1d44a2e83b10dea1adc0ad815d0322547427181e926ca0e84377837f1f82175c0d581b505da0da47f38feb1fc63f747e9868d06d906ae1768369208640d44d9836d207d066e35b84df09c616949a981990336044c0d5839d071906d64cd893b03a211020d5c23715e1066e2d284df03363d520d1c38f0e8d066ea3d91ae83331c4432a859683231adc2d2849b1c324c7c353816b0dbd062e00988af24e505f60b58f6b1f31058e08692d682bb057424d85a50d6e058c0be85cb0b9e06820bec7510b4a1adc0c683b302ba126c0b1842102fa125c0c5828f09be175c39987210d0a18220c6c7510b4a51720c5c06d26a505f60ad815d0936169435b81630842057c3a884e304061cc40af828f04fa0c8438141638ea24d94258415f853250e480e415d8d6e16943a8876107660ebc1db859b1b1a1404286815f09a2137c2718449002e05720afc5a502b61adc91d87510ec20edc2cd83af0766138c045801709be05760cd8d8d0e3616942cd87511c46124c05886ce82b716941e5875128b905361c48d2082330bb43b68b40820316544ed40f391622202075c76f162503a690794e2818357144b340bd9ee23de41258e1e816f4c4c94940b581de2862017c02f012e424405a80c10492273c82240b3812e3d240598125016d02ce04b802f1e9202d405e80b30206498c16280e91cc20984807928f1e2a35c40be8fa881d309241b58255162a392c91e8e6f074635c471440c1a122093c86b40bd805e025c1c780bd25a204e47b640bda44600bc04b80b502060ffc05b899f01823984130826d201e02f485340c1933e092412b82551c963ac405ec35d1a8a1c048be82cd22dd02de7e782551c6d02d684882551d2d02ce017838f11b2464405980d51d9d02ce1c792c7012e049c968402f812e0e3c55683f3005e464401e925d25a10286356930d0fa502763b98b84807b0f247678c74805f027455693cf06060bf402f803d00820b5c78380a1072e00ba050ca2f072628f204ec097279e0bf49314085810a0b7204dd27b27e102661208243004202c40914097871e026c04c826704c2025c816409ba2ee500a04cc0990136170c120409b871e45da04cc38f1cf6096c7258097a2ee4fda048c3f32402464203dc5572d1901e6748825121a101c6a948e9080bb57148094037a7320c04a96804f19e500c62a29578805f0bb41ca8a2c805700ac0178eb504ba419a017c26b04be3942015d0eb1d020994819401180225524625400fab2e43d2006d66f16b9001e0088e57001a00bc8408031000e11d42a09086800f00c400685410062003403d854f000e12a48a984e8800f00c4015802f1eee420484385170022046408e800f210a00dc84484d5081e395c01680071f9610c4409881710221e2c24792252afa15e47d393c71e1d00de018854b001900c60038fcb006e00c484481bf0bca175a01bc00d08c600bc84080111cae001c7e5807b08ee11d484590870bd61a142774031801a117400c802b1eee004472b80071f9601ec6c28031260655f405f8f0f20da256c01b88a310721e5c2c74031801e421426a8031001a1174011802f2102103c0038fcb0f06204424792250af23e9c0dc817103ca2872018c00d08ba00640179081001e421403d8d85095212ac0488f0e805f0034017805d002201ec01884e900f213aa018cd8500f600340388f0f1b16003c842805d0cb6423426b80071f96)))) (q (q (ReplayFast.packedGroup 6 0x234449a89891316261c18b8dc71b7503de0308065079a3c6c2a6855d01ee243c48689110aae064c39896a10e8a2454335842d298103de6c085b700c201944a788011006212c3cc88ed0ac224b449a8923125203dcb5089388ac30e5c4a788010fd64a222a6d2b7071e15342aec8cd0a9f1dbc46d454d80c60194780854d1211064e1e6890d1222018c030893908c611447a281931f7915363b7891e86db50fc1b6453f9292254229ec2d110d10abe0308065041e36646e382ae8a7736fc4a741b180c601849fc80ef1b4e46043db41ad835a06c47db4535866e180a293c06d00de02bc4a6451fabe21af49f093d7004d145e96f82d88787521cb3f83c289fb4c1417044f7a3f6246a26ed0c721de10047f0440d82fa01c2132c07300d201b40358ddf25ba232a021c53300864d7212ccea32136094486f41d58a6a28442de840c83a7074c0ea8e0104b23be20eac26503a900ae73394030055136e0fe940305b1136695094aa89af19c49ff44d5a29207fca678e1c899f1cb444f444d8c42113411344c188c22f049a1434f842610bc1a787ed0fde21c497b44ab8ed60662252c77119a1127e196872d2cc1126667a8cb0892f0b840209640892b22d493e9166875f08cc1c983ae892340fc866825d1d19123e6d18b28890f131c273401b803655ca23cce69294211d4237909688b332e45bf8ca118c613cc2ab839328ed115e51380ef194109fe13f8a1a88a71db45b8443f8aae10de216968c88672ac407789c688631bd437544218ede301a207c7172b3e45ca084c253250103a621e9637021a34c421d86bb021237cc074440d8b72285a205c3cf1e510fee91e95c718910fae1e7821f06bd0fa6119838c87cf08cc0d343e5940227d450189c12a4e26921dec3bd1cea095483843bd849e4ba21ddd38b10810ed62fc91cf288a57f445e43b3a3123f248a943b1a8fe50f200dc02100364e54ae643af865a51921d6c01d0026089214cc29904090e8e2f8931b042619c495141a78ce20c4c10781a6871b374c003438ba87a11821c4c0ef070b084c1a98f351d821fba1c1c2ed07262cc21bfc2132a310de62d7963486e72c7474e857e850716b49bb41ef9c6607ba0d7c6dd050506760d7819c810b0f4c042436f87262f3a043c5b3010d0db63a8938883bb4bbc0ee435b872e23fa1acc6ff2d390d169fb9608868319bc8a1432599fa3b0a16fc2ed2a8d07c61769418805b00b40f840df81be0b7a018c1c900610c860a196468623052cb3b430d809e3d9217fd2b705ef15dc8aa85ed1fde459c00a81c902450a5e3a985f70d7a53fc0af87370a160cf4984422d8e9e1d4412984a4806f1a0c35a829717d608b421c803685e331b499c8e9b04aa4252177d4d726c10ba63b78b2c85271d4c9e9904f07960a4c83a8d9e85cb29ec62e42bb8ed62b62007c6870d7a06cc0078beb28be54b4a3d841325790ab61728b36801f0aec34393a128f6003c156872b0e5a2d7a156d1a1055a51ec2318adf29fe090417483f305e20bbc33b8b8e85e31c142f787f506e50bbe33b924685d34684156947b161219dc1f9911e85cb1dbc5bb42ada8f62d0c2bf8c550e5a58b43fa91e70bde4b4c2798209152a4fe2007c6870d7a003c697935726f608842fd83d707b20b341e59486801f1a1ca3d800f0d7a0ab409b8de685b72dcc66b83dd18390ab61ec83cb07ae53fc35e82ad05ab0b348d783c285972f4cb268c02801f53fc12086bd0e8e1c4c38787332a42189c1658e7d0372003c1ec82cf9c3a0b3615b945683730fcc1e5924329be06e2165d4ff055a0fcc1ec8bc1001f003c15dd12119ad0ab62fc95f1091a553c302834485331ce4acd86dd0bfe1d3c33089d30d0a507c3a3837906810a5e342945f28fe4af2149c3cb24650a0e2ff86ad0d0a0a0c381427b8ce23d8c8bf95e683670bb4ab68b37072e2aba05dc3cb063a4c6201cc2150be60cbc13d92d328162edc3f687e700721e6444192a911da53c43488695074a02ec0bf84ab05ee135c0d99286851f0e4c27e42878d2657a2141d4d928d10a0610689b7265509fe07793f884f30e7c81d425f9ce21d0c73f424d84260c6413a8fff0f9508de109831326be4e7211ac42b0cfa084c9c7931a845f0e7c970422da57a4e0a114c3f32159082e10994ac83f70e4c119800683e73d1c7a641f1806600e470541ef9ffa3fe42358e3883d755c463d41c7a73650c42e241ab8b5258d20b6c5ab2c350236343808d0d6a137c0ec81ab1aca05b48d7822c83571ad4a1781c682db1cd404685a109be05b435a87451de6178c0d541e99d2e096484841d98a02373a0e3c4df02da1282046c687011906e66578702811b15dc35a808d03d2057ea6a8628811b1ad40f4862709be057c0e385ed0b52111420991a5292e541c27285ad011a05b44bf81d92a36274c3a6874522aa0e7c57881b90e260894b1094272c3202c4b41934b092607bc0f582c5031a2ef489390bf212218d451141ef8fee3d720f5cea11aad07a6387874483b3057c26f81c70d6a1a1c0ec8629293e1c5438e870f008635440f1c5a92b090766272925c83ab093470141d39e163c641258e1082bf057c0e485d883972d6457588811509071e34385eb025e1d320e0ca57163a5a9c3fb41bf8ea64d920dace6b215e097480b41ab92fe366a0c8d0d120860974748416d89be) (q (ReplayFast.packedGroup 6 0x106c211866882e304d43a6415d860601b469e411185864f8a04accd104662dc2049c17302e200541e14089a4d657d412040678ce25162032d25d1899018e0ae809280c354249c0403b851a1b8c1da4009801200ec46f808911ea019c466806100ca2204106879c801300ec04488f500ce2334031806100ca0e7c4a280090f721ed43cc92a9259a242415991908013025401d806300c2512c4998d490076022447a839f22a61cc449c82330e262514033800900c229541b191d907e604449fb875f1e2245ac17f40898076251401d9155031100ee033854f00c20194189803b030a0ac201dc09503a200ec0448209041a073410780a3062e239a051c577073e4e5c3af82fe81130c4c0c780950012018c030806505561f743f087eb0f76365c0c281cd0146369c1cb818706a623ec47c80ed1be202220c2c0950fc21eec03180610309028e051876f11e1028e04a831300c2019415587e10f76365c0c78773073e064c05187db255201948a5876f1332247c46b83c907d224e2051c0610145064e030838f072a028e47d8901011a462446b80a311f9063e3b9818f032e064c10688ee83274c1c0cb818f041a064a0cbc18f0346570c107819683471dbc4cc418f80120184032818f06260aac3f087bb22aa26020c7c06100ca063cae194c726da24e433581970be252fc30841978ede262a0c7c18f0326182c14e419380c2064c49c92f511cd064e03381af298e2c444738313055d063e39a809522aa2eec1ce87490aa606c20c3c391065a01840328313041a196204ac009012a22da051c9390cd617c442f40958ede2312033c0950012018c03380612896028c4bc88c51306063c4b58d9310ba1ef46d3818711e203b41e7839f032e47620c7d44b0146260c00488c5012a25e4031806700c216a4b1a896d09f2160442a885d039a1ef40c380ed0111028ea2580a30ede24ca051c0a3011a1dbc4ab8940814702540d1818f2896064c0f8876f00c6019c030893501460af20f8c06300ce01842c18859106a07c464085a90ede24d46ea892883e3018c033858310ba201c1e783cb0ede237c4a7890883271acc004853f00c6019c3b7892522b60f2c01a8193125a201442d8582831f018c033818f110a216c0f88d930b061dbc15ec929035624b20f8c09503471dbc497418f80ce01940d1818f1b761a5ca6589a91271068e04681a3127a1dcc4ca41a380ce019434b893902f31cc434184c2812b05e404a8179034623c4aba89571331068e0bc8095034605e448f83cb0692002429f82d118e5068e0bc8009118a05e44a283a1001214fc0d181f10b46260c2b88df101da0af447883cf162e3204a0a42bd80c614ec58182ed120507c60d1817900c601844c1896b0b422ecc0f888050f76369c0c288f1039a0e7c17b41f182f2251403193bd22aa240a0d1c1790eea25120bcd44b02f21acc004853f00c601843b788b7126616846d595151212237c4a788050f76369c4948d491be105e60bc818f8ede24f20bcc17912ae063c0d182bd289607c215ec06300ca24741d4894083e3018c03281f1075224ccaba88de83e32374aba91a08347063c0bc894f0ede24220c7c17912ae068c031806700c20194401880511061eec6cc86971272063c14e8da703e2243c48e891529524c1c01b418f831e24d44c48d972aea25f20c7c6bd031d0a7647788e7011a4e820f8c73100c601846d381f1126a26244b28d970d0a3bcc4be41f180c6019435e83010412502c1c788d703e1068e004806300ce019445988c111860a7435c88031106366434b88bb12721a1c18087312b6e068c104940b11590a76004806300ca22cc1d488b68327002429f8909124a24cc4a78b1711bd05e63b78178831f087c18041798796002429f895712824e342d08178811316a42b994f32a22573c8b185ed0d263b92004c009011106263b6893282f3512c499411187ba0f7c48440f7897603242744089a8960222051cd93085e376a04ad44b13050226499803b8ede260a004c06300ce01942d6800912c60f4c01d886901121ff416380951f5a063c4b1803b07a65a1429e409592c600ec2d693d12bad02264b1803b130a022476c8dff012a48846ff40898aee0224772806700c20f4c4b1803b10d20b0c78282bd1e6216b407b85ed0312091c789900d014614f207bc06100ce02241e98963007621a41618f05057a3cc477281c500c2019c1238f132a7e09740678e0c81130f4c4b1803b10d20b0c15e806300c2022476d8ed501ee40341238ed681ef0f4c4b1803b10d20b0c9a4853c8113258c01d8985011205a4910408992c6022404ac5931b010226a15943f0ff500ee033806100ca1d444a8803b1a320db4691403b92a2487c3a88089265e002c910807c8013019c030806500122544967932c801303dc56b83d10aba02548ae86b10d6e064c0878577022213341e885ad02f201840d4803b1a4e0022088c4af053a0ce41b240099bfe12fc00440958aee03dc56b83d10222153404a8561018616b4aea89d30932520400c845e8ac303dc2ae83d129d102562b0844280130254004806100ca381479387a51e41158630f8625073e37922aec10301ed1536491876f12a503de2bb80f711be238c4648061062e239c3b988ef13a624e42f8866f10bd0c5e046877311dd03de2bb80f70a79064e033806100ca) (ReplayFast.packedGroup 6 0x454ca09838f22a6235c0178395264a0e3c3a4856f22a600bc1ca93cd005e0e3c8a9829d045e0e549f2802f071e454c7a782abac6220ec9cd429d805e04641308395071e2b2c55f8ad311ae49bc3948acd158a08cc22896312a4e21e443e8a2f10da20f43c086b90b8a2b049cd8ac30b5e36ac55c833307be0dda133c85108562b8a130c6b5011a00bc1ca82ed071e235c3438ea52b8a118c12a876d0596307212acbdd1862593460641978ede2e12017c02f05da02861748b4880f746441fd88d8805f0bb4017807b0bb60a74050876f155104e61e783228167065c2ec85bf1ca900be03d838f256e0bb48a98577045e1cc412a8b6316b204e42ab80970166295c0174255871e01ec14e92b705da098422882ae81670e3c05191530e263494117857723124adc17683c914aa464412a80b3155a47842339311007a0ef4af6830d0cbe35ca130c38f00f60a7495b82ed02720aba12ac38f22a61c4c95b82ed235e0f0209cc38f00f6028c8a98731045e15dc95b82ed04aa025c0fe94cf04860bec2318dd30aae23641e78b31175e290418990d48147454c389813924be028a09cc40502720d8a12ac07b071e454c39892b708c601ec2bb838f23120aac133826104aa41cc80584790e02188c1d942ab80f608bc2bb82ed1d4e39742ab824f049239dc72382ab01aa00f2155c3f3175e3a5214ec07b05da0e3c14e92b722a615dc1178b670e261cc45ae85571a4a2dfc04b80b3139611441b191d90ebe118c8d782ff1f2642747de8bb5080a09540bf8e0e853b0bb408c8ab680f70bb408c807b156e01ec14e82ed071e2e145a088d716fe19dc15586b50d0e4f547528eef2b8a39f43878b67149a4dec22882b085570bb403d8b77045e2d742ad838f053a2e1446b8b7f16fa49bc2168bc516cd01ee14e82ed071e0aac117876d16ea4fe459b88d716e619dc39282b316e249bc2168b5f161201ea159c38f11ae0bb435a868727aa3a9477795c51cfa1c3c5848a4526f60ac6850831304aa438c6b48ea8855f1dbc59942ab823242d40d9422f8aea08bc08587110e2614b43af91d8853b0bb43b89436823302841c98397023102861c9839706920bb41c781b3168215dc8a992b70e9a1c44391873116660a742d082ff08c60aac1cb82ed07262cec59684510cd60e3c59c9179014210fc1c140a1872e0bb41c98b3b167217c410985a1165a23dc6f8917326d6051c07680fb084e157c435887510ee1fc431f863b29f209543618eff162a0284723429d872e0bb41c9838f069206cc5a085770e9a0a74155c68722450a761cb82ed07260e3c1a481b3256e2ccc8a9873116762cb42288b41032e16fc27c87230e1e1c4c388857716720a741c185a922e6519c17f842701da46340f0855f0e1621ac19791bf10ee2c548a3863b111a120c3618eff0eba1a8a14ec5572c5509b63b68b7c84d346a42dd85bf16bd098e131825704920a748324263a152098c13682692022398c4e7907885531d4c19b91912bda07dc285419785da065c153cb3504d71dbc0c94197872a064ca51839517a2065c1c98ac7071e235c153826b0e261c3c399835f2a4230041e78c1108a2549c5304197871e065c8a981d0854f0e541c7915307262b1c9708bf3181e064c46b93d50e9209ac343856f182231046004197872a0e4c563819305da0e3c38987330e6230049fb826b054e30441f58bd108a2065c34384632c1d065e5e886770466300460b83230d96065ca02907d234641ea153c39517a21cc413586710be21ccc3898209071e0a9c1ca839318022b1c22896312a4e21e4530886d079e184c1b0842d02162fca153c19305da1dbc59a429d871e444485489cf17e909ae1768c13072a2daa0e8c1930eda12120e3d24d092d02be05380af064d06960d290e28363091c86341a78cee3aea0d1d4ff0d6a53f4ac9831d0e05065e18a831914c1064e62981930e62065c2b78575191e069c7848685006e4f5466281a31831069e66781970aee06c20cbc19313a6065a0c9c1931996071c66281a716de0bb48aa839d198649bc655834108a231c40e88575021a48d20e8c4510e56064c21b8c8e834f071c6628ccb034e2c04105887903a1069e6658233038e33141358c1915260e540d3426b999608cc1b4839f079e30641ca838c84bf08cc33b820b04264d9a0e8d63103a232aa0f8c25f1cf5071e66581f1199e1ad43438bdb28f657145b78cab1cfa59320d8c7711985064e2a9897b1832071c5b78395036233140c98c8f03a232ac0f88ccf13a6332cb18823310f2069c436820b152617145808c71073e412a0f8c7731831074660c8193191e1ccc1178b01046a0de463841b18aa630640e88cab0ab206c466141d198323e74a6841c78aa64dd20d8c08d29a5064e0d8820929a6083c0d18a9303260f3c1cd8c53085a144c30581d118e207c465586c9038e332a0f8c39f256d07461e785ab1f5e2c5c3d483f30e321e7c12983ed089237220d8c1b118a507361cf874c8363534c0d1842d0cfa06c4449939b0ade32aa0d8c9d30652332c5b78233072a069c54981af879e0e7c1c641a39602314c21681a316de3c247e08ccb205e32aa0d1c67d04264c6ca5c87ed199a21c414c855f1995065ea698c1883271dd4661418f854a0aa480d41899e3a2b541539022830f061c128826b214d061e83b90e6830b))) (q (ReplayFast.packedGroup 6 0x3b9ca6e826480fb57f437286eb1d7e2d3200fc0b3083e006419a801f004a106c06d807d0e76008c20e80c081b702cc20f841d0032008c00f8025066a0bb41cc84f70e760306b0284628167047c22e4065819e0192051c42f042600bc1a787070e121854a18967a812f4fdc26d4091a4825a44296402f85da0e3c0418141005e374c398915302b900be1c780a3005e1c4c08c402f81060bb4017823d015609041c780a3269a0ecc277402f82821d7c176808303fa0e3c04888d903ea0d8c085802f175e49bc58e812b024a025c17f906e805f020c0fa8141079e005c1e8838f05da024405980c1005e2e7c771402f82820f3c051802f072a0dea060c0b305da020c0fe90b104b64062059c1410106028c176838f127e4aac00b801d004a04e4ad7408381820e3c0a0808305da0fcc1e480b30146036c185958d1a2a1a0cae340db818205040418ee7071e0bb41f99191258e012c07c905b1fe20f2419b87530e62511c39096030a0e0aa2060c38f0282020c17683f323222ab41e487530166028c060862108ca1d82060c0a30d11020e06080a305da020c7fa81670245020e0728127071e050406f80a3079e020c34782170e9e365405980db1b4a1a24398810282cf0394095964e81cb0e3c93780a30282037c1c78c3b0e260304176915301c9020e1c7814101be087406080b301460bb4124868907661cc4041875b0e9215bc09a812b026246bc09192c71876358c056871f244e16640c240838166028c1c7814101be092434487311b2a0f3c176948f042e094c041919102064b1a041c38f0282037c05183cf291e02cc12486890766030404184e7071e037c0a080a31b2a02cc12486890e62085c1768253020630ec10e83cf018209549428167189e093a12ac38f01be05040518d9501660924344873105da094c0818c3b07660304aa8925f030b00bc1ca925b0e3e1cc405182ed071e09542b7812301623fd4a87964b030a129a12ac2ed071e599c08e845b0baa50ea081c141045e00bc093812b020622641ab8d59058d020e1c780a3079e523c10b8025043a02cc176903b06ce0d7ca209665024e020c6238ff52602093ea70812284930f3c117821f0d7a1afc8c8903b06ce5a2cb324217843a0f3cad782172ab108761e7821d24ad06ee68f8c3681bf028c1c780df0766057605191748233454c8ba40df81460c8c0a080b3071e036c08c861b01bd04661b18da50e26041e09a874881bf0bb41c7814101460c8c06d92c71156030411180df0e26454c1c780c124de028c17680e593ba048a06fc2ed04a6028c1c791d90a121d7c09180a903760bdc27740db814602cc6ca8683028208bc01782ed024e04ac0818c4701be188c30d82c71bda117c23184a30a110306017811901b60e3c07280c106c6041a060c0db01ca0e3c0608c3b028300bc08c810781460e5427d40c181b6039c07280230166028c017838f1b1e3ca41b0861b0c461d64390925f0d061cf43998461058e3652059c0a3005e0e3c0598257049e09241b580c1020e050417889cf21b105060598257005e05041c780a304920dac06081071a3a49740a080cf1a39050605180c118b1041e7cf8e15208e0bf48f840c1805e02cc1b5824904ae028c1c780c11f3e385482382fd0f290306017839502320e3c060918915910306176838f079e030401e89d5024e3472060c3cf005e02cc1b5838f05e2049c1b081350e261d2a059c0c100ae0e3c4b380a31fea0c8c0578f0d0232462405993a0818304641c780c123124e82060c0c105da0e3c75291ae8183030473282ed071e3eac09681271fa24b1c7bd83f302f6425416281350e961c4c69240c1820e028c0178395023203041c780a302823e7c19183cf024e0d9a0a0c38f014600bc1ca8ea52312365492e867f2c46302c61b8c210b7a098a083c38f1e1a259c03980a3005e0e5408c83231fea02cc060cad10cfe2afa059c2c905da0e3c10b821d1d4a5644aac40a3853a0e3c157871301461d34059814124be0d8a059c38f11ae0abc39980a308c60a7411782b105da02cc4b380c10eba374a059c29d04c200bc1ca82ed071e500c70a8255007a01ec17880b30fed00f61f98aad007902ce1769403053a0984017838f00f60bc458e8a5705562c6a051c38f055e1ccc46b8463071e0a740ae80a3055e1cf417682610e261ccc1598107057a0ac4692870f0e1a1c4411788d7005e0e54161875d0ebe0f3c1e4835d05ee0fcc0f09255077207f4977824128061a9401284df088e4f7c1b980b317a90b0e14e8261005e0e54176838f1ba63b2c5ef84430e020ef20aec2af0e7a0a7413087130e660acc093829d055e1c4c1c782c306be0bb446b8dd30e7a1ccc15e8d250e1a08bc017815d08c60b2c1638fbb06190576176838f07e62ab40ae91e122fa3452165c2c7098a35ca163c47906d63a72161c2af0e7a0a7417682610e261ccc1c782b3020e349446b835d22ce0ee412180b122fa4fc2159c2ed071e0d8c8ec82b3079e4974794929a857b3d3c158838f11ae00bc1ca8bd70be20abc399857f053a08bc5e684f30e7a19ac389826101460acc0768ebd09be2f2a159c2ed071e0d8cb33840b23b10ac613082e5005e09841ca838f11ae309411982af0e66301414e822f17ee0bb42288557056215dc04b846321390ac6017839504c25042157c38f04c2) (q (ReplayFast.packedGroup 6 0x154c017896706425a9470387410292050c4fa87211dd2263c1a8832b068e00cc6a6884501ae1e443f887a7069603c2053d1f30e0600bc213862904121c4438f933113c61d143a393b9260e154c0a480d703ba33fc1908ee91c0e263c1a88d4d006621143c887f10f4e03c496991351379024eb3a8c9c80a7007c34382b9015900e61f991f31b1617448b18187163a15fc0c681a6803f4c1c35e86872ade18a410f8061003e024c02987512cb21d440af808d03b237a48d28445007214249c940538126007c343956f011a16d435e930700c21d841f980530459024e34386bd012654bc03940938d7a1a1cab7852513a6007ca3e862902be01848f98529014e1304a7f8af10e8a1cd405d95cf03460fccad3808d23ca428c0498b910d0e1af4314821f00c20fcc04685d11dbe424c55d81d502fd02ee34386bd2b4e5424289808d0542147cb3880d7247a0b048f28cfe80c31a1c35e8629043e413c0b380bb0b5e168c030401f8d0e55bc00f8bdb28f603fa0c3c3f3030e39ca0d3c1e9224d061e5d785550eda061c75681931d5e15ec71440ff8d0e0234068956f234a03f68518122803f4cc4a61400f8d0e023435e80ff02ce003c314821f034d003e07f81670d0e1af42fc81a3001e221c1e7821f01fa007cae792e6801f1a1c3878747011a03fc0b3839d001d059e343904f02ce1c3c2fc8747073e02ea0b3c6870d7a18a4ab7821f0176059c25e848c81ff1a1c35e80ff2a1206b43a983cb0176569c76685f9270106b634380ff011a069a0bfc349011a05fc3ba81a7a60e003a0bfc08d2799047e649942f0b3d02b6343808d0d7a1d7c01a80ad2b6a18bc38d80e6815b00d4343808d0d7a0b2438180ad0bee407a056c687006a1d7c046956f2aaa023c3438035015a0884a7f808d18f21742056c08d006a02b2073d555011d02b605685d6817702ec0468bbf0ba2044c7cb40bb81ce047c05d40e781760f2c34394ff01ce5654120946d052d039e05d868729fe1af4073945f2b6a18bc2fd817f00ee117ca1481371c2905fe1e582d905c20a1402493cf2a15039e05d83cb0ea61a1c04686bd02fe091414b80e7050a069c122822107961a1c35e945b0372521a073c687017605fc12282970d7a0b3434380bb048a0a5c11083cb0ea653fc04686bd01ce069e1d8819d85de1d820bfc22107961a1ca7f831d056e501c38f87130e3a55bc07384130aa204dc75240e7a80e1c74389941711aa521a05dc68702fe55bc07380bb0e624d52071d1f312cd02ee0bf86870d7a18a41e580e305aa038c34386bd02fe057cab78629011a2ab40ce81a707f24cdc05d41a7815a516c0dc419d955a02341d884e881c71a1c0bf956f0ea6067407184171a05038e19e88bf0d7a1a1c31493e1034e038c1e241a78d0e1af41668628833b0cf434386bd02fe0b3c31440e78d0e0f2ca7f80e704820cf4b4940e78d7a1a1c0af956f079653fc073959503fa0efca4384130cc9039e34386bd0c5255bc3a994ff117e0cf439c91ed01ce48120c2c141161d04f633b813c82ff17dc1e5871d2486537c343808d0d7a413c381831f195e18bc26290a282cf1af42fc828d228105762108cb88283115c22c41398e1e3aac3a341198c662e3a08bd15527f1042e07a9408820744ac2ee8ff281eb4fe4079cbcd011a2fdc07980f5005e45545fc8b31046606bc56182130e5a19c415085f10dde249c12f820b17fe016c3e587f510f209bc072932305d60f8c36a806881eb02345fb8a5d01ea2b0c0798bf91ec621d43f8888122aa2cc207ac08d14ba2fdc0798bf917fe00bc338820f1ec621ac43a87f310ee1f3c5e68001166208cc54e96312a4e50041378b8b17e2113c237830f07920cdc7d786030ad6110c6bb40f393524fe2072c02f2399036e06d8b3b0eea2dca06dc72f01b61dd49fc93a1152e03cc8d340db959a036c1b840dfa3ce20f48d381ca81b708cc1968bd7180e299c5fc93ab26550366abb8aa88183270c4f289a7136a069c50540b9829e02e406c80c1168a2b74539828f174103665968a59157e0a3c5c340c1a5ca324451f835b155502e65d18b4718be32445ec40b3a8d21c0a053c5671f3901de4e78d690c5d01ce2ba874480734694a4b83468013002401c406d80121de2034c009063501960538d66805b3b4c18a831914d9000600083290aee3d3a00fc21f0c5d00061cc82ed0002007c03280690de202cc016806d2a3e493ca648e0902fe060403b8f57106100b600082ed003e0194643812b00020bb400f8065190e00b40988830805b019400082ed003e493c03486f12a3e53240168e09258e02cc1a48d71023601cc69f87910f4e03c406c80779f663ec42358e2680e702e41a484a900e643943d39469246e0fdc3c887c3222601dc0ce8c9e81671bc400082ed003e019464380690692176c2f585e3106201b4a8f924f258e35c40d694c91c1200b476e8ef100e602e490e407381ea03c421480d91f6101b600082ed003e01940958c8680d3019400082ed003e321c0958dca800301b40008399066a0bb4027925f123601a408587351a0d01a6000951f17763682000d1f307320cd4176891b00021cd4450400185da0e6456d811700020f24034806d9c7a04ac19440698c4602cc111400187322b6c19a82ed06c20e6c10d81250c4601ac036806900e63b9ca6e80008167) (ReplayFast.packedGroup 6 0x302a0adc65702ba3014109802f02b6039c0af802f01da37c408580ef13ca07948aa936916662c743f48b8c82b70574602815b021615c40b380ed27d213c489f8bbb1665059e6028657042600bc0afd49d02b9056e0ae84f5227e45545994157801e32fa0a4c76b1819050e2d280e6827b28a403b41398e624f5208fd4c30e3e475cae48f1b1362360208cc67300ed0426215807681cf09ac0e880e7158e45542bb8b35297602344e98c110746304a053c213014d03fe33e807681e300bc10794bc81cf08bc0c980bd00ee039c1cf819301fe1dbc9378c010556304c398915301e103fe00082a681e31db460740e781e2039c0c940f1801e52ea073c76f182101863038021052a0d0c03084552899038e237807681bf11d403b40db88e201da06bc5f11e6903162198b56817b1dbc08540bb836e055a05cc42d00ed02b605686d10d8a339a059ccdd0d8e337a056d0e919c502863b48198812747849f9407780ee36544d48f4e80ef024c03b80b8812701dc631873101421a1404940a189863d3a040c5751be901de03b800f1b2901de318807705ca17c405980011e9e00bc33880ad0b5606fc3fb80bb0ede2cb40409247153a54143fa80a110da3d8c52c40bb81660004172802f0c6202ea056c2e5016600bc0008631015a02ee5ee8b4907ce08cc0d78a74815b0b940598671005e3d3c00086310ede2f2c59682330176461426b886b10ea015c3f988770f9e2a74ad8826f170e02043b1830f079202b42d48443237a178412c40bb805e000410781af14b102ce1728f4f1eea02cc3b783a3258502ce7ba8f4f05ca0e8c8aa8b488077149c1e58195007502863a78b1728dd020603b81bf170d01de8478ad90d72020403b80b3106d01de03b8001014102060408c6301731dbc5eb40b3805e423c56c800f05ca1ab41f38bd900ee423c56c80010102003c1728bdd165a09ec5eb40ad800214d2040d08f15b21b2403bcf7501022f743ad875d0eaa01dc17292af057502063ad875d0eaa01dc17292af18d101de0568bdd00ee0bb41c88b4880ef02b45ee8c6900ee02b453a8081169252ac3f68871065a0d240628bdd0eba1d6c3aa945d0d5a30f463393b70be62edc62284272c6a15fc52d84f10a5615c47a7408180ee02b45ee875d0eb61d540598ad928ba1ab461e88eb14ea319c1ad8ba70be64d644fc9155010102ce81080ad815a1dbc5e586b7057502b61a48077146200bc3b58ad90d5a3d3c3b78bd9015a2edc19692c2815b1ab45ec85f30eb6109c8de96350ae215fc4e98df32a0a15f45e840a7805e3ffa03bc75d0eaa1d6c9c68077012731a45ee408780ea4c5a03bc75d0eaa1d6c9c682ba80c30d0c4ae4053829605c201bc557294d00ce3b9810a803f3c740c48f251e55003e3438bdb003e1a1c04686b5057200cc00787110e1e1ccc313913d01cd003e343801f0572003c04686b50e8a4564a3d85d701625a0c0594033a8f6174200fc68717b6007c00793130d0e1ad4903947b006e57142318061296e02cc17c802f00a600cc1cf88d902b6295a019c08d0d0e003c00f947b006e1ad4ae2846300c252dcb288053010e00cc58e8a5707b228ecb26909f0b7a2e0c5a08b2b06b62ada019c00f0d6a1a1c0fc808d003e4c4c903947b006e57142318061296e594405982f900a6021c06a807729ba020408983c722fa518c5aa80dd1b1e074c7e3809300662c1c0c0813c8127007c007808d0d0e1ad4a3d803700c2594408994dd01aa0204a3181f92626481ca5b80b305f201dc8be95c516aa363c7e381d3078e03740298463213e02f416d81810eda289a043c7f70226474450e909e80a7007c007808d0d0e1ad4a3d803700c25944a5b80530aea154c2319313240e01dcae2830f05e2424c1cf8087143a044c04986270e3602e408f409381725a52043c02f27ce2ef4213811902ba037c3fa80da80c31a1c00f800f0bf2597a029c01f001e4c4c343947b0d6a379c3a6839f00a500e65c484dd07fa0ffc7eb403383aa28445038a0e803f1a1c35a870317b60774019801f001e1a1c35a870317b651ec01b8e2503ba02340fc803900c20204a1a9683268212c4921875f09d2518c08984d116aa47cc6c7890a80c31a1c00786b50e062f6ca3d80370072340469791630936417201cc27d0d3e48aa00fc01f0d0e1ad43818bdb03ba00ce9ea839f0e1e038c313401f8d0e2f6ca3d8037001e1a1c5ed86b50e060774a3d8463006600e425a922b003d00e61f9862f24be0704739401f801e1a1c35a87032d062f6c1f9803309c6007c08492af07aa51ec043805f0072014e6c7812280731ad4343870317b607744854033801e1a1c35a8703011a4174872922b0dd9007e34386b5007200cc26295f309c6132c317870f0e8e1a1c3a286b50e062f6c1f981dd24ba007a019c00f0d0e023482e803280731d7c00786870d6a0234aa985b30c1a00ce91582ee801f1a1c09c800e803f0c841628e72801f1a1ca7f86bd0c5255bc0af8061003e1d7c01a83d30592014c007806b006631e42cb84b520b900ce381862922c605cc50a9307016200dc376400f80a61a1c35e8629003e0b24381956f23e600d46c582d307a61d7c3ac8061043e109c0af800f29fe0234150809322c62854053930703ba00ccafb8091007100ce3818629041202340ee8037006651f4a6b4033806e))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc389947b255a0294007807700be49749268145002e00540058235025a07e405b84e88017090403b867703e62ff40e687450e2214bc00784df001607e4aff80770cee018c01b83e5140a06041ee8a471ee500de01b8b4b018210a47c8400b8e8a1c44297800f039a01dc38986ef025a0fcc69d870307de4d8435681a91bc2002c79b82f500c61dbc0cc81a7027a28e454f8b05135d018e07a803700c502de35b81130e064c4c05b8b54846b34ec51a4011a55a033c0a5805f2ce60042111c9d30296235a0b8d47b255a029408391f3001e033c0ae817109be030c03b805f24ba15dc00b803f039a36c41118235025a09146128b7907ba3382122c0770cfa2c2c1079050846b1d14389800f07e634ec38183ef0d5a378400582f51e0e19f42ab8c988447292451b8a9b046a29f2096c12d224e447c233911882e305740b88076843b05fc5518237186105c6052800f019e015c92e817102960e7c10d867d043a15643b6819920c108769d08a97046e307210dc00f0dde0622105c27f274106163b68184814b029402981b382661d32096c46d08e638c2052c6b9020e003c342870122ce497c9268017002600fc05382e1179202948278fbb006a04d4021812d23e64ab40fc83f3036507e603b8b1d2cd62ebc8978b24836704ccb34412d871e0b7c0d9812d05fd06ce3b681b2820f1cd41ce810683130bcc0c441f58e36596a0f7cfe10e863fea0f6c1ef00ed07a63ba806883cb463c0dc41dda0363c0c152902882af0b04115804b02ad076635c8f5083ab35d424b40b38cde01da056c0ad0165074e28080e683a307f412094cf2b51072e0e58aa10632299a0e5c313062a30ba0e0ce3500ed06e6572822a836f264c9ad41ad8b2e039a0d3cdf1150d068e1b48b191755065661281938ede33820c6d43d231e37ea0c4ccd1001e33520c3c42900ed055e16e800b033d04de2ab807680db4da407340558a465212014c0770cfa084c2158137005241448f98e4e805301dc109842b026e00bc014903702663912014c0770cfa084c215861710e6209c09b84810aa600bc43a87cf04ea09c4173847d00aa12a40c681890fe2182c8f984432ae60e9c4528e410e7e055c034824d06a60d2c0f680ed06560cc46ec88a122c6111c72480290ede102420184d3082238ac721806d2c8622240c386db1ca1055e0178e410a6e39340e4839d024504de10980770cfa12a4215802f0c16068c2378157026e064c3a18fa3206e1c040d38442832741442ba8442826f055c10980770cfa00bc0c981372081064e0ab821300ee10ac0178193026e40da0c9c30f02ae015c254860b088633c40c987430ae206546d241a78ae2139a0c9c1570c1612a4221852104a2084c03b867d0856185c43a87f1005e00141a5832b0c8a04dc003415780ee068c2378057042619f4254842b0c2e21cc413818d031200bc305815720c235b47da903d19e2069c0c98442834701dc02b82130cfa12a4215861710e6209c0c68189005e182c824903920ae11ec6788d6d296a068c0d3c39d0481068e22185530327274cabd961f09cd062603b844f08c6362c0c4847c831b084c03b867d0856185c43988270c16064c227818d000a11f20c9c21300ee19f4215861710ea1f3c4398827095200bc30581a70356068c0c98e4504ea12047208443061e154c8eb8dcd2b9e029a0d5c02f23e604cc81b41a7842601dc215802f035640dc09980770cfa084c21584a90c16069a0d5c21300ee19f421584a90c1647cc0d3418d895201dc227818d08fa062422185652952139a0c4d0511ada193c0c490268347182c1098349044e01dc33e84a90856068c0d3c1ab09ce1a140d341ab80ee06ac2b5844302ad068e10980770cfa10ac30b8873104e12a41a4860b044e22940c681931c8a110c7a196350356168cab5419383261a24a8d84e6832701dc0c9846f005e069c0d18a91088640da0d3d55b15e5068e03b87430cce055c2218cf103560656872823e83271ccc452904920ae110c344870109fe06aca5a90e51a41063603b802f089e117c8b4847d083e40dc82886890e02142481381ff031309448044187805e3944723863909ad055e0ab8e4482ff28e455b8ad307ce2c3a09ec077027a10a4641800f18f9059e87e90f90af63ec20adc2072a21055e824846f209905260a48313062a27c20a4c9ab133902fe87690d3080e3fb2053c75b2a4501a6017815700d22ccc0538c0d00022b140ad93c2814f052460580691e122cca034c149181601a456280a70d920572053c069158a303403181491816055c60280bf14be5a240538c030fea3ebc0b340bf846618c40348ac506d206ba034c1491816055c602892b26361fb43f388710f9a21ec3f98c0d017e05747b18068817f26a49e140698e52084c33882332b620394138826f05d61b541f180bf00d1059e54e8b8c80c74f345f081491816055c6028167158a00043648c0d16660574119817f14be029c13d94010fea21e46048005153a56c43568ad7171a1d8c4f281bf066e0f24301806300ea178478b417f8292302c0b38ac500022ccc364815d046606ba0b3c1491816055c4d4815a82bf362c81341398ae257ac63240a790da083c7b1815d014e21b44908c09053232fa053c0a7158a19ac09c40a781fe00bc8f3821325a62e34436892126be302452f8ec5014e) (q (ReplayFast.packedGroup 6 0x242a043c08700262eec2d4811d05b255e2043c22f177608dc2d885a90b5e047407e8469012a0b8460d800f010d0b8608e8069046e16a42d785b904e6139c4e9800f08c630940089138812b1dd404a421da0aa417c071800b1c99025608e82370b5211a41178bbb0b5e0af44e9800f2b120254113893b14d24042043ca63274230844f48be5010e2cda07ec66b0b5203f48ba822f0b622eec11b85a90b5e04744e9846328e60b7c0bf821d074617c45268b4126b22d4210ec2df13fe11a43058227058e087482a80e320bd03f61178bbb0b520af44e98045a7421db43b78c1d07462cda009cbbb057a003c00985a90b5e0474015d57301f9004e295875f0eb645ccad0852f268a004c796812d008a00ac27684fd1b060b82015c045025a3cb411b875f0eb6047405289d308d208bc0ec91570df21c043a281c10e6a0094a1e813b1f8e00ac17282c71d910b96a09867120563acc2ee876327420e8c5bb4045825a3cb43af875b0e9a0114170822f2c8104b600784e6808b1c042764013a6d616a400b8013002a04b4172852f007e0112172d36b0b52005c0098015025a0474024804f014e139c851870105bb1d1416dc7350245011600c804d0096011405384e70e02274c0e042d98b5e428a16ac21313d50b4e0e982592b664a94ad0406faaf60aea035c06b00dd0b460f0961c83871c7c0e1883323310b3e74590fb04fe4412159c25704990a9611b82ce849b074c15240dd846e074c06e4249ab960aea0c5c0ef0565053e0a7818b0285053e2fc924b2a2e062c3f3825725521aa413b828b0756053c12682590492009a06ec0dd05850b3e9758258859b061c13893c48597441c7d9857b22050b1e0ae85bf28390ac61588f808587128412c42c1a1da08b613f90ee839f31ec29540dd81ba1284975417d87ea08b208ed299299a08dc27f856726e60b049bf8dd12ae60b0c08e9587253a45a40e7817d1e850b0e94c929d0ace27ba0bec263046e05f201bcf0711a6038c01b42c18ace58cc00782bd8b5245d2037c06f04b10aee13385ec856f074c12c946122e509561138028849b093412a8258856713cc28e42b19c3609fc7c142af826e02e495942ab8ede289a154c4c9033d0236335808d0e6201ca153d511006207860f081e2854b08dc0d6421b8ede01a2046c2a3011a09f407f821a854704640468c9504fa03fc66f426b955a13ba08cc6ef011a046413584e70876129214ec1d3046e14b214bc27d01fe2de2046c08d04fa09bc0cacceb0ede30ba046c08d04fa03fc0ca428fa6e2038c7da428784ae12c203bc47f00ed0a0623d807684ff11ac03b405980b201da02dc05b00ed09f633b807684f711dc03b427588ce01da139c55900ed09c62ad807684df19fc03b426b8cf201da133c5790bb109962bc851084c715e42ea42618af248820b9c57902e5097e2bc87fa82eb15e40ba40e78b32039a12dc59b01cd09662ce80e684af126c073416b82d6039a12ac49d01cd094e2c580e6849f1724073416982d2039a126c50d01cd092628780e6848b169c07342378b46039a111c5a101cd08463a880e683f300bc6d4403b8d5e00ea0f9c02f050106d601781b483bb00bc97f41cd801e33c208fd4e5023d06ce017965681cb1cb407240e98ae603a2083c107299d06c601784ce835700bc2ef41a7805e58b20c8c02f2801063e017826e831300bc1394181805e09d202ac41700a905f62eb928d0ba9027e017891a80a3014404f4171805e05f20b1c02f296103869fd80e0829b00bc9c2414b8ea60a1a09ec02f2ac904b62d78162822700bc0c84107860e053207ac2ed0da503ce017866c81e300bc8e040c1805e59b2041c083294902de041821080c715cc9ca403783ba00dc79182a31e5d00de0c790b2801747cc0838223255a002c37a870122ce497c00b8013003200fc01b806329e63d9c6608569214655e2031d1f3020e029411192ad00161bd4380925f22ce005c01b824100ee003c02b80b7005e03040318077001e155c9fc810b09be044a060c45101e240942ab810b06260302078c451005e5014863812d205103060178a41150608cc12f8007073e28ca05bc00f020e0294111800b0dea1c048f992ad24be459c00b8037016e137c12080770cd6015c01780c101e6044c07a926f073e04f40788a77046e099a09ec76f1935044e5428c99041e0c4c5859026818300bc083822300161bd438091f3255a497c8b38017006e0904031800f020e0294111800b0dea1c048f992ad24be459c00b8037016e137c1208113032a04f40608a8a827b00bc03b91f3027a08cc0039363073e0c4c2208be70852402209ecb7d0ede2ce2089c107014a088c0059167002e090403b800f085a03c4060815c81e3497c33580570226470c43a87cf027a01a40788a42827b49bc0d5812d873e291a089c02f046604cc00340b7a2ce005c1208077016e00bc060815d00d203d42ad8cad16be0f9c54440f5805e321454083e716a50306099926e816f497c01780638266084201bc24100ee19ac00780570aa61d0c2ba856f0aee00bc003803702ba3f54119824716a62d8421690c4806f00bc00380371faa11440d84037801e1bbc0c48c6f273610b41dd400b805e088c083800b2ac61be406781b3029649747cf401188a201da005c0cf020e088c0b880110e9a04fc8f987450e22) (ReplayFast.packedGroup 6 0x9f407f8ce713a63382144c23703a60acc00d828b0aea0a7429580fb054a12d469b413d8406477c16b40d78e620fcc017866b0e7e001c09e8b2514ae035c0f041efa8b60a2470e41ed8aa607b4335874303de328c13f8fde851715d411b81d300d6024406ec23703a614ac21c95b326d60a7435e800f29fe0864341825701ba2da414591712bfa3e2212bc3cb2251006e11b81d30036003c01683230aea0a7429591f30aea00bc0948256859704746c542579ce236f4865826302d7038c863401b846e074c2ba852b23e60acc2ba823703a614ac00d829d023a095c63d8d3708320a9412c8a7102d6587215ed0611c9e038c82b42578596095c15e42cb842e089c0cc8575046e074c295801b023a093415282591b1605ac165802d064609ec71f80e320510b2e08e84df0bad0af62ba94488567074ca61427b844e06640168323205909e6b50800f119e2eb4375426b8eea09a68ba800f19a603fc8ba800f19a6085c9d0826904d6109c0848c770b5e15d45dd89d30a562ddc66b84f1227d09ae134811d196a085c9d09175001e334c2ba8bbb13a62ddc66b837f10de00441198879291909a610b93a115ce45d40078cd327f202e413482130712287c54c8c772cf221cc43a88430fe244d41a58b770e121cd41ce930b0a3109a68ba800f19a64fe405c8217274246840078cd31846060c0d98cd705323362131c013023a2f04aaf423d8ae216dc2df824d056651220fac483228e095a0f0c1e12741051e8aa811d028e5a6c2b881f50d12457c63d81c083eb16a4af886af2a621d840fa91d316d20a541ea41478b5215c408e814700de0bdc09f829c837b1dbc0de41e1823a07842d485710bca08f412dc1c9057508f608e85a903c2179417b8571046b04a414e41e1823a0784b0f422f8aea004c08e94f322e604ec03781d282b704ec0ad422d8216325c0d7c117017a2d7410b8aef0066329c00789a9035e326a10fc2231b55085e1cf8000837f4adc2b58223049e0f820d7c3a3194105ce94a929e8223118c0884171805e02e41c240b5816a4fe206dce1b1f06036c7c3401989a2059c0b9810104ae385a00ac015003205bc22f81679dc223a413f8dfc822340e481b827f1c8103f6392872702b903e62df85bb1411026ea2184e680ef12dc61c918a80ab03f40b3404b8df6121a001c1692a550006000802f009601dc01f809b12363a0c07c8731022247fc11e8003269a0ce41b180550e8e43b4327822c822303e446b809b00ee00fc0258007284204f207cc09b00ee00fc741804b0486001c08890ed04f603e2088c077013604448b490ee8223012c1218007013601dc01f8e8301b603e687a8d450279012e025809b807a0fca025c03d01f208bc02580b1015601dc088809b21e215bc79984ef00ee00fc741800f0d92118c877827f21da110cae68151096a05bc12d409b807e044407c917d0162154c04d40f980ee044407c90f324de3cca07ccd250e3e012c12280ab022216dc0d680e7035e16dc8d78d250e261c7c2b78ded0aa1012e05880770222098c0b881bf01f243cc025926f0339012e0df8111000e4fdc02541bf815604440d7c8d709dd067611982c682e349bc058811104c601dc13490f301f30fcc9638337079222348ee80f92b0d02be65d8ce919ca2ea46764077800201dc9a6803f033a01dc007803d005e295c0df80af064645c410b821f1bc606bc2098170837f044401e83d9045e2ebc01f8271033a00bc0df823103fa374c9fb8243048206bc1e880ab002e28ec045801e837f00bc00392d104a215bcb358463218d067603b81bf1bc60fac4438ca5033906fe03b800f007a00bc1918a3b00f639c20cec077001e04442734077807a044403b8a5702eb235c8ba4077a4de00f45928111045e2c7439583d904e618c4b3585f101fe2ebc05c84f30a322104438882510f6184c03b824b291905565a08319170904b63b490cc82230444000803d005e4adc58e822f0aee454c5d78731026e59ac2319104824b04940968e9501be446a096c27504fe3a5a092d1171d26038c88a4111a56e00fc8a987310aee000401e83f3005e027e74190f101c6037c8778bc121d901ee18a831303ad012e9378279007a012c07c8175045e00fc04f800107e601ec04180612556500c17d80250e620994001407b88d200f400082c5163a0f6401785b91f6e0554a06404b84f200fc01e800106ce0d8c3af83cf0e3e1c4c19d926f22a635c40258469022201ec58e83d9005e16e42484111a626048a03dc03f000200f41f98061805e3a0c81a825d2185012e0738bfb1ac500fe1cf800b019e497402f803f06c61c4c8a98a12807b0e7c01e812500f60f243a981110e8e12dc2129189066e0f241cf835f258e012c01e91dd00f6375c0009559112e07dc03094f511b202ac185823504d5044601e84c7098a06fa01ec07b073e462419b83c9073e0d7c963804b00f61d4c00084e721ca003c3649407007a571c088819c824f04b42214125873e01ec7528337024a1cc423141258ea6580a07ed5bd04fe0b2a03dc07b0e8604ac963407b80020e7c03d4095a9ce21fc27340938d0a49ec23140879ce2037c862407ba8a24b1c0938125235e024a01ec33707920d7c000803d00f5004e04387450e22004c04387450e6a08bc15e800f044e16a4398875b2b8a16bc00590e528d2))) (q (ReplayFast.packedGroup 6 0xac0a3807d13a6118c06387490e22131425a808f035a035c1598e8d01c6441a06bc07d13a61d340a38463018e13143a4871102d214b407684c9084e1cd40078001020e4fdc113904f01ad041e034891b1b4a49ac0838345003e027c52183dd151d05a63a4873513a6003c00095db1dd609046d2407da2ee00d60a3846309ce031c24384b5099205bc01a816902ba09f40bb86890c3201f43518c430d8a442c0718e9082ef443479d9109053e3a3a0b7c0c708760a8c344910901c63a3a0b4c035191209c46594147a2ee45d40a381678e021d320a3d1750e921cd400592d127ee0302091d2d124ba02da064d5310022032465e41158ed630c2069c5b70b7e088c2f640cf8392588205fc0bf218a10047ef40cb8026047485d40c98d8a32ea063c0c71d0e037c87b40c784ea038c742409b81961d24b08925d1b5901ee93d90ab00021184011884f2ccd01de0de94db15a500f6067801c806b04dc9fc4021871e0b44170809b03e1007600e811d015200845dd8122803b00740078eeb004a00d422f80d300f600f42728077079a008400b81150192031c0b39472818f0074069807b007a051c01a800f00ee05dc3a483cb044e02ac1db80c7269e0e7412140c780f601dc00e8025006a117c0078eeb079600f4069814709ca05dc11380d50ea647ac0b480c7045905a6113893b020101de00e8147004a003c37d80c901a6139406a807b007a1d4c05480ab0042005c3b081d900ee521ca3882950536561c0bb8253040501de9ba8aac803b051c01a8689028e01ec012803501a602a4010801d002e36bc03b80c902de18b43ad82a709ce3d7c0d195ab02d20aec39985451ed1068e03b8017003a00846d7816f0c5a1d6c01a807b028e0a9c2738f5f0eba068c0128017290e51c40a587330e6a46ba0b7c07b028e005c00e80211b5e188404a91750346009400b801d00f6516c0fb80210152265c7af81470ea6034c90b86932b0e463c53881bf02dd068e8aa8aac82ef02a4399873502df1cfc9f8407780ee525a0a3c02101521d1439982da80f701ec0a380a900420b720a3d47900f74dd403d409b84fe069203dc09b001e085c8ba8035001e02ac37580a901a6009403d811d00263d7c15d84e103a605dc7a98147058501ee00780a901560fc4012803508be0354270968b292e04945d78a3b02de061c03d82d082df068c58c8b508137085c012803508be1a2427280ab048602a41f892810042026c0b7825f048a4f441138f531dd6049406a83d9175e031e1388fb4813700840548123004a00d422f80d3023a49ec77580c924fe0b2a01ac03513a601de2709174806b031c01a875d131a1a0c4e98025003a005c03b945b03de0efc14a86c080ef00d43ad89d309ce3d7c03b809b006101de4c68683004a005c2238077019203540638125006a1d6c3aa801d0042416c39880d3067e47ac101918f045214ac14482d705a238b40808401088101de01a875d0eb61d544c68683003a008400b905b13a61cc4055802508ba4f6406a80c909ce3d7c2a185492a8a093c19f8229112201dc35540c78e620df43a44035806a026e4c6839d0d06274c8bc4035818e009401a854708b900d64c68683015200d4775811d0026587201ac0c701520354064809b09fa00d4abc409b81920354063898d0d0602ac556812501362c9451d820f006e0964080d4b51f6a038c13a8e44806f07f48ff803681372ab438f8683003a008400b905b13a602a40558025007a089c172944703fa501c90b95a90ebe04043498f5f01350b9605586492aae1ba2170c27501be39da168ce7521b6038c86e40c7804202a40918025002e0074010905b0e622ab4940872128b6463c10191eb131a1a0c08e8eeb018e049406a80c91dee52d47da8a3b01c6234a063c11d004a005c00e802120b61cc455692810e42516c8c78203215a263434189d301a602a405582d12cfa05bc08a80c7064645d48ad93ef05c224641628f1f03bd0b860cc84411336245c52342d193a6152c6c0917485972ab409280c9058a04a40b342b38b7216fc13440e18c460382153c6b70d761a22145c00f22e90a265d780b9164909be05c81870ede31f212cc217044d095e33d8ce0846f32dc2dd8cac8433188caed41cf8026074c0e7829c81234adc8ba40818aea004c1e586bd087a523c04880170432095a039c0730102006c103c2070b5215c4344811d042e341403782bb1b8605b407480b1054e53ac30d81f71f1d081e2d4857103870474168408180363f6c134815b0101057e137827d19d5056e08e85710b52457c3a68df7027601ba040c11d042e006c7ed82690ae216a48af874d05b204ec037961b005a06640b240738e6201ccb058683023a085c0408199044e00b4191827b02b638fc07180df02be40a20adc02f2046004c18840818ea6006c1e5808122e9012600983cb19021d4ca57811d0a5a14cc38f85030a0a33c42238049040e06a40e191af2c320a14249408180261cc408e88e5295e056c037401b842208dc0e9806b0566006c1458575053a14ac9b5821701f60b2c14483cb271a020417087310c024f740f292b90cca10d420a824d04b2052c7968d6d05ad0b860e982b300360a2c11b857526d60a7407d8289079608449c68081042e14ac34494af0e9a31ec09f84d5287a46d44854081810223cc34442d984de) (q (ReplayFast.packedGroup 6 0x1c1768019002a04445ed86890e02118c01c804700560684746402b802a00640038bdb0d121bec37a870105da044408980391b4a49ac2318047036a014c118876901ea00aa029c007001a15d4176800103320b5c07b81170d4e3a2405c868d19c9011e00382ed04fe09748634039800e0bb4742825d2189006609a800c802b0a2c01c800d0aea001c17680012bb6089ca1e846124be2f6c344844d025604c438082b103da01c400b8015067a0f2cb498054802b00e4003800d000250f492f85752bb60bb42308bdb0d1204ac158813103da01c402380170e02046c22682270032014c00a8a7e8033005c00382ed001a04ac1588bdb0d121c04098811b0aea1cd40008387047e49ac01590e5010a568c00c8fd913ae277a02ac0170002014c02a4071801a001c000943d0e6a264c92f82ed12364fec1138575031a46ac62d82651fca01c48fc84e922c201564dc8fd90eda02d201cc00d0aea001c39a82ed0002182caed8227287a4fec230925f12362f6c344844d023604ac09880550e3e099401c8c5b1fca01c48fc84e9028645843fe801928e501c60008227209e0f2c12984b8807300342ba80010c164feca1e805504ca001c176813102562f6c3448227008e00e4827806d04a63b74a394039808e005c006860b000e0004a1e925f0aea576c23081310256046c5ed86890e0211341138071002e0034098812b000e046c5ed860b0d121c042ba873500710156006860b000e0004a1e87351326497c2ba95db05da1184098812b02362f6c3448701089a246c113918f031a011c02a80830073371411f926b21ca0214ad180190072277a041c0070c160004113943d05da003439a899324be246c5ed85752bb61a24380818d008e01548c781310256046c226807180a60054a394039800e0bb401c80bf017227d202ac735067a2bd46ae4053808e000411380070e6a0f4c04289cd051a055c4aa403581f2283a003c02f0106235c006856f013204d4b4d8131025615dc2ba8087001e0004003803500aa014c036824527a2089c0388da480ab00342a980011c360ac406d824b04a208643808fa2806b020c46b800d0ade026400391af026204ac09a85770aea021c007846900aa067c0298f85033a00d202ac0f700aa132409340878a82118a041c00d00fb15dc8ba4073848a4f42038c6f707e6020a01ac00d0aa600041168297274205c401a4053800e49bc006800100e601c411680c5052e02e402990ff2bb63852039c00d0aa600043358071045a031403993a1017203bc1bf95691386272c42480110e4e14e2039cab301de2722038c233030a082a01ac03516e205cc656403584da460c0f4402b85823a0a006c03524f600bc006802a806b00d4922874c801b021c01a874d248a00bc8bb927b08c642ac039807d001a00440e5800f0016137c272807102a2070c221407d805e01f4865400d801a49ec10d4073806a1d3492287490e2200bc8bb927b08c642ac00080730122431c546800f0016089c0834091805e45dc93d8463220e1d2438890ab001a034c2df85e9235e039a043c5e50bc20bfa013d25d075a47d46c78041007a009a01ad0ab005e00d2041c0070106103452b4035a2ee49ec01a924d0016021c015874d0d121af404d82f724be029a043c9cf1ad21d243a6870f0ca61a2203dd25d008200f41154035a2ee01ec93d800108c601c43a68035001e1c043a4802b09ca1c4426f8151088633c40dc8da4806b45dc3a6927b08c601c403d800d006a1a2431187490e22021c7fa9581240e05b4ad9809f16362c7409b80f0810f45dc93d846300e21d3434486231b4a01ee8bb90ab24f60262039d24d16da01c606382ce801b49ec00082df001a370403881470e9a42ac3a4873102ce500c7fa832322e21a249038463050643c48878b0f14ae01cc0a0400d80e2000416f917724f601ec3a690ab0e92500c386870f000e1c046a280d52b020d64191868905fa456c925816d059204e402f800d010604dc58e407ba4f645dc038800104d209cc138815d15f2322c5dd940303f62d9a038d17700020b7c0388c3100f6003c6758319219601f486392ad02d101f613a80e3218a47cc738407b8e9a19ac0008071161e30c416f868919c249ec3a4802b0e221c34389873516fe56ec674807b06262a8c9e9829302820fcc52b917323e6027a03dc74d0d121d240388ce10cd60004587873516fe024c98d87ed0f9a084c16f90cb02d60602038c0710e9901e634e8b2a80e301c403e80790156000416f86890122048c6d28623010e031c590802d1bda098c5f1807a80e3000416f807d0126002c37a807080fb01e4055800105be01f4007927b01261d24015873509be09049fb8cf1002e017c06380c080fb01e4184926b00020b7c8558241004a02dc868868900fa117c95b80c9218d02de03c8307215609040129281005a0d1493d800105be1a2401585fd0506573a03ec00105be43448658689005609a4a9880b680f301f403c40b7823a09c45d8407980f2024600082df000e08cc005925f016e02448558b6702aa004409b90c704c6003203cc96708624b446d2800105be001c119807101ae01e40b4d169010d035e000800f24f60e2a03cd0ab02a901c6003807900e218e49a8407da156090a015c07d142600aa03ec00b0057051c03e800f13a61d2439a8463018e) (ReplayFast.packedGroup 6 0x40098def007e089c0f282bf275d000602c80370016008410b86310d12015c02d866b0d86013caed803904a21c04000404f8d8618c401b80590016008434486ad011200fe02b805b0e020a3a01cc05727ee089c4c980f707e60494144909701c64262010c63100b21b0c02880370041002e361863100a2016401b800b0043198c00ec76f1dfd002e00e803700b2014436886cb0c62008401c800b0d1100e6104800f170247cc32e4021803a082401b805900a21b443658021001e2cfc5c08d17042e2ad41068a4b1da20fcc59483db01f1008600e803700a21b440108b7b0426085c5884021803a082401b80510c621b0c01c8b39042e291c5b4802104820fcc59180f880730074104803700a2084c01c8217148d00e631886c316d2008412083f3042e01dc07c401d803a085c36186310d961b440288059006e00fc9fb805b0082003c11380391dfe2dec588804f00f6109c10c81cd0306004cb0d8b2680f718c474f810901722d3c5ad811d00265124b4d87fd1add013e5bd89930c624fdc115804f1d3e042405c8b4f272a2d6a01cc00f27f6264c113863127ee020c02d86c30e9e2da407b809101420fcc0928e9f00720a22020c03f00b619ac59f86891702186c311953104ee04840fb809f000208841898a4a807f016c01f925d00f6010422680ab007a003c30d8b3f1702526c13b809e803b00dc02c80510da21b2c041805b0c6200743448b811a2e19748f980d8803b002c0078631114a392c06c8e47229209041218093002209d400b8201003a02c47228d07064a04745b240f99d2a18e472c40d99c7618e472340598ede0162062c227148e0af204fc209156a089404f848e814b004489d40598c620164a3d846280b30144365807100b209f4028947b001e042c3928069002204dc89d810b026e00dc2bb8b39166e02e4423405980a21b2c318811d00e2118c02c4071806e2cfa02cc11d00d2004413e8575227609cc00980510c621d1438887350a5a3bfc59b80590572078a028c2170ede01443658ad10da22c44361805d801e2b2c05986ad11c20da4392863101b201745178b6901ee09041f981bd157242540d3805b0ff2424443d948d01c6029472c405d8166003c1b4863105420644a93820f044e004413f80e300ba01a402d811d201e4134775824080a31dbc028913f01f2016c028832d09e2031408580130a5a14ac0768427021a21d43f88070818b03e402884f300d2031431c80e710d60404086c66b26f103162f880b90cd6183c4398875104e210c3f880c50a2a0a02083ceb9019103e611980f88203047405c810a81f31dbc028832d01f2042c157947b00d103e602880b30be20cb4392811d00d2004431f887d0f020182028c1b10da21b5436586d70d861dbc3188051001e30cc5359531007609dc0dd8b99074a4a5c072405186920da41198631185224dc6138a6516d2090407b8b93164a069c3fa91e70ffe014207bc6ad0e9e368c1e5828d00421c6c38e870f195e145a028ca65184e0da419680710192082401083f317262c9496d805501161db47e680511cb10086736930f1b460a34903871d1de900060108000805f00bc0a740f5805e1362078c02f02fd03a61c0800081cf00bc24f40df89aa0002004c02f0011036e017838881af0c4400040d5805e1df2069c531000103260179134818f00bc32640c5805e400a060c02f2ac102fe0178fa2817700bca5540b7805e079a05ac02f109902861aa8000813f00bc57b409b805e44c2049c1ff000102466c18000811704cc000408782520002042c1450001020e39f800080e300bc1a64063805e0d4a030c02f06e9016e3a1800080b304ec0004055825e0002029c00f243100ce0198ca68073004c2994037873a0002015c76f05a9007e2bb81c0802b000419185750026005400f866b005600dc299813f0072008201bc0010056007c2ba8013023a0e7410b8ba5006e370c30f84392a5a014c08f91f3008e5a6c09d8761053a081c1ea4053992a00da023c5750026047403784eb03a601ac01e91d2806f085c0cd801f042e2e9400a803700731dac0164037800200ac2ba8013064640b481480e3062238fa015c11d1b16000400f8575073a04744e884a30e7e004c0a9852a803f000400f85750469007e00080150aea004c10b801f22be130c0ad813f0e221cc4113852b04c6046425582bc803f007c8bd8014803f1dc400a4019800204741ce91ae802b005408f9174802b3f6c00a801f003203fc7c68c28803f000410b81e103be0e7400a8b3f11021fb441a8c2113e22fb4259822e80330004017821703c2077c1ce8015167e22043f391bf184230dc4a1811d00d208342ba832300c608f408684e1002e022c02f8019044e5244add84d9074630cc21386b108ba04046178291006d00662ba80e903ea09e200ac001073a065c0ef8313042e0784106857511021dbc3f68a2b19b61e648e48c83001a3e3416c400d805e22043f687cd062608343b7832d042e07cc8a28ceb02f209ec67380df09b1001e3b79626800300342bb8175001a15bc1458019000e0bb400684632d2e2f6c00a85750d121bd4380802b024e3bac25484c903423694089926b047e513c5e492c1003e0b8c030803900b601640008efd017640fa000c00705da00040cc825d025900e600382ed000239040508e8c8057)))) (q (q (ReplayFast.packedGroup 6 0x51ec0bc816d167e27c407e8c2f004203bc1d7402b81a2001a012c731098645d2001c003005a0064012876b185209f4617817922e9009607f800280331dbc0164003842e000c90c4017842e4862001c041005a00dc001876b0041000e02083d7007a45d426187130e62546c01b801902da0f2c9a58e1d01be0a140018017004a508448540258aee02146ba8795014e17b200bc1c509861c34398951b0aee00dc1338223236a583400b40039b02000c0b082668033010401e917509861cc42bb80370646010c00b80851e92030caff8018802f004c4858241002e009422581c0803300f48ba804109861cc401b8f490032558c019401980260c8c2618731003200ac0d7404380260c8c10b84c30e1a1cc42bb802d006e011c0428f4909c2017c0248043045901261e69290808f546c48580e9018a0af41ee844080870c8c2618731006e3d24270805f002e090400c802b81de3dec7b982471efd00660168037042e00ac00c81492025010601e917509861cc42bb8037008616ac02383f3155a0c14b0d8041010a17b49268e5f05ea077a023c4c30e1e1c34398802d208e011c10989850096005401594f701de3d247c54043807a45d4261870f0e62010c9ad8049208e084c02594f7212a091c86c8ff522e2033489682f9239e02b2025c03703fa558c8e780ad2259012610b84c30e62546c2bb803707e62ab418283cb008202147a480490bda092472f806d1afd01263ad85ad03a9011e191904721b2084c11c404389861cc419180370116010201ed17509861c3c3988577006e56d4315832323e600f4020cae1132100f68ba84c30e624fd4372870f2b6a00ce01681df0eca0834833402d842e48648ba8041007a085ca8d84c30e6200cc191802d044e06648188043008e012c1b782568067004c01984c30e62546c020803d009636d401e80412a36130c398804b0092258c19682130cf656ec057404b997a33ac67384f3227d012600984c30e62546c020803d065a06bc02480c101de1fb4438804b009a32f4675870b19cd0136398832d1b6a1dcc0798c3080971c142798cb7118e32f2024ca21145603cc5134041802600f403e80410d7a45d4a8d84c302f2379c386870f04120a0cab781af084e03243f687ef0f9a210c024804b009a08cc0c7831900d2062c4f9404d82ba062c51340498fde210c0248773009732f40c58a2a809330dc33a8c30808f004c653867519410106020917480872a9c33a8aa2808305e40af917502f200f401f877303be0dbc618403f986e33ac75d8aa6807b00dcb2e4035826e0292018c76f1455008ea8d802300d1008601081d68047546c6354021a866294a00dc0ff02e100664cd81648023283451280112d49005611680138096016c00980151e9200c40328532802b016c009803d042e006c08e801513a6413c1318023003200840e9852b009e006c12682871a6d008610b822700b6274c234819b043a0acc1638069046e1dbc034803716ce3df45474019802a006c0118d5b042e016c009803d209e089c4e98263006e047414e8533003211a40cd821d05660b1c010961d013202a49e588b90069008602d89d3006e45f412191bb0dea008414780d88047005426f805b006e032c02d8013007a04740f1802304b6073a011c1e3023a008c067401580b6004c01e821700360054b0d805522ea011ca1e805b002600f401b8689042e00540db801b009204141e58c810c020154b0d80830ea6047403781e3236a3cb415b814b05ad00f600d8753001e00549bb808080731dc459b40318aea004c7a480430a6600f46b34007800e173200dc03700350086728905901c6418a00dc0550aea006c3a2873104c6004c388852b0042176c1f9811d009e02340188b1d2cd609cc89d40318206449a00dc0210036047402081e8803700c40418013023a085c01085db163a09cc01c821103a601ac14e95711e920384b2291eb009e008485285bd003500e6010811d163a09cc2dc85db08d200c480080871f2a004c8d7961d1f7e02a40bd82c5055213a2018c083002600842ed83f3023a14ac29987170e3e074c7a4846900622c7413985b91d5e44cc13f9603227100c6b018124804300841ec8055010e00c2010c0390042014201cc3f300a215c40188039007e3d24046804d1d36449c071911e806315c42d480310bd9014608e80512d1e01a2028c041009715d4025404f8bae08ec047404b80261d1438880870a5901061f9811d00b6020c00980410a5614cc38b871f2c0600fa020c041009604746c5805b0026020c10b83f301ae2074ab88761009e074c035829d2986591407d83d5054a03740ac404f88d20acc74c912501c64472020c5a90ae200842f68041009e0134018c03127d101362b883f30b52103c041821700ae148c02695710bda038408f858700a1015e00784df03d5014608f85a901a603ec08e82170ae2011c00a8dc305a606dc15d91b11fea04f2027c08722bd01062b883f3007236c401fcf49024900e62b8811d1b1611742819172804315c4065401d81fe1dbc56695bb1859002e4d48452800b26a49d082050ede2c5459e80ff03650006010800b00ae00dc02c805b00a21b4436586310d8600040078b811a2e17e43578217008226ec147400180a200dc318801d00b218c401b800b00421a24002808300b61b0c35682170112) (q (ReplayFast.packedGroup 6 0x6459d93d301ea299a011c9a90033004c08580b9000200444f680ff01b500262738013003e042c05c80010022008c60e8be513a60a642a98c1f001200944f4801909124f12012c0130052042a004c013183e0154498810b0022298c10a809b016a20fc076800913d201b48d04023a926007c012801302160044011802981de028a011c013021602e401182990052006424540298026042c1668841106a4ff499e4025803e09540084023800242da010c013003e042c05c8001002219ac3428be9042600a406d8c15044e00644f6401f9856000461280071352503a00bc03702f9000601b801f0002009400b8021167208cc31883d300461ae404b849527a6504a010c01f00020f4c0128631001e1af40688021006e025c0208b3e804300dc00f800101a200840be93768043009400f8001004216b401c4021801e034435e83d30c620da41198097007d0006000802100220094017800f04661dac009810b006a27c2017c0130002003c001866b003e1af401082330e5a00940858631002227cc4a395e1186e03040b187ed0fde30d441a887b108600ec0198b9b0d8600bc4678bef0906061c25640018026005c01280110042042c4f580ef01821fb443d87ef1086004c0858c2b000208cc396827d00650086012801700420094007803700e21dac5a0402d806e26fa012c03d004a00b43b7800f1d6d00f600f8037005a003c35e863107a6034404b803d008308cc01fc4950506139a01ec773005a00dc3b7800f170900b63b7803d006e009400f8017144200b44b1801927a6137c13084a2807b005ca09402d802e589a012c02d002200dc3b981970026009411640358182039c3f340338c7a1904382851b04ea1472016c013045a004400b800f0ede00dc5be8025865a1cb411980c10fce1fcc030401f803e00440128033006e00b401a89bf06de27c201ac033004a000c33580111d7600b400f80370ede272a016c013002200cc106822d01de018c3f687cd006e0094001866b005a0c4c8a2876f013900b60098011006608b401b8025006a00b45a04035841a03bc03187ed10f6000c335872500021dac59f832d046656fc0a686410e0a09fc06a403383be009600b800f238e004c00f8037002e003c116801104fa0094392800100660c4c59c89eb04662204adf80ef0fda1fbc382887b1086035428d82750c8100ce13e8037001e005c0088033167208cc440922f03b900ce0088017006e09f43b78025801e30ac75d8b7c803f00dc01281df003e0044012965d005b000c335863106de00fa012c01f002e00440078a9f18562df4119827d1a65007e3b7801f004a003c01b9122804b005c00f8021806e2ce200fc001002e18c4008836904661dbc00f83df004229941138b9308820dbc0e88c29202a504c37994e68043004400b801f00021dbc1b4800f000619ac01295bf06de17d40108c330d5e0252012c00f03bd007e3b7876b01ca1fd48f3888114ca003c5354017802a00dc008802501de007c00b89cb0ede26fa00bc01f0022005c5a0802d021e01e2016c01f002e2d0401680110c162d4434e8b2b0eea1d4c15693d304a9005e009802d0022084c338801f0c1618c40008033002e10bc3b780b7008a2c54a7384430df61bcc89b40178066007c00b4033805a18c426f8044805b007c01680710ede009a016c01f0ed65972015c0371681009e01b8b84804b00440338011042621d43f88062803f007c00840238d12000a00fc0b9016617c41098106802f1dbc5974011802248b400b800f01d5005ea359219006e004c01280230d72007c57780b9002e2c3c07f860b00222adc119802710d621d43f987cf2a4a062455e830f0796413c06f81c71a56396a013c013003e005c58785f115de02e407f860e804b004c00b801f161e17c457780b901fe183c0098017003e2c3c01b8ab70e5a08cc01185f115de02e407f801110d621cc3f988771086549431f8abd01c6413c9e282232741008e00f8017006e03c200fc76f0021005e4e98577274100460298ad31596005c90c8299159a00040118011006e2aa437a805c80232b2c14c8acd0ce217c4012801f108221ec00840258026042c3a2873300d2118c01a40238026042c21793a51581005e90c801315962c4407f810b01724c544398843003e274c5668acf002d007e009810b0aa6469c2b7806880330844039401780262b2c07f810b01724c5443588770be6004699180371551000e016876b042e4864009802d017a0044016802500060064016876f1842546c26180690e6213cc89f8c2e80231db40164003a2ea00440158003042e47d4113802d006e05e49fb80170eb61d7435786250dca007c0428f49018606a43b78bed13e229ac6178075000229e200bc013006e000c10b822702f24fdc261870f00560c8c0168627084e008c00b822d09e61dbc009822d15a203544f84017806e539c8f983f3004239ca008c2170006089c19180370d7600448ba857729ce05e41f9802127ee009c7394011a2ea004c00182172ace08b41138323006e15dca8d817908c64fdc0138011131e03bc00b402b804a00b200cc02d003200963b780708033009400b802b003230a401b8003041203243f387f3003230bc0728021005a00045f687ed11061af401d8c33120a087c8ba402b802e004c015822d005a00dc00391750ede) (ReplayFast.packedGroup 4 0x2c137801e801700045bc800b16f9007e002800100220cb401080c6802f005ca0984df003d00862a989d30325007e00b8005003e1dbc673401f8ee6001200bc017000619ac0088005002a02e406d801d8ee600c200bc00509be005a00cc9d30aee001400bc76f04d5002605c80ff01b65092002c0130022042c00f8009002e006400e8003000a02e407f80db28e900160098009003e043c00c8011002e007400182990426042c05c80ff016e2e6c5cb95bb006e001200ec0130426042c33586850172036c4f8810f016e2e6200cc01700120004617800118621db426f8c1c802f004c00f810b0172004400f80090dde000c33582130c2e21d43f88055002e004c109810b2636018c07680ef233e00b200bc0130dde015400f80030cd60044109861710ea1fc43f181ab001212a40858323044e018c0778017149e043c4d0401780261bbc001810b062a0ad405f8fc304e2076a004c013003e002437780030cd6042c05c80110426185c43a87f10ed64c6c01540098026007c08580110172002400b800317da19ac02a821301b6028c05b967913e203b45cc88750b5a01c41e687f1017606a4275807f14d5005e00f8023003e005c0108001006e36044d48b3b0572007461840178026042c05c80010022154c09b89d300d251ec01b80170cd6))) (q (ReplayFast.packedGroup 2 0x2e0048011000a000401b800b19c22dfc05c832d254e084c07f81f90fda03d4674887115461d3cb3c898518fd002e3b7800480130044002800b002a002400b80010555004e0098ca08013002c002801b00121a1400e40098e62004426180088037004400bc0ef0035002e009822d002e001401b8a7f000e) (q (ReplayFast.packedGroup 1 0x160058019000e002400880050026000c02d866b0ede1dcc8ba896303be00340134013800619ac3b7877315fa56ec013400b800a0004005876f0025) (ReplayFast.packedGroup 0 0x2170002001400780030d060654002800f00061a0c00087730229)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40544 : (runProg 6 (evenMask 217) (s40544,get4 s40544 0) p40544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s40544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7483,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,(R Z5617 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6717,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3805,Z7589,Z288⟩,⟨Z1047,Z5268,Z1047,Z1047⟩,⟨(R Z1844 u40 40),(R Z5749 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2693,Z6838,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z477 76),Z4359,Z7747,(R u76 Z477 76)⟩,⟨(R u71 Z1167 71),(R Z5396 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6000,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2923 104),Z6951,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z663,Z4663,Z663,Z663⟩,⟨Z1376,Z5503,Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),Z6404,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,Z7129,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7510,(R u65 Z31 65)⟩,⟨Z909,(R Z5046 u127 127),Z909,Z909⟩,⟨(R u65 Z1703 65),(R Z5635 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6746,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z315 7),Z3866,Z7616,(R u7 Z315 7)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨(R Z1920 u103 103),(R Z5782 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6859,Z2764,Z2764⟩⟩,⟨⟨(R u75 Z531 75),(R Z4420 u127 127),Z7781,(R u75 Z531 75)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5424,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u122 122),Z6974,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z700,(R Z4924 u96 96),Z700,Z700⟩,⟨Z1447,(R Z5527 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6472,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7300,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7529,(R u65 Z64 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5212,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1758,(R Z5667 u100 100),Z1758,Z1758⟩,⟨Z2638,Z6796,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z342 7),Z4107,Z7676,(R u7 Z342 7)⟩,⟨Z1108,(R Z5341 u96 96),Z1108,Z1108⟩,⟨Z1957,Z5820,Z1957,Z1957⟩,⟨Z2821,Z6890,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z587 76),(R Z4459 u96 96),Z7852,(R u76 Z587 76)⟩,⟨(R u121 Z1277 121),(R (R Z5442 u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2224 75),Z6248,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u124 Z3107 124),Z7009,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4956,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1496,Z5577,Z1496,Z1496⟩,⟨Z2423,Z6556,Z2423,Z2423⟩,⟨Z3470,Z7398,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,Z7562,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z984 20),(R Z5239 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5699 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2661,Z6814,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z422 65),(R Z4264 u96 96),Z7714,(R u65 Z422 65)⟩,⟨Z1128,(R (R Z5362 u100 100) u127 127),Z1128,Z1128⟩,⟨(R u104 Z2071 104),(R Z5856 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2858,Z6924,Z2858,Z2858⟩⟩,⟨⟨Z628,Z4543,Z628,Z628⟩,⟨(R Z1337 u122 122),Z5475,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6320,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z7072,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4980 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1568,(R Z5599 u96 96),Z1568,Z1568⟩,⟨(R u104 Z2482 104),Z6632,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3533,Z7446,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7493,(R u1 Z12 1)⟩,⟨Z864,Z5022,Z864,Z864⟩,⟨(R u64 Z1626 64),(R Z5621 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2556,Z6721,Z2556,Z2556⟩⟩,⟨⟨Z293,Z3821,Z7594,Z293⟩,⟨Z1054,Z5278,Z1054,Z1054⟩,⟨Z1879,Z5758,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u100 100),Z6842,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4371 u96 96),Z7752,(R u76 Z481 76)⟩,⟨(R u71 Z1174 71),Z5400,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6956,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4683,Z679,Z679⟩,⟨Z1385,(R Z5510 u96 96),Z1385,Z1385⟩,⟨Z2326,Z6420,Z2326,Z2326⟩,⟨Z3355,Z7137,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7515,Z35⟩,⟨(R Z913 u84 84),(R Z5053 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1723,(R Z5640 u96 96),Z1723,Z1723⟩,⟨(R Z2608 u122 122),Z6775,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3898,Z7630,(R u71 Z320 71)⟩,⟨Z1088,(R Z5314 u96 96),Z1088,Z1088⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨Z2770,Z6867,Z2770,Z2770⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4431 u96 96),Z7793,(R u76 (R u75 Z575 75) 76)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5428,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2180,Z6100,Z2180,Z2180⟩,⟨(R u57 Z3031 57),Z6980,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z704,Z4931,Z704,Z704⟩,⟨(R (R Z1471 u30 30) u61 61),Z5534,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6492,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7328,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7539,(R u65 Z68 65)⟩,⟨(R u20 Z972 20),Z5217,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1762 u100 100),(R Z5673 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2646,Z6800,Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4191,Z7691,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1113,(R Z5345 u96 96),Z1113,Z1113⟩,⟨(R u104 Z1963 104),Z5829,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2828,Z6894,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z591 76),(R Z4471 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1288,(R (R Z5453 u100 100) u127 127),Z1288,Z1288⟩,⟨Z2232,Z6264,Z2232,Z2232⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7024,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4961,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u126 Z1533 126),(R Z5585 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,Z6572,Z2428,Z2428⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7567,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z988 20),(R Z5243 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1821,(R (R Z5706 u100 100) u127 127),Z1821,Z1821⟩,⟨Z2665,Z6818,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z4292,Z7730,(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z5376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5865 u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6931,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z635,Z4579,Z635,Z635⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z6344,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3231,Z7078,Z3231,Z3231⟩⟩,⟨⟨(R Z808 u96 96),(R Z4984 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1578,(R Z5603 u96 96),Z1578,Z1578⟩,⟨(R u104 Z2495 104),Z6652,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3564,Z7451,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7498,(R u1 Z18 1)⟩,⟨(R u20 Z878 20),Z5029,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u1 Z1672 1),(R Z5626 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6729,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3830,Z7601,Z297⟩,⟨Z1062,Z5287,Z1062,Z1062⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z6847,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z485,Z4387,Z7766,Z485⟩,⟨(R u20 Z1187 20),(R Z5414 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2131,Z6040,Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z6962,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z684,(R Z4707 u127 127),Z684,Z684⟩,⟨Z1395,(R Z5514 u96 96),Z1395,Z1395⟩,⟨Z2334,Z6440,Z2334,Z2334⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,Z7520,(R u1 Z39 1)⟩,⟨Z917,(R Z5196 u100 100),Z917,Z917⟩,⟨Z1734,(R (R Z5646 u96 96) u127 127),Z1734,Z1734⟩,⟨Z2613,Z6783,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),Z4064,Z7634,(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5321,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5798,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6879,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4441 u96 96),Z7801,(R u76 (R u75 Z579 75) 76)⟩,⟨(R u57 Z1245 57),(R Z5433 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2187 u122 122),Z6132,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6986,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4939 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1476,(R Z5558 u127 127),Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z6508,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7354,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3727,Z7544,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R Z5223 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1773,(R Z5683 u100 100),Z1773,Z1773⟩,⟨Z2651,Z6805,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),Z4231,Z7696,(R u71 Z368 71)⟩,⟨Z1118,(R Z5349 u96 96),Z1118,Z1118⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨Z2836,Z6899,Z2836,Z2836⟩⟩,⟨⟨Z603,(R Z4503 u100 100),Z603,Z603⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5463 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z6284,Z2236,Z2236⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7055,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z774,Z4968,Z774,Z774⟩,⟨(R u126 Z1545 126),(R (R Z5590 u96 96) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6592,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3517,Z7421,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3780,Z7580,Z247⟩,⟨(R u20 Z994 20),(R Z5252 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1828,(R Z5731 u127 127),Z1828,Z1828⟩,⟨(R u20 Z2670 20),Z6829,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4311 u127 127),Z7737,(R Z461 u12 12)⟩,⟨(R u7 Z1145 7),Z5382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u64 Z2887 64),Z6937,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z647,Z4633,Z647,Z647⟩,⟨Z1363,Z5488,Z1363,Z1363⟩,⟨(R u124 Z2280 124),Z6360,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7092,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4988 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1600 u96 96),(R Z5608 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2509 57),Z6696,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7457,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7503,(R u65 Z23 65)⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨(R u65 Z1695 65),(R (R Z5631 u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6737,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z305 7),Z3840,Z7608,(R u7 Z305 7)⟩,⟨Z1072,(R Z5297 u127 127),Z1072,Z1072⟩,⟨Z1903,Z5774,Z1903,Z1903⟩,⟨Z2748,Z6853,Z2748,Z2748⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z4404,Z7774,(R u76 (R u75 Z523 75) 76)⟩,⟨(R u20 Z1200 20),Z5420,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6056,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6969,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z692,(R Z4727 u127 127),Z692,Z692⟩,⟨(R u76 Z1423 76),(R Z5518 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2344,Z6456,Z2344,Z2344⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,Z7524,(R u1 Z44 1)⟩,⟨Z956,(R Z5207 u127 127),Z956,Z956⟩,⟨Z1746,(R Z5656 u100 100),Z1746,Z1746⟩,⟨Z2632,Z6791,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4076 u100 100),Z7641,(R u7 Z336 7)⟩,⟨Z1104,(R Z5327 u96 96),Z1104,Z1104⟩,⟨(R u104 Z1953 104),(R Z5810 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2813 126),Z6886,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4451 u96 96),Z7827,(R u76 Z583 76)⟩,⟨(R u121 Z1270 121),(R Z5437 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6168,Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z6994,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4946,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,(R Z5565 u127 127),Z1484,Z1484⟩,⟨Z2402,Z6528,Z2402,Z2402⟩,⟨Z3455,Z7360,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3738,Z7551,(R u20 Z157 20)⟩,⟨(R u20 Z980 20),(R (R Z5235 u96 96) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1791,(R (R Z5692 u100 100) u127 127),Z1791,Z1791⟩,⟨Z2657,Z6809,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z392 1),Z4243,Z7703,(R u1 Z392 1)⟩,⟨Z1124,(R Z5355 u100 100),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z5849 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6920,Z2849,Z2849⟩⟩,⟨⟨Z620,Z4527,Z620,Z620⟩,⟨Z1325,Z5468,Z1325,Z1325⟩,⟨Z2247,Z6300,Z2247,Z2247⟩,⟨(R u126 Z3199 126),Z7061,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4975,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1554,(R (R Z5594 u96 96) u100 100),Z1554,Z1554⟩,⟨(R (R Z2453 u103 103) u127 127),Z6616,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3525,Z7440,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z269,Z3786,Z7585,Z269⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z1838,Z5738,Z1838,Z1838⟩,⟨Z2678,Z6833,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z469 76),Z4331,Z7742,(R u76 Z469 76)⟩,⟨(R u71 Z1158 71),(R Z5389 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2914 104),Z6946,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z652,(R Z4647 u127 127),Z652,Z652⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5001 u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5612 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z6712,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3577,Z7466,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,Z7488,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1615 64),(R Z5618 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3806,Z7590,Z289⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨Z1871,(R Z5751 u127 127),Z1871,Z1871⟩,⟨(R u124 Z2694 124),Z6839,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4367 u127 127),Z7748,(R u76 Z478 76)⟩,⟨(R u71 Z1169 71),Z5397,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6004,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2926 u128 128),Z6952,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4671 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u75 Z1379 75),(R Z5505 u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2321 u61 61),Z6408,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,Z7130,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7512,(R u65 Z32 65)⟩,⟨Z910,Z5047,Z910,Z910⟩,⟨(R u65 Z1704 65),(R (R Z5637 u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z6764,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3868,Z7619,(R u7 Z316 7)⟩,⟨Z1077,(R Z5306 u127 127),Z1077,Z1077⟩,⟨(R Z1921 u103 103),Z5783,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2766,Z6860,Z2766,Z2766⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4423 u96 96) u100 100),Z7783,(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5425,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2171,Z6080,Z2171,Z2171⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨Z701,(R Z4925 u100 100),Z701,Z701⟩,⟨Z1461,(R Z5528 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6480,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,Z7530,(R u65 Z65 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5213,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1759 u100 100),(R Z5668 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,Z6797,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z361 71),Z4111,Z7688,(R u71 Z361 71)⟩,⟨Z1109,(R Z5342 u96 96),Z1109,Z1109⟩,⟨Z1960,(R Z5822 u127 127),Z1960,Z1960⟩,⟨Z2825,Z6891,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z588 76),(R Z4460 u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1279 121),(R Z5447 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6252,Z2226,Z2226⟩,⟨(R u124 Z3117 124),Z7013,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u71 Z745 71),Z4957,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1497,Z5578,Z1497,Z1497⟩,⟨Z2425,Z6560,Z2425,Z2425⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7563,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z985 20),(R Z5240 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5701 u100 100) u127 127),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2662,Z6815,Z2662,Z2662⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4267 u100 100),Z7716,(R u75 (R u65 Z424 65) 75)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨(R u104 Z2072 104),Z5857,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2864,Z6925,Z2864,Z2864⟩⟩,⟨⟨Z629,(R Z4551 u127 127),Z629,Z629⟩,⟨(R Z1338 u122 122),Z5476,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6324,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u64 Z3219 64),Z7073,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4981 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1572,(R Z5600 u96 96),Z1572,Z1572⟩,⟨(R u104 Z2485 104),Z6640,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3534,Z7447,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7494,(R u1 Z15 1)⟩,⟨(R u20 Z866 20),Z5024,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1659,(R Z5622 u96 96),Z1659,Z1659⟩,⟨Z2560,Z6723,Z2560,Z2560⟩⟩,⟨⟨Z294,Z3823,Z7595,Z294⟩,⟨Z1056,Z5279,Z1056,Z1056⟩,⟨Z1885,(R Z5760 u127 127),Z1885,Z1885⟩,⟨Z2719,Z6844,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z482 76),(R Z4372 u96 96),Z7753,(R u76 Z482 76)⟩,⟨(R u71 Z1175 71),(R Z5402 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z6024,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6957,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z680,(R Z4691 u127 127),Z680,Z680⟩,⟨(R u75 Z1386 75),(R Z5511 u96 96),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2328,Z6424,Z2328,Z2328⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7516,(R u1 Z36 1)⟩,⟨(R Z914 u84 84),(R Z5055 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1724,(R (R Z5642 u96 96) u127 127),Z1724,Z1724⟩,⟨(R Z2610 u122 122),Z6779,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4056,Z7631,(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),(R Z5315 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,(R Z5795 u127 127),Z1931,Z1931⟩,⟨Z2771,Z6868,Z2771,Z2771⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4433 u96 96),Z7794,(R u76 (R u75 Z576 75) 76)⟩,⟨Z1235,(R Z5430 u127 127),Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z6108,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3032 57),Z6982,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5541 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6496,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7330,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7540,(R u65 Z69 65)⟩,⟨(R u20 Z973 20),Z5219,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1763,(R Z5676 u100 100),Z1763,Z1763⟩,⟨Z2647,Z6802,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z365 71),Z4200,Z7693,(R u71 Z365 71)⟩,⟨Z1114,(R Z5346 u96 96),Z1114,Z1114⟩,⟨(R u104 Z1965 104),(R Z5831 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z592 76),(R Z4473 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5455,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u75 Z2233 75),Z6268,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u124 (R Z3121 u122 122) 124),Z7025,(R u124 (R Z3121 u122 122) 124),(R u124 (R Z3121 u122 122) 124)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4965 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1535 126),(R (R Z5587 u96 96) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,Z6576,Z2431,Z2431⟩,⟨Z3509,Z7413,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7568,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z989 20),(R Z5244 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2666,Z6819,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z4296,Z7732,(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5377,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5867 u127 127),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6932,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z641,(R Z4587 u127 127),Z641,Z641⟩,⟨Z1346,Z5483,Z1346,Z1346⟩,⟨(R u124 Z2274 124),Z6348,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7086,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z811,(R Z4985 u96 96),Z811,Z811⟩,⟨Z1579,(R Z5604 u96 96),Z1579,Z1579⟩,⟨(R u104 Z2498 104),Z6660,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3566,Z7452,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7499,(R u65 Z20 65)⟩,⟨(R u20 Z879 20),Z5031,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1689 65),(R Z5627 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),Z6732,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z298,Z3833,Z7602,Z298⟩,⟨Z1064,(R Z5291 u127 127),Z1064,Z1064⟩,⟨Z1895,Z5769,Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),Z6848,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z486,Z4392,Z7768,Z486⟩,⟨(R u20 Z1193 20),(R Z5416 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2136,Z6044,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z686,(R Z4708 u127 127),Z686,Z686⟩,⟨(R u20 Z1396 20),(R Z5515 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,Z6444,Z2336,Z2336⟩,⟨Z3376,Z7154,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,Z7521,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),Z5198,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1735,(R Z5647 u96 96),Z1735,Z1735⟩,⟨Z2619,Z6785,Z2619,Z2619⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z4067,Z7636,(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5322,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5799,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6881,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4443 u96 96),Z7812,(R u76 (R u75 Z580 75) 76)⟩,⟨(R u57 Z1248 57),(R Z5434 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),Z6136,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6988,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z719 7),Z4942,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1478,Z5559,Z1478,Z1478⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,Z7355,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,Z7548,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z977 20),Z5227,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1787,(R (R Z5686 u100 100) u127 127),Z1787,Z1787⟩,⟨Z2652,Z6806,Z2652,Z2652⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4232,Z7697,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1119,(R (R Z5351 u96 96) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5842 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z6900,Z2839,Z2839⟩⟩,⟨⟨Z606,(R (R Z4511 u100 100) u127 127),Z606,Z606⟩,⟨(R (R Z1314 u30 30) u58 58),Z5464,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2242,Z6288,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7058,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4971,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5591 u96 96) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u103 103),Z6596,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3519,Z7424,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z263,Z3782,Z7581,Z263⟩,⟨(R u20 Z995 20),(R Z5253 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1832,Z5732,Z1832,Z1832⟩,⟨Z2672,Z6830,Z2672,Z2672⟩⟩,⟨⟨(R Z462 u12 12),Z4316,Z7738,(R Z462 u12 12)⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2907 104),Z6938,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z649,Z4635,Z649,Z649⟩,⟨(R Z1364 u11 11),Z5489,(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u76 Z2281 76),Z6364,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7093,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4990 u96 96) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5609 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6700,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7459,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7505,(R u65 Z28 65)⟩,⟨Z899,Z5037,Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5632 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6738,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z306 7),Z3841,Z7609,(R u7 Z306 7)⟩,⟨Z1073,Z5298,Z1073,Z1073⟩,⟨Z1905,(R Z5778 u127 127),Z1905,Z1905⟩,⟨Z2755,Z6854,Z2755,Z2755⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z4408,Z7778,(R u76 (R u75 Z525 75) 76)⟩,⟨Z1206,Z5421,Z1206,Z1206⟩,⟨(R (R Z2159 u46 46) u58 58),Z6060,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6970,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z693,Z4921,Z693,Z693⟩,⟨(R u124 Z1424 124),(R (R Z5520 u96 96) u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨Z3385,Z7297,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7525,(R u1 Z45 1)⟩,⟨Z958,Z5208,Z958,Z958⟩,⟨Z1755,(R Z5658 u100 100),Z1755,Z1755⟩,⟨Z2634,Z6793,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),Z4099,Z7643,(R u7 Z337 7)⟩,⟨Z1105,Z5333,Z1105,Z1105⟩,⟨(R u104 Z1954 104),(R Z5813 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4452 u96 96),Z7828,(R u76 Z584 76)⟩,⟨(R u121 Z1271 121),(R Z5438 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6236,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z6999,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4951 u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1487,Z5567,Z1487,Z1487⟩,⟨Z2404,Z6532,Z2404,Z2404⟩,⟨Z3456,Z7366,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3739,Z7554,(R u20 Z160 20)⟩,⟨(R u20 Z981 20),(R Z5236 u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1805,(R Z5694 u100 100),Z1805,Z1805⟩,⟨Z2658,Z6810,Z2658,Z2658⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4251 u127 127),Z7705,(R u75 (R u65 Z415 65) 75)⟩,⟨Z1125,(R Z5356 u100 100),Z1125,Z1125⟩,⟨(R u7 Z1996 7),(R Z5851 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6921,Z2850,Z2850⟩⟩,⟨⟨Z621,Z4531,Z621,Z621⟩,⟨Z1328,Z5469,Z1328,Z1328⟩,⟨Z2253,Z6304,Z2253,Z2253⟩,⟨(R u126 Z3207 126),Z7064,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z784 u12 12),Z4976,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1557,(R (R Z5595 u96 96) u100 100),Z1557,Z1557⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3527,Z7442,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z270,Z3789,Z7586,Z270⟩,⟨Z1032,Z5262,Z1032,Z1032⟩,⟨(R Z1839 u40 40),Z5739,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u20 Z2679 20),Z6835,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u76 Z470 76),Z4343,Z7744,(R u76 Z470 76)⟩,⟨(R u71 Z1161 71),Z5390,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z5988,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2916 104),Z6947,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z653,(R Z4648 u127 127),Z653,Z653⟩,⟨Z1372,Z5495,Z1372,Z1372⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,⟨Z3322,Z7105,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z847 65),(R Z5011 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1605 u127 127),(R Z5613 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7470,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7490,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5020 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1616 64),(R Z5619 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2550 121),Z6719,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,Z3808,Z7591,Z290⟩,⟨Z1051,Z5272,Z1051,Z1051⟩,⟨Z1874,Z5755,Z1874,Z1874⟩,⟨(R u124 Z2697 124),Z6840,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4368 u127 127),Z7750,(R u76 Z479 76)⟩,⟨(R u71 Z1171 71),Z5398,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z6953,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4676,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u75 Z1381 75),(R Z5507 u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2323,Z6412,Z2323,Z2323⟩,⟨Z3352,Z7134,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,Z7513,(R u65 Z33 65)⟩,⟨(R Z911 u84 84),Z5048,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1706,(R Z5638 u96 96),Z1706,Z1706⟩,⟨Z2605,Z6766,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),Z3875,Z7627,(R u7 Z317 7)⟩,⟨Z1079,(R Z5309 u127 127),Z1079,Z1079⟩,⟨Z1922,(R Z5785 u127 127),Z1922,Z1922⟩,⟨Z2767,Z6861,Z2767,Z2767⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4427 u96 96),Z7791,(R u76 (R u75 Z573 75) 76)⟩,⟨(R Z1231 u84 84),Z5426,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨(R u57 Z3029 57),Z6976,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z702,Z4927,Z702,Z702⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5529 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6484,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z7316,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,Z7535,(R u65 Z66 65)⟩,⟨(R Z969 u67 67),Z5215,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1760 u100 100),(R (R Z5671 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,Z6798,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z362 71),(R Z4119 u127 127),Z7689,(R u71 Z362 71)⟩,⟨Z1110,(R Z5343 u96 96),Z1110,Z1110⟩,⟨(R u104 Z1961 104),(R Z5827 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2826,Z6892,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4467 u96 96) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1280 121),(R Z5449 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2228 75),Z6256,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7018,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4959,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1498,(R Z5580 u127 127),Z1498,Z1498⟩,⟨Z2426,Z6564,Z2426,Z2426⟩,⟨Z3472,Z7407,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7564,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z986 20),(R Z5241 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5702 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2663,Z6816,Z2663,Z2663⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4271,Z7719,(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1132 7),(R Z5372 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2076 104),(R Z5859 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6926,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z631,Z4567,Z631,Z631⟩,⟨(R Z1339 u122 122),Z5477,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2269,Z6328,Z2269,Z2269⟩,⟨(R u64 Z3220 64),Z7074,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4982 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1574,(R Z5601 u96 96),Z1574,Z1574⟩,⟨(R u104 Z2489 104),Z6644,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3550,Z7449,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3612,Z7495,(R u1 Z16 1)⟩,⟨(R u20 Z875 20),Z5026,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u1 Z1663 1),(R (R Z5624 u96 96) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6725,Z2576,Z2576⟩⟩,⟨⟨Z295,Z3824,Z7596,Z295⟩,⟨Z1058,Z5282,Z1058,Z1058⟩,⟨Z1888,Z5761,Z1888,Z1888⟩,⟨Z2735,Z6845,Z2735,Z2735⟩⟩,⟨⟨Z483,(R Z4375 u100 100),Z7757,Z483⟩,⟨Z1177,(R Z5407 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),Z6960,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z681,(R Z4692 u127 127),Z681,Z681⟩,⟨Z1389,(R Z5512 u96 96),Z1389,Z1389⟩,⟨Z2330,Z6428,Z2330,Z2330⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7518,(R u1 Z37 1)⟩,⟨Z915,Z5193,Z915,Z915⟩,⟨Z1726,(R Z5643 u96 96),Z1726,Z1726⟩,⟨(R Z2611 u122 122),Z6780,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z4059,Z7632,(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5319,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5796,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6870,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4435 u96 96),Z7796,(R u76 (R u75 Z577 75) 76)⟩,⟨(R u57 Z1239 57),(R (R Z5431 u96 96) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u122 122),Z6112,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1474,Z5544,Z1474,Z1474⟩,⟨(R u126 Z2390 126),Z6500,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7542,(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z5221 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1764 u100 100),(R (R Z5679 u100 100) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2648,Z6803,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z366 71),(R Z4203 u96 96),Z7694,(R u71 Z366 71)⟩,⟨Z1115,(R Z5347 u96 96),Z1115,Z1115⟩,⟨(R u104 Z1966 104),(R Z5834 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2832,Z6897,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z598 76),(R Z4496 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5457,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u75 Z2234 75),Z6272,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R u124 (R Z3123 u122 122) 124) u128 128),Z7036,(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩⟩,⟨⟨Z758,(R Z4966 u96 96),Z758,Z758⟩,⟨(R u126 Z1536 126),(R (R Z5588 u96 96) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2434,Z6580,Z2434,Z2434⟩,⟨Z3512,Z7414,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7578,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z990 20),(R (R Z5246 u96 96) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1826,(R Z5716 u127 127),Z1826,Z1826⟩,⟨Z2667,Z6823,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4299,Z7733,Z440⟩,⟨(R u7 Z1141 7),Z5378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5870 u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6933,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z644,(R Z4619 u127 127),Z644,Z644⟩,⟨Z1352,Z5484,Z1352,Z1352⟩,⟨(R u76 Z2275 76),Z6352,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7087,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4986 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,(R Z5605 u96 96),Z1590,Z1590⟩,⟨(R Z2503 u128 128),Z6664,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3568,Z7453,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7500,(R u65 Z21 65)⟩,⟨Z882,Z5032,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5628 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6733,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3835,Z7603,(R u7 Z302 7)⟩,⟨Z1067,Z5292,Z1067,Z1067⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z6849,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z491,Z4399,Z7769,Z491⟩,⟨(R u20 Z1195 20),(R Z5418 u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2140,Z6048,Z2140,Z2140⟩,⟨(R u121 Z2958 121),Z6967,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z687,Z4711,Z687,Z687⟩,⟨(R u20 Z1399 20),(R Z5516 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7522,(R u1 Z41 1)⟩,⟨Z943,Z5201,Z943,Z943⟩,⟨Z1743,(R (R Z5649 u96 96) u127 127),Z1743,Z1743⟩,⟨Z2620,Z6786,Z2620,Z2620⟩⟩,⟨⟨Z334,(R Z4069 u96 96),Z7637,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z5324,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1951 104),(R Z5801 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2809 126),Z6883,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4447 u96 96),Z7813,(R u76 (R u75 Z581 75) 76)⟩,⟨(R u121 Z1265 121),(R Z5435 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6144,Z2189,Z2189⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6990,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z720 7),Z4943,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1479,Z5561,Z1479,Z1479⟩,⟨Z2396,Z6520,Z2396,Z2396⟩,⟨Z3451,Z7358,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,Z7549,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z978 20),Z5231,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1788,(R Z5688 u100 100),Z1788,Z1788⟩,⟨Z2655,Z6807,Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4236,Z7698,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1121,(R Z5352 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6918,Z2842,Z2842⟩⟩,⟨⟨Z609,Z4515,Z609,Z609⟩,⟨Z1316,Z5466,Z1316,Z1316⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨(R u126 Z3197 126),Z7059,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4972,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1547 u96 96),(R (R Z5592 u96 96) u100 100),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6600,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3521,Z7430,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z267,Z3783,Z7582,Z267⟩,⟨(R u20 Z996 20),(R (R Z5257 u100 100) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1833,Z5734,Z1833,Z1833⟩,⟨(R u20 Z2673 20),Z6831,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4319 u96 96),Z7739,(R Z466 u12 12)⟩,⟨(R u7 Z1148 7),Z5386,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2910 104),Z6939,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z650,Z4636,Z650,Z650⟩,⟨(R Z1365 u11 11),Z5491,(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6368,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7096,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4992 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5610 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6704,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z7461,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,Z7506,(R u65 Z29 65)⟩,⟨Z907,Z5039,Z907,Z907⟩,⟨(R u65 Z1700 65),(R Z5633 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6744,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z3854,Z7614,(R u7 Z312 7)⟩,⟨Z1074,Z5300,Z1074,Z1074⟩,⟨Z1914,Z5779,Z1914,Z1914⟩,⟨Z2758,Z6855,Z2758,Z2758⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4411,Z7779,(R u76 (R u75 Z526 75) 76)⟩,⟨Z1212,Z5422,Z1212,Z1212⟩,⟨(R (R Z2161 u46 46) u58 58),Z6068,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6972,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z695,Z4922,Z695,Z695⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5524 u100 100),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2346,Z6464,Z2346,Z2346⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7527,(R u65 Z62 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5209 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1756,(R (R Z5662 u100 100) u127 127),Z1756,Z1756⟩,⟨Z2635,Z6794,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z339 7),Z4100,Z7650,(R u7 Z339 7)⟩,⟨Z1106,(R Z5339 u127 127),Z1106,Z1106⟩,⟨Z1955,(R Z5815 u127 127),Z1955,Z1955⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4455 u96 96),Z7830,(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),(R Z5439 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6240,Z2220,Z2220⟩,⟨(R u124 Z3105 124),Z7003,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u71 Z739 71),Z4952,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1490,(R Z5571 u127 127),Z1490,Z1490⟩,⟨Z2407,Z6536,Z2407,Z2407⟩,⟨Z3458,Z7379,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3741,Z7555,(R Z163 u12 12)⟩,⟨(R u20 Z982 20),(R Z5237 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5697 u100 100) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z4259,Z7708,(R u65 Z418 65)⟩,⟨Z1126,(R Z5358 u100 100),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5853,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z6922,Z2852,Z2852⟩⟩,⟨⟨Z623,Z4536,Z623,Z623⟩,⟨Z1331,(R Z5472 u127 127),Z1331,Z1331⟩,⟨(R Z2264 u12 12),Z6308,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3208 126),Z7068,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4978 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1560,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1560,Z1560⟩,⟨Z2461,Z6624,Z2461,Z2461⟩,⟨Z3530,Z7444,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z271,Z3792,Z7587,Z271⟩,⟨Z1044,Z5263,Z1044,Z1044⟩,⟨(R Z1841 u40 40),(R Z5742 u127 127),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2682 20),Z6836,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z472,Z4347,Z7745,Z472⟩,⟨(R u71 Z1163 71),Z5393,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),Z5992,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2917,Z6949,Z2917,Z2917⟩⟩,⟨⟨Z654,Z4651,Z654,Z654⟩,⟨(R u75 Z1373 75),(R Z5498 u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6396,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),Z5012,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1611,(R Z5614 u96 96),Z1611,Z1611⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7472,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7491,(R u1 Z9 1)⟩,⟨Z859,Z5021,Z859,Z859⟩,⟨Z1623,(R Z5620 u96 96),Z1623,Z1623⟩,⟨(R u121 Z2551 121),Z6720,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3809,Z7593,Z291⟩,⟨Z1053,(R Z5276 u127 127),Z1053,Z1053⟩,⟨Z1876,Z5757,Z1876,Z1876⟩,⟨(R u124 Z2703 124),Z6841,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4369 u96 96),Z7751,(R u76 Z480 76)⟩,⟨(R u71 Z1172 71),Z5399,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z6016,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z6955,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4679,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u75 Z1384 75),(R (R Z5509 u96 96) u100 100),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2325,Z6416,Z2325,Z2325⟩,⟨Z3353,Z7135,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3658,Z7514,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z912 u84 84),(R Z5050 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1712,(R Z5639 u96 96),Z1712,Z1712⟩,⟨(R Z2607 u122 122),Z6769,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,Z7628,(R u71 Z318 71)⟩,⟨Z1082,(R Z5311 u127 127),Z1082,Z1082⟩,⟨(R Z1923 u103 103),(R Z5787 u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2769,Z6865,Z2769,Z2769⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4429 u96 96),Z7792,(R u76 (R u75 Z574 75) 76)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5427,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2177,Z6096,Z2177,Z2177⟩,⟨(R u57 Z3030 57),Z6978,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z703,Z4928,Z703,Z703⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5531 u100 100) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6488,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,Z7322,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7537,(R u65 Z67 65)⟩,⟨(R u20 Z971 20),Z5216,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1761 u100 100),(R Z5672 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2645,Z6799,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),(R Z4120 u127 127),Z7690,(R u71 Z363 71)⟩,⟨Z1112,(R Z5344 u96 96),Z1112,Z1112⟩,⟨(R u104 Z1962 104),Z5828,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2827,Z6893,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4468 u96 96) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1282,(R Z5450 u100 100),Z1282,Z1282⟩,⟨(R u75 Z2230 75),Z6260,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),Z7020,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4960,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1499,(R Z5583 u127 127),Z1499,Z1499⟩,⟨Z2427,Z6568,Z2427,Z2427⟩,⟨Z3500,Z7409,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7566,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z987 20),(R Z5242 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1820,(R (R Z5704 u100 100) u127 127),Z1820,Z1820⟩,⟨Z2664,Z6817,Z2664,Z2664⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4291,Z7728,(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5861 u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R Z2874 u103 103),Z6928,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z632,Z4575,Z632,Z632⟩,⟨(R Z1340 u122 122),(R Z5480 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 Z2271 124),Z6340,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 Z3221 64),Z7075,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z799,(R Z4983 u96 96),Z799,Z799⟩,⟨Z1577,(R Z5602 u96 96),Z1577,Z1577⟩,⟨(R u104 Z2491 104),Z6648,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3563,Z7450,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7497,(R u1 Z17 1)⟩,⟨(R u20 Z877 20),(R Z5028 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u1 Z1666 1),(R Z5625 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6727,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3825,Z7598,Z296⟩,⟨Z1060,(R Z5284 u127 127),Z1060,Z1060⟩,⟨Z1893,(R Z5767 u127 127),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6846,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z484,Z4383,Z7765,Z484⟩,⟨Z1182,(R Z5411 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6961,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z683,Z4696,Z683,Z683⟩,⟨Z1394,(R Z5513 u96 96),Z1394,Z1394⟩,⟨Z2332,Z6436,Z2332,Z2332⟩,⟨Z3373,Z7149,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,Z7519,(R u1 Z38 1)⟩,⟨(R Z916 u84 84),(R Z5195 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1729,(R Z5644 u96 96),Z1729,Z1729⟩,⟨(R Z2612 u122 122),Z6782,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4060,Z7633,(R u71 Z325 71)⟩,⟨(R Z1099 u54 54),Z5320,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5797,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6878,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4439 u96 96),Z7799,(R u76 (R u75 Z578 75) 76)⟩,⟨(R u57 Z1242 57),(R Z5432 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u122 122),Z6128,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3034 57),Z6985,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4936 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1475,(R Z5550 u127 127),Z1475,Z1475⟩,⟨(R u126 Z2391 126),Z6504,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7349,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,Z7543,(R u65 Z71 65)⟩,⟨(R u20 Z975 20),(R Z5222 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1765,(R Z5680 u100 100),Z1765,Z1765⟩,⟨Z2649,Z6804,Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4211,Z7695,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1116,(R Z5348 u96 96),Z1116,Z1116⟩,⟨Z1968,(R Z5836 u127 127),Z1968,Z1968⟩,⟨Z2833,Z6898,Z2833,Z2833⟩⟩,⟨⟨Z599,(R Z4499 u100 100),Z599,Z599⟩,⟨(R Z1312 u58 58),Z5460,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u75 Z2235 75),Z6280,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7054,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z761,(R Z4967 u100 100),Z761,Z761⟩,⟨(R u126 Z1544 126),(R (R Z5589 u96 96) u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2440,Z6588,Z2440,Z2440⟩,⟨Z3515,Z7419,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,Z7579,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z992 20),(R Z5247 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1827,(R Z5724 u127 127),Z1827,Z1827⟩,⟨Z2669,Z6825,Z2669,Z2669⟩⟩,⟨⟨Z459,Z4303,Z7734,Z459⟩,⟨(R u7 Z1143 7),(R Z5381 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5956,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z2878,Z6936,Z2878,Z2878⟩⟩,⟨⟨Z646,Z4632,Z646,Z646⟩,⟨Z1359,(R Z5487 u127 127),Z1359,Z1359⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6356,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7091,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4987 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1591,(R (R Z5607 u96 96) u127 127),Z1591,Z1591⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,⟨Z3569,Z7454,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7502,(R u65 Z22 65)⟩,⟨Z895,(R Z5035 u127 127),Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z5629 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6735,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3837,Z7605,(R u7 Z304 7)⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1902,(R Z5773 u127 127),Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6852,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z4400,Z7772,(R u76 (R u75 Z522 75) 76)⟩,⟨Z1197,(R Z5419 u100 100),Z1197,Z1197⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨(R u121 Z2959 121),Z6968,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z689,(R Z4719 u127 127),Z689,Z689⟩,⟨(R u20 Z1405 20),(R Z5517 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,⟨Z3382,Z7293,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7523,(R u1 Z42 1)⟩,⟨Z954,Z5203,Z954,Z954⟩,⟨Z1744,(R (R Z5651 u96 96) u127 127),Z1744,Z1744⟩,⟨Z2623,Z6789,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),(R Z4071 u96 96),Z7639,(R u7 Z335 7)⟩,⟨Z1103,(R Z5326 u127 127),Z1103,Z1103⟩,⟨(R u104 Z1952 104),(R Z5806 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2812 126),Z6885,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4448 u96 96),Z7817,(R u76 (R u75 Z582 75) 76)⟩,⟨(R u121 Z1268 121),(R Z5436 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6160,Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z6993,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4945,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1481,Z5562,Z1481,Z1481⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3454,Z7359,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7550,Z141⟩,⟨(R u20 Z979 20),(R Z5234 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1790,(R Z5689 u100 100),Z1790,Z1790⟩,⟨Z2656,Z6808,Z2656,Z2656⟩⟩,⟨⟨Z387,Z4239,Z7701,Z387⟩,⟨Z1123,(R Z5353 u100 100),Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z5846 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6919,Z2843,Z2843⟩⟩,⟨⟨Z615,Z4523,Z615,Z615⟩,⟨Z1322,Z5467,Z1322,Z1322⟩,⟨Z2244,Z6296,Z2244,Z2244⟩,⟨(R u126 Z3198 126),Z7060,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z782,Z4973,Z782,Z782⟩,⟨Z1553,(R (R Z5593 u96 96) u100 100),Z1553,Z1553⟩,⟨(R (R Z2452 u103 103) u127 127),Z6604,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z268,Z3784,Z7584,Z268⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1834,(R Z5737 u127 127),Z1834,Z1834⟩,⟨(R u20 Z2676 20),Z6832,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4320 u96 96),Z7741,(R u76 Z467 76)⟩,⟨(R u7 Z1149 7),Z5387,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5980,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2911,Z6942,Z2911,Z2911⟩⟩,⟨⟨Z651,Z4639,Z651,Z651⟩,⟨(R Z1367 u11 11),(R Z5493 u127 127),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6376,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),(R Z4994 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5611 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7464,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,Z7508,(R u65 Z30 65)⟩,⟨Z908,(R Z5041 u127 127),Z908,Z908⟩,⟨(R u65 Z1701 65),(R Z5634 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,Z6745,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z314 7),Z3861,Z7615,(R u7 Z314 7)⟩,⟨Z1075,(R Z5302 u127 127),Z1075,Z1075⟩,⟨(R Z1919 u103 103),Z5780,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2761,Z6856,Z2761,Z2761⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z4419 u127 127),Z7780,(R u76 (R u75 Z529 75) 76)⟩,⟨Z1224,Z5423,Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),Z6072,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z699,Z4923,Z699,Z699⟩,⟨(R u124 (R u76 Z1436 76) 124),(R Z5525 u100 100),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2347,Z6468,Z2347,Z2347⟩,⟨Z3388,Z7299,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7528,(R u65 Z63 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5210 u100 100),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1757,(R Z5665 u100 100),Z1757,Z1757⟩,⟨Z2637,Z6795,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z340 7),Z4104,Z7656,(R u7 Z340 7)⟩,⟨Z1107,(R (R Z5340 u96 96) u100 100),Z1107,Z1107⟩,⟨Z1956,Z5818,Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4456 u96 96),Z7831,(R u76 Z586 76)⟩,⟨(R u121 Z1276 121),(R Z5440 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2222 75),Z6244,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u124 Z3106 124),Z7005,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4953 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1495,(R Z5576 u127 127),Z1495,Z1495⟩,⟨Z2413,Z6548,Z2413,Z2413⟩,⟨Z3469,Z7392,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z3750,Z7561,(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u20 Z983 20),(R Z5238 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5698 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2660,Z6812,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u96 96),Z7709,(R u65 Z421 65)⟩,⟨Z1127,(R Z5360 u100 100),Z1127,Z1127⟩,⟨(R u104 Z2070 104),Z5854,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2855,Z6923,Z2855,Z2855⟩⟩,⟨⟨Z625,Z4539,Z625,Z625⟩,⟨(R Z1336 u122 122),Z5474,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6316,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u126 Z3209 126),Z7069,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z788,(R (R Z4979 u96 96) u100 100),Z788,Z788⟩,⟨Z1566,(R Z5598 u96 96),Z1566,Z1566⟩,⟨(R u64 Z2464 64),Z6628,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3531,Z7445,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z287,Z3801,Z7588,Z287⟩,⟨Z1046,(R Z5267 u127 127),Z1046,Z1046⟩,⟨Z1842,(R Z5746 u127 127),Z1842,Z1842⟩,⟨(R u20 Z2685 20),Z6837,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z476,Z4348,Z7746,Z476⟩,⟨(R u71 Z1165 71),Z5394,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5996,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2920 104),Z6950,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z657,Z4659,Z657,Z657⟩,⟨(R u75 Z1375 75),(R Z5502 u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6400,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z7126,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1612,(R (R Z5616 u96 96) u127 127),Z1612,Z1612⟩,⟨(R u121 Z2544 121),Z6716,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7475,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40544 ok40544)
