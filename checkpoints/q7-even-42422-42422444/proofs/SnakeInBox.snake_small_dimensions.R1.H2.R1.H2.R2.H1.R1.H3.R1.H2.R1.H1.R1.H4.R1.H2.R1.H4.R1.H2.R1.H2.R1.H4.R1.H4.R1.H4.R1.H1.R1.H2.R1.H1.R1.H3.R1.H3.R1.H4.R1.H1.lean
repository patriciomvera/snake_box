import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 1035927981128999074) (lf 125355600674856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436383241) (lf 909801899774525448) (lf 5436383241) (lf 5436383241)) (node (lf 135805189808295) (lf 7969903271426765963326) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 125353654681700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964941) (lf 11543707692) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 7969930263337716285448) (lf 16040845519) (lf 16040845519)) (lf 1076488969238724782)) (node (node (lf 14362787986) (lf 1026937269984591896) (lf 14362787986) (lf 14362787986)) (node (lf 1482805) (lf 981884780768084022) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 8781505944386189901844) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 18143888220177) (lf 8633995046589074866204) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819292319) (lf 117661971955796) (lf 12819292319) (lf 12819292319)) (node (lf 122609909481630) (lf 8781695104366632828964) (lf 122609909481630) (lf 122609909481630)) (lf 3211583))) (node (node (node (lf 1409359877) (lf 98965375057944) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 810742498443296812) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 5460866824533992112136) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161893) (lf 8560199086184591867974) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731785) (lf 1026906483658555416) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 8043699249423435006004) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 7674512144379207122956) (lf 14027440272) (lf 14027440272)) (lf 974899)) (node (node (lf 85231410240267290920763402) (lf 1053967664244621336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292339) (lf 117660227125306) (lf 12819292339) (lf 12819292339)) (node (lf 66526963769429) (lf 7969714100451206758426) (lf 66526963769429) (lf 66526963769429)) (lf 3195157)) (node (node (lf 3422871587) (lf 8486484144393913319452) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 14228062292) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 8191264187117543702566) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 106507) (lf 810742500255236140) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 837764096744439852) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 7453223270889304653832) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 8560289168072744091736) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1204243) (lf 963864884028997656) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 963869284357554228) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 7674611223571009454092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958565)) (node (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 1405189058061467672) (lf 954875278705459276) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 104576584825608357357961290) (lf 7453223284083444187168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227941)) (node (node (lf 55528894341157) (lf 10469965852) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1035947769116541018) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 8191264189316566958122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755))) (node (node (node (lf 112710479126669) (lf 1053944576715079738) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 981879284820557868) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (lf 7584194661)) (node (node (lf 46732801187861) (lf 12080021528) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879653521) (lf 1053941276368257076) (lf 11879653521) (lf 11879653521)) (node (lf 117112082825364) (lf 8781695091172493295628) (lf 117112082825364) (lf 117112082825364)) (lf 13872496543863466164312)) (node (node (lf 4228128799) (lf 8633886960198017777692) (lf 4228128799) (lf 4228128799)) (node (lf 4094124085) (lf 13690994764) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 8560289137286418513952) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 1026919682631049378) (lf 8633995053186144632872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126457663250626) (lf 1035953266674679908) (lf 126457663250626) (lf 126457663250626)) (node (lf 61029808136231) (lf 8560199074089963962416) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 1053934679298490408) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159889) (lf 738667312957390860) (lf 7047159889) (lf 7047159889)) (node (lf 9076843046387410583718) (lf 7969930293024530235454) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 128652189499498) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 8560289124092278980616) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913457)) (node (node (lf 2214797333) (lf 117654187327512) (lf 2214797333) (lf 2214797333)) (node (lf 4094074901) (lf 100063611977782) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 8560181044298291658772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 10625473221738958618640) (lf 7896161312436369653788) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564833) (lf 1026937269984690260) (lf 1564833) (lf 1564833)) (node (lf 53332689952801) (lf 7453277330577507614758) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 9328918552) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 7822239236948668891180) (lf 7046832169) (lf 7046832169)) (node (lf 129206375243971) (lf 8559919828922833928200) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098345) (lf 8560262136579375169606) (lf 8121098345) (lf 8121098345))) (node (node (lf 5436088337) (lf 819747494782369816) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 918833287546896436) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 102815008792731) (lf 126451891093528) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577454263) (lf 102262635233338) (lf 16577454263) (lf 16577454263)) (node (lf 66526426865689) (lf 7453277323980437848090) (lf 66526426865689) (lf 66526426865689)) (lf 3162395)) (node (node (lf 12013838499) (lf 1026906483659112476) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 14362083414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 8191327237512327004198) (lf 15772475619) (lf 15772475619)) (lf 3490125))) (node (node (node (lf 1155211) (lf 94567329038380) (lf 1155211) (lf 1155211)) (node (lf 1044931881915957384) (lf 8412634126500250615852) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 7231871349203642138632) (lf 114912724082885) (lf 114912724082885)) (lf 131407411962027)) (node (node (lf 10403094675) (lf 94565516541976) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 981883682330198068) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 7453340366678639755276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147495)) (node (node (lf 18143888187405) (lf 8486276978811053899804) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 963882477960216652) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7453340377673756033056) (lf 122060489244874) (lf 122060489244874)) (lf 3227943)) (node (node (lf 99517145063587) (lf 8486313014205142695976) (lf 99517145063587) (lf 99517145063587)) (node (lf 125358554316997) (lf 14630649946) (lf 125358554316997) (lf 125358554316997)) (node (lf 125909316706469) (lf 8560262121186212380714) (lf 125909316706469) (lf 125909316706469)) (lf 3342687))) (node (node (node (lf 918820095555379338) (lf 112159514951756) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8633859947400709554314) (lf 94566053838892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (lf 7315693613)) (node (node (lf 117108525670547) (lf 100063074762776) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 12080513076) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315822162) (lf 6272613642368306118676) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1007709)) (node (node (lf 6375858207) (lf 7527091322972686172188) (lf 6375858207) (lf 6375858207)) (node (lf 4094074909) (lf 8634112166567665778764) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034775) (lf 7453250307880231714852) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 88859811120685952419553286) (lf 116559507521576) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436399685) (lf 125352379547748) (lf 5436399685) (lf 5436399685)) (node (lf 135805726957799) (lf 8191327243009885143088) (lf 135805726957799) (lf 135805726957799)) (lf 3260783)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 11275206696) (lf 3288670247) (lf 3288670247)) (node (lf 12101532535098593296452) (lf 909820591069544490) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129454243941) (lf 8560181070686570725444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 983051) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 837768493180338228) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 6051198665889813790732) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992432)) (node (node (lf 2214797321) (lf 119853210615832) (lf 2214797321) (lf 2214797321)) (node (lf 12148162724) (lf 128655075131446) (lf 12148162724) (lf 12148162724)) (node (lf 48934106603545) (lf 8781559987581718446100) (lf 48934106603545) (lf 48934106603545)) (lf 3293453)) (node (node (lf 10625756950164750401552) (lf 8486457122796149047324) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 1026937271326900308) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 7453367402570055188518) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227975))) (node (node (node (lf 581639) (lf 810733704162213916) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 819749698234925100) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 7969660047360073564168) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608659625) (lf 8191291228506517274698) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456909) (lf 1035920280117379096) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 954862083492184116) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 6272613637970259607564) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 120409073885339) (lf 15704342552) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623157) (lf 126456320278586) (lf 8120623157) (lf 8120623157)) (node (lf 8120901657) (lf 7674755346455666966554) (lf 8120901657) (lf 8120901657)) (lf 3293467)) (node (node (lf 15235080355) (lf 10469769244) (lf 15235080355) (lf 15235080355)) (node (lf 5704884293) (lf 128657222615126) (lf 5704884293) (lf 5704884293)) (node (lf 15772442787) (lf 8560081977201117233194) (lf 15772442787) (lf 15772442787)) (lf 3473749))) (node (node (node (lf 1155085) (lf 981883684142137396) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 8560036922513145774088) (lf 936861435992506508) (lf 936861435992506508)) (lf 130857656139946)) (node (node (lf 1466515) (lf 963869282075574296) (lf 1466515) (lf 1466515)) (node (lf 91882494582086001678942224) (lf 98964100350004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400518164) (lf 7674755338759085572108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798647)) (node (node (lf 88521223348365) (lf 6862999529118679597084) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178115550791936065562) (lf 8486484170782192386124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999919527894007962) (lf 7674755349754201849888) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162411)) (node (node (lf 125906229436579) (lf 7822239234749645635624) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912860231) (lf 126451891093600) (lf 6912860231) (lf 6912860231)) (node (lf 1044961022799544484) (lf 7453367408067613327408) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3514795))) (node (node (node (lf 253969) (lf 14228217940) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (lf 62129856897103)) (node (node (lf 116558702747794) (lf 12482723864) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550840499) (lf 8633995060882726027318) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 7453232284685629177876) (lf 135804653084887) (lf 135804653084887)) (lf 761917)) (node (node (lf 14966595743) (lf 837755299040804892) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 1053954470507790412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 7674638258362913259556) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522869)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352519) (lf 126451891175526) (lf 5973352519) (lf 5973352519)) (node (lf 135805324288167) (lf 8781695110963702595632) (lf 135805324288167) (lf 135805324288167)) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 7822230229749414133804) (lf 7046766631) (lf 7046766631)) (node (lf 58829979623499) (lf 909831586588475454) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161895) (lf 8560226106682844512324) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187857) (lf 918820090991050776) (lf 1187857) (lf 1187857)) (node (lf 96768634470564) (lf 837768494790950964) (lf 96768634470564) (lf 96768634470564)) (node (lf 7584096337) (lf 7010429357724455305228) (lf 7584096337) (lf 7584096337)) (lf 958547)) (node (node (lf 10330573015638421438472) (lf 14630469656) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1499191) (lf 918836586081779770) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 8560262109091584475156) (lf 8120901719) (lf 8120901719)) (lf 3260687)) (node (node (lf 1335331) (lf 963856088607408156) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1053958869091172436) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7674737338654227218470) (lf 6913040483) (lf 6913040483)) (lf 3408201))) (node (node (node (lf 11275468937) (lf 774711504212951080) (lf 11275468937) (lf 11275468937)) (node (lf 128104447402121) (lf 837764095133827116) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456714) (lf 8559982879317617229832) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638249640) (lf 8560262142076933308496) (lf 15638249640) (lf 15638249640))) (node (node (lf 14026940553) (lf 810742494416699416) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7674584201973245181964) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 8043492070650799079562) (lf 7527028272577902870556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120606761) (lf 12483166266) (lf 8120606761) (lf 8120606761)) (node (lf 1777878) (lf 8781559990880253329434) (lf 1777878) (lf 1777878)) (lf 3244321)) (node (node (lf 1351717) (lf 1053928082765594652) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 1053962166686449754) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 7453376411968333201450) (lf 57731139018789) (lf 57731139018789)) (lf 3424599))) (node (node (node (lf 81000833945388945089052676) (lf 12080021515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 7453277314084833198088) (lf 1695823) (lf 1695823)) (lf 7584194667)) (node (node (lf 1220629) (lf 1035926877187244056) (lf 1220629) (lf 1220629)) (node (lf 11879702697) (lf 1026919679140855860) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 8781559983183671934988) (lf 119311307415701) (lf 119311307415701)) (lf 16577650871)) (node (node (lf 86321998758028) (lf 8043591149838238384156) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454618) (lf 1035940071327137868) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241869853) (lf 8781559994178788212768) (lf 6241869853) (lf 6241869853)) (lf 3309867)) (node (node (lf 125906229502117) (lf 8633913988392851816488) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 8053981280) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616135) (lf 8560181059691454447664) (lf 61029942616135) (lf 61029942616135)) (lf 3457381))) (node (node (node (lf 385031) (lf 9329049696) (lf 385031) (lf 385031)) (node (lf 59926672416811) (lf 1053936878858616876) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 7969903241739952013320) (lf 14966972619) (lf 14966972619)) (lf 131407411994831)) (node (node (lf 14429905043) (lf 112157702848536) (lf 14429905043) (lf 14429905043)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 16577667287) (lf 7453277320681902964756) (lf 16577667287) (lf 16577667287)) (lf 3227907)) (node (node (lf 1564831) (lf 102265050841116) (lf 1564831) (lf 1564831)) (node (lf 12819325111) (lf 13691125836) (lf 12819325111) (lf 12819325111)) (node (lf 122610177982670) (lf 7453376408669798318116) (lf 122610177982670) (lf 122610177982670)) (lf 3391803)) (node (node (lf 127005875298467) (lf 8486529186987256873000) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973270537) (lf 15704391786) (lf 5973270537) (lf 5973270537)) (node (lf 127008828350631) (lf 7453376422963449479230) (lf 127008828350631) (lf 127008828350631)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 1035927981531660455) (lf 1035920280788975656) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047159877) (lf 972852294557827080) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266394310) (lf 8191264200311683235902) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 33538393350181) (lf 8043600170231632674868) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 8560226073697495678984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131407344681134)) (node (node (lf 14362787998) (lf 116555749425176) (lf 14362787998) (lf 14362787998)) (node (lf 3557187621) (lf 981884781841825846) (lf 3557187621) (lf 3557187621)) (node (lf 14967038151) (lf 7453367392674450538516) (lf 14967038151) (lf 14967038151)) (lf 3178761)) (node (node (lf 53328528777241) (lf 918820093407363100) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 981901273442500692) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1004422578034032798) (lf 7453250308979743342630) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 102263909990424) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 810742498980167724) (lf 2751766537) (lf 2751766537)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032805) (lf 7969930297422576746566) (lf 8121032805) (lf 8121032805))) (node (node (lf 3288473609) (lf 85769423388696) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 918833286473154612) (lf 3288719403) (lf 3288719403)) (node (lf 14027423888) (lf 7969660049559096819724) (lf 14027423888) (lf 14027423888)) (lf 1007715)) (node (node (lf 85232590831888008332066826) (lf 125351842578456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388647) (lf 8634058113476532584506) (lf 12282388647) (lf 12282388647)) (node (lf 53332287332377) (lf 7453223280784909303834) (lf 53332287332377) (lf 53332287332377)) (lf 3227925)) (node (node (lf 6644097059) (lf 8634058096983858167836) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 981902374564741206) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 8560199068592405823526) (lf 15772459235) (lf 15772459235)) (lf 3391821))) (node (node (node (lf 221195) (lf 837764098019508268) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 102266124582956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947140) (lf 8560027915313891016712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609002) (lf 8781695132953935151192) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812111379) (lf 94564442800152) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8560054939110678544396) (lf 1744981) (lf 1744981)) (lf 958549)) (node (node (lf 18143888236565) (lf 6641602571436743295004) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 954875279242330188) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 7453232291282698944544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260709)) (node (node (lf 88253503491431971867082756) (lf 8633850937998068514856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561924366530) (lf 126458467762266) (lf 116561924366530) (lf 116561924366530)) (node (lf 107598678076773038304034852) (lf 8560199070791429079082) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139))) (node (node (node (lf 112711552868493) (lf 102263910432826) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 119858310889516) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 7674701293364533772296) (lf 5302214727) (lf 5302214727)) (lf 7584194637)) (node (node (lf 83417800140907063963435012) (lf 954863182198259736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 1053941276905127988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 6272586620770541846548) (lf 118761551593620) (lf 118761551593620)) (lf 1007723)) (node (node (lf 6375612447) (lf 810733702350274588) (lf 6375612447) (lf 6375612447)) (node (lf 4094124077) (lf 1026932872743518284) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 6494001601647080685604) (lf 6241820701) (lf 6241820701)) (lf 3178801)) (node (node (lf 1026919682631073957) (lf 918826690477129768) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 126458200121538) (lf 1053967664647323748) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407277777123) (lf 8781560002974881234992) (lf 131407277777123) (lf 131407277777123)) (lf 3441003)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1053934679835361320) (lf 2751782949) (lf 2751782949)) (node (lf 5973352457) (lf 972858891627593748) (lf 5973352457) (lf 5973352457)) (node (lf 9076870068535266164902) (lf 8560262132181328658494) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302667) (lf 9329115248) (lf 1302667) (lf 1302667)) (node (lf 90673421238059478307651620) (lf 7527109350565335220276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434573) (lf 8781695088973470040072) (lf 62127843434573) (lf 62127843434573)) (lf 62129856716849)) (node (node (lf 1677893641) (lf 117655261069336) (lf 1677893641) (lf 1677893641)) (node (lf 3557072917) (lf 12214599734) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 7674755343157132083220) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 87046200935750735069642768) (lf 8043735265026314502172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1450145) (lf 116555749523540) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 8560081975002093977638) (lf 53332287299617) (lf 53332287299617)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 128652189450264) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 8043600165833586163756) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314784459) (lf 5682263782215928414216) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 8560289158177139441734) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 954855485616750616) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 918833288083767348) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 6272586616372495335436) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 120407194837147) (lf 15435874328) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577388711) (lf 12483035194) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 7453340374375221149722) (lf 8120967257) (lf 8120967257)) (lf 3195163)) (node (node (lf 15235063971) (lf 1053928081825988636) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 125358687682646) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8560262118987189125158) (lf 15504007363) (lf 15504007363)) (lf 3375445))) (node (node (node (lf 1269899) (lf 94567329103916) (lf 1269899) (lf 1269899)) (node (lf 1044931881915941000) (lf 8633995055385167888428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 7305658325498614562824) (lf 112713566560397) (lf 112713566560397)) (lf 131407411765419)) (node (node (lf 12013707411) (lf 94566053412888) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 981883682867068980) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 7453367388276404027404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147479)) (node (node (lf 88521223397525) (lf 774704905331245084) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 963882478497087564) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 7453367399271520305184) (lf 122060489244826) (lf 122060489244826)) (lf 3260711)) (node (node (lf 125905424130211) (lf 810740299420041256) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 14630715482) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 8781695107665167712298) (lf 128108474179749) (lf 128108474179749)) (lf 3408225))) (node (node (node (lf 918828891648401546) (lf 112159515148364) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633913991695816810634) (lf 11543511084) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 7969876220142187741192) (lf 7449731143) (lf 7449731143)) (lf 7315497005)) (node (node (lf 117110136283283) (lf 12214255640) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 12080578612) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 7453205263087864905748) (lf 119311441748167) (lf 119311441748167)) (lf 1007677)) (node (node (lf 10805829787) (lf 7822239228152575868956) (lf 10805829787) (lf 10805829787)) (node (lf 4094009373) (lf 1035940071998275660) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034767) (lf 7674611236765148987428) (lf 53332690034767) (lf 53332690034767)) (lf 3391797)) (node (node (lf 88859811120685952352403462) (lf 963862685677174824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973270597) (lf 15301738596) (lf 5973270597) (lf 5973270597)) (node (lf 131407277777095) (lf 8560262124484747264048) (lf 131407277777095) (lf 131407277777095)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 11275272232) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593296392) (lf 909820591472197674) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 66527500755045) (lf 7674755369545411149892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 1138808) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 8486340042399976734772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 6124985642184786214924) (lf 6510223437) (lf 6510223437)) (lf 13577312604388730732592)) (node (node (lf 48930482233353) (lf 1035947767908483096) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148162708) (lf 12214730806) (lf 12148162708) (lf 12148162708)) (node (lf 6510288983) (lf 7969930269934786052116) (lf 6510288983) (lf 6510288983)) (lf 3162383)) (node (node (lf 10805829789) (lf 954848890426392604) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738332016672) (lf 7674728331454972461094) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260743))) (node (node (node (lf 1122313) (lf 1053928084040663068) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 100067101294636) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314768067) (lf 8781316786604770230280) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638249700) (lf 8560226109981379395658) (lf 15638249700) (lf 15638249700))) (node (node (lf 14026940557) (lf 92366493253656) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 8412670159695316156468) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7453205258689818394636) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 120409073901723) (lf 8053981208) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623145) (lf 1053944574903140410) (lf 8120623145) (lf 8120623145)) (node (lf 14564376788) (lf 7969903251635556663322) (lf 14564376788) (lf 14564376788)) (lf 3326235)) (node (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 14362214486) (lf 6778626117) (lf 6778626117)) (node (lf 8634112179769926238370) (lf 7453340383171314171946) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133))) (node (node (node (lf 42334217674757) (lf 1053941278180196404) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 8634031084182186917932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260748) (lf 8781397851398063046664) (lf 114362968260748) (lf 114362968260748)) (lf 130857655943338)) (node (node (lf 1728659) (lf 981883680853491736) (lf 1728659) (lf 1728659)) (node (lf 11216124826914795094032) (lf 12080382004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 7969903243938975268876) (lf 119311307530437) (lf 119311307530437)) (lf 7986667575)) (node (node (lf 720662262378037388) (lf 7527082315773431414812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 981896876469731404) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 7969903254934091546656) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 99517413531813) (lf 8633895973994342301736) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 15435874400) (lf 6912925767) (lf 6912925767)) (node (lf 125909249589412) (lf 7969876242132420296752) (lf 125909249589412) (lf 125909249589412)) (lf 3375461))) (node (node (node (lf 385041) (lf 119856096346202) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1035922480349102124) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7969885227341442498568) (lf 14966989007) (lf 14966989007)) (lf 110620845065368920025317422)) (node (node (lf 116560313360530) (lf 954875276826345496) (lf 116560313360530) (lf 116560313360530)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 14967054551) (lf 7969741118750436147220) (lf 14967054551) (lf 14967054551)) (lf 14020074998952721350716)) (node (node (lf 1302683) (lf 8633913981795782049820) (lf 1302683) (lf 1302683)) (node (lf 1432179320012783646) (lf 1053954471044661324) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913148743045081579550) (lf 8560081973902582349860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227961)) (node (node (lf 127005338443943) (lf 92366493712424) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094343) (lf 15435956326) (lf 7047094343) (lf 7047094343)) (node (lf 128108608413863) (lf 7305793463174249873470) (lf 128108608413863) (lf 128108608413863)) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 810742497369554988) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 972886379418288198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 8560262135479863541828) (lf 8121032807) (lf 8121032807))) (node (node (lf 1140957193) (lf 954848888546885656) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 102266661453876) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027440332) (lf 7231790286609372577804) (lf 14027440332) (lf 14027440332)) (lf 1007735)) (node (node (lf 1269787) (lf 7516979224) (lf 1269787) (lf 1269787)) (node (lf 3691405351) (lf 112162668904506) (lf 3691405351) (lf 3691405351)) (node (lf 5973401625) (lf 8781623037976501747732) (lf 5973401625) (lf 5973401625)) (lf 3293455)) (node (node (lf 2617548835) (lf 963856090218020892) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 128657088397396) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8560181054193896308774) (lf 7181475939) (lf 7181475939)) (lf 3457353))) (node (node (node (lf 1179785) (lf 810740301231980584) (lf 1179785) (lf 1179785)) (node (lf 97318121808009) (lf 8486340038001930223660) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 7453205256490795139080) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638233256) (lf 8781623070961850581072) (lf 15638233256) (lf 15638233256))) (node (node (lf 11879587985) (lf 837764092583575576) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 963869282746941492) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 8560027917512914272268) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 8043618172539944263818) (lf 756690505747988508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120606745) (lf 12483231802) (lf 8120606745) (lf 8120606745)) (node (lf 1777876) (lf 8560226083593100328986) (lf 1777876) (lf 1777876)) (lf 3277089)) (node (node (lf 29140078370853) (lf 128653330300956) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 119854821277786) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 8560181056392919564330) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067))) (node (node (node (lf 81000834017446539126980612) (lf 12080734260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 963864884700430380) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 8560081958509419560968) (lf 5436465227) (lf 5436465227)) (lf 7315742821)) (node (node (lf 29139004497941) (lf 1053941275965161496) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 125356405981236) (lf 11879686313) (lf 11879686313)) (node (lf 118761551708356) (lf 7969930265536739541004) (lf 118761551708356) (lf 118761551708356)) (lf 135805122822326)) (node (node (lf 87971467526284) (lf 810733701276532764) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155389082) (lf 1053954470105055308) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321749) (lf 8560226086891635212320) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 810742502202319010) (lf 102265856147496) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044291) (lf 917600) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 7674755358550294872112) (lf 61029942616103) (lf 61029942616103)) (lf 3506533))) (node (node (node (lf 385055) (lf 9329115232) (lf 385055) (lf 385055)) (node (lf 33538124898341) (lf 128654404042796) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (lf 131407411994799)) (node (node (lf 14429905055) (lf 112158239719448) (lf 14429905055) (lf 14429905055)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7969786154746709934100) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 1826975) (lf 7822338307344378200092) (lf 1826975) (lf 1826975)) (node (lf 12819325103) (lf 13691191372) (lf 12819325103) (lf 12819325103)) (node (lf 1004422578034032798) (lf 7969930278730879074340) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506491)) (node (node (lf 127005875364007) (lf 8634103139577201721384) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012361) (lf 15704457322) (lf 7047012361) (lf 7047012361)) (node (lf 135805726941383) (lf 7674737351848366751806) (lf 135805726941383) (lf 135805726941383)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 1035920281325846568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973254153) (lf 666609718516678668) (lf 5973254153) (lf 5973254153)) (node (lf 9076870068535266394278) (lf 8560199081786545356862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 126453166243942) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 819754094670823476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8191327221019652587528) (lf 1712209) (lf 1712209)) (lf 131407076245678)) (node (node (lf 117659959279762) (lf 116556286296088) (lf 117659959279762) (lf 117659959279762)) (node (lf 3557187605) (lf 981884782378696758) (lf 3557187605) (lf 3557187605)) (node (lf 16577716439) (lf 7453376399873705295892) (lf 16577716439) (lf 16577716439)) (lf 3211529)) (node (node (lf 53328528777233) (lf 918820093944234012) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819243169) (lf 981901275053113428) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018385) (lf 7674611237864660615206) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 6442647559) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509478091) (lf 5903588682303826657288) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738601) (lf 8560226107782356140102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957257) (lf 85769960259608) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 1007699)) (node (node (lf 85232590957989897477251082) (lf 125352379449368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292327) (lf 981886981401952314) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 7453232287984164061210) (lf 8120901717) (lf 8120901717)) (lf 3277077)) (node (node (lf 11208532131) (lf 981870488727535644) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 119861129461846) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 8781559997477323096102) (lf 15369789635) (lf 15369789635)) (lf 3440973))) (node (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 7822338316140471222316) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 6272640657369000624136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288167125515646877738) (lf 8781695136252470034526) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5570256915) (lf 1026915279751708696) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 981883681256456244) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 7453277316283856453644) (lf 46734814781461) (lf 46734814781461)) (lf 958517)) (node (node (lf 18143888236557) (lf 6862963500321660567580) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 116561923440716) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 7453250305681208459296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358017388738) (lf 1053962167626055770) (lf 125358017388738) (lf 125358017388738)) (node (lf 128108474425541) (lf 8781559999676346351658) (lf 128108474425541) (lf 128108474425541)) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 102263910498362) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 1026915279752134700) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 8560145008904202862600) (lf 6375989323) (lf 6375989323)) (lf 7584194605)) (node (node (lf 83418980732527781374738436) (lf 100062001020952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7453178241490100633620) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 4228112411) (lf 810733702887145500) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 1026932873280389196) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7453232293481722200100) (lf 6241755165) (lf 6241755165)) (lf 3211569)) (node (node (lf 88858040197222780681601030) (lf 112161460944936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200178887) (lf 1053967665184194660) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608643271) (lf 7969930285327948841008) (lf 128108608643271) (lf 128108608643271)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 128654135607336) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094281) (lf 1044925281758674980) (lf 7047094281) (lf 7047094281)) (node (lf 9076870067985174806694) (lf 7674737355146901635140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 1138800) (lf 1433739) (lf 1433739)) (node (lf 90673421238057828838834188) (lf 7896044232040197341236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223439) (lf 5682263784414951669772) (lf 6510223439) (lf 6510223439)) (lf 62129454063665)) (node (node (lf 48929945329673) (lf 117655797940248) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025196665124454420) (lf 125356540198966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 7969903248337021779988) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 10625756950164884652048) (lf 954848889352650780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12752126112) (lf 116556286394452) (lf 12752126112) (lf 12752126112)) (node (lf 12986944728738600517712) (lf 7453340380972290916390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162439))) (node (node (node (lf 73735) (lf 9329115160) (lf 73735) (lf 73735)) (node (lf 7046766601) (lf 819749696624312364) (lf 7046766601) (lf 7046766601)) (node (lf 120410416439491) (lf 5903624711100845686792) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584161833) (lf 8781695123058330501190) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 963862685005709336) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 7453178237092054122508) (lf 6107586627) (lf 6107586627)) (lf 679987)) (node (node (lf 102814874558611) (lf 128650377510936) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161190) (lf 125356808634426) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 7453367395972985421850) (lf 6510288921) (lf 6510288921)) (lf 3244315)) (node (node (lf 11476983971) (lf 85769423945756) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 8634112172065223917654) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 8781695105466144456742) (lf 15504007331) (lf 15504007331)) (lf 3391829))) (node (node (node (lf 1400971) (lf 837768496066019380) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 918828889500385324) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 7453232278088559411208) (lf 114912724033677) (lf 114912724033677)) (lf 129207851638955)) (node (node (lf 14161191059) (lf 11543085080) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 119858847760436) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 7453376395475658784780) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147447)) (node (node (lf 88521223397517) (lf 774704905868115996) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060489179290) (lf 7453376406470775062560) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 99517413499043) (lf 810740299956912168) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302181955) (lf 125352379449440) (lf 5302181955) (lf 5302181955)) (node (lf 127558718603460) (lf 7453340386469849055280) (lf 127558718603460) (lf 127558718603460)) (lf 3440993))) (node (node (node (lf 918828892453707914) (lf 116557561593940) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8633913990596238000266) (lf 1026915280557473836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 8560172030501967134728) (lf 7449862223) (lf 7449862223)) (lf 1957999)) (node (node (lf 117110136348821) (lf 1053944574500093976) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (node (lf 14564384979) (lf 7969714097152671875092) (lf 14564384979) (lf 14564384979)) (lf 893021)) (node (node (lf 1319071) (lf 819740900531290140) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 1035940072535146572) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 8560054952304818077732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424565)) (node (node (lf 100616656707747) (lf 117659019165736) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047012421) (lf 15301804132) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777063) (lf 8781623053369664536624) (lf 131407277777063) (lf 131407277777063)) (lf 3309935)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 6862999537914772619308) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593280008) (lf 936842188833816618) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7047274597) (lf 8560199085085080240196) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695919) (lf 774704900767711256) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8633913994989921583156) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 6272559594774731063308) (lf 7583965261) (lf 7583965261)) (lf 974965)) (node (node (lf 5972959257) (lf 1053962166686400536) (lf 5972959257) (lf 5972959257)) (node (lf 99517749035156) (lf 12214796342) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769431) (lf 8560226080294565445652) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 10805813393) (lf 954848890963263516) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 1035944470581657684) (lf 5033746499) (lf 5033746499)) (node (lf 12986944727638820388896) (lf 8560172046994641551398) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293511))) (node (node (node (lf 1677860873) (lf 85771236016156) (lf 1677860873) (lf 1677860873)) (node (lf 97318121824393) (lf 7527109346167288709164) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043708269824413548682) (lf 5903651732698609958920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108541542568) (lf 8560262138778398425162) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10805715081) (lf 92367030124568) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 954862084565925940) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7969714092754625363980) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 120409073868947) (lf 917528) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623129) (lf 1053944575440011322) (lf 8120623129) (lf 8120623129)) (node (lf 14564376788) (lf 8191264180520473935898) (lf 14564376788) (lf 14564376788)) (lf 3178785)) (node (node (lf 15235113123) (lf 1035913684256079900) (lf 15235113123) (lf 15235113123)) (node (lf 6778691653) (lf 14362280022) (lf 6778691653) (lf 6778691653)) (node (lf 1876069) (lf 7453367404769078444074) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 98965375615028) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 954857686519414828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 7453250292487068925960) (lf 112713499443340) (lf 112713499443340)) (lf 129207784521898)) (node (node (lf 12013756563) (lf 98962489376792) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 8634103146174271488052) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 8191264172823892541452) (lf 119311307530389) (lf 119311307530389)) (lf 16577781975)) (node (node (lf 87971467575444) (lf 7822230220953321111580) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911211163) (lf 981896877006602316) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 8191264183819008819232) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 125905692598437) (lf 819747498674798632) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 128650914381920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718357668) (lf 7453376415266868084784) (lf 127558718357668) (lf 127558718357668)) (lf 3391845))) (node (node (node (lf 647185) (lf 119856096542810) (lf 647185) (lf 647185)) (node (lf 33538393350187) (lf 126455380754476) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 8560181037701221892104) (lf 16040730831) (lf 16040730831)) (lf 13503521126143398363182)) (node (node (lf 954862087519248530) (lf 112156629106712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12148170899) (lf 8043735279319965663286) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 7453250299084138692628) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 12819095707) (lf 837755300114546716) (lf 12819095707) (lf 12819095707)) (node (lf 1432179319744348190) (lf 128656551526476) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245099727) (lf 7453340379872779288612) (lf 122610245099727) (lf 122610245099727)) (lf 3277113)) (node (node (lf 127005875314855) (lf 92367030583336) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399625) (lf 15436021862) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526599) (lf 7453367415764194721854) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)))) (node (node (node (node (lf 106663500726410) (lf 3383707) (lf 106663500726410) (lf 106663500726410)) (node (lf 3288670245) (lf 8486313016404165951532) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385855918090) (lf 972891876976427088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500754985) (lf 8781695121958818873412) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 981870486713761816) (lf 2214731789) (lf 2214731789)) (node (lf 95119165653132) (lf 7822338320538517733428) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912791199888) (lf 7305577262904345001996) (lf 114912791199888) (lf 114912791199888)) (lf 974947)) (node (node (lf 50031738724379) (lf 8053850136) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309031) (lf 8634031091878768312378) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882073) (lf 6272613645666841002010) (lf 66526426882073) (lf 66526426882073)) (lf 3326223)) (node (node (lf 2885984291) (lf 117658213859356) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 116556286525524) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7674755353052736733222) (lf 7181492323) (lf 7181492323)) (lf 3490121))) (node (node (node (lf 11275468937) (lf 92368305782824) (lf 11275468937) (lf 11275468937)) (node (lf 128104984289445) (lf 8633913990591875072044) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478159274122) (lf 6125057697579801018376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 8560289163674697580624) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 918828887084204056) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8486466143189543338036) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 7453232280287582666764) (lf 14698569923) (lf 14698569923)) (lf 135255098540210)) (node (node (lf 8043618171440365453450) (lf 8412471988117571960860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120508441) (lf 8043735291414593568844) (lf 8120508441) (lf 8120508441)) (node (lf 1794139) (lf 8560262112390119358490) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 55528357437477) (lf 85769960947740) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 14630518874) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 7674755355251759988778) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835))) (node (node (node (lf 81000834017453136398098442) (lf 981886982677020730) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 963864886311043116) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 7231979435594699227144) (lf 5436465223) (lf 5436465223)) (lf 7315742797)) (node (node (lf 46731190542357) (lf 98963563118616) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390276241) (lf 1035926878395613236) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708308) (lf 8560226075896518934540) (lf 118761551708308) (lf 118761551708308)) (lf 8121147497)) (node (node (lf 1302559) (lf 8412526031313100505116) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 112157703012428) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321741) (lf 8191327234213792120864) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 1026915284316102818) (lf 918826689403387944) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 127008023109831) (lf 983136) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427989127207) (lf 7969903263730184568880) (lf 65427989127207) (lf 65427989127207)) (lf 3539301))) (node (node (node (lf 647199) (lf 1053967666459263076) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 94566053969964) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8560199052099731406856) (lf 14966972615) (lf 14966972615)) (lf 131407344877774)) (node (node (lf 12215107730) (lf 13690830872) (lf 12215107730) (lf 12215107730)) (node (lf 12550824099) (lf 8043744286519220420662) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 8781442893991406600212) (lf 14967038163) (lf 14967038163)) (lf 3318163)) (node (node (lf 14966841503) (lf 918820092333621276) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 963886874932985940) (lf 12819325087) (lf 12819325087)) (node (lf 122610177982622) (lf 8560226089090658467876) (lf 122610177982622) (lf 122610177982622)) (lf 3522875)) (node (node (lf 819750800968704162) (lf 1026913081534218280) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 5973352517) (lf 983152) (lf 5973352517) (lf 5973352517)) (node (lf 135805726941351) (lf 8560181067388035842110) (lf 135805726941351) (lf 135805726941351)) (lf 3252619))))) (node (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (node (lf 7046995977) (lf 666609718919331852) (lf 7046995977) (lf 7046995977)) (node (lf 8781695141208057757862) (lf 8781560010671462629438) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 33538393350157) (lf 819754096281436212) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465229) (lf 8560262102494514708488) (lf 5436465229) (lf 5436465229)) (lf 62129856913489)) (node (node (lf 18143619751945) (lf 14227767320) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074917) (lf 119858981978166) (lf 4094074917) (lf 4094074917)) (node (lf 16577650887) (lf 7969885233938512265236) (lf 16577650887) (lf 16577650887)) (lf 3227913)) (node (node (lf 53328528744465) (lf 112160655638556) (lf 53328528744465) (lf 53328528744465)) (node (lf 1564849) (lf 119860995244116) (lf 1564849) (lf 1564849)) (node (lf 53332690018337) (lf 8560054953404329705510) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 1409392645) (lf 6442647563) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 7527091331768779194412) (lf 3288670217) (lf 3288670217)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258153) (lf 8191327255104513048646) (lf 7047258153) (lf 7047258153))) (node (node (lf 3288604689) (lf 10469212184) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 8633995059783214399540) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8559955859918876213260) (lf 5839167571) (lf 5839167571)) (lf 1007667)) (node (node (lf 85232590957989897410068490) (lf 15301640216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322663) (lf 119859250413626) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7453250302382673575962) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 11476967587) (lf 119857237147676) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 117655798022230) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 8560226090190170095654) (lf 15369789603) (lf 15369789603)) (lf 3457357))) (node (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 918828888426643500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 6494001586253917896712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407411962059)) (node (node (lf 1220755) (lf 1053936877918584856) (lf 1220755) (lf 1220755)) (node (lf 16040452263) (lf 8634058110177997701172) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 8560081960708442816524) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 8043744298613848326220) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245001371) (lf 7453277327278972731424) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 95119098552483) (lf 7822230227550390878248) (lf 95119098552483) (lf 95119098552483)) (node (lf 125358554259650) (lf 128657491050586) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108474425509) (lf 8560226092389193351210) (lf 128108474425509) (lf 128108474425509)) (lf 3318163))) (node (node (node (lf 774704907479523466) (lf 981896878281670732) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 6862972516324592599178) (lf 1053936877919010860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (lf 7315693645)) (node (node (lf 99516339626131) (lf 1053942375476805656) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 98964100481076) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 7969687075554907602964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007675)) (node (node (lf 6375596059) (lf 98966515908636) (lf 6375596059) (lf 6375596059)) (node (lf 4094074925) (lf 125358016593996) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 8560036937906308562980) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 88859811084653856798556166) (lf 954855488033030184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 128658162139236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643239) (lf 8560226095687728234544) (lf 128108608643239) (lf 128108608643239)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 92367030714408) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159817) (lf 792727000757698602) (lf 7047159817) (lf 7047159817)) (node (lf 1908841) (lf 7969885260326791331908) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 983047) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 8043618184630142189620) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965263) (lf 5903624713299868942348) (lf 7583965263) (lf 7583965263)) (lf 13577312605488510992464)) (node (node (lf 5972893717) (lf 14362001432) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 126456051843126) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 8191264177221939052564) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 10625756950164884619280) (lf 8412670146501176623132) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1597507) (lf 14227865684) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 7305793449980110340134) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591))) (node (node (node (lf 319495) (lf 1138712) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 8633895976193365557292) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509461699) (lf 7453151213295266594824) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121032745) (lf 7969930299621600002122) (lf 8121032745) (lf 8121032745))) (node (node (lf 10805715085) (lf 92365419511832) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 7969687071156861091852) (lf 14430150867) (lf 14430150867)) (lf 111830139851395718072385586)) (node (node (lf 120407060603027) (lf 128650914381848) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421721) (lf 1035930176930496570) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769369) (lf 7453376403172240179226) (lf 66526963769369) (lf 66526963769369)) (lf 3277083)) (node (node (lf 12013854883) (lf 85769960816668) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 126458199326806) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 7453277332776530870314) (lf 15772442819) (lf 15772442819)) (lf 3424597))) (node (node (node (lf 1663115) (lf 918833289358835764) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 918828890037256236) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968260804) (lf 7674593206973476683784) (lf 114362968260804) (lf 114362968260804)) (lf 130857656139978)) (node (node (lf 1269907) (lf 954862082686615576) (lf 1269907) (lf 1269907)) (node (lf 11215841098488869093392) (lf 98963563479092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 8560181039900245147660) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986798679)) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 981896875395989580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410617757850) (lf 8560181050895361425440) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 125905692565667) (lf 98967321215016) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912794691) (lf 15301640288) (lf 6912794691) (lf 6912794691)) (node (lf 127558718603428) (lf 7305793455477668479024) (lf 127558718603428) (lf 127558718603428)) (lf 3490145))) (node (node (node (lf 139275) (lf 116557561659476) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 1026915281094344748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (lf 62129856929895)) (node (node (lf 98966516703378) (lf 102262634922008) (lf 98966516703378) (lf 98966516703378)) (node (lf 12282405043) (lf 918834385984782390) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 8781388850795878055956) (lf 122610110881991) (lf 122610110881991)) (lf 892989)) (node (node (lf 12819112095) (lf 100066027552796) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148511) (lf 126457528238156) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 7453277329477995986980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)) (node (node (lf 127004935774371) (lf 8634058103580927934504) (lf 127004935774371) (lf 127004935774371)) (node (lf 4765294601) (lf 128658296356966) (lf 4765294601) (lf 4765294601)) (node (lf 135805324288199) (lf 8560289146082511536176) (lf 135805324288199) (lf 135805324288199)) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 7527082324569524437036) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 909831586185822270) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7969930296323065118788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837191354318986) (lf 810733698323546136) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 792728653582860428) (lf 837768494254080052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 6493920523659648335884) (lf 62128917192781) (lf 62128917192781)) (lf 958563)) (node (node (lf 5972893705) (lf 119854821228568) (lf 5972893705) (lf 5972893705)) (node (lf 12148048020) (lf 8486421110491804434490) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348761) (lf 8191327227616722354196) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 88521290514576) (lf 116558702215196) (lf 88521290514576) (lf 88521290514576)) (node (lf 13356277955) (lf 126458065109076) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7453376409769309945894) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 10470121500) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 8043618180232095678508) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 7453178234893030866952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542568) (lf 8191327260602071187536) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11879456905) (lf 11274616856) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 954862085102796852) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 7453223273088327909388) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 6862900449933387776138) (lf 983064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3557105689) (lf 128655343566906) (lf 3557105689) (lf 3557105689)) (node (lf 14564376788) (lf 8560199061995336056858) (lf 14564376788) (lf 14564376788)) (lf 3211553)) (node (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1035947767908532314) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 8560172049193664806954) (lf 55531981545509) (lf 55531981545509)) (lf 3359063))) (node (node (node (lf 80999653353768227677749252) (lf 12080021511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 954857687056285740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968211596) (lf 8560054936911655288840) (lf 114362968211596) (lf 114362968211596)) (lf 1071985919098699946)) (node (node (lf 14161240211) (lf 1026919677798285336) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1026919678603984948) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 8560199054298754662412) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 87971467575436) (lf 7896017197248293535772) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454634) (lf 119860458373196) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241869901) (lf 8560199065293870940192) (lf 6241869901) (lf 6241869901)) (lf 3260715)) (node (node (lf 125906229469349) (lf 8412553059507934543912) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151171) (lf 15704342624) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 7969885249331675054128) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 385035) (lf 128652189450336) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1053936878321745964) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (lf 13503516619794991923246)) (node (node (lf 116560313417877) (lf 1026932871938015256) (lf 116560313417877) (lf 116560313417877)) (node (lf 12550856883) (lf 954863183003811894) (lf 12550856883) (lf 12550856883)) (node (lf 14564384967) (lf 7969759133148945661972) (lf 14564384967) (lf 14564384967)) (lf 3195139)) (node (node (lf 14966579355) (lf 837755300651417628) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 112158240014412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099679) (lf 7453367401470543560740) (lf 122610245099679) (lf 122610245099679)) (lf 3359035)) (node (node (lf 127005338427555) (lf 11275075624) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159879) (lf 128650914431082) (lf 7047159879) (lf 7047159879)) (node (lf 131407143526567) (lf 7674728344649111994430) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 92368305192984) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 8633886968994110799916) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 1044949470611832912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 7674755370644922777670) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 85768349646872) (lf 3288473613) (lf 3288473613)) (node (lf 96768634421388) (lf 7896125296833490157620) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 7453151215494289850380) (lf 114912791199888) (lf 114912791199888)) (lf 974931)) (node (node (lf 50031738740763) (lf 786456) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 954865383637680186) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 7453205266386399789082) (lf 6510288981) (lf 6510288981)) (lf 3178773)) (node (node (lf 2886000675) (lf 981870487116922908) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 14227996756) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 7969903258232626429990) (lf 6913024067) (lf 6913024067)) (lf 3260747))) (node (node (node (lf 1376393) (lf 92368305848360) (lf 1376393) (lf 1376393)) (node (lf 128104447385737) (lf 837764096207568940) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 8781695128555888640080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 954857684640038936) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 963869283820683316) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7453250294686092181516) (lf 14698569875) (lf 14698569875)) (lf 991349)) (node (node (lf 8043618172539877081226) (lf 8633832917002489233436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405152774043533336) (lf 954875277631717452) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 52232909840411) (lf 8560289133987883630618) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 55528894308389) (lf 10469900316) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 125358956118106) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 7969903260431649685546) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440987))) (node (node (node (lf 95118293082253) (lf 1026922978950807610) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 117659287601196) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 7315742765)) (node (node (lf 46732801155093) (lf 98964099989528) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 126455917625396) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 8560262104693537964044) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121032793)) (node (node (lf 2214846491) (lf 8486313007608072929308) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 112158239883340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 8560262115688654241824) (lf 6510321693) (lf 6510321693)) (lf 3457325)) (node (node (lf 1026919682362613922) (lf 8412634124301227360296) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117661570228418) (lf 1035953266137808996) (lf 117661570228418) (lf 117661570228418)) (node (lf 57731273252903) (lf 8191264192615101841456) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 647215) (lf 125353654616164) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 11543642156) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 8781559980984648679432) (lf 16040714439) (lf 16040714439)) (lf 131407344877742)) (node (node (lf 14362591378) (lf 116554675683352) (lf 14362591378) (lf 14362591378)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 7453340371076686266388) (lf 14430134471) (lf 14430134471)) (lf 3482023)) (node (node (lf 1318945) (lf 8486421093999130017820) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 963886876006727764) (lf 12819292335) (lf 12819292335)) (node (lf 122610177917086) (lf 8560262117887677497380) (lf 122610177917086) (lf 122610177917086)) (lf 3162431)) (node (node (lf 1035923583082487970) (lf 1026913082071089192) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7047094341) (lf 909801899371872264) (lf 7047094341) (lf 7047094341)) (node (lf 131407143297191) (lf 7674755366246876266558) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p28551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c7d38fbf9f7e05140a18c9e9f7f32cc0a38cea8eb301141a482590eb21f1c3888fa70006015a7dec2a71f753de63aa87fd0e9200bc1538f789f77029c1674ea59d4a09527dcc31d0e993e9e022816506923e9c0904f77808a1cec39b87eb101a1d5c3958f769f6f081c01c4f0d9e1a1d4a7a4cf4904ad3ed63a9880d0f020dda7d9c2cf05a609c430b8dc3047e076a7d8c045015a1ce43aa818904aa3ebe0a082711e313eb60518fab04aa1d4c40687150e6e02040c58459091a12846ff4fab814600dc0128df5009209c4035844d1bfe3bcc1fa840b1c0637e4700847d09de3eaa07ac01b0032078475d80f49f5700dc0128f651be93bce7cb85891de53ea600c83e080cf0114024825704e2019a7d3c72f04b13e962bf85811e9b12dc2a7472f9e9a1cba7d1c0bd093d1e1e3e387868e9b0ac40178fa28e631cc43a64fa184223e827d1c16506923b9c1bb87490ffa1e0a7d0c21718b11e863c487a0930311044c04f9f90161ca27cec0c900393e6e0b680969f3306940ee4efb9df6096272dc04d1cb53dfe0178f7e9f2f02ac22f80808e331c640404f95817e3e4e23880969f2302fc7c7c473012d3e36120803c8e4b1fac3924f73805a3dca7c5c271059d3e2626c80f09edf0e547b747698ed202027c3c2ab1dcd3e1605f8f809f070f4c5e14f81809a0adc04b4439809e10e27bfc31d03d53df61928382887b013c21e4f7b8572025a7bcc31d1dcd3dde12c800b02413dd679387549ee7084c1698ea71dcd1c7638e80809ee3136429d4f6f8c7e107a7b6c71301013ba677481e69ed700b41068023006d3da61a483709ecf3c9c3b34f65872e0f7a3b4c76903d11e163f587849ec70a541714f618b123d7e0408ef39de6063a7aec7c70eb13d6e0bd84f301fd3d660b28f5780863d5a3cbc7890f2d3d5e1b881210f0e1cc63e387309eab069c0ed4f538e2a0202794cf2903113d460d281da84a70d241294f4f8aa612ac2b485428ef3204c3bc4f4d8fd61d5a7a5c2551e93015c7a3c7590f8e1c427a2c5f307c93d0e02480b1052a019a7a0c2b903f93cfe379880110262042380c7010f651fce15c87f29e7b0a540ad47bd90261ef2401c80510051c6e38d80808f5b204c3d64ea58ea23a941674f3b815a00ea783c0af1e0d3ce623a80969e6f12042bf4f35815a3c62799c0850116019a77dc0811df61d4a798c80b0ea13cbe0cf85e103d53cb604087691dcd3cae3fe87489e531ce4793c7fd0e0d3c8e01782131e451dde40e87769e4b024c1c142d18ea63c341684f23804200da790c80d0e1d3b8e77182d09cbb1abc3798e5d0fed047e38987510102047c12c4f1f808a00bc0cf8f1504aa1d1c78ec80d0ea51da63b487489e3700bc78a4f198092019a38bc71701011e463fe87909e2f1d343e387949e2b067c0f34f1380ae3c461678f0f8e1e3c3640687649e17013c784c46f012d1da63fe87168dfb1bf43b44f07809205440334f05806e3b860408ee10e053c0e3f5872e9ddf3bbc3a24f0190161d1277fc80d0e551e36405878c9dfb02043958efb901a1c5277cc0450546029c77a4ef7805e08440f281890e8a202c39a4ef583120204779cee10e6904ee025813a9de3031c07e4eef90161c0a776c80d0e413bae37e874c8fc3204c3f04ee98e9a020437e871a827f012c09f4ee7833e079209fc0cf027d3b961678ee381021d8c770c80b0e253b7e0428edd810e0e0a76dc2c50fe706940fe46ff8dfe1fca76cc01b03b53b5e0eb83109dab012c09f44a38a56126431484a29da706bc0d886bc8e031c044044ed180c2115a767c6c90c361b823b5c8130ed5139e36783d309cd3a3e17783128b231bcc2c88e8f10213b36746801c9d970bc41894ec98b1a1eb4747c8130f951db63798e8f0ed91fe63fc86ae8f5f20143d747278e021c9a3d5c7ab0f7720743dd47b7903a1eda763c35906b60bf41344ec5900a1db2761c017003216ca760c19500c2055a75fc2c104cd3af615f82689d770f042274eb98856113a251c6e10b1a200c40287cc8937126c04484a29d6f00641e141a98352069c1ae4eb586b20d7402681a7058209a2759c23f007d3ac618780cb01dd39d61cf8e749d5f013c23b839f08793ab606380ee8bcb179435e43f787ee32041f98c7287ef3a7c64183f718e13aae077801703bd3aa61688ea78e8a3a9640587628af711f40bd85030af53a8e405877e9d43022404981969d3f10241f88c749d3b0f8474dc5e50bde1af274cc2f106213a5e047801c9d2b1984749c6c10b863a4637987d71d1f201440a4e8d835206ac35e4e8b88ee0f7a744c481012d3a1e06684c09d0b11cc0b8857a9d0702d40b681969d0302d401d4e7f818e03c273ec473094139ee05b823b007939e611f803c9cef0af43424e75809e11dc21a4e67809e0e647334e7388e215f61cb83e08af315f404985789ce311c42504e6f817200f2736c17108e615fa735c47107c139a605c803a9ccf112423784349ccb11c41ef4e63897212ec35d83111cc3074400e4e5f8de61eec72ec81d101d396e161826a9cb306b41334e5790021f5640987d48ebf1b942ab866b05161bcc3af87f5102d3956372855708321512729c0d70271394625984b50039393e2a986e50ad212ac2a04e4d8a26124c7234e4b8cc6157422146e18d7e1b82724c49509322d7a723c3d30821) (q (ReplayFast.packedGroup 6 0xd240b288e5182f02bc1568fb500cd239669280c302ca0ab41a481411ead20760168faa903702ac779481982be3f3a40bc0a71ded204e1518ea48eb30ab43ac404180823c4a408c02f1dd11da60178768901b0a947b9480b855a3e9a129c04504a520160238f6e8ffb11b42b947f980623cba1fbc60f07ed1fd61558f1e8fdf102c74f4037805a00da322c6e30c89190e37186428c831b8c32045418dca15022dfc6c10b7d170636085c08243010c09041e5805e079202dc04100b5095602282548247010c09141278086049a02bc04100ad106e023841a87ab00c41ea4125808604920f5c02f03d5079e01781e683d300bc0f4441d808e107202cc04100b10176020805c8fdb125c725430d8d8a0c32266c6c30999134636184d0899f1b0c26744cb8d86132a12cc04504b1107e023841e869b1b9c1a645458dca15122a1c6e50a850d463738350869f1b9c1a744c98d86132212bc04504ad170e36085c28b771b042dd45bd8d8216f23f5c8050ff11ee640287b88faf20143eb47e7902620423d1c8130f451d76409875c8df31ff437c47738ffa1dca3a0c7fd0e811c8e3fe87228fa3202c7b646f590161bd23c5c80b0fcd1df63c5877c8ee31e2c3b847618f161d823e7c7d10f9d1f0e3e887c28f671f443d947a98fa21ea23cec7d10f391f963fa87e48f4f1fd43d3479b8fea1e6a3ecc7f50fb11bee40e86fa8fbf20743ef47898f121fba3e4c7890f911f1e3e387ec8f8b1fac3e247758fd61dd239dc7eb0e751bde40686f68e7f203439f46f390361bca40ac8190de5204640886f2901f203c37947fb902e1bca3fbc8150de51abe3fd86ae8df71fdc357400f8df6003a37cc6f9001d1bde37b800e8deb1bd400748e3814200b479447538692059415683708ea300bc7c3474582be238a395c4711e891ca63728f4e8e43013475e4715809a3afa389c0b91ce11c3e05e8e7c886b013c21a406d809201b2035c04900d510de02784368877013c21d426f809a09ba133c04d04cd09a6026826884d701341354707809a3962136c04d04d901a602480688b3f012c7294139809604e209bc04b026d04f6025813c89170e7c7454347817239e208fc1511f9102062458d8d1b9a34ac6d982a50086067c08f8d49014e0204664827704223a92040cdcd023e3524695815f1b66010c79d8c61095a33fc0638213014e067c152802f01fa0404042817b1c06167c1388f33028204440538fad0e061c1c40587fd0e261ce4040818b08d2161c1a3459f8426067c152802f04aa3c7c3a985d7101a1c540408f9708d237fc6fc8e7309ee37d42028e00895b057c472434b82aa3c621a3ce0109ee37e208fcdb3033e34ac0218dcd054a3f6c67f811f1992027c13b8027028e3d2a08fcfdb19fe34ac3878c610042373405180c302da36cc0cf8043054a00bc07e8103002e034c0688fc90282153c1a3807d02ce380c27985051c021af40868f230e061c14405880d0ea2047c3908255122a038c13882730b460c040f08d74868f008410980a30186067c02182a5005e0d1c0868e0109ee13cc6fc8fe11c050d1e01082130146030c0cf8043054a00bc60c8c171e461c0c382880b101a1bd439487450ea21c84007812102463c54773825501ca167c256834b068e1b4413c85551cb91c3e057803a89173f143958fd9054e122c3878d25186e32b46938d1f0426010413b819f04aa3c347de470f82ca1c3c0178f4918aa32fc6a280a30426007c0a281111e533ca401b4f4980860a9c1a4819f04b23d241098f789e930a9c61d8fc3184d1c3e02182a71b0631346a18cbd0692028c0a2801f04ee3d22245cfcd1a4e32fc62a8fdb19ea042c0a38d8318aa084c051802f02ca010c01082a71e461c0c3828707101620343fe87130e1e1d9c040805905a610fc22c848b1f4636f27f0c46901023ba438a880d0dee0f3c0074fcd854e01147e68d25186e32b40cf80a304263f7613b8ea49f9b01147ed82a702ca0d247ee819f04b21d543fe8fcc9fbf30bc0a38c269fbb011465e8cf104ee030c0a382570e5e04827edc16d1de11cae7e2872b1fb334a46c487499b5e010c1a482b1033e1d22471c0430186050c090472b9f8a1cac6938c5511c60e327ebc5af00393f56226849e91cb028c08381431e523c8a3bfc70310161dfc1ba48e39b0605b407e80c719ea034c08180af0426028c017816500860a9c7ea8dbf09ba04347918709063a1fac4718775068214844724fd58146012427b84f31b7237042348ee504e201ac1fa83ef1b7a11346da472b8e560e323a4c2590eaa1ff43a44fd38ea620343c083729f9f041c0a188e79eee0622395cfc511ce1caa7e6c2a70e931d24017831d1f423b9a7e5c0a31e45239e0cf816d008a0a9c07e8103002e006406080d1018e3f2c61b8ce50146084c0108fcf1f9a0954189827104e60c740858d2311ce07847e8c5a30ca93f3e0b48d350a0613cc69783f91a653f360cf802f008a1d543a987fd101a1be43a48715001e3c5404083cf0bae11641f08d2e9f9702bc7d38141032d1cae7e28c4d1a4a05b407e822701820d240b280a3005a02bc02282a71f920504090872b101a1c543b2808105a6116424784a11b393f2605781969f8f05b407e4f698562010c0cf834904b21d4c406878102ca0c747b44fc59d020e327e1c09f04ee05143ac4fc18182) (ReplayFast.packedGroup 6 0x1c2c01b8025199604346688cd309da136435e85c9078d3346207840b07f2335c6688ccd08e23c5627f8e9c9aaf3554388839d033e3d6464f8d5706321d44775870b1e2a3f2a6abc39d033e1c447ac8d551e2a355a7acc0a3054601147ee4f158216327a6abc067073a05bc0518033033e0a8c02288131e2a09c413b8c9f1f9603f4381801701a23af4780831303ca076c7a782490662171c32a88da9aab1c44051839d0546019c0408d571aa701140858ceb005e045c6a98179018e03f407f8f5b063213dc6aa87511a9a059c7abceeb1de5355e040871101460e740338f451a823d5c0bc8f590166354406380fd06321d44775870b006e355c012840b00c2352c7c48d529eb3031c7a28d4101460a8c0bc8049033e03f407f831906520c843a887471dd63c743858255006e09c4012806b1a9611340868d51003a102c1fa8e8d1aa613ac6a64d57806e0094205840d1a96354c6ab85cb09b20f22397c1210e5e09627abc0810e220e740cf82a300ce33ac7e587031e023cc40f2825504b20c64138834302f23b741a54f4f81fa005c0f081db0492171c32a892e9e973a340f04f4988fe15f27a3c0a31f9600dc0128d029e8b028c15182731d491d263a487549e5f1a2c1694f138bbe117440847118e220264040803b1875394e164847502f2025a388c39d033e0a8c0338e531e5e32cc13b82550eaa3d74795871103ca0c647898f3382f23bc2789ccb31f7e3c4c6754f2f833e0a8c7408c2704ee09543aa8f5d1e561c440f283191fb6309c7ef8f13185d3ca63a58775067d3c8e1648f1f88fe025a78ac045182e204c13b8cb69e27009c02b4e53873a394c7898f3b18753c4e0cf80451e0e09c44094e53873a02047298c3a85a30a8c16882549ca7067c0228e5310253bde0b38ef388d21c6a75ec01701a20c4c0f04e8b8592025a1cece8b073a08a410e8da31d66359274fc7bb0ad61502745c0811a86029c74f8c4d1d16029c0af8111182e35947738cf11de609c477b80251b223af40a08f190166365c6ce4f0d8e061c2438587d10e761bf40c7849105a53af6088802d1df211646cb8ebc9def00b405382a3008a00dc47187030e121c2c0a087d10e761bf478c818f05a602cc2488d9c9de70a8c02282cf10261d9c0028ee99e4e00da773c15f028600844714d9f889a01aa6cbc40b081a0fd46cf8da31b2e3b8626c85cb1d7f0e5c1e34ebd9b3a02cc7ea4ea5833a008c12a8f75006d3a7e0408d43014e3cec745ccbd028a09dc1518045008200144094e598052067402b8f4704a9394e13881551e69305e0228273182d392e0858036982f0674409439d844e3132086c39d07361af2040c38900cf020418c8067021a305a6e6c0b500711e0e0a38782821b04341c6477f902a1f3c2c6448d854a08241e6c09f00520a14020410d80ce08440408067091a349c1e68cbf013e36cc0b28043054a00bc7408c55003e04343a38eeb1e021dfc790871b0ec635a422c82d31832123c02c8dbd087e3e8a086cdb3197e315400f816d013e0a9418c81e503d206640cd8d6918320104138810d19ea031c07f86d9065a1aec18781db01e6078412485cb1b6a136c27b83ef1b71043604f816500860a94017810b021a3b847e54c1982da05040a38cf5018e394a3bfc09f1e021d8c1528285059d1d6e3d48814821b007c04f82a502ca1dfc01b8c19021a36fa246c067054a0f340408319033e123465682770eb60952246c19f054a12343adc7551e5608440f247499e561d42246c25904aa0d2413b8cc8879b019c79d83cd1b9a1d2469443cd9e76019c040848d1a4e36cc62a8165079a35142568cf502220c646d980a304260a943ad81e5000a066c47180371ad205043858e590dfa09c47de475b9b66028c109874b1dd63c0439d870b0ec606247b58fbd028235a41388e58879b05b46d9816500860c6408f8cf501860f340cd8fc90282042c3ad4c1988b2175c1e88db909ee0f923adc0210186028c1098db302ca010c1528051005e3f2c38187050e163e7c3e88eed0dfa048409180e5068a12a42aa8c190eb60b4c16786650519306622c80af0f76150422f84a11b790f360b6811f19ea00840518213054a00bc0f287471dd61c2c38d8459103a043437b8dbf071e0f347258db8903b3f2c08f8cf4891b019c1528f3b005e020418c8045033e30647458c611a56352410980a302be12b43a88cff0e8e1d2c7758f1d0e761c2c38d825504e635d41388e5902820444051881d031602cc2468dfe9d17067c15283191d16084c61b83490ea6096478e87809d17067c15283190ea21d1c3a58f1d0f0a09641a48d1f02c20dd272cc0c71e66394e7588df981fe1b641964c19833e0a9418c8df918c2084c3a887471dd63c74385825504e23c1c60c8cfe9c9713dc1ef4df986323e840cf82a50ea21d1c7758f1d0e16096412a834904e230dc7838ce51833042c7e54c179b9a34a46d782ad069205940cf88e59f6a096240cc3011f651e0e061880a80cf020418c8d251b1a360c6c48349055a019c65e827704ae1d5c07ac7850ea5019e6928d8d02ca360c15683491b12020418c80491e76313405188e51a860dc440c87830f0233c43b98f1d018e096412b819900160674138801d1eb235940a0806700da02cc07a83010222089c19f48e59a4a05941a48c1711ca054467848e59a4a))) (q (q (ReplayFast.packedGroup 6 0x375218dc2870102140c27b87d11bbe377439a858703150a1e07f801907bd020622e845f1baa140c6ef402b80560c2c071402780ce0e7401782a50102349c0218211004e0a1c62a80a30222045c0858d451b7e33d40b78fdb018e0c64194832101fe3d6c27684f71b821af46dc816708d20fec38d8dc31dd607940cd83ef1ad236d42e384d9060b04341e342878422349c02182a5005e3a046a280a702be042408a8cf51b7e031c0bc80ff01fa3d6c27b83191b8236e4234871b0ed23bac2ef81e51b86066c7598d68804f0e7404082111a4e019c1828d4502be009c62a8287197e0a2600f814511c50a1e01782a500860844053815f095a33d414482871b790a26063840b1b7e3d6c6e0845f1ec10a1e05380b3050e05040c488e30e7a009437e8db5059e1134388428781663c640348271089a0b3c6da8767004a3ba2013cd451a4e057c0538211054a0db40bc848f028a062424687390e7a35a479587730dfa009c40b81e906820cfc0cc8818804f349c6a280a7054a08440af814503121ce439187371e423bfc39e86fd059e0a2414383190636349c6a2814502be029c6088c1301fa0304063812119ea0d34013877d00b203942b086f2891f3cec65f430581020c1404c80a300763152182c06702de0e740408d271d020c1465f872502ce123c6e0470f8902335a247c21118aa007c01b87051dda3c843818f01054a123c0f281990016066c6b4870f19ea031c07f8f5b0a0636fc1fc8db88e1f315400f814701c6015c180827103b6078412485cb0e1e36d42008dbc8e4b00bc15280430422315400f80370e061f4422c8f011f3e05bc24781e503d2002c2eb872501fe006406383e719ea36e40a3845d08d2048c6de8dc10a7a3a12392c5d718aa1c946e0845f08d236f46dc8e7309ee36d42028dbe8e4b175c22c85031b7211ac66b8dc4891f315400f80370e161bf43828eed063203f47ed80c119ea051c071830b091e35a2182c081073a349c740830500cd19c619483210d79172615285db0d1219ca182c16f054a084462a8049015e0c140b38dc10a82371440e811f1f921c0c382870b19ea05047808eed0dfa030c01080e3061635a424781e90bae17842488db88a830b24744449188fa32da247c30106320cc47c58f4e860b02bc02482a502de010c017836d103a047c7e487030e0a33d40a08f9f0fa23bb406180210246048422c80e301ca12a42aa8361012e0c14164834d1b8a1dec236854086970c040cc81da81030e740cf808104ee027c0228211102502061ce80670e4a32b41088081069617240888f3b186d0d2e0b780af023e33940858191807630da040c39d0e4a0844656819f008a019c04080a7102609c4247815d02c634d479d8c37069612440598d311a060642248cf190282064469884731f49064606380fd1eb60c6469987510b161d2c39d81908697123c0ae8211033e029c022881304e20a946728fcb0e063c04798875104b20c641a18edd02fe0d2a247c0a70422305c691819f008a204c1388671186e1244672848f016634c4206881b081634dc01b8d33004a0fd46968ee11a5d124605382a5005e00847e588e30e061c2438581410fa21cec37e8f19031e0b4c05984911a6119c6108819f014e0114409827100920a9401780ad1e6a3ec40a08f2b1df2062478d84590e7a1bf40bc82d3012e19c41648d3881031c940408d1e99a711cc2c04cb78a060f92392c045073a0a940178067196e029c0af87250422336408a810919a6327c0bc80c701fa03fc7ad831909ee33543a88f571999340e0a08f6e99b308440bc815f02fe33640a08f6f1f7d336610880a7054a00bc77c818908b21ce439e8f2b0dfa3c6c16985d70ce2335c66c4725996e0e740338f3b1eda0444109815f014e067c0228725102609c424780850426067c15280c701fa3dbc18c8141102d123e10980a7054a00bc78c81411df2062447184590e721cf40128f2b0dfa3c6c16983d10bae123c2508e130afa387a40dc0a7008a0a940178f0c8e4b084c0af80a7033e0114152802f095a204c13887250166342c2058d0d1036343c7868d0490370114152802f10351c960248f1900d6050477c88e30e4a00942268d029edb057c0538045054a00bc1088f6d022a042463c8c2f02f2031c07e80ff1eb60c6427b8c7b0ea23d5c6374f6d8422057c0bc8f6d0282050c6178f6f818e03f4077831906023ca43a84f6d8422029c152802f1df2062422c87390e7a3cac37e8f1b05a6175c3388cd718fd396613e8e58873b34941ce8d829ebb140c1ef4f5981660aac0cf802f004a3744226806b04e209543fa8f1d0bae3d4c73983d11ba93d1e238849c9e8b02bc25045418f861502682c0891e8e0fd46828ef7872e13bc1ef4ea9872e0f0a745c01b078917262e48d1e9aaf0a942ed86891d52079a6aac45f1aaa05f46ef4d5588b21184688c0970592378a66bc2c90d0933460e4801c835306a40ed472588b2342c22f84611a1e34440be8e8a801f1c940074cb7873a08442e4471184e201aa2e4c39d033e0a8c0338711014635542e48cb304ee007c12a87551e4e354c01b45c99aaa1c441ce80671aae05bc051819f005e0a8c0228f590b92045c6698fdb018e0c6407f8f5b0ea213dc66a8eeb1dee33322e4c19f02de3d640518f45196e3f6c063832906420c6407f87511dd6) (ReplayFast.packedGroup 6 0x4946568e7b1a4609f406241258556067c7a18f351a4609c4062c20b04aa0c743a4402b80ce0aac0cf8045005e009c015824f06360d2c2438bff1802318461d834910161d6440c8f7704b2000c062827f05021c340c587571e3a01642ae8f031ea6203c74f8124890f0aac72c88230556396473d88131a810d2e02882ab033e05040a28fbf187635241a482590eaa1d047e080391cf603bc1038d41060200a413e81c2849f0aac0cf824f069631841a481650f06096461787571fb61e1418c837686970aac72c88230556067c1a4880b04b203043aa8f2b1f8e0c643a882071b99093e02882ab033e05040a3824f18c23f7c1a4825910361d5a127cf6919fe3734103816d1edd00ae03382ab033e01140178027069600ac18d803b18c2309c61d834900923ddc12c818b0eae3c747818f53024a116429e856b18f605ec2bd809718de0af42358c7e80570d2c03382ab033e00ac6308349101609640618757103630ba015c34b00ce0aac0cf802b19920d24405825901821d547e380391e560c643c0402b8696019c1558045005e009c024802b090e05443a28cff0e4605b404b8e7b08b20c5c6ba87170616059c46d8e030902194a015c0270696019c15582bd049e05443a28e0719fe030c01f8e7b040e09046ba8e050056176c256871e8e47030c391802b104739ec6ba47458556067c1a482590eaa3cac3a2803e8f03081c3a8434b80ce0aac0cf834b063600ec63083491fa609621b9c78506e51d161038737863a1d421a5c34b0282019c155819f008a00bc2438c61184e0d240b2804904b23c747a984591f35121e03382ab033e01140178027090e33241a4816504b23c747a9845902da025c1ad8822890f121c79a471184161d42243c2db007d0d2e0a0824f00cd0c6e0b2815f1a91093e01382ab033e0b5c1278cc904af0d240b2831d11c9093e7a18f35188231841058fb880cf009c6928d830e4a31340338cbd04ae0d2c6a1815f06360aec04d801f005a010c4718189040e1cdc39d82231e423bfc6b2805700b209c42438719049e1d1467882e30e2202fc6ce4487887e11642438d9d017e127a1a5c027070a095a18dc145070a350a12bc725189a019c65e809b1b0634946c682ad0692095c1a5831b1a850d2e3928c4d1b0636341568067197a026c12b8e591aca007c6928819103a081c386805900ae09c41a58cf10e22367421f8165005a010c013878108b21c6440dc78510351e0605d849c8e2310046cb8d908697206438f80c30f060d2c07142579a4a360c3928c4d00ce32f404d801f004e05140a38d4319e2239c01b87111a4a32f40a38cf1040e009c0a28d430176360c6c68349055a206c3c08f1d04ae09c417147119b1a00b440d8d8d02ca0d2415680430f021e1477f8f1d0e320964388800b18b314f409348e7828a350c0a38cf11b1a1c0c751881b8ea61df618c8fda8e230af46d2846108da36747368da080cf009c1c38d251b06019c6a18d8d10361c9462680a11025019e40d8711040e009c3928c4d1b063494473815119e200843be80c31032202c38f8199033a038c0338d6490371c440138725189a050440d48e78e4a3134388802710373d0c1118d648e23009c3928c4d1a4a360c40b8d430142206c388881d90321c0c01b8003000a202a40cc349055a3e7c79888190016096240dc0a1016205047a18d651e3209c475282ad0e2120661a481650241205e1c5802690270ab41a4831a8efb0e146c6477b8caa1ae40d585a30626077a392c081004d1c461c38d8c8deb0aec0be8f908a8305f42a044c381e203dc0658310875b1a14341839d8b52195218dc15f11cd020605b803a80cf0a5418081da804f019c0138d891a5236bc01782ab0086020418d8c591f42044408b810b1a8e377467c816f023e3f6c0638cc506323d6c07f809b0ea2377c27b8eeb02ce3bcc6ea431b9b120c6c10c820b1bc23acc6b7431b891e36246d7819f00860aac79d8cc51d02351c0af8109022a051467c8ddd1cb2031c7ad81791ade03fc6ef8eb309ee37846ea85df08d22042040c0271a5236bc6c48067063631647d083ad1a8e057c040828919890206050815f02f2010c155802f073a02cc6ed8ee719f2031c07e80ff06320204796439d809202840af817900860aac01784c31baa0e743e88703006e3d641fa8dda89870124050815f00860aac01784c31bb63d6472980371bc61c0c38887d0898702840af817900860aac0178ee71aaa33e438d80c71dd61d4418c840b020a13dc6ee4491818e04121d6cdaf05560eb404c8075014a026c6ed8cc50092394c6f184911baa178478d874f0f1219da248c4711e890eb60cf8043005e1244662801f006e1c0c3828f011e423bb43a883191fb633e406181470dea039402c838f098610fc1d683c31ba112460bc819f055600bc02480af0e4a175c3bd8ddf0a8212446f185e11ba91dee05780490086059c3bd845908da34423bdcf530fa23c743818255006e09c40108f0719f11c9615587f51e3609c47758f070e1633e401080368e230aac03e846d1eb2377c01b84910e06175c256cf011e350c6e18d8207007d0c6e0138e811b5e019c18d848f813200ea246c5d707c10e7622c846b1a210c6e6c48d2902f2351c0af819f00860aac0178f3b198a051472c8d6f0076022405c8ddb007e08fc6f0831b1e26)) (q (ReplayFast.packedGroup 6 0x123e3d784ca8913074c13f44878b4e169400e43d1896215220c8c55503210f3e07683148743168c2e743919e7e1b821c7c26106ad0d46178835686970ba41a84345834e09a218dc0ed062d095e40187e2833b166c3224191895215120c6c02f0f2a1e447758717000e079a0c3c04708ce1f42090c049015e025a06bcec1012e01240ab409d82e202f47c7409b8b52193a039c0731bae10146e7407387de0fe46e940718aea12dc2a4406f82e6033c09b4059816e3e3202bc0c902d6052c09b403583c607741798312804f04dc09d80d70a91002e139819d05a1000e01380030016020462a838b02223512005c003001600d40058099032201cc005807500e202640378003004e026c02b818d1876016404e81870576309c0908049018e05e437a80fd01fe31ec18c84e50ea2030c3a5418d891e002a04dc0730016009c0408c3b015231da02bc0990076026a005c0030016205c02b81111a3d015e40b800b00de000c0c6800300de002c40b811100ae352211dc5b11fad063615582170222354a072c5f50bf61af202bc21700ad002e03782ab033e00bc0228003004e01cc3928c371876057c04d800b017e016408a82bb18f2031c0bc8f5b01fa03fc63d831909ee31bc2348f530e363c7477582550ea209c410382e28017057c155819f005e011463b800b18c2045463c80c702f23d6c07f8c7b09ca117c2c48f530fa21c6478e87350f8a09642b6811d0319002e0af819f005e002c22f845d18f631bc063817b0a0603fa04dcc3b021230ba02bc2ab00ad01ce037802700e630dc1c280598556067c02c4073817600ea037c0030e4a313440b81111a85019e1d183a10d79002e02282ad06923bea001c0270006002c0338c5501420e2c6a24067891e000a005c003004e0394050800b0716347a005c00301ca026c050807300ce009c005806f1965030e3e2857080df01bc1c28cc880df085c02b400b81ca019c0138217070e01bc00180e50142019c0cf80730186002c6a440c3833e3c1c13882550eaa3cac3be875080df000c0728067004e08ec10b82bb00920294050819f00de01cc04c802f070a33ac6a880c3004205e47298f951ab235342f08f1b0fea1d1c13886f70722367c6a5424f821a0f0a11dc00301ca02940508067033e01bc0388073005e009c40b8d4919d635441a480c300420964397875502823cac37c8f43071e35041068f1b079e175c7358d4c81cb000c033802701ca30dc11d83871a5508ee18e807100e60264127831d03471d2c3c2837481cb009c1c380e4834312bc26d4121840e082c7b18c4081cb019c0cf800300e6123c02cc25718c1015e0cf800b86920c743a482588007009c1c3823b0006349c6088067004e0b2c6d982b102ca085c18e82891ad201646e1823d00160ac410b831d051235a40b28c110596030c01080370e061c147cf8f011e4207940cc80e5197e051c02b40e5842e008401b87051dda030c14a8f4303b6050418080e280b336cc1588217063a0a246b4816518220b2c072800b99ea068465f801f006e1c0c3828f9f1e023c840f2800b0346015e02b8121024601641a2875e834705146a28c191fb506861588217063a0a246b482951e863c1c0a08d4511c6062400287391e560792072c2b1042e0c741448d6902ca010c6088c13005e0b2c0618021006e1c0c3828f9f1e021f447908eed03ca07a422c81a30342176c2ee8dc5057a0c6c65f814700b20484091805701ca19ac1a284a905161d84357431b809202c47a18097028205b44718d448513066c7b58eef03c90a0623f83e084ff0bbc188423b80061c9462a4003804e0e1c00141c388fa0f9a092c76d0619031611e82e28007000c062802700ce04946958217195a007c01b87031e021cda092cd2b024a085c0b08d1f03861c0c7b580371a4600847a1815119c9070e155819f1e023cc43a8836f04b1049669581251a3e085c05882ab033e0c743a887470e963c7439d82551f5e0622092cd2b0556067c10b831d0ea21d1c7758f1d0e16095401b827100423c1c67240c58006019c1558045005e009c06280b1017602fc18d8125199235246ff801f042e3b9c205803719fe380438180c71eb61f4422f8e02824b0c6c155819f0692096410b8124818b000c03382170189062e0bd80fc818b009c062838b063504961558045005e1d5478e8f271e563d4c01b8f1b08b2009400f83d10bae332c2be8ccc818b009c0338003071603147dc8cc905123522062c2ab024a35247738cff018a01ac78c814111c600946fa844d1bfe3dc42058e00824b0aac0cf8045005e0d2440e825902821d5478e8f431e4e3cac7a98f6b006e3c6c22c802507a2175c6bb857d1af1031613882951d4a35d2001c027070e000a015c5a30b99000e03382ab033e01140178027005602dc05880bb017e30dc6308c3b184e0c6c63b8349028a3ddc39782591032062c0018f1d0e1a3d4c24480588057019c1558027005634ac61b80c51a3e05840928cad03860c740c4873d0f0e0dd20e1c19f0282052467280c70072081c11d80ef1a460c0418e802904fa070c19f87750e85093e7db8750824b031468f81610556067c18e8fb11e56049418e8710818b0aac0628141049e32b472c8e7b1a45093e0a88ce5063a00fc73d82071a461d441858f28824b1d4469182191cf234da062c2ab033e) (ReplayFast.packedGroup 6 0x392a3cec3fb0f3937566ea8dd69a1b15546864ab382ce2aca6acc65b1ab13b9e05f8f4698f30aec63c40c5817e0312083c1071dcd094e1568252900b118c40247fd82d21ff23fcc2af0ff1151e0bb8546995f05dc657416d82da03fa617c65b185d365e0bc8d969a73196469c4c3b8c2230ea60cc2c7183138162f38e048e0f0afc3834f4f9e9e01aa7b5c439086e12c41cc84e09ed309a404a84369ec71aa42a24f61826215327acc1311eaf152c35d835c9e9f021c0448269003610da7a2c4810586025a77bc47d1ded3cd624b858c9e6304c47764f2d85ee0cb2794c0df0a213c8615c82029e3706941004d218cc216ea3f9c6b90c11082e11787f283cb066c10581e483d7067c0f54cb586d20dac5114143828632d46904f138d9e1b2c5fa4be18c4218643148be09e230fd46f143f79b860fda6e9c35d051e3ad23f7cdc319061fbc6434dc39ba6370a786c62d0c5227fa77dc3b316d13be60cd82b103c93bd605680689de708f414785cb1ddf069c0ee4eed8962152a774c1770f013b8635e810d1d4b16b400e4e9f872e3992744c8eb11c20cc449b4e8586ba0e0a736c5eb05011c860d687209cb30ac418e87689c3f044405080368a8f11e42a3857e9c2716bc214864e9c23013c19583231da61af41d3801c8cff0694102467d8cfa025433f4e0784c20a62702c6b10d6e08dc76982b903fd1cfe39f874680b70a941428f1100b5380e33385ba9b3f17846cf4e018aaa37fe25484c89beb19843474dcd83363732609cc130b2932be2a38138828705240a18cae9bc7378c20084071c49378e706840d1c21378615287689bbf1adc2704ddd8a7614e462dc4af09c11e761f98c5a80b70a1402d44118f3a10426edc3b10e0213226ebcdd71c1e103c7084dd7880a101c7144dd587de0fec1fc8e1a9ba70fe41fa83fb1c7137460cf88109b9f0aac78d4289841a0a226e6c2091b6537162aa8d049b87370c205840d1c51370e711840f1c49316e1f68c68986b166c32d85bc985b316c628479d8f3a2022615c63b0c7216842e9460b8b3216ea303c60b0d62181a38fc4af0e3d3096215864e9847019422b4147828e30b461081451855051e6118c25028e30d2611c1490286308a6e0c1c10cd2170a6dfc6611a4d32261fa83f3191136f60cb8cec98b7082462d4db983b21d063a083109b6b16843044db3854a20426d7c26f05ee0d626d2c4f701fd36860cd8d9f8566079a6cece9707c1365e1628f7c9b23112c6c6c399086936260b08ef49b073b4c0fe4ab38a7e049a1bbc169056a0dda4c7c4b9074e1af24aec0cb05e603ba480c399003907ae15581ea91af108c03846418ff61f9432047c18fca1f02450c8d71202228406f898e9203036c070890091af235c4ae80dd156535e607f8011012d35de0ff8013012d35d636486e09adf19ac2214d69895e359636c86bc9aa7199c6a94d59876a35562cd85ba9aa70ecc31185ba9aa305bc6084d4d8cc2156c28f8621076a1cba6a5c6a9098a17026a4c06b02ad351e21584549a8b1fec3d384469a871b642844d4185ea03ac18a475b8aba1d6c3f64d398cde16743204d378222045c2ca4d3580ca0a6a1cec04f009a0e72699c049009a0a72698c049009a076414e4d2f83a60a5a678c08f0106013c0248cf08da31b442ce8e5c9a5b12543474d2b8b321b0472e4d29809e012c2a64d279826163a692c7b30991348e20c8e4e9a3b1ae41884d11878e1152674c7d90edd32c62cd85bc995701346558cb1028a051c6744cb1995601240268c95028632c2687c60f0b9d34362918d058952132a681c04f0096340a288c4a70a22132a3dac7710f69340e258854e8bc7178c35e4cff8ff61bfc3474ce38ff61f642dd4cab809201340258cab1a3a05246714cf98fca190a1a6c6e706c60d3243fc87f11121994423487f8cb2197c424487d90fa198432d888890fb21f432c887e99eb004404580fc99e312842294ceb809e012c7a64cd98092012c0ab4cd58e02132a666c04900960562665c08f01061282247c48f0fed332639e84c8998b1afc3708801197f1f543f386a30b7932d60a38cb4997b0afc0d681fe8eef0ae40d2822f03fd0d3632f8251101e1ddc1a641b3836606d435e4cb7834a08cc0ff4cb388ce0e542f083d498ff1e0c21e4585856205a438b45718b0a15c263dc17506aa04da63cc0bb02de025a63bc47f07c931be15b828f18c3069c1334c5580322ffc72880f09883310462d82171b1531061148211044e314261dc6610f2930de25b856a985f166c2e04c27817a02bc6504c198bfe0812609c7cf1029304602682c1012d30063288eae97ff16ac473c6d70d79239604480870d05236e16f80630535208e0b980cf02092076277847d07c91d7e23b875e90370d5438a4819816201aa40bc37905ee0d5a409c06502b5202e54d836714851e562cc85bc8f0712dc2a54781819204da3bec6b70b991db625884da8ebf0e7c1f047598fae1f8a3aac065053d1d260dc83108e8b1fec37f86928e87112c1cc83c28e831ae42e9473d8f66205239cc4b109b91cd6178835c8e5f1eb43ea85bb0d521322392c4b109c11c8e0ec83148e3f0f0427047118f461f2a386c4af09bd1c160eb83168def1fec3f286448deb12bc26e46af8856153a2fac3c10ba517762d1864e8af710ac2a4456b8262152a256c5a70039)))) (q (q (q (ReplayFast.packedGroup 6 0x124c7184bad9fe2205c08d87210e523cb436c86d71759420e36b81f50b4218c430250818d8a2f5c5358bbd0dc60d9c32f908107560f0481e8b610ff610643d38d6f092a2f6a840cbdd17ae29ac32f83670dc62ef41d286c517b6420481e8b610ff610643f28d3917a60cc419c8b0b1ed227da840c45520e6416283fc3791e593f5e35b85a70b4a3f5c270507d8b4e16846ce507588ea1282839c0491fe2205c0a78f8909c2098c72845459fe2205c08d824d0a8941be7c482b7071941b617f86bca0831824302854788fe0f7a1d2c04f074a11e42a3857f16e302440be8ec6874b0c045b88f3115020e945194b7196e241b4837865f06ce3cc437186c5082e41d43fd86f3101e1f943b887bb2082393c83950419e62105c83c8d39208210e621c843b0126006407e5041878241042e985cd037241ec173830d0662036438f8bb4a0f72bfc58784af0c621b54805507996262ff483bc335126941d62a99073979641c61988b06a0df3cc41d2506d9e620e945ee905986622c2a805ce8d03b50e9640b83a50872402c21d50418d6e41621d2c3c11fe2205c0968f89010e0254131843d074a1284820504d85ee4132835c3792003205c36c90009f571b945e34f598dca3eaa4becf591aa225f2834cbf70cca29e2830d06117f1419e1b38a7a9dc3007417e8ee0a0cb070474950638dae400a5b8cbfb14ef0cec4984a4b94962dc43358a76a0c3199453d4a4b8cc61994525505f8f721efa5f1c6290c462f8a82ec6cd1621416e6b48538a0b30f0427086b90b4e0e9c81f843d0192024c23790410271415e30785cc9347157c2a989a2a0ab29ec3348be6a0630d9c0e09030a0a7414c2ab855316bd414e5dd855d16a9414676286ab8d560c32827c367129941368008356a097197c54050499796154c5ee50478dae16b435e504581623c624d2c9a5177615644d749a58aa6157c4d250439546155c56250338d6e1acc8195041809e00741cc8457029e138281fc35d06b20b04134495992b2256c2ac8ac492b3154c2af8958a07b40f42a9855d16ad40f65b08557177940ee249858ca073188c29585bd206f395c370503585ee35a2819c1f90c190e4635f8390a0631fdc817cec50fae0c3481385c0a05312c4814502d8b4e072c2e74f079e0e115a5b7c6c916dd40ae36a86bca053136c1cc83c4a04f0eac06c84e0a04b2b442af8964930b40944c2855d135d40962b2855f16bd408e36b8ee0a03f407c5b090218aca26c280fc55d0abe261a4a9c953154615944ad49538aba157c4a9501d8d8a2e4c8048a589f133e241344af595ea154c57b498b9316154c2ac898c93172e0c2af898aa0370ed480ccd251aa935661da8d591a4b34943ed4ba38952129c5d1499f8ac6267a80bc33116193e262d38f889bb7405c5e38bfb16ea2fbc25485251bb635d280bc5550ab62ee280ac667076e33224cfc5550ab6267a7d5c4a919911e967d587a5088528b61988a2c94570cc45155013876e1cba7b4c37903ea3da2808c36703821fdc3eb83b5185d28ce1988a32a0130d9c804500f8aaa156c562500d8aaa15842ad8b4ea017025400d8268a01307047f0500781ba2382802cdcd192527160df89c49feb156c4b644ad895a173a7f2c33115ed35467f2842302623d642a586b70d763ad41ac85d30896055c7fa8d5099931b0c6644f298d863ca440a5003902e0de48004ff580c23fd27d8cfb106193ca63d98f28a0031c847964fff8c4635627fec33115f53fee1988b109ff30cc45134ff78cbe197450b497d92fa3d3c0988ff581e605627f9c2e706193fc617b837906b13da636b8f2c92fb005c00c8f6892f725f47f8897b0aba26327f8c55f0aca2cfa4bec5610ab6158c4be4fef8c2635d27f6c1d505313fae1d385b29fd314ec6a14fe784963bd414f4fe5897e04d42a5473d8e7a13427f1c39f08ee10da4ccc50f13313f86371859b0cb63f7e74885bc8c831b8c2cd865b0c813f7636a860c9fb3013c72884db09ba0e647ebc0e900393f563668afe9fa7238419a8a889f9f10f423784569f3b013c26d84dd07323e727e6c01908793ef67de8ae49f971afc3608ad89f9300640794fc5867a23827e1c0171da93de624c862d0d1d3d8e48b832f1609258616d829e8f8312e400e46f789a213241858d4a833b196c0ce46998b9a174c0ea86388d2f3de44b046458daa14222a2c6f70d2e1a6432287c10a891bde40786f70f763d8a7e0c1b5034e173a7dec36913753ede30b8d749f6b183c1d585cc9f6705cc06781389f631ab42654faf817a12827d6c47b0d053eae3d7830909953e9e24c8c129f471fc43474fa185b6075414f4f9f81c2037c45347ef803a0bfc3d5c4bb0d790fde1fb87ee832312a40c887ab09913e5e29084d086970d841a54f8f85be0a7a7c6c36106d225e27c5c7e30c893e260d385d29f0f1b843658ac29efb1afc3618ab692e30d841b489708def1b8c37b4f7986c20da44b94f7792c60d9454b47598eb216f27bac65917d13dce40086e091530cc419d833911513dc60d682bf04dd3dbe5fb866117c93db61618682952b1b345444961952a0d944b04f478dc62b92797c5210a46237a56acf2f15aa196456b4f2f8cc2196c5704ebd818e3af2020c09f00813c460558f2e8b0b00bc2c2457188be15c26abc2151aad2036051880c9c9712147884dd78042) (ReplayFast.packedGroup 6 0x1ecc4048aeb1e5a426a21dc4230262012c1de86d5025a3b8425283ab00a6348c8258d6f170a3e4c293843a9f272df47c94b858d8a279c5ce8b8d170a295c2a990a589320d9c851c2cd0e8942862958b8e85170b341454d238846012c1de90990daa348a7cbc6d50afe13ec240860c9a473cb44544d0b8096174c7aa823d03960e34830814d1a46342a7aacf5503b60bf41ab4dffa13e37fc6b78b7d179612a47cb90a1065e10ea850c51f161137fe24887e50dc220043d6833116162c1c2ad8dfea13f3ff45d0509d866214ac57b509b952a1b82837c12d06f204a407e4f97a0963e4e2a28cc893a30ce419889d089230cc429084909da33b4422a83a900c23e4a768ced1089e108404b4f61809635462d385a520c12eee35c85a7207d2df62ad855517752c3e1ac8f9705fa41823dbcbbb09522e32273c4e715a2147c55b44e78a56149455844918a4a2bda21dc91d0a3e2412211c43b0262014c5be8b710ace1604047842308fa12046a8854f07560ef425286b30d6e1aec25f801d0a320d743908fc10c1a183c7f8849101b22c3c3db84e71f0d2c3e28c8ba117ba156c26687ad0f96163424c8bfc8f6f0cc457d84cd0f6620246ba8b0e89cf1ffc56f8ac30f6e139a5b8c08b16e135462398423089d2df66a88f608923014c21d813102aa056424887430a9e1aec278c38906b1124621d813102b201840aa8ccd07122b841ad84270921130623c8580889b01843a1844d0906025a21dc4f116fa10ec2604f97809641ca54fc55b1f2d06462aa819088770ef421d882320e51bce7e09060898313c46668b7d00a60ef4837838909821ad41ac812d153d1306830801709821bca84cc721212f3aec1ab4263836e098c04b50938aa62e12848c55b0aa62e1a837c82302a92df67f8812d0f99146628c851f0a562e8228cd06f16fa14645c6506f8a4a2f727c4c04b002640fa691c0bd1da1342e5708d2308ad2b061bc906f102d13c656084f095c31154227814d094202547634ac180322a7e3e681008fcb1b343648b0e8f9b3fc409480fe89e3342c024849120c2205c00b810089233e24131906088770df424840539caa13c402984b11e6204c42a784790fc9014e02984f1077e0f0421d8aeb0f9a12bc7e98ff10db2012c37990608f9b2bac24d857915a641e469c8a9f15c212642c687cd100618a47c34a9f8a56144c560459d8b3a19bc32144f180a62a7c2588d031e6204c426d84e10ace153c5b880ed08f2160427886f3207e0bdc848909315a54256314861915b9424e5748aeb155a2a242ae8b56a12340fc2138eba9cab0bc4718c0ed06252b865548ac915c210647184d39959a15a45614a9f80a62a7c25784e101da2bac7e984af05ee1b6481a86f31fae012c81f4d238842128254fcabb2116014c72a80ed1a722bac4688a9f0c1e348a55dc6bb21152a7e35b8a9f0ba2046c75a48d191a2235428e8aba9a472bac5698f8710021ef45728acd155a348c5614a9f9caa1adc252805301da34e42e68ad315d62a7c468c52f0a2a234254fc60f15a62bac54f8f86a11f0b2c1c64e558a72138a0b7c16f02a92a7e40087bd15ca2b343948e55153d4236314862f139542063148ace9a7334e4840908b8a72136a840c6b70d7612cc2fa8eb5029e342a553c66b154d41e62ae8553154141ce1ac835b009a3aea52ec8cb0a2e2972838c04b009a0d6a830cebb003a3fce096903e921314c428c89089f9f29843948a5c9d770bf417f801c9c5f169c0db4d6f8dca1b8c5e24d399bba138a685cfcf08a92fbe22a80b30941111e1d4801c80a7014c2588d031e6204c42a7847916e216043f284db09e21bcc81f82f72116111c49b4b578d9a128a3f2c3c10ee30e6421b46f385fa169c35e405380a60e96830865f0cb229fa029d08100a60e941e0903d17961b142a286e507820eac3fd87a717f62dec5408419092635ba1d2c053074a40f45e585450dca1b143fd87e517f62dec20c8bfd1a722fd449b9063088f0cbc58a43a580a60e945e584470a8b0d9c54044478aa61b9422a80490d8a1bcc40a87710f9e3aec2b48bb51fae41cc38f85f5162a03640dc8ff280a70e945f78545078214ac24d805306ce29fc5318a51092e106471784d90612342a029c52b078240f41d586e30d8a05043fd88150f361e9c3e7907114c62d5c5e484930c52304c223858d0e8a10540b18053059a0cec47150718d8a1b8c3fd87a707820eac83d84190926110a2a2cbef20f240f42a2836720d30cec4664545a0d21b8c36287f7100615145e48fb71786418c83845458dc641ec20c854521170c04844c33b1d1141ee19d88fca0f30e9422a907906ce41cc5195079874a11548458bef0dc61b1418087f7102a200c3e78ebb20f215a48445079809241a47eb90730bea173483c860f1f6e0e44366907aa117154c844d07320e141a628585150a5e136c257890e97df1b147d58bc714f6154c1b387f7102a200c3e7906907822fba834cbc70aa63eac3628a7b06ce20543e787f710060e948348bef96ea2fe424b85530a563edc2c6862917de15a437085a1176240d482e506988aa41cc7fd4a4b9496197432f865914991c4622187110b19412e8259068a10f421c32e865f149d421e53c866b16e5421619789169d773aec22a84850b1a142c26d84e30d6e1aec0a78eb50be9245619d89149c63)) (q (ReplayFast.packedGroup 6 0x149e32d8621076a149c80c4a2f802e3fca3f5cbbd0aaa2e3a0d4c1a917b51b4e5c08afb09560b9e17386d30fd528b6538836715b527164e28a249457419c57247598b361a4413a82830eb21d82513d0550cb2197c32d8a6c943f2f243948bb293e3397c39449e98ab62bd23b0c59b0c850a360e0828d0ec232c22b5c1310ad6153c5b884c08fbb1b8c7488d548ec31d843ee49d18ab6154c55749cd9a9a3e8a4bec7fb0b3633e23d8d05f09d11e9e08683c48f4b147c80d46d18d823f82221c4950885197607981548b230b1c6c140e381121602029c0e300a6133609886d0888b024c24e419189723982094c5911a19014e0c88bc70cba064409482f11dae3e240298bd7173628342a984cd1aa218bc5ba8ddb088a15a43d38bb08cbb2fec0c8c12905e23b5c0c8865d13e20cf448c465d9796064609482f11dae1e940c884cd13ee0cf448f44cd85e23b5c02987b105e23b5c2958f890cba284424c86291aa2133431c897d0dc21b1c36586bd1cc627b24bec2f11f1235442548553100220243d687cf0996163406c8569062a27b40e886d520c21ea625c86bc8cbb0bc419e833306220c4c4758eb50296205c1bc8ac1071a3bcc266419182521e941788ed700a619745b089f7171e10641d885250322046c7f88333161519765258053084604a43d282f11dae1ea432e87b193d20cf448347a993ca0cf447e47a585e23b5c0298bdd15022e848258a130aa61974254851f16f613343078bfd09320b3434987f10f5a1e923d3c6d51cc61af2266c2f1099a04b47c48d510b9a173c1de8e608f4b164426546d185e23ad474c459181b20c4a222c3b10926147c7648e00835319bc5e940e3888a2bac2c88053025204c40d484451efa2eec07185671fe21b443788ae916ae2a22368cf4714962ae4368855b0a4205fc3f387f702aa20043d780d921363ed426846d19e8e2ae42ad85211a4d164656984458352014c09480e30ace1e945ee854509ce1b1452581311742156c40a87a917fa2dec24b86d10b2214340bf8bb502ae12dc028854f082e11123d2c053025204c407185671fe206a43d287a706ce28ca3d3c1311fe21b145258bbb00a63ff42ad85210f4e1b8c3fb8d270f5e05fc0aa80d909a2132c1d5869f20ae0e423d3c1311fe23fea3d2c12902623fc482c46d18fce1f2c0988c130b1a05fc2b381571eae3d3c2a644e78dc62fea176c479086d0bae06c815481c704c44be854c801f0cd426582ed05d6003c07144918b421742211d00d0da104a621181a900a604a43d284e70f4e2b3483c8a1f155a12a44e884908f4f108c4e647a589ce2a8c5428ad115622b141d886cd1c021ecc40490810dc1108e09481a90845197625484190a3e12461d884930992110c3d387b08847014c84f900d084612441b38a8106ce28ac29083670dde12a432e8a7b0762124c20c87a48cbb0d9c7fc449188761b142489087102a1ecc32e8b550a3e0ec424984d11826351406c817f00a2056a32ecb7b0a3e0ec47ac449189220cc4513866b0cba28ba513caf10cbe289a248c331160e14841988f5907622bca211c053213e108c2488367145a29a2248cbdd0876124480686c5102a1ecc1988aef16020ec47004a1f9fee2a9c50f49d188322b924e6c0531571239e0aa8159015e01aa094c8170e423fc409681290e030de479686d901fd1bce00d83c28da31b442ae855316791b4659f8557170513365dd8eb50b9d11362d088e688771b8c7d544238846197432f8a4688472d6c3358a66874b169c0e585d2835310ec760842319e206a461b84b711ae15dc2a78427161e0dee1bd8096835333c40d4843b1fe2108c029844d0c1e18c41d284cd07560ef4587838902aa03643798aeb16fa35bc82586d08de71f94379849109cd1bce37088010f5a2a7c7008bbc899b33c42268ec11776014c2e98eb5047a1aec35a8ebb099a3b1c1c68091012a2b842bf853b1d5e1422266c37b06fa025c2108ed0874b0e945d0444d977617342e783bd1d763ad21d2c60f0c620e9455c41a988762eec2118053089a12dc2a7842703522c3c2e983890e86055a226ccf108763b045dd842300a606a42e985cf07560ef43078639161e1b541bd837d071205540ab80d913a2129435d835d207e1c841318f9707ba113433684cd209635bc37986c316fa133c3d887b30dfe20542a289cd15ce3de456846f3970a2ada266c43b177633c40d485d3077a173c31c84230daa27442528b0f0712055406c860f07563fc402986f31152139c84d870109991bce21d80530de62ae24e8d06d1dc11bce7f889d08877012c7b0843b0b9e17341de86f303964182379c1310876012c7b085cd077a1bcc40b83ab00a6296457584e7211a2c2455c4a59884604c47b0843b009617341de86f3102e173c7aa8edb06f62e1c1d5805314b23d8421d804b0b9a0ef4379881711512e1e36a86090c0a3abc5c349d180a627425c3c3dd075910ee30781310846014c7b0906f1a160eac21d863120d637fc2738ab915d62c2684d88010f5a38045664a59a09635bc5d08b7d0da31b445e584a90a3e3e4a368cd6f0d8a2c245348bd10f6e2f5417383670da10e9684e87e50d8a1b844008fe5074a2e1c52c86e50aa60d9c3f3443ba0de012c2118f611a160ef484c83ab0c1e04b409880530c721b5477084a50876139c55c900f0992) (ReplayFast.packedGroup 6 0x15a448746dd8256153a369cc41045a08a410c8c468197032c06686bc8cbf0bec196465d95120ccc4e7464380be055a2c7c4bf0a9515ae3648bae8a4f017c16f829a899b0d9c83243b98a3a240a1a8c5250a6222fa0d4c01103510d161a2835086f7062c284435b8d962eca17fc6cd16250bf61cb83e285cb00ec12442838c2a2fc213dc6e31735098e6688310835303cc666412985061a4a029c6110cde09ea007c00f00a62f3c029800f17ce003c029826302520bdc17881a884c7098c1bc900104c628bc3e6426384c6014c094800f0351098e718800f00a6098c2ad8b9284c7098c83582e484c704a435f800f00a6098c1728a671fe2046c3718a7117562efc516865f13e10b96029800f02522c3419a892684c7014c007812902623fc426681a9a02e2b6a094c05317da003e0d4800f02522f72007c129001e0bdc82c41a98252003c1788ad28253003c09481a904c60bdc7fd426382522fea0d4c129001e0bc45724129801e0bdc17286bb04c604a429381a90a5628cc2cd865b0dc60bf42a987488353149c0948263001e0bdc1788aa30d820cc44f490090dba1bea094c12904c6003c17b82e50d7604c461b854f0aea0bfc0d480d906b628cc32d81c106ce0c343b787d90ffd0d6e17b82f11fa50bfe0078129186e15d42bb856719d6098c17b852705fe14847fe42ff82621aec2a7841705ee0bc417f865d02fe06542b5835b0b1e156c1dc435b8f961f840ce824d06f60d6a2b5c65b0dc61b041b38d270ab63ff21aec55b157104a6131800f05ee0bc417286bb0ad6149c3218aa30b36196c37182fd0aa604a4198835d0a2a2bf2321c527001e1aec2b5826305ee0bc41728aa30b36196c37186c106ce190c2a990090fee1b7472e84a90da5190e09486fa8a4f003c17882f71fa6098a17ec6c12061098e32182fd0a4e003c17b82e50d762a042cd865b0dc61b041314643801e0bc457542fd8a4e003c17882ff05fa0b9435d8f310262153c57584170ace340c32d87111fb2007428584270c86293a388cd030b36196c37186c103820d9c81787f70aba00742138b7a8c8715741d984930e21098e0e08367205e1fdc2a98f62835313840ac844b1ed5003e0078bd7001e29ac0298a270f76098c0079059102e1c8483f86d7049a07042cd81a90c861f8c3eb87ff8c4632c23ddc00f17b91ee636a87b18d7a1e962d58ea483df16b40f786088eb3411c00e469187761382131c263001e2b4c48f8a67066a2c2a131c00f04c62b42274c3c505cf006c0ee42639c62149a007c2e70a56003c1318a7705cd0ee645f83351451003e13182e70772003c19d906b1d11003e131800f05ce41a432d85530d820d9c19890090c2618942748aff175e3da44f644e98aa61b943fb87b90ad212ac36584e884c728bc34882628e533f144e7426387723f4c173400f85ce14ac394800f04c60b9c48a800f20d61ca4007826300a6289c173874994c62c1c366835c8e53003c83583b9001e098c46982e7066a2a0a37dc65b0b36070481c400f85ce14ac1dc82e7001e1bec0298a27159a298c5e38ba503821b2c52c83310c262c1c8318bc286bb070452c861f06622c0a173c3b905ce41ac58a8937065e2baa173c35d0eb20ee41738ff10236154c37286c1176a2bac3948a8085cf0d741dc8a2f0e922bac08d8bb50aa614f43ac84ab05cd1d261ac837d02090d761dc874904c62b2c842906b1609098e7c481311d6a40fc1ae872104c51d262938bcb0df712c42b543b99c62003a1d7c65b14b104a636586cd15f9003e29386bf00a61d242ad852114a604a43d2843b001e0de41d78bc714561f9c40788010f763fbc5d643af801e3fc408d88170e4214842ad83af14c612a4835907f14be1b1c52343af801e3fc408d88170e4214842ad86bf075e402456684a920d641fc69c8ac30d8e1ec21d7c8170e42184c30f907f0dae2fca007ca9f087614842ad86bf0282166c5518a8520122b3442b88591512426c25486cd10021ffc80c86fb0f5a0ebc1dc800e8f4b04a429387491f1204c47f8835d1d6a40fc39082630f4a2a7e588833115c91e962b584a500a6294c2ad8a9f0f492a8e5198a24953f04c47f88527150b187c53dcae906622c4a094c05314a61d2429384cd0251294e32d90548253299c0948b11066a24c2094ca670a4229ec5298e99037232c452c87db0d9a1ecc09488ea94f7299c30f90771625294e48c8335160d1d262938053173629ec848874915724074198861315f6418c5cb474994a62e6c533890715f614bc3668a850e922962542c61f173d29ee29381311fe23ad457d83311d322ae2518c335120d149e0298bed17ba149c540426382620d740da801b06b20df461b84b70aea153c1318ec1086d149e5d085270eb2156c36084e715d640445fd47b787ba1832293cba1146213343db8bd9099a2df448e852717a9299e1788a2f0d2128c65d084cd17f62f2c254855b126e149c5fe47bf89722ffa3acc6690cb629e2348c379209a1b643e6427b8cd21b0413d87e7101e3f843f887df0d2209cc3b0427b8eb21fc43ea87e1196209ec3b042e79ade1b04173859b14f22f14394c36713e10b9e17383671f9e1efc51842e78fee205417387c30e522c123dfc2e70f7d0bae08d82ea94a719a432d8a5294b31b8472b8cb0948f15a43d849c5838227123d8c7b10a85))) (q (q (ReplayFast.packedGroup 6 0x1240258153106a2124655414590a220c44278853083205220a1c14302890526027804900963efc4468d1f029232b2446c04f0092012c7df8ce490fb0e7443e487387823102434c6291125217637286e710b9219e43988690aa6219a439c5570aba21ca421c36106ce210a441c893111a187c44146418d82190282cc6b50d72180a7d2c1f50491378e30783fb1bc5358e10d822b044a358a629c049009a0a6a3f9c6b50fe53116622863f18a5218e027804b0a9a023c045804f00963e9239ac04d00961cd2424c849111209444314ddf8782377c2fa5055803212f47c4c54f1f1215225ded0371aa926be4ca855b135d269e4d3855f1779410e00e813520e52ee61dd842708a926ae026804f1fa109861308e07053a02c605880689347268c4d58559177140e6306848b0c9d407680e8ab6a0631834319490f8676243a61dce57187540761db8aaaa03704c47f85019867222ba80bc261102d338e1858c3a9047208c83f806e979b1c0c01b4b898b32338a3eec65b0fb9147e5c8851f17991496292852b171140464ca80df12c940365ce86111729402606f8932a00324a406f8adc8df71bec48f42dd85ba0a7a7fec4ef09153fee065801c9dd30cb40bc8a2b1ad203fa6c5c4b109ba359e2a78ee90a911cbe3978f72988702d40cb4c378782136a616cc37003908361068c2d188508366b38213041a35ca6b3cd67043e362a7fcc2a707993fde7c7821f1ecd3fce2408fc09fdf0324066854a9fcb0c7415881e88edf1acc3b741ef8daa07bc796801c9fc30b140fe4fcf858609ba7e5c47107c927e60fa82448c570ecc70146258d86158c3f341459946339c0a28cec8c2f185c313461d837606f456c46178c3a18944fe861713f11896309861f1405187630e86250c562f7a313c62713fe188450746278c5a189c5f44fc39102212c0e088549f1f008c7c74fc185921a0a7dac01507893eae06580ee9f4706cc133402782ea0d540134d099a2a0fd46844f978bda07fa7c9c1b30e293d9e7b382ce9f1f087c01b477188de1dc27c4c177026d3df6192838c9ef3325c6488c1719293db600c83c49ec7011415182731dc93d860d682bf03f92bd60678af49eb311dc1cf83e69eaf08d401e4f5580120034408458d88da11842c64f098b423c227a7c46d0ced3d3679d82429e6b031c0804f3185e21af2796c5ab07b6182278bc61f0cc233163608cc50d3a1a6c7ef4dfd81da3a3a667cdfd1bb2333c38a82771b753c4e72884da9e230e041c6441188221b82784c6310b9d3be60eb827e9de710cc2a44ee186ca1f9a4bec6c112f93b6e373818306ca304a284d073019e007204ec09d08e21422768c16b009602f47844ec982d604da41cc04d00920a5c41c4ec78be615f20dac26b04ce06d43274caf819e32ba752c64b1ed93a262d18650939b126433089cc8eb7198c3ad4e5f8aba3cd21a7c2e906c20d3a72ec3ef1c31335666a86e09c7b377c2e94e31858606cc6d74dff9d1e077a6edc2a91e21267e03284548ec3196c3b0498b933e262a6aac65b1aa937563628fca9b7f031c0b64c55803631526c1c6c11b7d1dee147877a9adf0c7477c4d658bc232cc78b81e89aa31d2c3848037000a079a65fc6c1197d348e75b80f09a3b074c1884d0d85ea0c4a685c0bd1e7133e60e98e98938f0a7c14e82d704dd22ae455833b067a271a455c8cf067222aa658c05f1f1d322604880930d053106024804f08a90fb66ea8c6b07da321a61bc85913d12fc636b81f5208102b6056806a978f41e48214bc38b4a2efe1df85cc97773a040ad4bb1872e17325d7c5d50b9e16941e148298a5614c44144bad83da06da2fec5fd0d792eae2a4854f00e205dc04b4b978dae1822517c6d71ca228ba0e7c5a7039e173a5c7cfc104dd2e1e0b58ed4970b056c0ab80c901e52e0e17d8ed4970333ac52f801c96e313d40334b5f803a04b48394b5b89720ea23d4c6d90f5115ae789856a958b2ac47008ac4967b056c0ab80e716792d5e1778bfe94bb29745344b5587a62ed259bc6e70dc62cda593c6e50dce2c9a59fc3bf096613823d5c6d50f552cf6025801c96272c4c5c6855d16852c4e2ad856116bd2c467e18266961f19ac249855d1825215e42b8b8f0ac22d82480c04f12012c2642c8b00960f3d34669854c960b16941de85cc8b1f04bc2c74b03856e09aa580c4b71ac92bfe15b82bd0ca12bf615b8266888b02142224af582e603fa579c173019e03f2571c1751da91ca6571872894730d9c1b08a3895e30d8c1b08a2495c70ce419d88b695c30b041374ac18c7e0952557c0ed09c22a9e35d831295470cb454fc17901fd064653b89e903212a263628f7c950b0b140ff44c18982153a176c75f05da1422541c427089d29de1778d6487db0fb46394a5f897e04bc52f8a6785da153a52fc5490a9610dc0978e9694a7025c523c5770256152a4f8ce61117e27c2519c6d7145f216435e4a2d872e22fa484c52b12111fae84887ea9457034c35e4a299532094457149f181ce0c4a4f6ce2b191238f24f4c6d90f55245668e85ce91a7039c00e48bf85e60bd400e485985f221621a8c3510e91216617d801c90af156c2ae8b4489771b6425d82fb0d79203e728801d01d213723ffc7490fc7149485047cd80ca114a3ddcd430db21dbe35d832c8e932e8428f8bdc8e2300ec12146fb9232) (ReplayFast.packedGroup 6 0x1dc1508017015201ec65482a9192e030c0fe8235846e08d4155cca718423d5c110c40d1941030e03b807b19520abc64a8f71056a0de464c407b802e01dc150807b040a033c069832b064a32647188f3880ff0bec067832506b101ee03d847f193a11d465080770bda0fcc653407b80ee0a8400880170152025c03d826f192a0a8c1568c9719321a041108c91064a082a03dc011054201dc00c8ebb01a61a0403cc5f70bf901de1508c93056632a403b868319260aac64a82b1193201e41aa8019002201dc1598ca9002e02a4324807b194a01fc28287ee80ff36cc25f858280f7324c1558c95056632a43258c9f0c7a0ac464c807906aa32341a182a5192e004403b8c79191e13ac650807f00f6030400c85890a7e2acc39987a10f92107c2b6839509ca151c64e407999260a9464b80a900220a8403b82b11932025c1558c95002e0b7c38a407799260aac64a82b119320acc65482a1002e02a403b838304de0bec3248329145501de1598ca908f6327c23f8c9d072a120465284eb19420aac64a82a5192e0ac464c807f00f201dc060801900220d0c75d8355191a14fc559872d0e661e8420f863d1ba632440cd86f90046030c61044eb856632a4054847519c906c623d864718fd06be83b81af036213ac651801b07c202242058f85184141de00d83e2a0e702fc250506f802e02a407e503385f240cc823506d88c211ac2338ca1193a327c0278f94a0cf08dc7b2c40d194d3ce61568c94818b0adc0624b23857a3ce2560c241046a181a0cccc9503320abc56040a98152419461040a9a0be32848338c9d0126102c2008ca31eca326a052c0a501522c8a134c1a7051e09a2833d05f19422234832c0850075418e2348c9d08da11946548c9f073e39b2062c28f018941860d9826e98b309bc21e834318b1417e0498085094140fe05380a316472c8c647478985521e227b2c4f71ec9401e64d8e7319393fde05182a71fee0dc41388273192a0d0c38350058be607fa7fec46b08da119c64e8ca51ffa327a771c77707191e2634482d28e2727a41ef45c9907a025c60882a1058a0aec64a8c93192e067c77181e70e9e1e2420685c9194218fc3898c9e9f8f11fc1f34fbf82f204127abc83d05423e5464e8f5707f630827cfc0bb1f353e5e1fa8c9c9f1f1a1c3458ca7046e325a7abc0b71ead3e1611c803c9e47101c1f0839719353c0602c8c969dc720f42ef85db193a3c8c6544ed3840e084c01e8c209d4f39f46524ddb894232820b0c161188f0c9464c4221808a17fc64e80310bda329c04c8089010a021c0418ddb184202e405a8d6f1942323c64b845d0d1a0a8c13982211dc6058c6528c4707e2328a6edc5ff1bb539e60688a2a89f7116c22e845f193e327465284fb1eb1381627281049bb732742f68dd187f6329a6d9c17d0c96153c2c14d898c7a09ba6b7c0b7012d358e0b08045055a1c646c4878502821d4c1b88c8d068604da6abc045055a1c5a68fc4011935339615282ab192e3e1464a40018002175c3424caf88ea1602656c227045a325c7028ca69957043400e4c7b9f1e00dc64881a5004a00740868c9a815700c422d804701520fc40618ca3194a016464b8c3f188e1c5c79580aa988f05740af8c8d09e6033c07f481d9eb6328a387c17b01fd02ae22d80471d6632443878c9d015600fa387c81d0bae17cc80240ab840e08e40558c93195235bc6e68c990bae1c3a61fc2a105460a941548c95192632a40d682391f2d030e5e68c8f0b12058c02383f3194e016464b80a908ba00c401f8eb3040e08e46488c9303360a946d9871907a6030a61ec37519312f361fa8b239d023082055c0ab111b0fd46104811805e1c7440887a1001a107a2f4c0451ba10d1e0ae81630bd23292002c1111aa21cec0c4814100020c7464c8005008a010c64a8c8d019e31ea002c7d110221c0c0028e1e800307a43b48f0100022f32104c2150412084c6538c91184208a41a38ca0845308a465383f51d663082442cea703d11dc62248770800f1a242ed8215054a1e2c0228043000e32546468d5703ce0d5416082710e9e09ac3c4863d0ce51e2e152802f10221c6c7718199033e1f1c1388c950ce6206c38a863d06a640fa389c4770d12176c10a82a5182232546e7874f0f1219cc31e8fe30892326c2038713184119d60bf815f191a056c65742298cea08a46ed46758bb20aa4345845d0ec61e2c33a40ab85521a2c10380ab047208fc6498c910bc23684795876705a51d960bc810309e6328c1f883f9194239a461045e989e6334a12ac19f04aa32741088d9e84ab067c1598e791922082413981e70ea2175c18c875f193e18fc12a8f1d0eca0b446508e6b00323f1c7dd8c8e85a31a2c16845e38bd2178a441c05f02b519fe33f8c6b07ea385a33fc3e907de3202112c6e3044914060788e8e89d713d427586bc89f713ec2808ed285a302ac1684203840619fc1254869841e241a429c5070d7921462ff8c76844b1b943738b22841f3e7c803896681ab035409b420d841a083c6b18851041a083c6b18c3e841f08341108225041e311a428c2151879213e1fa83e918d92136257902a908703b4666483d907a220a420c843109a0d8c420483d90d233d44d58893011e0234317861b107a2214424c683210520d60eb8f0890631b9c37188608833129c28784ca8293)) (q (ReplayFast.packedGroup 6 0x35bc03f415381a2034c02c801100f6324c1568ca70bc61a12091c3291d09016602c820700f6324c044803d00ff085c610405980f6324c02c8123192a116401780cf191a010c069807700fe327423e847708fe32942a88c9f1952059c29f863f0e361c7411a8eeb0f4227bc3a881850e0a2b1c1988bc480ff094c02c8123192a11640448075193201ec64980cf191a01dc00884711ca611cc64e8ca9194a17840b385e880b301d464c807b019e034c052807f194211cc237855100b2308405180a1192e0e146474059991a0294650846f193e11cc652853f08e232a47408c8f02a6029c64b818100b2181a0c0ce81191e324c0528ca108e232742f089a10302244a091c0cf191a048c0b3815f194a323c23e8473193a2f346504123824611dc2378c9d04a7328404482528247033c646804300ee116403d8c93005e1c64781871d0f42048c04480c1002e327c11a826f06862acc652847d08e63274650825387ea00ec6104235993e32a422c804300ee00bc38e87a10e361f1c31e85dd030a14fc652847d08e6327465085e1072a19cc24a841a830b116400c841f083a0e4c21f83c51935048e22c80c1002e11fc240847b193a329464f853f15660e5411a407580f6324c01780cf191a010c06880770182005c1b6816500ea01fc0c28f0304a6116423f848108f61c7464e8ca5193e1e8429f8ab3072a0d24091841e84a70614781807500fe033c646816506da01ec649804301a6034403b8011002e02a412985d701ca178c64e8ca7055a0d7c64a80f5050218f43258ca5193e11a429f881086bf059403b80c10032067c1a485e91b9e049c23187470a7a327c78e843d0c7a0962156c0a9042a086c64b8d6f18410a0607a86490c961af42a785050b05094e342807483cb152c21e41b19f8e06c442941c38a063f1a0c2c07500fe033c646816500f6324c017804301a6034403b80190e32070c652818508ba116c64e8c9f0a0603947ac4185803203440698075019e32340b2804300ee01ec649802f00fe1c6400880a908b2025c0e18ca50e960db400b8ca11f2202e464b8c210426061464e8463193e1a142eb8dcf192a192c07a41c388d232740c2c0e5050101fe00880a90132029404b8475194101d60678c8d02ca0db403d8c9301a201dc0608011002e02a4654807f0132029404b8ca108e211cc2378c9d194a327c2f0853f00ea1fa43cf8f4f100a048e31e80f5192901d60528ca108e632942378c9f0a7e01d478187c5024615bc0a081851d42323a03fcca9019e32340b2807b192600bc021807704a60ab438d87190e2e3bac3e2879100fe13940e18c9d0bc20f540068f7e838713940678c8d02ca006428184f7194a328c2b88e6b194101fe0678c8d008601dc0b2807b192600bc156871b0f8e00640e18ca500fe17841f18c9c80ff01dc7a7863d00fd070e03d8c93005e033c646804300ee0594156871b1dd600640e18c9d0bc20c7472c81e50412085c6488c971cf63082156c46d08d6119c6528c9d193e140c7ac4253995201ec649802f019e00642eb82530daa01fc156846108d632847328c9c855b18f42eb8ca9191a059402180770e361f1c33b407f819e32341b6807b1926034400b80f5192a0c7403f42538bae32a40678c8d02ca0db403d8c93005e034c0688077002e1af42d485a101ea32541af819f06920ab4129827106e217a410381dd192206f45964371803211b4230846b194a0abe6508c9d0a063992156c04300ee03043ab8f1d1e063d4c093846b08ce14f464e8eaf193d03d61ac826e80ff07ac07a874a80f7033c646804301a6034403b807b06320cac19286bd193205941568c9d00620abc0fa80790b5232a403f8f7108d632541a483710e361e1c3a943719ee2325400880a90132029404b8039194211bc6108c9f195a18fc4ec42af855a327403d80f9019e3234069801101520abc04c80a5012e32842378473193e1544652853f1f062e92157c2ad193a00c40678c8d00f60c9464c816501a2034c19586bd0632010c03b82af195213ac650845d0e361e1c0b28077002e1d4c1b88c95068619247e744eb819e323403d8319064a32641568c9d055e32a400880a91a1611d404b80bf1ef90abe0188165008601dc235871b0f0e059403b8374855b033c646807b01a2034c19586bd01f2006400b85f903fe3f1c7ac83e71952327c238847d194232942a88f8f0a7e2f2203dc0d301a2005c102807b193a07f62fc86010d7901ee06980d1002e08140fe80cf191a01dc03d42ab87ea328211ac41f01870d0c6c4407b80f2030c03d8c20818732a423580310796081c0218e81158208e46478c97194e057c053871b0dfa1e2203dc0a902061b5435e85e71ba101de00b82a100ee01ec65480c3040a034411a40c380f632a403b82fb018608d60698078818701dc150801703fe030c64b82a7188d030e054823480f70aa464b866d00f601dc15080170152030c10281fd158208dc15540c3856a3264192807680f701ec03b80c3193e0abc1568ca8855f006400b8c190bfe191c17d84ea855b004415080a90186327c23b809700ee005c1548c97055a0b840fe42ad8186327c23b807b055e3254326801905f61c4a061c0770186311c17d807b00ee006415a82ad195232542ff864909d727a47e340c3882e01ec03b82a1002e081460c809a80f7) (ReplayFast.packedGroup 6 0x328c759803f01fe324410384f909da3d8c0d98c94824f3a0464780070b12162c40e8ca48247058c64740bb82d2311a050cf65046e06bc8024037815200dc7bd40778222028418c802d000e02a405d8c970572358c836807719523284205845d08b6117c6518c9d193e32942ff84ef1eb101de05f82b9015211648368f7b00ee32a205dc2cb02fe0db41c640378176323c08880bf194200dc8338f20806f1ddc64880230176323c05f8ca1005a026404381610246088c6538037046e3c9c0ff8cbd09f632546ab8c46824702fc110410587f2101480340b98b46174a002c5eb0afa39b431983a30ba500060818c97194e11d424280a920ea020c0438c270172323c61081231926049c0a98c95000a00040b18ca509e632ba000c319054a089c088903f0cda301460380011936009470f88e30e121c2c39d87750dfa063c19f82cf05a6157c1b4866519fd00061528111207e0c641448c91034e089c0038901003a327c1cb8c9d08c60002002cc97191e308464982a5044e00b481f80070152062c0828ca509ee418c0b18c9d000a175c1f786390c66326c2e5824282a7040c64b8485194e41d46138c8f0172308423a81231926049c1528227005a044481f8007008a054c18c818b194a418c0b18f631e0a001464880250bae326c2e5863282a7040c64b82a5044e044481f866d090a30146038751101a1d2c795873b0ece0b3c13c827519fe0d1c0c4855f031d049e83a80b9194611d461080870d0a17ac1fc8c9c8247021c2f68684820711d483940d186320c9461e40c3800e02a427280fe80fb308403e807e8183112424e407d984240fc64b82b91926086c15e8ca90bb60adc64a8dcf0e961f143c282bb1932001c05480ff01fa13942818319194a0ddc3fe874d068614f403e407f87f6327203eced5191901ee05f8b2280ef001c0098015009e20f464f8ca708c632742f58d9c80b306347aa83d4805f11c4650400d83fa0f82003c0770182006406780d101a63234021805900f6001c65482bd05920b0c1638c9719323254649903f069200bc03e800d193a070c65281b1193e2acc2328efc801b01640038ca9057a325c1638c9304220b2464c82c3192a1cdc02c800719520b1c649802f019e32341648c99058632541a4819f057a325c81f807b012a010c03b80c100321d1c7958f1d1dfe1c5c12c812708c618f4006407d80b2001c65482c719260b0c64a819f057a325c81f82c9193202540678c8d01a6034403b85d701ca178c64e8ca7042a0d7c39881e6800f01640038c9705760adc15c8c99192a324c03e874700fe175c18e81ea80ff01f43a38059000e325c15c8c930576326415b8c9500fe327418e87f880ff016404a8fa880fb033c6468059000e325c15d8c99056e32541a482b91926067c03d809500ee030400c8f1d1dfe0964093863d0c7e003629e843d193d001e02c809501a6034400c8017000e324c0068c9d00fa07f41f380f9040101f60068c9d000e324c02c8095003207cc1f0400d819e323402c800719260b1464c82bf192a0d2403d903f008601dc0068c21005a11ac1b98718801b01640038c93058a3a04847400780b2021c769903f00f6016404a80cf191a010c03b8019000e3294236800d184201f464e848d207e17a464a82c11cb2326203ed03f0bc23734648822900eb39a4650400d80f600bc0678c8d008601dc38b87910e363bac0548075193a17846cf8769001a0c641ea84e5020501d602c809501a6034400c80a91d3a0a1c65384f7081e328a003c019000e118423582ae800f00bc81f807b00b2033c646804301a6034403b80190e363bac0038c9900f6033c646804300b2025400c8f5d193a178472c4007a07e025404382c1000e3254653819f04aa367c6108075193901ee02c8095010e033c64680d301a20064008807d02ce057c0b28ca5191e32642a08e8118f20b146548c21192e324c1098075193a0fd46ed4075815217242818ca71d360f9a02cc0cf191a006402c8153193a01d40b38f5d194901d600880a900b2025c0618c8f184e048c6548f9f192e1a2c230807f013201d464c807b1926033c646804303021e2a061c12319520dc40678c8d02be06040618c9f024632a403f80110152016404b809900f6324c017804300ee030400c80170e321c6c78187c70bd219dc64a863d18b106060a98c9d00b2006424641538186327c0918ca900fe00440548059012e026403a8c9900f6324c01780cf191a010c0698077003217842358185191e057c38d81810f8e079431e86768187048c654807f002202a402c8097013201d464c807b192600bc0678c8d008601dc060801708ce054c64e85e1030a323c0af87190e3606042f48f030f8e329464a8ab3018619da0a9c05900320f7c0918ca908ce00440548059012e026403d8c93005e033c646804300ee13942818ca502ce14fc38c87c50ae5048e02c86850152033c06880d300ea326411a8123193e175c07281531939048e323864b02461af211ac0590d05054e03f80110152016404b809900ea326403d8c93019e323403b80c108c6054c652818102be08266478185979a309a0c0c0430ed20c643b24153805e010c0b387690e320c64781838306862aca03fc01100b201ec64980d301a200641568ca700fe3a7464e407f802202a402c807b1926054c6548209192e))))) (q (q (q (ReplayFast.packedGroup 6 0x121c2e84161892e1a3a093c65b12f9048e0678ff0822f1a7c34d8563091d04562d583db0c05044e2b180dd091d041600c80ee81a3034406e80df12c503464c980db1569002e0058cc7197609cc66140c5937a036c57340c38ad22eca060c16b188502fe17b8b8281770ce446e40ab9d421602054c67f080231ca053c5a90b4618ca052c16b032d028617a80e70e4501fe32c859c80fb0d8c548407b8c46170a03bc17d0b0101d66a383bb00b300742d88265008f10ac32a4045935e158c2af8b8c806f00747288690805f2df48498b8c805b113c22a80b31e31009635c86b10659008e0ea8f08801b029c052400b801636c413e8d7280170a1413b8d6c801319f4342847b0ca9001e212809a8003000400380bf004a3282003c1150012327427b8ca3192e001c64982a500ea308410980010132102c6508c270016323c082873b0226175c6a8400b822a002464e8503194a13dc6518c9700ea308400080bd191e044c0b185870155002603a8c21192e001c649811509ca002465284f307f2328a004c2a500ea3084109800108d200240b182088013000404c80751842002c02c4007992e04540008099010601d46108007015203f436c8323044e003464e80090e0631ec08882088013003464e80751842325c6e880a9000e03f41928c99054e0c8c08a86d909ca008c2eb85e700121af427e8ca480473a8c054800701fa0c9464c82a7063200040438cb71922008c6518f5b194a02ec1ba402380ea308418c8001022e3fdc0b08208801b02a400380fd0646045436c8001011213fc033800c801311a43c68001013201d4610802d07aa0fd40048c2702461f42005c02f0555000600380a901fe002c6508001193a01d403d8c20801700047388c9c8003001c0548001063203f2000c0a1194201d461080230016324c152821307f6000465483ef1936030c6b28c9f08de0302017c5e10bbe0004654400b80ea30840058ca11f2e002c650802f012a01d461080371d8e347a01bc00b024e3282005c02f057e32541638ca9004640fc03a8c21006e329c1158689008a3244005863d0c7e327c3b88046808b00dc0228ca6808f101c64d4045834a01d4610802f011a001c2038c9b003a0e5c03f4037805e0afc64a82c71952008c01b8c9d0be61cac735875f0746327c31f804504663c6c19187a8808b325481f80751842324410f8c16806f00bc15f82c7008e00dc64f87710732112474483c4806f00bc15f8c95058e32a4011903f059618fc01b820704663de201bc02f057e32541638ca90c7e011c0228023207e0b2c01b8f79034a172c6ff8f1a808f01d40238c20808b00bc16382bf058a32641508095011a008c03a8c210be2179c0f981fb03ee011464f80c1008f0fbc64d4045995211ac64a8045059601d461084170c7e195c01b89d307de326c0238c91052e09cc4e14047a07e01d4610802d000e172c65581df03ba0bc413889d906de3b9201bc075044e3082017c02300ea3084054802519423c2c64f8037193a089c0174037804a32840548471012e005441e8ca70be639aa017c02519423a9c0128ca1004601d4610800701520fec0008ca9005e02ec07e402f85520e542318047207e01d4610802d000e02a438b871b0f221e1c01783d501a23812017c2a9207e011c03a8c21005a1c743d081870ec60aa4169866f093610fc20d4025806e0092011c02f1942325c011803780ea308400380a908163694651402f992e39c4011c02309423284012c0a11939008e0178037193a01f404a802305c601d4610838b191e0e1c111821719323244649828f041601dc64a4023993a01d461082ab005e00dc03e8459012a023c6538075184202a40008f9108de32a41718ca5193e03140128023193632442e5863a818b09c40b48c9302ca32440628c950c7e1fd20b2cda10e7e05920b4c39501860f543c787931e3a1e140b48f411ec206620b4c0bb01a20c9415a8c9882cb09c40cd81c502a716d431d407d994e01d46108207047a08dc6488c9300fa32a46d0874f0f2e0fd4650846f193e030c659407d80ea308400082aa806f01f401b8c9c80fb175c03e8ca11dce39cc3af845480fb01d461085d70802326c1cb83e300f7102c27b8ca2806f00bc01b8c9300fa0b6403d8ca1014301d4446407d805e175c31c8ca680f7175c05480011952178464e84711f2a00541f040378bae00bc653823705721ddc65e829d05c500be03a8c21015220f403e85d702a6324c01b802f193a176403d8ca8805f0ae403a8c21014200ba0a9c07d107a02a42ed85df1952327415e8f1e80fb01d4610822d02a632a441e860f00ea02a40b481811926181c0b28f81012e325403e82bb008a373c64c8f2b00ea3084203840f1936328c77b8ffd0b0a32920c0c169107a01d461080a91ef601fc00383d91d2e07e4837416980ea30840b2807f00ea3c8c6104165907a01d461080a9012a0fec64e8f950441054e41e8075184202a403dc07b04410296154871680eb01d40528127994e001c05483f3193a36942048ca2814b029403a40aba07e063a052c1151d02323c0528163194a140c64e80ab0cea327a08ac007015203fa052cf01024e30fc7408153193a323c0528007015203fc27b85031946329408a845f104e20947af41539d02323c0558c9f000e0fa464d890108ba00c405280a907e2) (q (ReplayFast.packedGroup 6 0x31c18947338d6e16ac38b84dc8e630bdc1accaf506b11cbe469815a8e5b1adc27f8b968e57105c1e8471d89623d2a1c9c56307251c6e7d98ff08e3303e4280471781d60072389c6e317cd1c2e3148bea894f3a3c063870a861b129c070830d09951c2e668827e834b3b2c1788311039233e4066870b0f7206942d480eb0e051c2e066902a8e1312e43dc470385e20c4475a8ecb019203c2139c52904e51bf623384dc8df30eec3b646ad8866193a321c2db1e9a2582271c4e300ca190a355c1d305b6092c658803a8cf719e433d80968b3f06cc136435f8b3e04e40c5835e8d330eac06c870c8d1b14e439c45db8756176a344c1831b051a1e0e082088cff0b8416c80968cef1f4c3ef87608ceb12bc3dc467387563a4a325cfef01dd191e26a80eb0f61190e39c84dd096a17f231ec23b0cad17f62fe815889c7137427184b30789189e21090728c3f40a41e84615848e0204122445b8d6e1aec22d416f82ea05ba309c1c10455182603288131846267c768815884f3187c37883b704f21a7434f8d251a410a3e2b083b7051e1a7434f8d251c0509e613c8f72822714a4089460780ca0a72302c60d1cea193a02cc3bb00b1009e2158047004e1532301c4bf1de6007202cc3c50d5e04d402c45ff84761af22fecb8702b517e61dd84da86ab0d5409d45f7818e03fa2f8ce7901fd17ae1f78d928bd31a6c3528cd48bcf129c14145df83b224522edd0370b85015e02b838c8bb30e0c1c645738c7217321e7c0ed0ae60f3a2e8c0ed09c1155607684e2851f199c14742818aaa0a022e4c6590cde1a3a2cecc250d6e15ea2c8c5990c2216ea2c5c1950c8516264a583691441161e314862317d516161b1836512990bee17d8c831cba38922c1cd87042e315a2bec6b90d6a1aec304859120b115ce35d84dc8ae308cc818456f8c9e19541618fa285830b041a342fb9c960bec63a456d8cc634b22a8c6870d1a37b22a1cbe317ca18845fb453f9a722b4a29ec6270c463c3431789fc8a1f386c71483e91c710d5e7138e3707e63902118c231007d02fe05f83571da914163658fd48a07394427044fd8f5230b20f5c6cb03d513ee35e84bf897e12f400e43f18b460fc410a44f989ae3a1a276c1d51e12168c34c44eb95a2082459444cf8aba4082168c6e71675067e0cf82d0895316c412f8650893b074c18b43b98a1e0ee21cac3951306157c5ae4497809a3d1213bcd6b197209dc6b842579f6e095c03f448f9c3a36dc31f8e14837f0d844a241bd939e06f40df8a24864b0c94100448d81a2228c07088dc88ef41a4512446f9c761a246f2446d81220214171446982f203f2233c6bb096612d466883ce88cb1ad435c860488c73c6422944618c2a1664315445d84be16c45d6445b835e183222ccc370d6e17d20dbc5b1036d112e31c83a08893198469544478dca1b9c547443d8d821f7220fc6211399107624b86928837216400e85b11ad1104635f86230fb90a2e311866705150fee331866116cd0fe61078869132e036c55c43f18cf6026a1f5c1c7003903761f5901101ba036c55b43eb920a229407088de87ab0cec48f43a39652157c4bb40c5818a24ca1cac55d0aca26b21c9c55b12b50dde3308aa886eb277c33089e286e72f642918b9c86e30dc4491865b12590dc6330865912410dbe47b866111f10d7e7b684e0861b1ed4186434989e601bc3c143478d6a1aec83043439eee0d841b48974867f0da41b28a8c86631ae435a86bb03663dc47e78604865325c44ad897106ca2a4218ac62908210c0624c8495169d09e6333827885f70fcc42742eb884e4152169c01714bd045636a8114858f0a4c77742c58daa3cb20b9c47b1d4904fe0b9813e857f005462a405b813e016a15dc4b717550ae617d8a2a851b19a414642b385663592029c6e300a50ad618089c4855f169483e42ad85f2411a155c39908960f12150c355010a021c5718b110192220a054c0a90cfe0fe41f883eb18d102a605482a1080a0ff463842a19c1a102c63340a98152383a14bc0e90f490a3e2ae83b70a421cba145c6bf0fee0e443eb869d1aa50a263ea86bf0aba354c33386a30fcd0a1e7f183d082e31b243098669072102ae0b880aa82c3198c0b0428583f206da141c6c3091d0a062548d0505d6150a13ec5a10be909e62b0901282271b0c0894275820a0f12139c0dd19a909661b586650fed095636086150b32199c748862a815302a4711425385b63fb211ac665051508ae2de8ce9041104765e4811d137d08a65fa8bfd0cde2fea111c427077a1152110c179064a3bc210fcbab0862294a10dc5a90b5a09ba10ac6550c9e0b0c34241b189b206c2109c0c706f50826174836106190806162820483f71aec25984b51cc202e426b831483230bbc0c841f78cd207043ea876b0d5616f2092c6c50ab6148c06f81f70d8a156c06f812483ef1ab424741eb8a2a29620f3c3b5099d07962ae903a83bf136422341c586d60d9452041c38d861cf209bc137027a05dc2a441b19f920f1a0d7c06707bd069607387a483371b9c770419984a201fa0c7c7f70d4616ea066c0cd0f8106361778b570eb1062e0648138831302bc03441878caa0a7423d8d90830b2f840c286230c362f7a0c2cbe117d216d45f0828280f701ec31190368303006c133826d0586384a0bec5b1008d05a600b81dc82cb) (ReplayFast.packedGroup 6 0xf0a089c4670d22201206ac5ad0aed01ee06a8a2700f61b5c17781f5065a05e413f87371d7a09ec29d8113094e21b42ad887884f7044c17786d703ea0cb40bc87371bfa3da413d41139ed21f2413f81b90b0e1afc3fd87d902260e4434e85bd17d5044e17786d703ea0cb40bc87370a1620a4253407b81aa289c03d811305fe2e7c2ad8bda85ff0ee417f878d0b0e0e42089c07b01aa044c67a86d5104e201400d83db0a761fe2089c07b144e33d40d2811280f70d3467a84b501aa0bfc51387c717b615742af89bf01da2abc18d8805075606e4348807b16c50d3606a8a2705fe1e342c387c70721035606a8a27069918961ed860c894f09fc0e48e8f019a0bbc36b81f5065a129c3d283db1a863fcc7ee434d85de1b5c0fa832d02f20db413f8f690e6e3af40dc88e3069a18943f58ceb096e1ee2312cf6905de37f413d434d966e161c35f83911e2e1a845388b2d069a2f9a13dc4af0e660d2426d8d03204509ce17780f90f7e334206ac0d5144e242429c8273001e1c0c51380d5121214e4139800f05e21cd42828311062606e40e48eb5068a03ac389871702721be480f42738b0e141459b839104e6161c28286e110021f5413d86471ffe189457d464797ae156c5cd46258a0a1b8440087d51ffe28c213dcb930ab62f3a139c5050b0e2cdc1c88cf5096a136c26e80ed01d6407c1dd885282272cdc2c387e307221a7c366905d15f6356458640d58daa035429d811319ea1ff2089ca2701aa14ec3ff81130b0e1ffc3e286cd0dc220043748a27066a1892089c6d50b0e044c0078b37113233d445d41138b0e044c34d86a50dc609ec4dd82731261035606a84cf8e6a069206ac4af01aa210c07688050d22104657988e681ab33d451384110daa133c39986470d720bcc17a80d511a6109c3c54733934e154c2ac89b08c8f1b541888647109a0724399441191c6104439a82f1109a16ac2d688108823161c35f8b3707221b3482e8aed161a23ac585841109320eac76d8aaf12dd238e2958531123d237e35d8691117d1bf642180ed0df9234e38b8cd1062d1ff6402801907b61ff245dc80507b61fd2089c3910d3e1b344758afb022625ba312c9070c4a229a44cc3910d3e1b3444c48b18b0e1b9c34d86a50dc625cc58e827311d9226618883130372036478b828315f11c4e2c38f170e260e423c5c78b066a22642af88f4896b1aec25a84b304c5191e32383128aa30b6c125446f8aa211ba452c361067622ea2c4c00f0b11228e4d4836b14c916262c48a9706c62882446ccf9001d220e64480fc90d321a44ba8363129521a61b2836b147d1fe63fa87f9062504ae042812a866721a419a8332852b0a5440c486993aa0cf44744333866622ca429c8bf04c50ee61dc8b7f0a52242a3eec7dd12860d8c4a8484f83061652413c8271326157c5c548278ab6158c4d647e9839a1fa2412cf710491080e1018248903b24fc4e1805513c1204638b8eca901b0dac521480b95e2202a402c7ef03921fa23fec4b906f51fe606682128feb1aec17a837a8fdf22fc18847e9917e234c189478b8f16157c2b28aee8f8b1f1457b855f12d51f7e2af855d12711f761b5836514291e2e4b4855d12d9161e2c3878a8fa704b45af838902a9155e2ab855d176d1f463aa8bae879f03b459f83cf09ba12d4730472b8ace1caa08ec11d16711f1e298852b12351e761df82f30e2d1e0e6f1879d18ce0ffc638462f917e15de38b831281ab12bc2a4854f0e7e15dc06a45878f8e161c31786290f06075c50847c98dce1b8c59947c78c52034c53d437d9c022b22186c36906190d16048837d06891f162b18ff48f830dac1b389508f6b3cec12547b1810e07cc17247a987b622fa3d0c3bf101d1e7e0f882e48f2f1b2c3648abc8197032c07847898b4236d41cb904087270e4c4aa855f15611df61df877c8b4f2c042d38b80839712d40e5461b8b4a1732069c6290f2e186c2c3860f0056034c2d187890dae07d46da839717e11e5e30d878901a6161c36b85a1210632242f847939762072a3c8ca1d06c60dac549800f12bd1e3e1b3836106d228ec00789488f1b1b8c5fc458986ce0d842c4800f147d1e262c380d30f121e2e314861b8c362fca3c4c60f0b4207d416284bb0f11072e0e5801c8f1320f4307902d0039034e06981908f0f16942d3871683ff031c07f809102f207fa3c2c6e3141913ee043806889f31b2453a41918c5e18a430d8a0281a7161c30785a10b9a1b5c0698397021a0c8c6da40d38c1e161c0c885a1039e20f400e80d31465076e1de8c2c8323076c17781910b0e168436b883d04fe074427d844d0f0a043427c8e8e83b706442c385a10dae183c3c18ed903b641020c8c5870f0e168441e819104fd1e1e3c185870dae183c3c38db503b707e40ed47878f063b642c385a1107a13fc51947858b0e168482b47838b0e1684687477d8b4228ba3bbc8e520e91dc62d184ba83ff169c0ff80248ed726644c6476980d20a6a3b2c27f1d1e03ac730476387821df461b47619cc216940c844ad8baa0ef425647599cd611423abcec309751d4e56f833b12551d4629f8d168e9f272419d88b088f33bb423c87468257064c0958d488e9b12dc52341b5836a194a3a3c4b11acd14fe37d833b0a7d038e04280e28e7f12c435e473d955a1574569473b86722b6a39bc2ef01fe))) (q (q (ReplayFast.packedGroup 6 0x144c05881d70ffa06143198331190e0bf46e140b18a72214c0d780b10c72089c17e83330ec618d2199c63902d20fdc82f80fe844f137c3d381d10666186c113433383fe1732113ccf50c5d06be4298539066607243fe83df035e089c7d28cf50bde18ba113c3330466089a0d7c8530a720ccc3fe83df0392137c075830f035e3e9467a84b509b50f7e11782268667214c29c80b111da23a40e885cb077e0ccc317808f07be0fda476c0b111d216842e68539016223a40e8885309be0c3c07588ed035d23a67cc822681cb020c04682e28163214c1a380e5016221c618882f304fe33d431785390c72177c3d382fd077618d624d83f68163214c07280b085831aec13f84db0c763ed4516857c81630c4417986b50d763a644e380b105320b04830846581220e32058c31105e6012431786b904fe0d1c16b8f41016211942fa863a81cb03940e681d910a60d1c31a85390f4e0bf41fb862909351e9e30b83308c530eec678862e8663144c43840e581ca214c0e6804f0c5e0e6447440e58c520cc407247778926126447c433183b2214c1a3863b0eee3a3c7658313066215f414d804914591dde0e681d9061e15dc3d386d7034915de1dd8cf10e2d0cce24d8e9f0eee15da072c629039a214c476853901ca012478940e583b20d1c31d84df061e03ac0e6829b009a1c5c06a8e510c0e0ea47b080e50da6284c484846f066523b6429849b188223a629c8f128c53073416b82df0c5115de1dd8cf120b215da314c6290349144e484851289bf2a9c26f462990a63a3c17782bf01d61c5c74b8621811635e21abc3570186143c310862917d9238e05c89011fa1237e24586548c7b127c23a8f0b011e18f22a3cc770cad040e24d81031c250fce2a38c76843308b410c83f291ab002432848cf8bf639dc00485af1d2d17ee3288653009e08ea206ce1b1c2e103463545478a8e17ec03343f398960fcc62748bb9d1a1af476685a503b917ae16d8fe6804300842f548a390be0e3244cc2fd07ed21e617383c690e3386c64383ed08023f2c71c486d8786126c2f748678c7e390a048c0870121217e3e2905f1dba1282048c091032d209e1de87408fe7126c66584ac891f209c24783ef1021119623287f307b21a0a429c1a50e6f0bbc34045ef872e0fda2ecc47120e5089e0d280b785de1b5c19683810e6d00f601e8087010a02dc2ec41af815217bc0338e97035d01ce11380728f070e1c19645838b061e0a423c84712011e0e41382190f05211e1cc81d1078d08b611682171b360fd46d34583845a085c2c18dad0c7e368a422c2171b5917ae6278c4907d2312a010c02108020fd46c740218bd6366200fc021003e00023c1cc4518990bee3c182fa904f31f462b863f191520467168e210c7e36ea406c4d90a370eec38145138a3614b4289890c8a37247428d8ba68ffb126c66587f9896a136c26e83bb01d6214a3f5c4b50e0a1f0426d446f88de390c6f5868b1c7116ae1058f410622257418b40c381862f6a06ac6b90b5603523f4c61914091f264868ba70306266a3e3c25114ad030e0618bc88f8b025479246819cfe0c4a15ec2bd0d011f062e5879d06211efe7508fae8f1b24fc1b289d88f17076426183168d871b0c3fd87d9076a16ec3548cc88a0b12642824787890e21646b4478190e60f047eb45578aae2d442a98b588df312c437c83990a9d15964ee856512751dae17b82eb10b1181e5ff87a514650ade3aa8607056e418239ac427025e007208bc11707211cce36585150721063e40088030faa063a391cd0310cd1c4e6988723167e22fa256cb051cc212b2381c8bf06251be62588a671dd91bbe2af856311fd15662ac89108dd3233c29088d48d9b237c18946a1877a2a0a34ac5a11099175661585d48d232abc42183bf031519be3f487ee8c8f03a42434625984624043e6448d863603b401a40d1891a034448145ad893217222c8c66f02c102762fa88730f0e377a02dc095013900a6014805a851f148414741f786ce07da1e7c843079d0d561b187c082eb05d41aa43538cc21642169c01905a50b061a982c089ab12cc34841df89aa077a284c271199d061e0c38650831f1b040c745058abe3b6a08bc695022d001623f8004813b023c04e405b843a016a10fc4b7043d049e371812680eb340c03a4491a0e2410a233d0710a110a361b3828c83f726ac0fd41e7a0e2425a0c5c9f10fdd044e3b585210a2a262203dc8e30a0a124403d8e8f01b209fc0dc846703160d1c77c81130b0e09cc2d681e7108a0d8c42f41e78de230d41d787db0d3e1ecc0f388708b5b211c1b188608a0b124467a88050032044c0d286d50972135e1ed84a78a760dea089c491068e37f4076884302261042248c18b00f60d1c1a2c34506ca20321a2c97906c6253a0d2cf351a1a04020c5c347001e161c03d8f690e6a069428286e110121f3c40087d5068e1c0c76582f11d323ad41a2818b096a032413181c903723b5c37886ef0a72136c7ce83ab07760f442e18567114607942518b62868f33e41a344798c621242233c6d705de07d4747832d01ce2a7a03dc07b03a63a6423342dd80c60b72233c07b068f0b6c1a343b98daa1ae431288be868f074c14c8f711a3a074c1218f3b007634bc0438346869b1d1c21b80930f0211e217fc3b5076623ca03dc83500f509ee35e810d09ae) (ReplayFast.packedGroup 6 0x126c29d8d2303f9045603c86d5016e14ec3ff83f30b42032a05bc49b00f202dc24f83171d961c140e481f3022a11120f9cea10f8a0e3208ac31719ea0c4c45f83db05ea072424e8ecb08d208cc38381f3022a0bec48083ac88d30c4c17a86b90d6a3b2c25783b918b62404234838d0ade0244341446985ea11a224fc0b7093e0c3c1218221096b3f6c1c6449f81d633d403c83111dae19d4245c1c9088b18cc10140b7816e024c750838d0f8a3bc476540b7893601e405b831706260bcc222827103b214f4205863b0c5e11b478d86d3031a379c6d38c831a2a0a940518f671bad11b61ed857c888b0c4c17a831719ea111431c840705ce0f842024445862601e425784090afa28b42704409862e01e4257863b0b96138205bccf5016e0c3c17986b501d6126c03c8717081218e4206c40d072e103e27b81fc881b18e407584af06f613640b2822e88131ad425783db06f615f426c8c2a816f03ac24d8079062210240ec853d039a18ec20586750e2e3c6c369818d016e38e426c8b71045d102e02680830ed1102618880eb00f212bc67a8675117618e4358840907c20e5c2e682e6881318e4202840797863982202c4e9045d100e36a87a50c1910067ed8d0d01f90ffe2f783c687df0fbc1fec53b03f90fce31d8330850f13bc14343ef895e17421f2ce3510ce37221f1c4d91a450b8e04a808905c5084e36a85e504250f7e6ad83f51a9d0f3e1fb8ea903fb07f40be840f0806102463440b1879e02c41f784011bf50f3e6fb8c5d07ea37ca1dec7e9141d0d5e2d482c0866707442d082c08663126c1e4817c85831eac384801c857f363410a422f8c6e127a113c5a9109907f60be81af835e10141fe8c82835f31b42058e18834b196c32c89fc831b0634249849913c506364f9849513b902de05b88b50a5622ba05bc5310a5a27d203cc0b700f2069407380ed1d0200fc734818d1e7600ec043808505c20e3422b8453108e04020d2c0b71d1e0c5c1898e7b05ea3a047df838c831b14e405b807901ce3a0401f8e691e76144c01d8087010a0224170838d02ae040411f81d7035e06341ef818507ca143a0c6c079016e00ec04188050036021c042810103a6206c0eb823f01c6144c29c8383026222341ab823b11bd040613f8e99070502de29c8079016e07f408083bd19e2062a080c079016e07f40ff851302020f1c00a801907360e640d28e8f031a06141138af50e1e153c37d8e40844f321c0888dbf1abd07fe42180ed0a3507f608080b700f206bc1e7886c835f0f247da8e8b01da394426e4101816e04040d785cb077a33c43f7410180f202dc0fe83cf0b963adc13f810083fb18ec37e83c8816f07f405b81a51d1e3be42e685a103fd02de03c81fd034a09fc7478ef903b2039c31c80b71b7e03fc2368f7c83fb01e42aa8519035e05f403c85550a3206bc1f6849b091611c422a806180c212820d7c6330c760f7c0d2417d881a05f41ff8401190d05f664084071c7102c662f83e918c501e642980790076021401f8083096a14e426e80eb01fd026e24a849916c101e60be80b110a60cc419981af00f2350413f83111d320c5c1258cf505e628b445f8afd09b20b6417083bb044e0fda03cc1af02fa214c0eb81c900f233d47da85771d1d01e60be833110a606bc0e4822f03fa092419980b1096a18bc2d782bf04061ec416082f100f2026a160cc610ca90afe2d780191d1e0bbc15f8cab064e0e347508214845f013c1cc862e83fb07f40d24227888a18f20fec17d05b208bc0e480b10aa2214a0d7c17d06620ccc0588853035e09fc188824b048e33d435d82f305b20b84317820503fa122c1f941af866205f40588853039206bc2f18203044e013c16042038492080c1008464844f09242f680150092020c04783e308aa089a2f6ce8f01d612d4317823b0752214432745e382fa0cc40d78249039202c419988531f4a1ec467a84b50c5e07f42458429093f126c17d41fd8b520ea40fe860110a20bc47d18656835f05f40e483310162214c17081af009e122c31783f3885e10a4113c49f05f506be0be82d9045e072419883330162214c2a88cf5096a18bc2d783a907e6089c0d78afc87e716bc1d4809b0caa0fcc1788afc8aa33a3c05b80eb0a8e31bc467454795ea3fc2199c1d30aa10cc60be80b110a60cc405383331a8209fc1888e99062e33d435d86b505e61e7448086330ade0b6c04d85ed04850cce429817d0a72075c1998cf5096a1374198817d10a602c40eb833319ea07243178399096a18cc18785e301350e763bb891b092a23d2198c85306622aec188433182fa214c0eb833319ea0b0625a908a844f122c2a3417d90a605f418882f30d721ad435d8e991a8202c411383a1066224042b7831709b20c4417988710c520b02198c17d0661089e18b88530c7626ac3e080b883f7122c63b85dc82fb069405888531d1e07ec11384d9073a05f44d583bf0ec905f67cc84e903ba3bbc05b817d0b620bf432a8e6707ed0e7642984d903b2073429e85770a26126c1e28c87072e370a113c853016207ec015839d1f3202dc29c8226873b0bbc74780b110a6073429c82270b520e7415f8a2e83f70bbc31d863903f6113226fc42d012d0f7e0fa80b6866718ec3198233016d02c6058827f03490cc618886bb2116214a0d7c6db1e6102c642981af0a72)) (q (ReplayFast.packedGroup 6 0x14f416381af0caa02c20aec49d0059051e3af84711ce62fba09bc4c30ebe113c1cb8ebf07c2076404484628217000c678802100f20f6c3818021000a042c1878680821701e41ed87ee8013008400185d919ea002418b83131e860bd45168451073e3344730863b0321002600180050042176467a810b0ebe00242618f4308a20e5c75f83e103b20b8a004c75f05b20b6c822800903ae3afc228905f1f2900263af8311001228b43ac410b8042001400180790daa0f741ed9073026e1fbc7a1830f02160764182845682170c3c36a810b02d213fc3dc413780f21b540028835026e0c44182823d07f904de03c87a90041042e1878e63018e22ea058c225131602c450687e5034a0ebc1c8893d06ca275a05bc2e320e502c650789e713ea27fc114841e813b217c25a4021800a1a0403c86bb0161002618b8201104e0b643198146800b000c03c8005004233c404e86390ebe02dc0788009062503c603c809d0ebe03ac25680f107c236747358089039a118a078c3bb05ce0f5c227845500c6128205bccf100f23a641888a2d117e0f5c22787bf20e6228a04ec3db01aa22fc4264021800a000c03c84af19ea1fe440684f51bba03ac010809d1d9a0c3c033409d86220274179863304060b640a3402187b603c2002c00319ea1b3467a8003000a00840758639016e0fdc40682fa81fb3a3465586bd1d9a0e9c227402180f2008407e863b0afa213467880d481fb1c7c187869480430c4404e863b0af900160018cf50ff220346ee80eb000a00840eb863305f602de82f80fc804333d43fc880d00f212bc188809d0d720bcc45f86330752080c31382fa800b000c67a87f9101a37740758079095e133c07880d5075210a42108347000a0084839823705f5008601087bf114500861108f070719001667a88830805000e03c849b000609fc7478021000a1cdc17786d900ce12bc6b480eb1d9a0abc7da863b081d001617780790db2019c13f8ef9091207240028ebd1b39008624d8003004202dc747863902150456771832c816f000c03c8e8f00421c64177849b0d2a18ec085402180063be400286330936000c0858e8e800b09fc177807904e61a04113807b1125000e24d80b700060b640028021022a04dc11e807909ee0f3a09bccf50622051c51687410c65045605b800319ea008403c8115039218bc1cb823d0936103a08ac079095e008467a8311145a13dc26d4107872a21a41c84021800a02dc00182d909360084083814703ae0452083c021000a02dc0018cf500f208f43198e6300f20c44058c6b50161008600280b70006126c01081070626042e10982fa820f000c05b82d9000a00840a381c919ea18bc00c81d7030a082c03c84af05b6081c24d86b505e20c3c7d182fb120204dc1c3838b02ba34241ef810b020e0e7469d415d98ae314461c8fb918c9051e188824705e60812010c07919ea08f43198e99062e0c443f587c10d7202e445f8b5b069210e2002c00319ea02dc24d807900420f6c0788005028e075c1e483fc828f33d43f7400580f233d411e8237000a0ee418840f181aa213417a82f311a5008600180b7093600840788835022b0f2417d40f180f21b5411e83110d7602c617a84a68043000c67a80b700f2035442682f50042082c11e81ee8043000c67a807901aa213417a82f311a61b543fa80b705b2175c170820709360c5c26c8b5b05f608dc201802108f6025c0ae838701623f9418e82b10345000e05b8003022a03c418b8ecb06261ae417a814719ea0c4c5168639093606462078078828f31bc7a18f2103e607641718573108e3f4415e86390936051c10c822d0b06320c63e8c751852322c62884410bc22da20a3c639093606340c88cdd1b8e38cc0a38e3e81e302dc08a800303a203c4066878b00320b8c1f041f3879208ba0e8c49b0a76348c0544115800601e436a811506261aec17a82f303e5045605b8079022a16841de830f03a2076407282c0877b000c26141659c922ddc2498bd8828f18fc40e41158006033629d87ff07e5000e03c8165062633d40018009945a0452001c1651d96033467a83170c720c4c17a84070a7a0bcc35c80b718de3d0c2d58079095e126c117840512020b5c3bd8137071600241bd8583045a000c6418147130230a21bdc18d116e320c0888d5a82cb033431c80b701d60dec2ef80e5090e0ef4187879d02c90ef631c85df01ca0c445df8e6086f7033431c849b00f20dec35a82f3061e33d4206871686f702dc07580cd00f20c441bd83bd039a36742838066877b0b8c17383e086f7033431c849b045e084e1f183f6819b02dc03c80cd062e0c4c17a84090afa084c38980e5080d084e18981151f6a28b208ac4f70e19033603c80eb019a0c3c67a8674819b01e418882f3019a18ec2368114819b0c441798079019a0f6c08accf50e2d033607580790daa12bc1bd84d90e8102de05b8115019a084c18b87050915084e24d820103ae0f2431983fc84030c4412182f3040212d2066c11519ea02dc24d8079019a0c4c38283c9117e0f6c1de40cd99ea126c03c8445061e075c0e480cd0a761ffc1098330888b092c12186310be60f241dec53b0151045605b8115088906460c883bc888b18e424d83ad8a760f3a08ac115062602dc17a82f30d761ad40f9c0790a760dec1ed8cf50039045605b81150c72) (ReplayFast.packedGroup 6 0x2f2a0f7c8d7085608520eec8fd120e0a3c48f41d98ac240520ebc75f1e92193a0e9c67b0c9d006e00d8a7d0cc229ba0e8c0c31c81068628581a10a2502c62d880b0800b001433088c4839b021c388415d82ba170a0e4ce6908ad02c611d80b1009a17ea0e2cd29097e152a0d7c8e70bfa01ac0428ed4826304c425e84330a9d069650f8bda834702b45dd419f8ab62f720c8cb990f8e2c7a0c5c7fb038633243ec8d4a830316bc0bec181015105e604380890d0902c633e823b0c920234058416f8a4a147a0a3c6610cce2dda09bc137028e2e420b4c3fb17d505766178542828f0ec41da8b64826f0ecc1da8b42822f13540668f89085a3daa08ac55b1135042e2af891e820717a408b410186de198c333892281fb19843338b7881e31b047ef40cd80320332076cba3050503ae37286e71649039e17588630039035613388d4819b10cc7c440cb85b21192058c5af0bf63a5c34240a988521952050c4c10a9502764948b950a462f42040c373126501c6218807080f30edc5ce40678e9a137c15d404f8716055a01ec03d0cca198c3308a48807b00f4536866b16c500f63338669149900d600288c8803719943348be880132f745e585691769001633286691245000e001807909ca001418c827f05de1b6473d82311d020e341b683791e7600fc01d8eb31cd203e41038ef909120724041808904c632ac38a827319ae019c4c781850012006c4088dbb1b3638b46ec8509033d006e1f48d951c2a0acc70e40099c7e369c71982b31c4900160018005007e33d44028019000601e479d8e810076021c04282e1071a04041c1815703a6003c2678131054208ec46a40058006001401f8cf51dae075c38286b50d720bcc7fd80cb077e174a002c00500123b2c00d40219d060e3200dc0031cf63a0401d8edf0719002600180051cf63a0407e400580063a64740803d19ea000c7408e99000a00241228d97071900260408002800b0c440018e811d3201e411c82410c660ee41c682c902f20e0a001c00504fe01e436c80031bfa0bbc004848903b20c1400d8083011e1284075401b800a0bbc03c86d9000637f413f800903b20c1474780e7003619ba004c003000a3a3c07380791bfa09fc0048ef90ec2023404789ab0d06020c04784a11356013c07287ff0a7600842e385cb14ee13fc0544009800a01e40018dfd05de002436c83050106023c25080150a7602a478a81028013001417780790db2000c6fe83051d1e039c13f8035117613fc0044035800a0bbc03c86d9000637f41828e8f01ce201400dc06700131ffc29d80f107d9001600180790012001434881d9014236e46988e6306221fbc1cb86b5094d001667a8009000619bc00d8019000a39547658cf9019a189482f8ef0800b002401a80050c7614f404e810b00050276001838d114619bc00d80191fc21894369837a800b002401a80030716027400280cd0fde01940e68b3c800b01e401a863b00363d04162801905ae14f4001809d0ffe14ec0668005190e36ac4098311042e02c204ec0ed1e7a0c6a01ac00300f220140e98d1d05b61aac00c84b906361ad406a4009801233d4001818b003201e4348803505e23b5c384809c806b000c01a810b8326100204ec53b0c721fcc25683ce806b33d400180090316006401a838d11463ccc0ad816f02aa0e0c57180870d4201aa01accf5000600240c58019006a12b400c87f300061a441d6403599ea000c004818b0b4a01e473186910a7600d431c823d1dae1ad43fa8a2d0ba500d600c86d509ad00260048003006a0c4c04e810b029613c2085c31301fb3ccc1c6409d800600d418980ed001203f429d809d02070ffc0fe40fd800600d418980e719ea01e4078c63b0c661c24402403585e60bd435a86bb19ea000c03c803501e21ffc29d84a7066228b41f78471028e12847d783db01661cba078c63b006a0bd435a86bb19ea000c03c8805094e0f6c31940d58486129c2f98632806b000c0768aaf03fe1042016c4990b25002667a8009005a000c03c803501aa21e405b80eb8c760fba06ac0030626039c03c8207100a0b6411e87090163082c3ff853b066202c413484290206384c2278f4907ed02c60c28dab1b922bcc7998d3d1f72382a01ac009061e33d4016803505ea000c03c8005100900b6001807901da2abc72a848d062607fc1e2839905b20b8417a8295057617f2004c003062201e467a831b0fde0c5c07380058d6a1aec3ff853b094e176451683db0c6605f2001c00505de1a04002827f00120764244853d0c76073400181b900f21b641778e8f095e35a40758577188201ec26d80d501e203f433e850b1fd61efc7ad8455022a0f447a182c706f22a14369848f13461e3450489fb1e2e282a004c079000a3a3c13f800300121b641778681095e03ac74688bb10e60772004c0050e6e00240028ef904fe072403c82ef1d1e000c6b480eb00f63fac2d983bb005901ee678823a80130014177827f000601e40048cf10665008641e804d08de0f94444400984fe01e40048f9903ba18ec39682ac801309fc0dc82ef1d1e01e413984cf002201240278083011e20f443e84a10a0211443a382270756217403d89a511023a4c2c281c512ed0016010800500060024678810b0ebe051c09b83171d960c4c0dc86b9145a114445f82eb02ba18e478d85cd0da6)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc01d8b010646090a061c6390936161c29d8d7f018637aa049c02105f6024c14c829f1dea041c1218f7102370de40c4838c820f18e45d740a586f22b82049c09312f6008417d80030b0e292c2a38b370ad602941aa8390818738e410e818c8127008417d809301860a6414f8f711dea032e1218639039e0832061c58700060bec010897b0126292c45880af8d7e029410a83551e7d02961a284f90721024e1bc8ff120d60a7c1c680af014900e67b88ae10659008617d89ab0172168c01083bf10b235a448480b900420efc4d582fb10b2168c06580390dae28bc13d8017050a0bbc13281af00720bec05c80211e12168c1df89ab10b228bc51984d3050a09940fc80cb05de005c36b827b000601b409e876f0712050c4a0833912cd00e606582fb0b46008405c83bf135621646b480030b0e112c15f8039012a022404982cb05b62354035824d0272030c588804e818715ac37088010ef2030c18982f5030e04741a540c3964e15ac37088070dfe041c04d869280730bec22580cb0b46008405c83bf135621646b480c3023600e40eb411b8b4602e415f809511aa022408d82170e21046e4d582650699030e17d85a3004202e41df89ab10b235a42b5858708961b8440487cf100e1bfc40080cb057e02241d580030d7e01a44b0811b164e05ec20b85dd0cda407c40581e50fce0bd4061417b964e15ac37088010f7a1afc80f880b0fce0bd41988240823715ac37088070dfe20043de8ff1023605ec20b85dd0cda069417a809b0d1d05ee2b586e1100e1e6c40087bd10061afc80f81a5062a096417a830507221b94173413986f2099423340cb85f6168c01080b9077e26ac42c800309620dd4226817b019604e42d183bf135621646b4825304be075e29c87a08273000c17d89ab0172168c01083bf10b20dd4258844d02f6032c39f86c70b0e1b846b483ab0256085c050811b025e37e41b6813881971cfc2588d6903ae2bfc16d80cb11a9075e0eb89611dea062412183270719075e10b824320ca01bc050417b817200841df89ab05f62164258844d089505860bd8eec8273200440387790f3604e41a78b2116622c6c7268b2a82732b7c5618aad1c9a2b4a010c7ff01720ccc75b86f305f63c242d183a1004204e415f809302c20b6c11b87010431058619985a305f6008478480b902720afc04981d71d6e05844b08743078617741cd8f370a76350c07f416181720ccc78482fb0042168c09c82bf0112050424d86f3040e0eac0018587043201ac1bc853b042a058419d839d1bca382466d8ff91af508566ba8752827326ac05c8eb70de63c242d1813912c21d0c10080350c0504e680d8346804302e41998f090de60bec09c802105b6168c57f80d505ee0de4580835882733c242d180b9027225840348089057d04e605c8eb70de6168c15f8219012604e2010c0b906663adc3798f0900420af44b0402181723adc37982fb042a238c10082c304ce0de4010421586660bec05c85a31e120854299800303ae126c1d5858704860bc44bd832306561af42b584a50dc220043d684c905820c441c8421583ae3adc37984b71fd215d410a437b915614a429090190dd104e609c8ff086eb0de440b826509210dce09f804e86df064c788433380061ca205dc0bb11650cc6335866314fd0c564db89bf133a261c24a83d306290c7613786f307490c5e6998333077e0c5c12e8299070e079a18bc80f003a13643e9407d80fa0d841b38a390f1e28f42c88a3480fb2b9403e831d0b221e420b0c8010f5a2b1418b816106610d361df880f003a136409688e6868f3c242d180b91d6e1bcc06a809512020fc2199c5d30c8e38f2198c37d15690c7650b8363151501f603e8a1a82c3201c37f88010f460582189c313144219ac554431b867e255a18bca9d1c022a82189c6630cca285a082c10506990c46188836906ce251a188ca1906d62552187c30f06d20d9c44a430f91720dac44b421592020852182c7a308850c0624a8b6085f7000c8448fd285eb198c17a42598dd609641b48a2485eb199452842f383663e4c57e838c81971a34077801704ce1c5406542f19806306c1fa8c1c85df097c2548fd10cf210d215ec06902f208020b0c7ed02c2105c15e42e796a22d1c1808e4680bf017c33d8200857b19b42ee420d938e13ec13741e5841a2f6c0f28b78841b15b42518b60801717140058486830f0af451a8663147d00e612f81868017022c0268083011a023c6bb8039107a0124005820d107109a61348a5c859316a481c42c78cee30d2160c2c1168219ac52a42c18cca198c52242bd8cd6199458c42b18932428a139c273056227f2159cb6b0cce2f7a158c66306e90abe3ef8564852b12ac22442738cce0dd2134c2690a5e145446042699186147452d426384c614bc28a88ac84c727ac28e88ae848f1b943738a36840b0814527866314f909065ae8b531c9e2d2211ec9b90abe2f5211ccf6f0cb63dd2117c94d0abe29a2116c4bf084e153c2a486dd029e334c22942258a5a1412110cb7b04aa2fd210cc0d5012a0afa10bc1ed03e2035203cc07916ed084e37386e31669082e53c843d14dd0816335866516ed080e37088010faa170c1d787951df505f611d817d003908062fd804d04761ab400e41ff8c66185201ac48104290016002803483fb40a46c541f38dca) (ReplayFast.packedGroup 6 0xf60b4827f031e0ce4556805502d209fc06180d300da015401e816904fe030c056818f067206f40698acf00161afc31d849b092a1d1410e8d7c837b1b5c37286e70dc62b942d480d304322b3454d82f70e7d01b6295806c831f01544f2805502d209fc061818f0a56034c036418f80aa27da056c16904fe0154005818e807b0154005803d02d209fc0c780c3015a0ce40de86e71e8e405c54d41bd8d7e1fdc3eb80e4815b273c0de86e70f0a405c05641bd93ca0954503418f839e0ce4139403d80aa002c30b803d02d209fc061818f067207ac29589f6831f09fc005803d0c2e2b4c29581bd198905a602a8003037d04060e086e701e103f619d810080db199c0c7405580aa002c0018adb0676249a02ac1690dbe05a40368055046d0386070836906ce253a070c96706d62892036c00303f20da429589b080ab01540b4850b01c2002c35f852b05b603f480f8bdb06020ecc21e8bd71c0e25840fe8b2700a2351202ac169000607e429580fd203e2f6c535805503821a8c1d98e9480ab26c41b4901f14d6070402a80f100da3022127c3d515a508de2958b6083f314ac56941698b0e05a40fc83690676229a0fcc00302d2259c1b58a2506ca2a6c1308ae505b62ab4574829912c2093477a825704862b7c0fa8a9507662ef20b4c62303f241ec11b901f02d2407c14586e70dc62cac1308bd6846f407c0fc800b007a08dc52882418382331211bc00b007a407c0c741f98006254c0b7cad3155a05a6145869b0dc20a2440040e1801607e438581f9001605bc0fc800b046e03841b489b281c308dc0fc897b001605a44d98b9301c2040a11bc1f90006002c56d41f98c461f8c11b824106d226fc0fc8986848303f44bd8cc5031e261c5a2830b0205063e1d9818f0dc21a6c14542378c46000c10ccad315720a3c55641dd86760772106c003157209e455641f984f2265a0e7c0b9039d07ae15a8cc483cb19ec32841df83ea197c38741d781ee0e441fc8c0a839f2b5c3318aa4837f22a432e41a989ba09d426d40cd89620332054c5af0151069625985f8834315c431d418d81d2077a0c4c0031e9505ee32d81ea82eb158c18641399a52180a08ec2a102e9046e325873881cb2ab42308ade8173199c1bb40af8756140a056c33913b5024e68184b10eda0ab43be407d88f63f72010c9ab01721dc4010406791a20ce41314021877e1e1a005c02100ce002c28582fb105224240d086f5077e02b2033c0210016142c17d8003017e2422010c7ff001701f4005802105f602bc03382db062e17541df80e500920a440498017101e03e429c4093890e00742e780930c71039616d82d7053a04e431c8b8e80cf01f4057800b00420bec00185870d7e292c0078b03166e039417082d900ce046c4058215100240f43f3411b8dae0472033c2d31a0612c4033853921160efc3d088590235019e68180670f0d03960728819001e0dca072c2e301ca04ac0bd83bf0ba905ee42c85a702f502be0058003015e04f616d8728819f2ba41b08b38815f002c01082fb015e1b5c067811d8c6207d423c81890f11033e03e80210006033c007880a819f008403e800f10ae292c06740af80fa0084525800b0596000c2c386bf001e202c42b8b37027901f6005802105f602bc03e82df00d2047409cc29d009a16842e986d7077e04e442c8f710f05047603e80af0b42174c00582df00d20a7416b82fb00421bcc13782f706f23fc43988b011f6501f617d80af0b42002c010807d0006047452582cb0b0e1afc59b901f0ff60e4437f818d03121ca20c6c6cb06b62d3420e8ba883131b5c31881f521060b646da83dd0d05033e2c38b370006033a057c00b00420bec05782db05be0b5c31c80690b9e073c14e826f009a048c243418785ee0de482685470d6235a20bdc581086e0f4209ec3910ff61b245b786ff17a610745f9413984ba28ba005c13900150416082872482730bec0658332819f033c1d585d4823b1f741aa8369037d033e35f881507221ecc34f84c91155032e31889f881270be414240878dae1c84136826b1cb6167c04a903309fe116a03ec6d705ee205c7f8871b0e422c04411400b80420bec04980cb00160a6418b829f1ee201f47a6863880fb3dc42e781cf15c20092005c02101960bec049800f1496000c2c386bf166e002c10a8801100e1bfc03e87e70e46021c2e986b70b4a138484580ad81d21e1a043c00f077e216406780ad0076021c0ca826b02b603a400e811b83da38ba067c3bf10b2090c12581ed0b8a416c407400b8196024c31c85d50b9e002c07480cf11cd032e01082fb015e0a7c77a829902363dc4065411b82360a7a057c2fb0042041c001858714962cdc80f80ae820f0de482686d90a8d030e4a98339055d02fe37a80f901dd024e01082fb012602fc14c87d1053e18e4061838d1e7605341218ff11ee1030e1bf8379063902fe04980210006161c05f8a4b001e1afc2b58b370dc2200440386ff00fa215c3f3407d801e01f205fc2fb0042024c061853b0db2000c2c380bf0ba60e9435b85a501f20bb40838325048602b4079838902b5041e525800f0d7e0e3401281a9032a07c459b82150576200440384230dfe1f9c03ec07d0b1102fe0618baf05f60084049800f00061bcc75b80f30b8a09b405f81a30db2090c18f824e817f0e3447381950326)) (q (ReplayFast.packedGroup 6 0x1f540fb8dc101b20eac62d403186ba2b4a00cc003027a0062013c4af0976047c5194019804e00643948fa518a63cec0b9807707020dfc7b486d70536086c2f84019827a1ca400c829f004e1ed200cc72905b600c40a0802704e2034c2da8207038e006421f806518a6019c12b8b850cfa01743ab83eb0a7612e431286d900b63eba02ec5190a6a37ac7218cdf0552027c02e406798a634d40e382551ca214e436c8063071a204c1bc837f01d23b34054826e80c7071c1c48e810176054c26a80a9029636ba00cc03101a6009c0eb81c718a6018c00c807f012e0e341bc80c30b16149c0bc8066812f314c1b781950f3e1b6406980630032071c728809707ae026c279849b05ca0c8c70885ff0cfa120a04dce5109b60b94191810c80ff034c01881d718a6018c00c836f01fd019e08e820115c1018e0e383eb101e03a40e2403180ce0b6c03381c70b6a026c629803100fe0224788838d06f20dfc05c8685012e018c46d8ae11c260fac25d864d1a2102e60a9853b07ae108425c86d91a8611cc190810d089d022662981c70112018c05e845708a603e448040899d4202447cd407f81ee03f401380d300fe146429a866101a23462018c09b18a6019c0bd809b004e019c0e3820704e2034c72881bd003202e4788838d06f20634044809911b605e407183e715c2167429f813b1ac239147158def1a7e11ac15480310086057c772418d804e030e7be82e48173071c72881bd0032024475083e71f3602f405a853907ed026e05c80678372034c2da809b1d56030c09a850b00ce1bd41bd40c38e9e0cf419c88d88173102c06981d70172034c06186d901921f6440382150a1602fa064c1b90b7a02bc2cb8faa8187071c7288027017206e4069856b031a3c4448482151002202440187d50f9e02bc07780c9014214fc1d780c2831b06342b581b901a6405c4848202838b142c0578e57042906360488ea10d0a02ac06985b50936242429c846f03fa07420b9c1f5058a18540a9c0f907d504560f681c7048902ee0f882d5049101761678f0f00b902be0dc81c7015e0982013c02702a5026e05d833d0676272a013c0270006034c2da863303ea3da404d811519e2190c0e380f901f60fac25c83db1fd2100c79b80f309020bac4098faf0c49026e01385b50c6607d416d80cf038e026c67881a11a6a095427b80f908061e9401b8173031906866788633019e000c0bdc0f907d6047e07784d4813716d431980cf0006026c08bc82f0676216a067c1f50c85026e0018027017212bc2da86331ed20b6c36c81b9038e045c07c87a507d60f6c0d080570c8a142c336836f0172034c338838d032a19ec7e7829b023e053427081c50756170c3ea87f1207a3314067809b1be9015e1b78f5b1e6e3f6426e854f0ce2015a08bc1c7037212bc2da86331ed20b6c36c800301a603e407d87a507d603bc1ed811703423cdc322850b0ce20e340bf85030756170c3ed87cf203e093c662859509320d0a0b6cd370829009e013816d00ca000c2da853905b6258469a81c7009a095412b86331ed22b8403b416d8006034c0b68539121205ec19d821882f7126c2da83c905fe0e7470b416d804e0b6c1b785390b6a18cc7b485f709c5028e3708f870d96243a013c00301a616d416d80a30c661b5c0fa8f690c8606e40ee80770a3216d407e802702f60dc419d8ad4804f14dc28c85a9059219e4013407783ea1b5c1c6865f02d9009e07b8077004e0fe43a841dd83ea190c29c8cf1034a1b5c12f81f507d6394432f84dd070217da089c5a9145d028e18c803d046608fc0ee85d71ed2028c28c8003017200f40dc80d301fa044a051c00305b6081c13885b5121214e40fe853f0af236a46f48c85054a028c44282ce83bb16d43194113822633120bdccc506521a5c0bd833f133902a605483bb08520a4c22a41d7800604560ee821881fb0e4c19d86ef022a227a03fc56b01a6146437088010fc21eb429a81d701fa083456f81b90532093455c807f01a223742888abe80ff01fc57290170636083c20c40fd860e03f2106c0d30dc220043ea8795197e0ebc4af836515ca405c54940fd8f5a1f543ca85bd197e1aa41b483090996264205cc5b501fa02e2089c0030686044c7c6820c82270ca40898515067d054616d823b12c232c414c83a902a210bc7888c110719097e00b82f903da2a8a061c7d504be1b043ca85570fee3ef480b80c30652397c1a142618b6a16fc2e185990cc20aca12fc43b202e2c9a0e7c1cf077610a422741318262060212ec1a703c100d601a864e84b3403c4e88ab08273163c09c425780ca07ac5c24255834a203a123c7f720a203c20dac095084a06d42128475089d08de7e68ed4843b1d3446b867e83a73b540ab8ec10556074a0f5c19503260b6c69a825b012e10944cf87cd1a16384c1e341e78dce0d843f341cf839e2d7a09acc3b1ae902ce4008d4d15d101d63a3868c80b312c4681857b0d5e016409a8e7d016601d20e7c26503cd016625880591d7106fe569855f03f2238424c884e831f19840c741bd8a7203bc26e419b8c162b7a0c7c669144105a636087e7197e111c0e08246818725fc0cd8b16815b3a2c0f040558b5228ca01ec03d001605a413f873b007a002c02a8a00807b05a413f803d00db0ce47e2403d82d200f402a806d06d22502036c27f139d) (ReplayFast.packedGroup 6 0x1ce201cc4b12036062c36c821d0282019415b8d351772071c42c80388283087436c901b028212c400182070b3e1c740ad867d045206143198df1049636046e582a31e760f34670415b843a12c40fa82431e763a040ad838d052e19c20c5c4b10a72144c12a82ad0cfa08a40c286331c850586002801681370a1c3b68e8b072e2e0203ec6d900061c7416980e103ea01f4121803b11ca100a03ec1f50e9a0b8416c83870cfe0aec012807c80af001402b809a816306143198d18813716d4001802f16260114030c25700c101d60b080b10135018680d8181078e018202bc00500ae000c2da8075095e062c4d289850af613cc05f418b8db212bc0bb8633002e061c03d806505b6258414d80631ef901ee07c807b206a05f20c3c6d9095e05dc00181ff03c202a407c841a82ef0be40f68e8d036606da09dc74d00e219fc25786d9031204ec0d1824a80eb16d40bb89a5130a10ac02c807482ef015c2da816f022505c65658bc1164a29842cc861282df18cc0c285390a26095412f85b10d66026c2bc80091c8105a623e8580822718cc0c285390a26126c0b28e3880af16d40fa86d70b523ba417c86bb05723da40b4817120a626140b7874d00e2044c30f867f07b6015c201417180aa057e2d483db0852057a0b7c1f50dae16a477482f920a62614279813882db16a47b486d70ade10cc02a416983ea1b5c2d48ee905f21aec15c80030a72136c26e811301de24040d2839720a6187c30686dd0cf216020b0c1ef01631abc09780b082bf0eec1d4406795ea0584033413d893205b209ac2ad04a904c616d8c5282531b3c2a98294823f2b9c3088adc823b0c1c1b489b9136a26f430882c6822304445118363153104461b38361148104062da801b172a2e7455b8a57163e1664308810081cb126c1e4853301c901866a381b500c23ae2085c18b0d461a9469285c0820700145fe40f181e20c2c14140fd8d821fec3fb87d90f5e040c1a980fc82072b9c37b8b9c81fb2e5437b8adc81cb04dc28c81651c2d01460c28050814707d40018fa50146090a070c67d09360614319822902ca38fa068c4170c822fea05cc1c708b902ce3608e9317120c2c56e40a38c1e06e436880bb15c9027e2cd81c10dda12c46b383a3082e0ba4128902f1f15026e2bd8c25008e1abc0718177092d00a621e85b50052082a04bcb4b07a62db203fc6c10ff61f643ca80bb15b9006602880190d821fec3ec80510f2a01fc1d98a4e80a31b040288b8914e501fe0e085b70c562aaa033c4b1014101762bd842b00690146360809717122b72014c213005100661d98b6c802f2f742ae8b7a800b00140018116800b000c00c8017031e006400b85b50676001200bc0170fc6005c00c80d300a203f402e83f91572259c070810280a30144569801700a2019c12c801901a61ca455c809b0dca01fc7b480b3042901fe0698019101602e2033c0672036014400b801901a6202c54d86e70171019e02880170061014600b801901a6014402ec06708ed014619d891f0ab6241a00bc05d03f20174028801700320cec187807f013e0cec06981c10a16242448c86e5012e1a6405d407f8a5615644d8405d81a60064028801700ba25643608967159a038437287e70f9606fc574405d8676247c23b80670aa6157c44e40518032014402e807f00320cec04fc52b11850176028801703f2034c19d83670382142c4848919123e1bd4372855301a10146394801900a211da02dc18100a9014602880170032034c02d8acd15a61b942a9805d1ed20de4007821515be2ba40e7880702e204d424286ff0251017600b80d300b62b3456985530dca238400c86c11016027c0b4839102e21fec25787990fe21a7456f87d90b7607d41d58ae909c23e9c24c80e90222104c6fa83cb0cda100a02dc33b00ce24642a9891e80a3006423b801701a6014402d8f69042a20043ea80e480b7005c069801900a22f1c405811c80a30d9c0e0903d1989005e39480170a161ce475680170a161db41d587390032034c2da901b00b6014413481310276017403fc8b90a5e286a02ec33b114a10f4463405b8962142c0d2825512122c240f682ad035607fa028c0170032406c285876d07561ce406989091016043409d843d166e00a604b8ae4802f1ca400c80290b6a005c02e80d308ee01444708ad312ce016c54d405d80b2061a02dc6c1044a2ba2028c33b00ce042c4534029803211dc80d80190962005c03f805d0db2167c2da871d043a10fc069805115362b4c572825100b61fc4400821503ea090c5748f3b1cd2126413b8d850d2600a4660405b84a21f543f08d55033a0eac20b876d0e4a0f440748f5a80a3034c19d805b038223c449888010b36094410a822b051a07d406c80511776090a03fc0170032034c051880108ee1f5425880d300fe12c40698539211609541d582ad0335005e00c80d30b6a047c01e81b90e3a1b1c0f0801701de176c392413b81d21b6480d84b1083608ec219856e826304c419d8a1b0aba285a098c8c30aba22f208fd01b0032202c0868477023b034c033816e821b1cf419d891f0aba23f204fc80b013e0cec03388cc81a3036405dc6c1048d02e63618ab8813f2b4c5618a9b0dce1cca04dca6300ce2b3204bc669099901fe3ea81f7204e3702033c66906ce090202ec4af0d5e04c4097841a80b7))) (q (q (ReplayFast.packedGroup 6 0x14640148ced00721f246058057006e051c2f34039920a2e340c18994806f006400285350006037407b8519005233b43e48c0b004e015c01b80e300720e041c3854119a633ec68d8d130d16040a01cc5190b6a0e3416d801b0bce2e8201bc42b15ea1532014cea10122006400280270b6a02ac072859d07160e2403b8684804f006429a851900ae001436085b5004e15e400480291aba018c0f9800304ae006c40a87b30f862e8414080ed0212245a014c02702fe146400481f30d8216d40148147010900a60bf851903d6006c04240278a6a146400180f701ba00962bc80091a2d006602b80050032009440b8f69049a08a40938bfa804b006402b8005006e00940148003004a16d40c2875717f610f41d580268053000c00285b50472084c36082290fee1f5c02d84b10d1a03446b34025805200e401280590071009e0778c5a804b07d40018025004d00e636b825f0a720694728801d018e1372014c0530b6a08e410980390052000c16d80cf037205cc307823f0da2028c572892f01b626e2014c03903ea00a425780031d5a1382014c0030b6a0eac05680290c1e185201cc0630006041403786f8806f00142da801900ae013c01b8039027e16d43198ec10076014416d88251a69016e2da8bdd17f62bac5fe8bb517962fd40c28c35060604a201bc5b500b6027c01b8d350eaa071c060825480b71b5c12f853904a9013e00c8005009e014e2da80e080a32a045fd8bfd00a62fd2027c005009e0dbc16d80fb0256018a027c019000a084c02b85b504721b043fb87d700a2018c0b2804f05b6033c0b981b9047e183c36880a317aa24bc08781091825013e0278059895e03e41908606809f12bc0fa86d7004a197c09f88e7146603641ed840311ca00ec035804f014501462da823900a2026c03e8173019e183c0dc86d102ba0ecc5b94051822a04d4073401980ae001402d801900b21c6c02880fb00a2016402f85b5001215e403840859a4e2f7203dcad114d207042754071830a18cc29c85131c81017e1c080030dae07d43b7865f01f606f2028c05901d616d402f8389070e01c4028807b0c66030c0bc82dd1c26054a028c0030b6a006c028807b18b6061431980d900fe06e41258f3b039101ee0048bdd138224dc5fe8bb50a2e1a22038c6d703ea16a415c8ee90d760be40be81dd02be0fac067405f80e201642da805f05b602bc1c680911d42065c09080b5017a15fc22b845312021d7c0c2863301f200244f6405f80e2016407580030302014402f86d9095e05dc07c801c80bf16d400d80eb00bd01462da801b00a101c600186d70b52009c2f840598b6a0164258805580de1aba00cc00500aa006407d80628033015402d85b500320d7c7f8401980aa016c02b8005003201c4075807b028e1b043fb87d7000616d40c286330bd606e403f8795126e03145e88b2f044a26d203dc14701d601ea038c063095e056a00cc00500ae016c02a806301d601c436c814700061b043fb80190fae02a2038c4af0db207d411380a7028e0e340cb80b50492090c30781b91d6219cc270405f8006017c10b876f0bee138202fc5b50d6e17dc27080518756014202ac05b00aa017c0998ff080bf03ec02f405580b6015402b80050d8201c41bc82d100be1b640a387f70fae0214054c0030b6a061431980c90bd502160a3807b800600662da8185003101c62da805b00aa000c002807b00e219fc1c68197016a021417b8817071e18cc12e824a810b000c1a480be80f716d402a811280bf16d429c81fc80ab12c47b480cd00a9016e02b80050b6a017c02d837906fe0e040428389015202e436c84af030e05dc03d831f102603a42ff40b986f20dfc1c0838902de02a636b81f50b520ae47748ed50d760be442c80d702aa05f40e980a907b20542042c00500ae016c02f8085000a07cc11040af85f202e2042c6d703ea16a41908ee880c715e4004849b02ca144c29c8e3680b716d4042806301f60dbc16d816f03ea3da43b7805a80c702142da80af01aa1b6425781770c6601ec16d8d350eaa018c1c640d5810a02bc2da816e815f1b5c0fa85a90ede197c2f8815f0835021602f808503e61b040a387f70fae000c2da81850c66006416d838d032a00ec12581b9015e036403f40858dae07d47b4865f027e0354042819306de055c16d806a81ab16a407f80a7071a065433d8604814f16a4170867f0cf61eda02fc4b100be01d402a82ad09aa057c116405f80be0dfc25885b502c2044c36c8071043e05dc66b80a70b1604bc10040a789621b640bb901b01aa029c09d41618962056e2d4867080bf12c40ad842b0dba017c03a415b82b60dbc16d812a82b7406c168822100bf12c436b81f501ce0ab432f80710cfe05b41c6805f032a3e6c12d829a80af001402b8141833e2e8208ac1f502821b5c08a860c82831adc57a80a0822b05a408a41359f82120408ac58f01fd039e0fa86d703be1dbc57a854a80af001402b9048818302940fa8f69004a3f3c27b8fdc806f12bc2da809f026a16d40fa84af0db2000c0c481cd006d027e0fa84af00060b641568255006f12bc156803703620a5c51983db07523eb47ee403781f200da02bc05702c2000c00285b50072019c04f82db0006068408a81730eae039c1bc8ff1071a03040bd824a813f1b640029025047a400c117809f0692) (ReplayFast.packedGroup 6 0x3b3c403802d0dfe16b2016c0d30dda126440386ff0d260b2c347866d10121f3c295855d006e00ec0bf802d0ace04342ce8930807719b41c6837f06f200ec0058b7518c23a2201dc66d007624c201bc5531231005e2af85530282005c5e589c109620f048458781161213843a68a83084e088c0a78b06801b013c02c800d006e19945124037a12a1264575852b00ae1b6456f8ecf006e201c404880b0dfe1f3c83f86930b2a0b2c0bf8f7c80af14ac35f84990f2e3e1c25188071012200c2b386ff0f9e1a3c34985950cda0b2c0bf838d06fe0de402b880b0fed016636b86310b42420c0fa8b9708fe016416c867f0d0603ec3c4802a80b307d42d086d70c620ae45cb879301950036027800d00b2199423b4059867601641b3847680b324ac01bc52b01a612643648ecf09460e4440388090ace1bfc3e7868f0d26165433682cb02fe0e341bf837900ad003602a800d0a5a24da006c04f006e016c3628499063222445408bf5111e0d9c30c877f0fce304c02c8cff0e8a1f2c0b183410b1a1dcc006405b85a207cc27382f70b462c0202cc4990fce304c67f87450f321f2c0bf866d04520b2c09e8e89071a0eac1d283790e2900de01b804e80af2cdc5938e890b3a318400540558cca2a0201bc0370cca11dc54040378a261b1424c803701a60cec10a8801100e20240f386ff0f9e1a4c2ca82cb02fe0e341bc88f0806f144c29c80370a8a01542738bf516aa07ec60d4055926e2ed47948ba0806f144c29c86c50932014c24d8063183a1db41d582fd1c46025c02a8111203600da02ac77f0e561d6a029c1a508b2072c61b404f80022b6c000892706762fb2021c6c5161d010633e82291b5a21141088c8b1cf619f41148df08003000c0004035886600d409c40278a7a009a01dcc2508561adc35882f30ca500e6168901b03e500de65a904e80671a9c5ee8bb5174227042868174804f18ec6b940058c76144c6bf4001800200145758005003f0cdc49b4019866e24cc85288ca800300040028a1280030014000804b1fe2219443d81310006215441685b51f86212c445866906c21b9c41e86c1024a21bc68188750aa602ec08781091f4d003e415887710c208944194007a09e2592000c003000a2bac003800f003200141b0800106f22cea000c36906120d8418382db04e2081c002838d16760bdc40b8ff11ed209340b582290cfa0474096814b029a37e467e8d0119de000415382310082007c619401980060014575800706c2003c80b80051675003e0038003000a2bac0028544800f00cc003801900ae001436085b5001e0b6c1b7823909ce1fdc3eb80371ed2009c0dc8039174200ec08784c7185e24ba01dc6c10fee1f5c6a580d90006042c0ec83ab0076407406f88fa80770194304899f00a6056404a8236807306e436087f71d8a000c2758055007200ec29180431e5d00ee36087f71d8a20543d98003038637147d883ab203a014c5654039956e082458f402785b61d540134037800e001401984e700ae1b042da82390fee1f5c00782db0032000c3a480fd006e0eac00180d9009e400401d8053007201e2029cd3500ca1d544cf81a70e6a0562027cab7173a338c5ca40379742000c07e804f076e01fc0dc875516f5003e01980070032015c0018005001e2e8449b80df15d5003e0078b370b6a289c36087f71d8a20543d9800300a600da02ac003018e03ca029c7ff076a1342021c20911dd00de55b8b1f0d0e295a019c019000603dc0038057000a1b042da823901ba00dc13882db09ce205439380430a76028c01987ff03ea175c103831919e633ec15281e90e963cac3ba876706823eec08c404f80a6403201bc0070032015c00280371ed2000c29d821301ba03dc3ff804f0322021c67b4037800a010a003c019000a16d401b8007004e000c0304007803200142da8007004d00e6671901c804f1ffc29d81370792059424d8e16800f00dc02b8019004e001400185b504ae006c0038039174200ee800803b0c22402408f403ba00216640f980b3098e13140788aea800f3da42d4818100760e0407c8ed51d8219ec0f28007182100ee0fa86d910b20cb201cc057003200dc00285b50006095c0f98039024600a400180f2807316d400d8101007600e4029c11f0d821fdc76288150f6603f42dc8fb0806f009c00c8005006e000c06e80f70b6a014c7b4802880a7000c06e84b701ee015402940378032000c07b802700ae001406e803700a71ffc29d805182ca126c68940398102184404e403783e6000c06e80f7006e010c3ff853b19da00e402782db015e0e341908356809f16d400d83b50385010e00180dd01ee16d4014403b8d821fdc762807b102a1ecc03f81711b8a3cbc0e08350806f07cc00180dd01ee3a8401b81f50b521ffc29d8faf1a2612ec01d86431d020fac61883db07ea341a01dc71b0b5212ec7648ce7008607d46798ea11f5e344c2eb809102fe000c10386c10b6a006c0c087f71d8a01ec693856702ce117c027803b1d063e7c124404f86320e041c2819719f602646f0403b8db21dbc3dd856f1f4639b460040379d42024400180dd0e3600dc16d808905ba3e6a01bc5b5030a07cc36085b5003620543d9817102021d246e240298ffe14ec0584027800a00642da80e5003200a401380030b6a0182014c005003214d400180dd01ee)) (q (ReplayFast.packedGroup 5 0x340c25787230afe350c28581af110e21fc4208831107a022c04181970292051436287e7001e1fc440085c9042a0592003c001010602340478620800b000c02740018006000439480068003001400b804f03aa002c00480050002013c00b81d500160754321825303da07c400c800d04de121c17b8b010e35005e0028001002e075432181ed01f2121c19184fc8033168c0ed84ec801b094c091826e80030014027800d00020754005802305b6094c321806306de07b40f8901b097e0284137812f0b4600d400e400d800a013c000800980ca3e82000c0050002002429a80f70a32013c0ea800b01ba0142004c001000a00240ea8fa1001614e4031811b01c601a2004c001000a002401e8539038e39440d4400980ce018a000c00d0a32001429a82db04e200040ea825300460b7432181ad03e2002400d84bf0ed60064052826f01ea0e340998196803703dc29f857907f2345a004c51901ee14d406e8025001212fc00cc5a300b9000628c80f70a6a081c0008319114200a467d85d703ea01dc6798381054a07a47958767059e3eec04c8dbc801b013c29c8052801308a433e8d1a800f284c00f8aea800b0014003893506762ba2003cbfd000b0014036800c800b2f7400286ed0de2003431680010932156c00c8007008a2c4c0178a57156e406c16681bb0d261fc43ae8235049a06442d18046800f003431680050aba00240034019840e18ec0f18a6f0c3a0b346be80b7004d00261038001001200b436c8019003623ec19b8aaa803709f401540078aa62b2c19b8916800b2f74002800d00420154000862d0932006c0188111196a406c0034031951218b454082b100b600e457581bb00650086006800500aa07cc544862d15020ac41b38aea800b00145ee40198962402a002c00d0032001200dc2070c76078c6ea8ad9003629bc30e82cd06ce30343a240198962126431682070002002401686d92016016c010904b020e167c00c8111144628a416682b1181e02dc60a402d896214e43b68c37012600fc24d86391131001624c800d0c5a0014000800d001218b402d802d0062081457580198d8a0062018c5a1095e081c2fa8ed9146500b624c862d040e18e401582050936307c00c8aea8057081c31c83c10baa00ac7a8804080132b6419b8924800b000400285130a72081c004857900c638dc1e081a5016e39bc73280731909001629c820703c629bc30e8004801b00341278bdd001b00b40068728805b0034509401780022fb2006c04f00b200342a9855f002e2bac2958a2515be2b344b380310e7a3b3c80d84b110022a6c03a87e103322b9200bc059002e0cec495852b01a6) (ReplayFast.packedGroup 3 0x449b8005065e0cd40018aea8003000417d4005800600040028fd3150d0016002800106762c52002c8eb00030004003800500060022002c001000a26ac047808d1091001e0018001000e0026004800b067a0ce4410400b905a0cdc42a40099076207c19d883e800f001c000800513560134129808f00963fc44208831011600540088013001203cc07788731a0612bc66c857f02fe36746a1850b022e2154425887b008621aa004c0050002013412980090ffe14ec666808b010601240258197028620da004c011002a004c6ce804b1fe226ac047808b10e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28551 : (runProg 6 (evenMask 217) (s28551,get4 s28551 0) p28551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h63 h64 h66 h75 h76 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s28551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u67 67),(R (R Z5182 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1831 36),Z6007,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2659,Z7783,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R Z4688 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1086,(R (R (R Z5312 u63 63) u124 124) u127 127),Z1086,Z1086⟩,⟨(R u71 Z2023 71),Z6874,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2874 u120 120)⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z4862 u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1288,(R Z5481 u112 112),Z1288,Z1288⟩,⟨Z2232,Z7144,Z2232,Z2232⟩,Z3337⟩,⟨⟨Z769,Z5008,Z769,Z769⟩,⟨(R u96 Z1585 96),(R (R Z5760 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7566,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3988 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,(R Z5205 u120 120),Z983,Z983⟩,⟨Z1898,Z6713,Z1898,Z1898⟩,⟨(R u36 Z2678 36),Z7821,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4745 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5365,Z1129,Z1129⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6896,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z2941 57)⟩,⟨⟨Z620,(R Z4890 u76 76),Z620,Z620⟩,⟨(R u75 Z1379 75),(R (R Z5558 u63 63) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2254,Z7303,Z2254,Z2254⟩,Z3413⟩,⟨⟨(R u1 Z825 1),Z5031,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4192,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,(R Z5233 u124 124),Z1015,Z1015⟩,⟨Z1928,Z6800,Z1928,Z1928⟩,⟨Z2740,Z7849,Z2740,Z2740⟩⟩,⟨⟨Z387,(R Z4775 u76 76),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5388 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z6977,Z2131,Z2131⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z652,(R (R Z4920 u63 63) u127 127),Z652,Z652⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5714 u120 120),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2316,Z7405,Z2316,Z2316⟩,Z3491⟩,⟨⟨Z882,(R (R (R Z5056 u63 63) u124 124) u127 127),Z882,Z882⟩,⟨Z1755,(R Z5830 u124 124),Z1755,Z1755⟩,⟨Z2585,Z7675,Z2585,Z2585⟩,Z3738⟩⟩,⟨⟨⟨Z288,Z4408,Z288,Z288⟩,⟨Z1058,(R Z5290 u124 124),Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2783 62)⟩,⟨⟨Z459,(R (R (R Z4798 u63 63) u76 76) u127 127),Z459,Z459⟩,⟨(R u96 Z1225 96),(R Z5412 u120 120),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7036,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4948,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1507 62),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2365 62),Z7486,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3534⟩,⟨⟨(R Z915 u66 66),Z5144,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5855 u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2632,Z7721,Z2632,Z2632⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5187 u120 120),Z971,Z971⟩,⟨(R u36 Z1835 36),Z6047,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2663,Z7787,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),(R Z4712 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,(R (R Z5326 u63 63) u127 127),Z1092,Z1092⟩,⟨Z2032,Z6881,Z2032,Z2032⟩,Z2885⟩,⟨⟨(R u28 Z558 28),(R (R Z4869 u76 76) u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1300 28),(R (R Z5492 u112 112) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z7156,Z2236,Z2236⟩,Z3355⟩,⟨⟨(R Z779 u32 32),Z5012,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5768 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2463,Z7582,Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4024 u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z988 28),Z5212,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1903,Z6729,Z1903,Z1903⟩,⟨(R u36 Z2683 36),Z7828,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4753 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5370 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z628,(R (R Z4896 u76 76) u124 124),Z628,Z628⟩,⟨(R u75 Z1386 75),(R (R Z5570 u112 112) u124 124),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2258,Z7347,Z2258,Z2258⟩,Z3441⟩,⟨⟨(R u65 Z845 65),(R Z5036 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7627,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4244 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1021 u92 92),Z5262,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1951,Z6810,Z1951,Z1951⟩,Z2758⟩,⟨⟨(R u65 Z418 65),(R (R Z4781 u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5394 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z7003,Z2157,Z2157⟩,(R u57 Z3020 57)⟩,⟨⟨Z663,Z4932,Z663,Z663⟩,⟨Z1461,(R Z5722 u120 120),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7455,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩,⟨⟨Z892,Z5083,Z892,Z892⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R (R Z5836 u63 63) u120 120) u127 127),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2596,Z7683,Z2596,Z2596⟩,Z3757⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4528 u112 112),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1072,(R (R Z5296 u112 112) u124 124),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z2790 62)⟩,⟨⟨Z473,(R (R Z4810 u76 76) u120 120),Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u11 11),Z7070,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z725 7),Z4955,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1519 62),Z5743,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2402,Z7506,Z2402,Z2402⟩,Z3550⟩,⟨⟨Z942,(R (R Z5156 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z1819 36),(R (R Z5860 u120 120) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2644,Z7727,Z2644,Z2644⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5191 u63 63) u120 120) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1839 36),Z6469,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2667,Z7801,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5333 u112 112),Z1105,Z1105⟩,⟨Z2038,Z6887,Z2038,Z2038⟩,(R Z2900 u64 64)⟩,⟨⟨(R u28 Z563 28),(R (R Z4876 u76 76) u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5505 u63 63) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2246,Z7162,Z2246,Z2246⟩,Z3378⟩,⟨⟨(R Z784 u32 32),Z5016,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5777 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z7606,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,(R Z5220 u124 124),Z999,Z999⟩,⟨Z1911,Z6744,Z1911,Z1911⟩,⟨Z2696,Z7834,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z363 71),(R Z4763 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5375 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6934,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z635,(R (R (R Z4900 u63 63) u76 76) u127 127),Z635,Z635⟩,⟨(R u28 Z1398 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2262 36),Z7383,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3447⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1723 36),(R (R Z5813 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2551 121),Z7641,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩⟩,⟨⟨⟨Z247,Z4284,Z247,Z247⟩,⟨Z1032,(R (R Z5267 u63 63) u127 127),Z1032,Z1032⟩,⟨(R Z1973 u118 118),Z6816,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4790 u76 76),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1205,(R (R Z5401 u112 112) u124 124),Z1205,Z1205⟩,⟨Z2162,Z7022,Z2162,Z2162⟩,(R u57 Z3033 57)⟩,⟨⟨Z689,Z4938,Z689,Z689⟩,⟨Z1472,Z5727,Z1472,Z1472⟩,⟨(R Z2347 u125 125),Z7474,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3517⟩,⟨⟨Z899,Z5092,Z899,Z899⟩,⟨(R u36 Z1771 36),(R (R Z5845 u112 112) u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2610 u122 122),Z7706,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4588 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5302 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2831⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R (R Z4825 u63 63) u76 76) u127 127),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R u121 Z1268 121),Z5460,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z7101,Z2221,Z2221⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z740 71),(R Z4972 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u32 32),(R Z5747 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2426 u63 63),Z7517,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3570⟩,⟨⟨Z948,(R (R Z5171 u63 63) u127 127),Z948,Z948⟩,⟨(R u36 Z1823 36),(R (R Z5866 u120 120) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2648,Z7732,Z2648,Z2648⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z979 28),Z5198,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1879,Z6579,Z1879,Z1879⟩,⟨(R u36 Z2672 36),Z7810,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z334,(R Z4740 u76 76),Z334,Z334⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5338 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u36 Z2047 36),Z6892,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z568 u11 11),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z568 u11 11),(R Z568 u11 11)⟩,⟨Z1341,(R Z5539 u120 120),Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z7168,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3386⟩,⟨⟨Z811,(R Z5022 u112 112),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5784 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7613,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3653⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z4124,(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨Z1006,(R Z5228 u112 112),Z1006,Z1006⟩,⟨Z1921,Z6777,Z1921,Z1921⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7844,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4768 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨(R u28 Z1409 28),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z7387,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3471⟩,⟨⟨Z864,(R Z5052 u124 124),Z864,Z864⟩,⟨Z1732,(R Z5819 u112 112),Z1732,Z1732⟩,⟨Z2576,Z7667,Z2576,Z2576⟩,Z3719⟩⟩,⟨⟨⟨Z269,(R (R Z4311 u63 63) u127 127),Z269,Z269⟩,⟨Z1049,(R (R Z5276 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1977,Z6833,Z1977,Z1977⟩,(R u62 Z2774 62)⟩,⟨⟨Z440,(R Z4794 u76 76),Z440,Z440⟩,⟨(R u96 Z1213 96),(R Z5406 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2177,Z7026,Z2177,Z2177⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4944,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5733 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z7478,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3524⟩,⟨⟨Z908,Z5111,Z908,Z908⟩,⟨Z1803,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1803,Z1803⟩,⟨Z2619,Z7716,Z2619,Z2619⟩,Z3780⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z4664 u112 112) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1080,(R Z5308 u124 124),Z1080,Z1080⟩,⟨(R u71 Z2018 71),Z6870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863⟩,⟨⟨(R u75 Z535 75),(R (R Z4856 u76 76) u120 120),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2225 75),Z7122,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3321⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z4978 u63 63) u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u96 Z1580 96),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7546,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3591⟩,⟨⟨Z958,Z5178,Z958,Z958⟩,⟨(R u36 Z1827 36),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2655,Z7776,Z2655,Z2655⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u67 67),(R Z5184 u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u36 Z1832 36),Z6015,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2660,Z7784,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4692 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1087,Z5319,Z1087,Z1087⟩,⟨Z2024,Z6876,Z2024,Z2024⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z4865 u76 76) u120 120),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u28 Z1290 28),(R Z5485 u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2233 75),Z7146,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3351⟩,⟨⟨Z771,(R Z5009 u120 120),Z771,Z771⟩,⟨(R Z1605 u127 127),(R Z5761 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2453 u127 127),Z7572,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3996 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),(R Z5206 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨(R u36 Z2680 36),Z7823,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4748 u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5366 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6897,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z2942 57)⟩,⟨⟨Z621,(R (R Z4891 u76 76) u120 120),Z621,Z621⟩,⟨(R u75 Z1381 75),Z5562,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2255,Z7314,Z2255,Z2255⟩,Z3415⟩,⟨⟨(R u1 Z827 1),Z5032,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5794 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z7621,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4200,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5234 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1945,Z6804,Z1945,Z1945⟩,⟨Z2741,Z7851,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5389 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6980,Z2136,Z2136⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨Z1447,(R Z5715 u124 124),Z1447,Z1447⟩,⟨Z2318,Z7417,Z2318,Z2318⟩,Z3493⟩,⟨⟨Z885,Z5069,Z885,Z885⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5831 u63 63) u127 127),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2586,Z7676,Z2586,Z2586⟩,Z3739⟩⟩,⟨⟨⟨Z289,(R Z4412 u120 120),Z289,Z289⟩,⟨Z1060,(R (R Z5291 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6851,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2786 62)⟩,⟨⟨Z461,(R Z4803 u76 76),Z461,Z461⟩,⟨(R Z1231 u120 120),(R Z5413 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7056,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z714 7),(R Z4949 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1509 62),(R Z5740 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),Z7490,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3545⟩,⟨⟨(R Z916 u66 66),(R Z5145 u120 120),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5857 u120 120),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2640,Z7722,Z2640,Z2640⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),(R Z5188 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1836 36),Z6155,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2664,Z7792,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4724 u120 120) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1098,Z5329,Z1098,Z1098⟩,⟨Z2033,Z6883,Z2033,Z2033⟩,Z2888⟩,⟨⟨(R u28 Z560 28),(R (R Z4873 u76 76) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1302 28),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z7158,Z2242,Z2242⟩,Z3357⟩,⟨⟨Z780,Z5013,Z780,Z780⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5771 u112 112) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2472,Z7586,Z2472,Z2472⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4036 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨Z1905,Z6732,Z1905,Z1905⟩,⟨Z2684,Z7830,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z344 7),(R Z4758 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5371 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6920,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z629,(R (R (R Z4897 u63 63) u76 76) u127 127),Z629,Z629⟩,⟨(R u75 Z1387 75),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u36 Z2259 36),Z7364,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3443⟩,⟨⟨(R u65 Z847 65),(R Z5038 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5806 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1022 u92 92),Z5264,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1957,Z6811,Z1957,Z1957⟩,Z2761⟩,⟨⟨(R u65 Z421 65),(R (R Z4782 u76 76) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5395 u124 124),Z1182,Z1182⟩,⟨Z2159,Z7010,Z2159,Z2159⟩,(R u57 Z3021 57)⟩,⟨⟨Z679,(R Z4934 u120 120),Z679,Z679⟩,⟨Z1464,(R Z5723 u124 124),Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),Z7462,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z894,(R Z5085 u120 120),Z894,Z894⟩,⟨Z1765,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1765,Z1765⟩,⟨Z2602,Z7687,Z2602,Z2602⟩,Z3759⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4548 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1073,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6859,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2792 62)⟩,⟨⟨Z476,(R (R (R Z4812 u63 63) u76 76) u127 127),Z476,Z476⟩,⟨(R u57 Z1250 57),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,Z7076,Z2217,Z2217⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z733 71),Z4956,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1520 62),(R Z5744 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2403,Z7507,Z2403,Z2403⟩,Z3564⟩,⟨⟨Z943,(R Z5158 u112 112),Z943,Z943⟩,⟨(R u36 Z1820 36),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2645,Z7728,Z2645,Z2645⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R (R Z5192 u63 63) u124 124) u127 127),Z976,Z976⟩,⟨(R u36 Z1843 36),Z6471,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2668,Z7803,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z5335,Z1108,Z1108⟩,⟨(R u36 Z2041 36),Z6888,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z2904 u64 64)⟩,⟨⟨Z564,(R Z4878 u76 76),Z564,Z564⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5507 u63 63) u120 120) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),Z7163,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3382⟩,⟨⟨(R u96 Z787 96),(R Z5018 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u1 Z1666 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2479 u64 64),Z7607,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨Z1000,(R (R Z5221 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1914,Z6747,Z1914,Z1914⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7835,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4765 u76 76) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5376,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6940,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z641,(R (R (R Z4901 u76 76) u120 120) u124 124),Z641,Z641⟩,⟨(R u28 Z1403 28),(R Z5581 u120 120),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7384,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3449⟩,⟨⟨(R u65 Z854 65),(R (R Z5046 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1724 36),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2556,Z7654,Z2556,Z2556⟩,Z3713⟩⟩,⟨⟨⟨Z266,Z4300,Z266,Z266⟩,⟨Z1044,Z5273,Z1044,Z1044⟩,⟨(R (R Z1974 u110 110) u118 118),Z6817,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4791 u76 76),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1207 u32 32),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2164,Z7023,Z2164,Z2164⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z699 u94 94),Z4941,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1484,(R Z5729 u120 120),Z1484,Z1484⟩,⟨(R u62 Z2351 62),Z7475,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨Z901,Z5098,Z901,Z901⟩,⟨(R u36 Z1773 36),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7708,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4624 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5305 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6865,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2848⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z4849 u76 76),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2222 75),Z7103,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4975,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5748 u124 124),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z7520,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3583⟩,⟨⟨Z950,(R (R Z5175 u112 112) u120 120),Z950,Z950⟩,⟨(R u36 Z1824 36),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2649,Z7769,Z2649,Z2649⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R Z5201 u112 112),Z980,Z980⟩,⟨Z1894,Z6639,Z1894,Z1894⟩,⟨(R u36 Z2674 36),Z7813,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4741 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5339 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6893,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z2938 57)⟩,⟨⟨Z599,(R (R (R Z4886 u76 76) u112 112) u120 120),Z599,Z599⟩,⟨(R u28 Z1343 28),(R (R Z5541 u63 63) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2251 36),Z7169,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3388⟩,⟨⟨(R u1 Z814 1),(R Z5027 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5785 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7616,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),Z4128,(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z1008,Z5230,Z1008,Z1008⟩,⟨Z1922,Z6787,Z1922,Z1922⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7845,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4770 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5383 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z6957,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z649,(R Z4914 u112 112),Z649,Z649⟩,⟨(R u28 Z1410 28),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z7390,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3472⟩,⟨⟨Z875,(R (R Z5053 u63 63) u127 127),Z875,Z875⟩,⟨Z1743,(R (R Z5821 u112 112) u124 124),Z1743,Z1743⟩,⟨Z2581,Z7671,Z2581,Z2581⟩,Z3733⟩⟩,⟨⟨⟨Z270,(R (R Z4312 u63 63) u127 127),Z270,Z270⟩,⟨Z1053,(R Z5278 u112 112),Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6837,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2777 62)⟩,⟨⟨Z452,(R Z4795 u76 76),Z452,Z452⟩,⟨(R u96 Z1219 96),(R (R Z5407 u63 63) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7027,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4945 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5734 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2360 62),Z7481,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3527⟩,⟨⟨(R Z911 u66 66),(R (R Z5114 u63 63) u127 127),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1805,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z1805,Z1805⟩,⟨Z2620,Z7718,Z2620,Z2620⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4668 u112 112) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1081,(R (R Z5309 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2864⟩,⟨⟨(R u75 Z538 75),(R (R Z4857 u76 76) u124 124),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u121 Z1277 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z7124,Z2226,Z2226⟩,Z3323⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5002,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u96 Z1581 96),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2449 u112 112),Z7557,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3595⟩,⟨⟨Z961,Z5179,Z961,Z961⟩,⟨(R u36 Z1828 36),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2656,Z7777,Z2656,Z2656⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u67 67),(R Z5185 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u36 Z1833 36),Z6029,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2661,Z7785,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),(R Z4700 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5320 u112 112),Z1088,Z1088⟩,⟨Z2030,Z6878,Z2030,Z2030⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4866 u76 76) u124 124),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1291 28),(R Z5486 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2234 75),Z7152,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3352⟩,⟨⟨Z773,(R Z5010 u124 124),Z773,Z773⟩,⟨(R u96 Z1640 96),(R Z5766 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2459,Z7573,Z2459,Z2459⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4021 u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5207 u63 63) u127 127),Z986,Z986⟩,⟨Z1900,Z6716,Z1900,Z1900⟩,⟨Z2681,Z7825,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4749 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,(R u57 Z2943 57)⟩,⟨⟨Z623,(R (R Z4892 u76 76) u124 124),Z623,Z623⟩,⟨(R u75 Z1384 75),(R Z5564 u124 124),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u36 Z2256 36),Z7326,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3417⟩,⟨⟨(R u65 Z840 65),(R Z5034 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5795 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7622,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),Z5258,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1948,Z6806,Z1948,Z1948⟩,⟨Z2744,Z7852,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z405 1),(R Z4778 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),(R Z5390 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6986,Z2145,Z2145⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z654,Z4923,Z654,Z654⟩,⟨Z1450,(R (R Z5716 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2320,Z7428,Z2320,Z2320⟩,Z3498⟩,⟨⟨Z887,(R (R Z5072 u63 63) u127 127),Z887,Z887⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5833 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2589,Z7677,Z2589,Z2589⟩,Z3754⟩⟩,⟨⟨⟨Z293,(R Z4416 u124 124),Z293,Z293⟩,⟨Z1067,(R Z5292 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2787 62)⟩,⟨⟨Z462,(R (R Z4806 u76 76) u112 112),Z462,Z462⟩,⟨Z1235,(R (R Z5414 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2189,Z7062,Z2189,Z2189⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z719 7),(R Z4950 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1510 62),(R Z5741 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2368 62),Z7495,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3546⟩,⟨⟨Z938,(R (R Z5147 u63 63) u127 127),Z938,Z938⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5858 u124 124),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2642,Z7723,Z2642,Z2642⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R Z5189 u63 63) u127 127),Z973,Z973⟩,⟨(R u36 Z1837 36),Z6395,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2665,Z7798,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1101,Z5331,Z1101,Z1101⟩,⟨(R u36 Z2035 36),Z6885,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2897⟩,⟨⟨Z561,(R (R Z4874 u76 76) u124 124),Z561,Z561⟩,⟨Z1313,(R (R Z5498 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2243,Z7159,Z2243,Z2243⟩,Z3372⟩,⟨⟨(R Z782 u32 32),(R Z5014 u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5772 u112 112) u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2475 u64 64),Z7599,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4044 u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z990 28),(R Z5215 u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1908,Z6733,Z1908,Z1908⟩,⟨(R u36 Z2685 36),Z7832,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4759 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z6926,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z631,(R (R Z4898 u76 76) u120 120),Z631,Z631⟩,⟨(R Z1389 u92 92),(R (R Z5576 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2260 36),Z7371,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3445⟩,⟨⟨(R u65 Z849 65),(R (R Z5039 u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z5807,Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z7632,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4260,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5265 u120 120),Z1023,Z1023⟩,⟨Z1963,Z6812,Z1963,Z1963⟩,Z2764⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R (R Z5396 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2160,Z7016,Z2160,Z2160⟩,(R u57 Z3022 57)⟩,⟨⟨Z680,(R Z4935 u124 124),Z680,Z680⟩,⟨Z1469,(R (R Z5724 u63 63) u127 127),Z1469,Z1469⟩,⟨(R (R Z2345 u110 110) u125 125),Z7468,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z895,(R Z5086 u124 124),Z895,Z895⟩,⟨(R u36 Z1766 36),(R (R Z5841 u112 112) u124 124),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7699,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4580 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1074,(R Z5300 u120 120),Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z6861,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2825⟩,⟨⟨Z485,(R Z4822 u76 76),Z485,Z485⟩,⟨(R u57 Z1251 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u75 Z2219 75),Z7078,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4959 u112 112),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1553,(R Z5745 u124 124),Z1553,Z1553⟩,⟨Z2423,Z7510,Z2423,Z2423⟩,Z3566⟩,⟨⟨Z945,(R (R Z5164 u63 63) u127 127),Z945,Z945⟩,⟨(R u36 Z1821 36),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2646,Z7729,Z2646,Z2646⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,Z5194,Z977,Z977⟩,⟨(R u36 Z1844 36),Z6473,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2669 36),Z7806,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4734 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5336,Z1114,Z1114⟩,⟨(R u36 Z2042 36),Z6889,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z565 28),(R Z4879 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2248,Z7165,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u96 Z798 96),(R Z5019 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u1 Z1672 1),(R Z5781 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2480 u64 64),Z7610,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4112 u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1002,Z5224,Z1002,Z1002⟩,⟨Z1919,Z6764,Z1919,Z1919⟩,⟨(R (R Z2715 u100 100) u120 120),Z7838,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4766 u76 76) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5379 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6942,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z644,(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),Z644,Z644⟩,⟨(R u28 Z1404 28),(R Z5582 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7385,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3469⟩,⟨⟨(R u65 Z856 65),(R Z5049 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1726 36),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2560,Z7661,Z2560,Z2560⟩,Z3715⟩⟩,⟨⟨⟨Z267,(R Z4308 u124 124),Z267,Z267⟩,⟨Z1046,(R Z5274 u120 120),Z1046,Z1046⟩,⟨(R (R Z1975 u110 110) u118 118),Z6823,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4792 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1209,Z5404,Z1209,Z1209⟩,⟨Z2166,Z7024,Z2166,Z2166⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4942,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1487,(R Z5730 u124 124),Z1487,Z1487⟩,⟨(R u62 Z2354 62),Z7476,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨Z903,(R Z5099 u120 120),Z903,Z903⟩,⟨Z1791,(R (R Z5848 u112 112) u124 124),Z1791,Z1791⟩,⟨(R (R Z2612 u118 118) u122 122),Z7712,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4644 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1078,(R (R Z5306 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u71 Z2013 71),Z6867,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z491 u66 66),(R (R Z4852 u76 76) u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1271 121),Z5465,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z7112,Z2223,Z2223⟩,Z3317⟩,⟨⟨(R u71 Z745 71),(R Z4976 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5749 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2438,Z7533,Z2438,Z2438⟩,Z3585⟩,⟨⟨Z952,(R (R Z5176 u112 112) u124 124),Z952,Z952⟩,⟨(R u36 Z1825 36),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2651,Z7770,Z2651,Z2651⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3881,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u28 Z981 28),Z5203,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1895,Z6675,Z1895,Z1895⟩,⟨Z2675,Z7817,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),(R Z4743 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5363,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6894,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z2939 57)⟩,⟨⟨Z609,(R (R (R Z4887 u76 76) u112 112) u124 124),Z609,Z609⟩,⟨(R u28 Z1346 28),Z5547,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2252,Z7295,Z2252,Z2252⟩,Z3390⟩,⟨⟨(R u1 Z817 1),(R (R Z5028 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5786 u120 120) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7618,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z4180 u120 120),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1009,Z5231,Z1009,Z1009⟩,⟨Z1923,Z6793,Z1923,Z1923⟩,⟨Z2719,Z7846,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z369 71),(R Z4773 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5385,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6965,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z650,Z4915,Z650,Z650⟩,⟨(R u28 Z1414 28),Z5709,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2295,Z7393,Z2295,Z2295⟩,Z3473⟩,⟨⟨Z877,(R (R Z5054 u120 120) u124 124),Z877,Z877⟩,⟨Z1744,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1744,Z1744⟩,⟨Z2582,Z7673,Z2582,Z2582⟩,Z3735⟩⟩,⟨⟨⟨Z271,Z4392,Z271,Z271⟩,⟨Z1054,(R Z5283 u124 124),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2780 62)⟩,⟨⟨Z453,(R (R Z4796 u76 76) u120 120),Z453,Z453⟩,⟨Z1220,(R Z5410 u124 124),Z1220,Z1220⟩,⟨(R (R Z2185 u110 110) u122 122),Z7029,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u28 Z3080 28)⟩,⟨⟨Z705,Z4946,Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5735 u112 112) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z7483,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3528⟩,⟨⟨(R Z913 u66 66),(R Z5141 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1808,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z1808,Z1808⟩,⟨Z2622,Z7719,Z2622,Z2622⟩,Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4680,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5310 u120 120) u124 124),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6872,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R (R Z4858 u63 63) u76 76) u127 127),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u121 Z1279 121),Z5473,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2228 75),Z7127,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3326⟩,⟨⟨(R u71 Z751 71),(R Z5005 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1582 96),(R Z5754 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7559,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3596⟩,⟨⟨(R Z964 u67 67),(R Z5180 u120 120),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u36 Z1829 36),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2657,Z7780,Z2657,Z2657⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5186 u63 63) u127 127),Z970,Z970⟩,⟨(R u36 Z1834 36),Z6031,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2662,Z7786,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4708 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1090,(R Z5325 u124 124),Z1090,Z1090⟩,⟨(R u36 Z2031 36),Z6879,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z2884⟩,⟨⟨Z557,(R (R (R Z4867 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨(R u28 Z1299 28),(R (R Z5487 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u75 Z2235 75),Z7154,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3353⟩,⟨⟨Z776,(R (R Z5011 u63 63) u127 127),Z776,Z776⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5767 u63 63) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2461,Z7576,Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4023 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z987 28),Z5211,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R u36 Z2682 36),Z7827,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5369,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6899,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z625,(R (R (R Z4893 u63 63) u76 76) u127 127),Z625,Z625⟩,⟨Z1385,(R (R Z5565 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u36 Z2257 36),Z7337,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3437⟩,⟨⟨(R u65 Z843 65),(R (R Z5035 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5800 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7625,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5261 u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1950,Z6807,Z1950,Z1950⟩,Z2757⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4780 u76 76),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u71 Z1174 71),Z5393,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6990,Z2151,Z2151⟩,Z3018⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨Z1455,Z5717,Z1455,Z1455⟩,⟨Z2336,Z7438,Z2336,Z2336⟩,Z3500⟩,⟨⟨Z891,Z5078,Z891,Z891⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5834 u63 63) u127 127),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2590,Z7680,Z2590,Z2590⟩,Z3756⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4524,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1070,(R Z5294 u112 112),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2789 62)⟩,⟨⟨Z472,(R Z4809 u76 76),Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5415 u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z7064,Z2210,Z2210⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z720 7),(R (R Z4951 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1518 62),(R (R Z5742 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,Z7499,Z2401,Z2401⟩,Z3547⟩,⟨⟨Z940,(R Z5155 u124 124),Z940,Z940⟩,⟨(R Z1817 u67 67),(R (R Z5859 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2643,Z7725,Z2643,Z2643⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R (R Z5190 u120 120) u124 124),Z974,Z974⟩,⟨(R u36 Z1838 36),Z6449,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2666,Z7799,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z5332,Z1103,Z1103⟩,⟨(R u36 Z2036 36),Z6886,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1322,(R (R Z5502 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2245,Z7160,Z2245,Z2245⟩,Z3373⟩,⟨⟨(R Z783 u32 32),Z5015,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1659,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z7605,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,Z5218,Z997,Z997⟩,⟨Z1909,Z6742,Z1909,Z1909⟩,⟨(R u36 Z2686 36),Z7833,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4761 u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6928,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z632,(R (R Z4899 u76 76) u124 124),Z632,Z632⟩,⟨(R u28 Z1397 28),(R Z5579 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2261,Z7377,Z2261,Z2261⟩,Z3446⟩,⟨⟨(R u65 Z851 65),(R (R Z5040 u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R (R Z5810 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2550 121),Z7637,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5266 u124 124),Z1025,Z1025⟩,⟨(R (R Z1971 u110 110) u118 118),Z6813,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4789 u76 76),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1203 u32 32),(R (R Z5400 u112 112) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2161,Z7020,Z2161,Z2161⟩,(R u57 Z3032 57)⟩,⟨⟨Z683,(R (R Z4936 u63 63) u127 127),Z683,Z683⟩,⟨Z1470,(R Z5725 u112 112),Z1470,Z1470⟩,⟨(R (R Z2346 u110 110) u125 125),Z7472,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z897,(R (R Z5087 u63 63) u127 127),Z897,Z897⟩,⟨(R u36 Z1768 36),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7705,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4584 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,(R Z5301 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2826⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4824 u76 76) u124 124),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u121 Z1265 121),(R Z5457 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z7094,Z2220,Z2220⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z739 71),(R (R Z4965 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1565,(R (R Z5746 u63 63) u127 127),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z7516,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3568⟩,⟨⟨Z947,Z5168,Z947,Z947⟩,⟨(R u36 Z1822 36),(R (R Z5865 u63 63) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,Z7730,Z2647,Z2647⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),Z5197,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,Z6577,Z1871,Z1871⟩,⟨Z2671,Z7808,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4735 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1123 u94 94),(R Z5337 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6890,Z2044,Z2044⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z566 28),(R (R Z4881 u76 76) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5537,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2249,Z7167,Z2249,Z2249⟩,Z3385⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5020 u63 63) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7612,Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨Z162,(R (R Z4120 u63 63) u127 127),Z162,Z162⟩,⟨Z1003,Z5227,Z1003,Z1003⟩,⟨Z1920,Z6773,Z1920,Z1920⟩,⟨(R (R Z2716 u100 100) u124 124),Z7843,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4767 u63 63) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5380 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6953,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z646,(R (R (R (R Z4903 u63 63) u76 76) u124 124) u127 127),Z646,Z646⟩,⟨(R u28 Z1408 28),(R (R Z5583 u63 63) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7386,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3470⟩,⟨⟨Z859,(R (R Z5050 u63 63) u127 127),Z859,Z859⟩,⟨Z1729,(R Z5818 u112 112),Z1729,Z1729⟩,⟨Z2570,Z7665,Z2570,Z2570⟩,Z3716⟩⟩,⟨⟨⟨Z268,(R (R Z4309 u63 63) u127 127),Z268,Z268⟩,⟨Z1047,(R Z5275 u124 124),Z1047,Z1047⟩,⟨(R (R Z1976 u110 110) u118 118),Z6827,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4793 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1210 96),(R Z5405 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2171,Z7025,Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4943,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5731 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z7477,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3522⟩,⟨⟨Z905,Z5109,Z905,Z905⟩,⟨Z1802,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1802,Z1802⟩,⟨Z2613,Z7714,Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4660 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5307 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2851 u63 63)⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z4853 u76 76),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R u121 Z1274 121),(R Z5466 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u75 Z2224 75),Z7114,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3319⟩,⟨⟨(R u71 Z746 71),(R Z4977 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),(R (R Z5750 u120 120) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2440,Z7540,Z2440,Z2440⟩,Z3589⟩,⟨⟨Z956,(R (R (R Z5177 u63 63) u112 112) u127 127),Z956,Z956⟩,⟨(R u36 Z1826 36),(R (R Z5869 u120 120) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2652,Z7771,Z2652,Z2652⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3980 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5204,Z982,Z982⟩,⟨Z1897,Z6681,Z1897,Z1897⟩,⟨Z2677,Z7818,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4744 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5364,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6895,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 Z2940 57)⟩,⟨⟨Z615,(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),Z615,Z615⟩,⟨Z1378,(R Z5549 u124 124),Z1378,Z1378⟩,⟨(R u36 Z2253 36),Z7301,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3412⟩,⟨⟨(R u1 Z823 1),(R Z5029 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z7619,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R Z4184 u124 124),(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z1012,(R Z5232 u120 120),Z1012,Z1012⟩,⟨Z1924,Z6795,Z1924,Z1924⟩,⟨Z2735,Z7848,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),(R Z4774 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5387 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z651,Z4917,Z651,Z651⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5710 u112 112),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2310,Z7395,Z2310,Z2310⟩,Z3489⟩,⟨⟨Z879,(R (R (R Z5055 u63 63) u120 120) u127 127),Z879,Z879⟩,⟨Z1746,(R (R Z5827 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2584,Z7674,Z2584,Z2584⟩,Z3737⟩⟩,⟨⟨⟨Z287,Z4400,Z287,Z287⟩,⟨Z1056,(R (R Z5284 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2781 62)⟩,⟨⟨Z456,(R (R Z4797 u76 76) u124 124),Z456,Z456⟩,⟨(R u96 Z1222 96),(R (R Z5411 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2186 u122 122),Z7032,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z707 7),Z4947,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R (R Z5736 u112 112) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),Z7484,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3531⟩,⟨⟨(R Z914 u66 66),Z5142,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5854 u120 120),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2623,Z7720,Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4684 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1084,Z1084⟩,⟨(R u71 Z2022 71),Z6873,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R Z4861 u76 76) u112 112),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2230 75),Z7139,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3335⟩,⟨⟨Z758,Z5007,Z758,Z758⟩,⟨(R u96 Z1584 96),(R Z5758 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7562,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3606⟩,⟨⟨(R Z966 u67 67),(R Z5181 u124 124),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u36 Z1830 36),Z6005,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2658,Z7782,Z2658,Z2658⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28551 ok28551)
