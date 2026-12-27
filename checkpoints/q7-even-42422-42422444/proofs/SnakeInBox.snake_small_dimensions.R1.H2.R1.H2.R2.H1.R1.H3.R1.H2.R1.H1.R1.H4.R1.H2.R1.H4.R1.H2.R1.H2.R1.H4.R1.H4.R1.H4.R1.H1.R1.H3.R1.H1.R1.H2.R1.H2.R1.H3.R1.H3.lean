import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s27786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 131948912312406) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115943860034904068) (lf 828739304229896204) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 7969822198936891752496) (lf 15504023779) (lf 15504023779))) (node (node (lf 109960827576454) (lf 136348502573176) (lf 109960827576454) (lf 109960827576454)) (node (lf 57728185999369) (lf 134700510019610) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 891794097059708948) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960203) (lf 8191327257303536304202) (lf 16040960203) (lf 16040960203))) (node (node (lf 14027202705) (lf 1117009263874179112) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 7674476113383164837896) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 8781541974282720559126) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 85232590957989897477251082) (lf 981886979388653626) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 7674755336560062316552) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 7674611236765148987428) (lf 8120901719) (lf 8120901719)) (lf 3293463))) (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1117018059967332448) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 7010438369321756573716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7453376419664914595896) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 8412526031313100505116) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 1103503965503078436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 6125039690877872898070) (lf 14698537163) (lf 14698537163)) (lf 16175177957)) (node (node (lf 1220629) (lf 1080990361923141672) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 666607518621007880) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 7969714100451206758426) (lf 132505178546321) (lf 132505178546321)) (lf 136905708437688)) (node (node (lf 18143888236557) (lf 1117002666804428872) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 6789068428839538032652) (lf 12685058221) (lf 12685058221)) (node (lf 136354006204616) (lf 7969903257133114802212) (lf 136354006204616) (lf 136354006204616)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1117024657439916144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 7674566191972782178324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 7453376422963449479230) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 981870489130188828) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 1103500667773452336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 8191093041535610290198) (lf 121510062301381) (lf 121510062301381)) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 94566456492076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 720650714149552136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 981901281160872082) (lf 7010501426313609642016) (lf 981901281160872082) (lf 981901281160872082)) (lf 991329)) (node (node (lf 121506572181645) (lf 8043735291414593568844) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819243169) (lf 7674521151578461880332) (lf 12819243169) (lf 12819243169)) (node (lf 999919527894007962) (lf 7305739406784581795878) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035))) (node (node (node (lf 188423) (lf 109960223506504) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 1103469879568367636) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 7305703368091958116372) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 8781623064364780814404) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957261) (lf 1116991671687872552) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1103512763877933126) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7305739397988488773654) (lf 6376005711) (lf 6376005711)) (lf 132507124760752)) (node (node (lf 5973155863) (lf 9150539922645040398388) (lf 5973155863) (lf 5973155863)) (node (lf 16577257623) (lf 792708308187611144) (lf 16577257623) (lf 16577257623)) (node (lf 9002984002601856041108) (lf 7969885240535582031904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 6375858207) (lf 1026937269984690260) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 738667311682322444) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 972868785957175334) (lf 69825364418639) (lf 69825364418639)) (lf 3260743)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 125352782102614) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 7453376395475658784780) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 8191237171017337569328) (lf 1892579) (lf 1892579))) (node (node (lf 352267) (lf 810733698323644444) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 1103486373048336416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 972888033719779464) (lf 909808495569223700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040878251) (lf 999917871512141912) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 8456421416) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 5534689829625983565832) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 909809595080851478) (lf 62128917192781) (lf 62128917192781)) (lf 2007253)) (node (node (lf 120407194837147) (lf 8855464078357723643962) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 936823496263729160) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 792723701350400036) (lf 66526426865737) (lf 66526426865737)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 126452293746784) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7969669061156398088212) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 8781541992974418231352) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7526974222789667537028) (lf 837755301054070812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1103483074916057126) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 7010483406417541988374) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909)) (node (node (lf 46732801187861) (lf 131949851967528) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 6789077433839769534472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1080978823360118928) (lf 7674593216869081333786) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2007277)) (node (node (lf 88521223397525) (lf 981894678385999944) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179320012783646) (lf 7453151215494289850380) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558297154224275482) (lf 8781623046772594769956) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 85770967449628) (lf 9463472261) (lf 9463472261)) (node (lf 10846892702916925472774) (lf 1103472077786349576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535120453701) (lf 6493992585651732906004) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 8191327250706466537534) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 9150611967044938924060) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 134702523285560) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 7674593214670058078230) (lf 130306155323533) (lf 130306155323533)) (lf 1974385)) (node (node (lf 10256777031044682629126) (lf 1026915281496997932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308711) (lf 7969732104954111623176) (lf 12819308711) (lf 12819308711)) (node (lf 1531272257522515988) (lf 7674593220167616217120) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 9150611993433217990732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416589985) (lf 7010456379322219577356) (lf 12416589985) (lf 12416589985)) (node (lf 14832804045) (lf 8191183122324250886182) (lf 14832804045) (lf 14832804045)) (lf 3277119))) (node (node (node (lf 1237127) (lf 126452897726560) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 1103490770289606676) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 7305739396888977145876) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227497) (lf 909835983359918150) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 109957605818408) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 134704133898320) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 7453340372176197894166) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 3825377289) (lf 9150566944242804670516) (lf 3825377289) (lf 3825377289)) (node (lf 1107986675349635222) (lf 7969822176946659196936) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232775720983) (lf 7969930276531855818784) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 14966595743) (lf 8486529211176512684116) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 7305658327697637818380) (lf 15235342531) (lf 15235342531)) (node (lf 14967062734) (lf 7674674290458467172394) (lf 14967062734) (lf 14967062734)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1026940568519573594) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 8191327223218675843084) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859747) (lf 7969903263730184568880) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 1026906483658653724) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 1103478676735262756) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 972858890352525332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857723248810)) (node (node (lf 12013707411) (lf 126450683084840) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 6124985639985762959368) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 8781587010278994346006) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121147479)) (node (node (lf 120409073901723) (lf 8412634141893413404744) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 1071931485487693832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 7674701308757696561188) (lf 8120967257) (lf 8120967257)) (lf 3440925))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 8855473108646722584676) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 7010456383720266088468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 8781560007372927746104) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 1103478677137915946) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104460) (lf 7674566193072293806102) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13503521126143398363182)) (node (node (lf 99516339626117) (lf 810742499382820908) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 7674521149379438624776) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 7305703371390492999706) (lf 5839167571) (lf 5839167571)) (lf 1941693)) (node (node (lf 121506572230805) (lf 8486529204579442917448) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 666609717644263436) (lf 1564859) (lf 1564859)) (node (lf 122610245066955) (lf 7305676356389798494246) (lf 122610245066955) (lf 122610245066955)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 126452897726504) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1103500665089097736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 8191093040436098662420) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720617126) (lf 7969885260326791331908) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 94564442800168) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 134702925938750) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 7674611229068567592982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584161873)) (node (node (lf 1543675913) (lf 9150422829054728552500) (lf 1543675913) (lf 1543675913)) (node (lf 16577405095) (lf 6789149491433807593480) (lf 16577405095) (lf 16577405095)) (node (lf 119311307530389) (lf 828750299346173984) (lf 119311307530389) (lf 119311307530389)) (lf 3326211)) (node (node (lf 2214846487) (lf 981901273039814740) (lf 2214846487) (lf 2214846487)) (node (lf 104465954111648) (lf 7010483400919983849484) (lf 104465954111648) (lf 104465954111648)) (node (lf 1826911) (lf 7674728331454972461094) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 2751602697) (lf 136347495694347) (lf 2751602697) (lf 2751602697)) (node (lf 26940786647049) (lf 1103472078725873686) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 8781478922788425629716) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 8781587036667273412678) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 1117002666804314152) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1103512765085892696) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 7453367393773962166294) (lf 14027448523) (lf 14027448523)) (lf 2007267)) (node (node (lf 5972959241) (lf 8855464075059188760628) (lf 5972959241) (lf 5972959241)) (node (lf 3825639465) (lf 7674728314962298044424) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 8781623044573571514400) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 12819095703) (lf 9150666041026793046100) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 7969786150348663422988) (lf 1613893) (lf 1613893)) (node (lf 14966964382) (lf 7674737340853250474026) (lf 14966964382) (lf 14966964382)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1026940570264436826) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 5903633724897170210836) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 7305793459875714990136) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 80999653353768227677749252) (lf 85770363011100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1103490771363348516) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 6493947550754970746902) (lf 120410416455883) (lf 120410416455883)) (lf 1974509)) (node (node (lf 14161207443) (lf 1035953265466703912) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 7305577260705321746440) (lf 1532083) (lf 1532083)) (node (lf 132505178595529) (lf 999881587628425238) (lf 132505178595529) (lf 132505178595529)) (lf 2039929)) (node (node (lf 8043618171440365453450) (lf 954873078608461896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 6051198665889813790732) (lf 12685107357) (lf 12685107357)) (node (lf 14564360392) (lf 7453376408669798318116) (lf 14564360392) (lf 14564360392)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1080989263351119972) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 6789122476433113088020) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 8191327247407931654200) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 1080949679992782876) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 1103486374122078256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 7010501420816051503126) (lf 114912724082829) (lf 114912724082829)) (lf 16175194343)) (node (node (lf 810733704834072708) (lf 94566456410156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 6789122469836043321352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916739) (lf 7674737332057157451802) (lf 14295916739) (lf 14295916739)) (lf 1040505)) (node (node (lf 121506840682645) (lf 1035937873914544200) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564831) (lf 7010438364923710062604) (lf 1564831) (lf 1564831)) (node (lf 999920078253867210) (lf 7969786164642314584102) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 918836587893719098) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1103478675124649996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 7674593213570546450452) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498665) (lf 7969930296323065118788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 94566456066088) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 134703328591940) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 7453277321781414592534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057660081)) (node (node (lf 3825475607) (lf 918833288486420532) (lf 3825475607) (lf 3825475607)) (node (lf 12013854871) (lf 747672311913824264) (lf 12013854871) (lf 12013854871)) (node (lf 119311307415701) (lf 7305793446681575456800) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 4228112411) (lf 1117009263874195540) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 6789140486433576091660) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 7969885243834116915238) (lf 69825498701903) (lf 69825498701903)) (lf 3342661))) (node (node (node (lf 79174032212100) (lf 9329164384) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112224777) (lf 1103500666028621846) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 7453376399873705295892) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 1071965570348154950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456905) (lf 116554675683368) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 6124949611188743929864) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 7674737329858134196246) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 50031738724379) (lf 9150666023434607001652) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8781532959386884407304) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 7674593222366639472676) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 2214830097) (lf 1035947767908483158) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 7305739392490930634764) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338129) (lf 7969930282029413957674) (lf 6510338129) (lf 6510338129)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 136347495694422) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853827) (lf 7969849200743446724620) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876195) (lf 828759095439196208) (lf 1876195) (lf 1876195))) (node (node (lf 109960827576452) (lf 136347898544139) (lf 109960827576452) (lf 109960827576452)) (node (lf 1400875) (lf 1103472079396962336) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 8781541973183208931348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960171) (lf 8781623067663315697738) (lf 16040960171) (lf 16040960171))) (node (node (lf 7674638256168252833928) (lf 6443155496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 7969624018563054534664) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 7674755344256643710998) (lf 16040845519) (lf 16040845519)) (lf 1108019663920054450)) (node (node (lf 85232590957989897410068490) (lf 9150566947541339553850) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 7969903241739952013320) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332425) (lf 7969759141945038684196) (lf 53332287332425) (lf 53332287332425)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 125352782102624) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 7305586274501646270484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 7674737348549831868472) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293049477) (lf 9150395794262824747036) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 134701181108260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698504387) (lf 6272613643467817746454) (lf 14698504387) (lf 14698504387)) (lf 16175177933)) (node (node (lf 3557007381) (lf 1117019159478976552) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 5903633718300100444168) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 8191075029336124031002) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1121531563521802424)) (node (node (lf 15944730714125) (lf 109959619199048) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 7010429357724455305228) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 8781559996377811468324) (lf 1794139) (lf 1794139)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 1103463281693196296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035941177416278150) (lf 7969714097152671875092) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941351) (lf 7674737351848366751806) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 1080949679992864796) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 1103503966308384816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 8781388851895389683734) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055)) (node (node (lf 954862087519248516) (lf 8486529189186280128556) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819308723) (lf 6125057697579801018376) (lf 12819308723) (lf 12819308723)) (node (lf 1744981) (lf 8191093047033168429088) (lf 1744981) (lf 1744981)) (lf 925793)) (node (node (lf 6936696433977169445004) (lf 9150539935839179931724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685090993) (lf 7969669056758351577100) (lf 12685090993) (lf 12685090993)) (node (lf 14832853205) (lf 7453313359374526644262) (lf 14832853205) (lf 14832853205)) (lf 3162431))) (node (node (node (lf 319495) (lf 9060483158) (lf 319495) (lf 319495)) (node (lf 31339370061863) (lf 1103472078591655956) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 7969786154746709934100) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273269289) (lf 7674755370644922777670) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2214731785) (lf 98964502642728) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1103496271471706186) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7969822184643240591382) (lf 7449747535) (lf 7449747535)) (lf 132506990543024)) (node (node (lf 2214764553) (lf 954862085505450036) (lf 2214764553) (lf 2214764553)) (node (lf 855785096216887446) (lf 7231952413996934955016) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9003002017000365523092) (lf 891800694129475616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 10805829787) (lf 1080980466318442580) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8781388846397831544844) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 7305703380186586021930) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 126452293746774) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 7969885229540465754124) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7453376415266868084784) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 900805692213231644) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1103489671583268896) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211819656) (lf 7969930269934786052116) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040681643) (lf 1071975465952804952) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812127763) (lf 1035947767908483112) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 5682263782215928414216) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 8781559988681230073878) (lf 62128917192777) (lf 62128917192777)) (lf 2007221)) (node (node (lf 102814874558611) (lf 9150611983537613340730) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 8191327221019652587528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973385289) (lf 7010591500505180471332) (lf 5973385289) (lf 5973385289)) (lf 3277083))) (node (node (node (lf 1597579) (lf 3260783) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 1117024657037197408) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 8191029990041315360788) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 7674755362948341383224) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 900805693824106524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 1103489671985922086) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 7231844335302459260950) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301)) (node (node (lf 99516339626131) (lf 136347898544168) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112755220) (lf 7231799291609604079624) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1080978823360086160) (lf 7969741122048971030554) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007261)) (node (node (lf 88521223397517) (lf 1080973869248675912) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070832476190) (lf 7674512144379207122956) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350219) (lf 999889284209819684) (lf 122610379350219) (lf 122610379350219)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1103478674856214536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 6789140490831622602772) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846502) (lf 972881980096708670) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 9150666010240467468316) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1103489673596534846) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 7969741119849947774998) (lf 121509793800333) (lf 121509793800333)) (lf 62129856913489)) (node (node (lf 10671546515) (lf 1035922480751755308) (lf 10671546515) (lf 10671546515)) (node (lf 12819308695) (lf 8191093033839028895752) (lf 12819308695) (lf 12819308695)) (node (lf 12544182333624451366932) (lf 7969786161343779700768) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 9150621000632472748108) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 104466222612656) (lf 7305604284502109274124) (lf 104466222612656) (lf 104466222612656)) (node (lf 14832803997) (lf 828753597881057318) (lf 14832803997) (lf 14832803997)) (lf 3309887))) (node (node (node (lf 1368199) (lf 126450683084811) (lf 1368199) (lf 1368199)) (node (lf 57728185999399) (lf 1103500665894404116) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 7674674278363839266836) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 8781560015069509140550) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 1026930672914726952) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1103512764549021776) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 7969849206241004863510) (lf 6375989319) (lf 6375989319)) (lf 811059)) (node (node (lf 5972860937) (lf 1026919677798645812) (lf 5972860937) (lf 5972860937)) (node (lf 1107989974287171734) (lf 828737105206640648) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106488855) (lf 936836690403262496) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 10671579287) (lf 8855464092651374805076) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8191102043237306908684) (lf 14161633475) (lf 14161633475)) (node (lf 122610177917086) (lf 7969822195638356869162) (lf 122610177917086) (lf 122610177917086)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1035947767908532314) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 972854492306014220) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 8191327243009885143088) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 1035913683047612444) (lf 1663115) (lf 1663115)) (node (lf 12550791339) (lf 1103483074781839396) (lf 12550791339) (lf 12550791339)) (node (lf 12175202411205714526218) (lf 8781623037976501747732) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 130857723052202)) (node (node (lf 14161191059) (lf 131948912312360) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 6493920521460625080328) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 8191327228716233981974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130791)) (node (node (lf 6862900449933387776138) (lf 8855355999663247949896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548475) (lf 5534689831825006821388) (lf 1548475) (lf 1548475)) (node (lf 8120901705) (lf 8191210142822503530532) (lf 8120901705) (lf 8120901705)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 9150621013826612281444) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 7305604288900155785236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 7969930289725995352120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 954848891365916700) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 1103489672254357546) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 7969714098252183502870) (lf 114912724082885) (lf 114912724082885)) (lf 13503584177088541343790)) (node (node (lf 117108525670533) (lf 837764097147093036) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 7969669054559328321544) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 7969786158045244817434) (lf 6107603027) (lf 6107603027)) (lf 1810621)) (node (node (lf 121506572230797) (lf 8855464086054305038408) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 8781316788803793485836) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 7674611237864660615206) (lf 122610245066907) (lf 122610245066907)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 131948911853575) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 134699302060040) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874311) (lf 8781388850795878055956) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 891820485338775620) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695903) (lf 1026915279751708712) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1103490773510832196) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 7969759134248457289750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129454063665)) (node (node (lf 3825393685) (lf 837768495193604148) (lf 3825393685) (lf 3825393685)) (node (lf 16577405079) (lf 7231871349203642138632) (lf 16577405079) (lf 16577405079)) (node (lf 121510330785989) (lf 7674701306558673305632) (lf 121510330785989) (lf 121510330785989)) (lf 3350935)) (node (node (lf 4228128799) (lf 116554675699796) (lf 4228128799) (lf 4228128799)) (node (lf 103366442483872) (lf 7305631306099873546252) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034775) (lf 8191237165519779430438) (lf 53332690034775) (lf 53332690034775)) (lf 3178821))) (node (node (node (lf 4899086345) (lf 136348770959456) (lf 4899086345) (lf 4899086345)) (node (lf 57727649128485) (lf 1103478675795738646) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 7305793440084505690132) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 972886378143219782) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 109959619084328) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 134705073422430) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 7674728322658879438870) (lf 14027448519) (lf 14027448519)) (lf 2007251)) (node (node (lf 5973155873) (lf 9150611980239078457396) (lf 5973155873) (lf 5973155873)) (node (lf 8120639541) (lf 7969876220142187741192) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 1071944679627227168) (lf 48934106603593) (lf 48934106603593)) (lf 3260687)) (node (node (lf 14966579351) (lf 1117009264277127252) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 8191147079233580695564) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177917086) (lf 7969885246033140170794) (lf 122610177917086) (lf 122610177917086)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1035947769519194202) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 6124994653782087483412) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 7453367412465659838520) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81000833945388945089052676) (lf 6641602571436743295004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1103492970386636836) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 7010456384819777716246) (lf 13893214411) (lf 13893214411)) (lf 1941733)) (node (node (lf 12013756563) (lf 1080989262411497512) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 7453151213295266594824) (lf 1466531) (lf 1466531)) (node (lf 132505178579145) (lf 6789122479731647971354) (lf 132505178579145) (lf 132505178579145)) (lf 66527500640313)) (node (node (lf 8043618172539877081226) (lf 9150539933640156676168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548469) (lf 6124985642184786214924) (lf 1548469) (lf 1548469)) (node (lf 16644776148) (lf 7969885242734605287460) (lf 16644776148) (lf 16644776148)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1117018060370149476) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 7010483405318030360596) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 972878681561825336) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 85770363387932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 1103489672657010736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 7305649325995941199894) (lf 121509793849541) (lf 121509793849541)) (lf 16175194319)) (node (node (lf 954848892909928580) (lf 981879285223211052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759956) (lf 7231844327605877866504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 7969930273233320935450) (lf 14295916691) (lf 14295916691)) (lf 1040497)) (node (node (lf 103914654638221) (lf 9150666034429723279432) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819341473) (lf 7231799293808627335180) (lf 12819341473) (lf 12819341473)) (node (lf 999920078253867162) (lf 792724800862027814) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 109960223178824) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 1103490769752735756) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 7969741118750436147220) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 936856481612562500) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 98962489376808) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1103492972668338246) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 7969786155846221561878) (lf 1695823) (lf 1695823)) (lf 132507124990160)) (node (node (lf 5972959255) (lf 954862082821095476) (lf 5972959255) (lf 5972959255)) (node (lf 12819161239) (lf 6789194527430081380360) (lf 12819161239) (lf 12819161239)) (node (lf 121510330671253) (lf 7674728328156437577760) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 6375596059) (lf 116556688965716) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7305649320498383061004) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 7674755353052736733222) (lf 69825498701855) (lf 69825498701855)) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 126452293746699) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061833) (lf 1103503964563554326) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013061) (lf 7674737328758622568468) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 7969930299621600002122) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940553) (lf 1026937269984591912) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795094032) (lf 6493884492663606050824) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966972619) (lf 7969885235038023893014) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 50031738740763) (lf 1116991672091082804) (lf 50031738740763) (lf 50031738740763)) (node (lf 2039993) (lf 7674737322161552801800) (lf 2039993) (lf 2039993)) (node (lf 6510288983) (lf 8191102056431446442020) (lf 6510288983) (lf 6510288983)) (lf 3211543)) (node (node (lf 6509830173) (lf 1117012562409111638) (lf 6509830173) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 7453313345080875483148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 972870984980430890) (lf 53332689952801) (lf 53332689952801)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 8456503382) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 7674728317161321299980) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 7305766433879904206896) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 136348771008632) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1103478676466827296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 7674755343157132083220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906463915) (lf 972891875701358672) (lf 15906463915) (lf 15906463915))) (node (node (lf 1204243) (lf 125351037157416) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8190984947447971807240) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 7969903249436533407766) (lf 1712209) (lf 1712209)) (lf 2040053)) (node (node (lf 87421711769747) (lf 1116994970223116346) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559979) (lf 7969930263337716285448) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769429) (lf 6789194542823244169252) (lf 66526963769429) (lf 66526963769429)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1080990361923141728) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 7453160227091591118868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 7969885253729721565240) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112710479093893) (lf 810733703289798684) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1103512761596231716) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 6493974572352735019030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175177901)) (node (node (lf 5704491029) (lf 126452293746728) (lf 5704491029) (lf 5704491029)) (node (lf 1387139475112869924) (lf 6124994647185017716744) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 941365585509941392) (lf 720660609754202138) (lf 941365585509941392) (lf 941365585509941392)) (lf 1121531563521802424)) (node (node (lf 18143888187405) (lf 981894676372734024) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 8191291207615796346916) (lf 52232909840411) (lf 52232909840411)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1103464381204840456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 720657311219318804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7969930293024530235454) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 1116978477548699676) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 134701986414640) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 6494001593950499291158) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 1237015) (lf 8855464070661142249516) (lf 1237015) (lf 1237015)) (node (lf 12416606375) (lf 6493992579054663139336) (lf 12416606375) (lf 12416606375)) (node (lf 48933972254741) (lf 8781388857392947822624) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 1117004865827766348) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685090977) (lf 675616916899020812) (lf 12685090977) (lf 12685090977)) (node (lf 14832853197) (lf 7674674288259443916838) (lf 14832853197) (lf 14832853197)) (lf 3211583))) (node (node (node (lf 581639) (lf 126452897726550) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1103478675661520916) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 792714905257377812) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 7969903275824812474438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 1116994970222805032) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1103500669518282826) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 828744801788035094) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 3825475605) (lf 98962489655348) (lf 3825475605) (lf 3825475605)) (node (lf 1107989974287270054) (lf 7305739390291907379208) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9003002018649834291348) (lf 8781541979780278698016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 10805829783) (lf 1117009263874277460) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 6494001588452941152268) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664121374) (lf 7969786166841337839658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1117024657037197398) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 8781541968785162420236) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 7969885249331675054128) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 85767678656540) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 1103500666699710496) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211803272) (lf 936830093333495828) (lf 972891882211803272) (lf 972891882211803272)) (lf 15235375275)) (node (node (lf 10134659219) (lf 1117012562409111592) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 5903624711100845686792) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298487368) (lf 7969930271034297679894) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 2023543)) (node (node (lf 120407060603027) (lf 9150666026733141884986) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 972852293282758664) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 7305739405685070168100) (lf 8120901717) (lf 8120901717)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 131949851967584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 675621314945531924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820014244) (lf 7969903268128231079992) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7527046286980976582794) (lf 918820092333621276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1103500667102363686) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7305631311597431685142) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 117108525670547) (lf 810742497369554988) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 7305586267904576503816) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080978823225868432) (lf 7674611231267590848538) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2007229)) (node (node (lf 121506840682651) (lf 1117002666804510792) (lf 121506840682651) (lf 121506840682651)) (node (lf 1432213954964602910) (lf 7969660049559096819724) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 122610379350171) (lf 8781650068370359042084) (lf 122610379350171) (lf 122610379350171)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 9328918568) (lf 11074084997) (lf 11074084997)) (node (lf 10847144904496058220550) (lf 1103483072902791176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 7010501419716539875348) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 7453376426261984362564) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 1116978477951549468) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1103500668712976446) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 7305676347593705472022) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913457)) (node (node (lf 86871553228934) (lf 1080958477025542188) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577454265) (lf 738665112659066888) (lf 16577454265) (lf 16577454265)) (node (lf 1531270608053633044) (lf 792721502327144480) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3285391)) (node (node (lf 1302559) (lf 9150666036628746534988) (lf 1302559) (lf 1302559)) (node (lf 104466222612640) (lf 7969687071156861091852) (lf 104466222612640) (lf 104466222612640)) (node (lf 14832738461) (lf 8781478932684030279718) (lf 14832738461) (lf 14832738461)) (lf 3326271))) (node (node (node (lf 1630343) (lf 136347495694343) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 134700107366420) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 7969822183543728963604) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 7969930297422576746566) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 1035937872303685672) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1103503968992739416) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 8191210135125922136086) (lf 7449731143) (lf 7449731143)) (lf 679987)) (node (node (lf 5973155861) (lf 1116991671688233012) (lf 5973155861) (lf 5973155861)) (node (lf 1107989973884518550) (lf 7305793433487435923464) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232641372183) (lf 8191327234213792120864) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 12819095707) (lf 9150611997831264501844) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 747674510937079820) (lf 15235375299) (lf 15235375299)) (node (lf 14967062686) (lf 7969876238833885413418) (lf 14967062686) (lf 14967062686)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1117012562409160794) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8781623033578455236620) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 972874283515314224) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 1080949679992406044) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 1103486373316771876) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500821782538) (lf 999880488116797460) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 129757540335786)) (node (node (lf 10403111059) (lf 136347495694376) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 6789068426640514777096) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 972859989864153110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2040055)) (node (node (lf 8043492070650799079562) (lf 9150503904843137646664) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107381) (lf 5682263784414951669772) (lf 12685107381) (lf 12685107381)) (node (lf 136903762026697) (lf 8781505953182282924068) (lf 136903762026697) (lf 136903762026697)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 1035953267077333092) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 7969687075554907602964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 936849884542795832) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 981870486714236956) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 1103490771766001706) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 8191075027137100775446) (lf 121510062301387) (lf 121510062301387)) (lf 110621361578709332299202606)) (node (node (lf 117110136348821) (lf 8412670155297269645356) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 675614717875765256) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 7674728324857902694426) (lf 6107619411) (lf 6107619411)) (lf 134156258083004)) (node (node (lf 88521223348365) (lf 9150611991234194735176) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 5903633720499123699724) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 6789194543922755797030) (lf 122610245001371) (lf 122610245001371)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 131948911853579) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1103463281961631756) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 6494001592850987663380) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 8781541999571487998020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 1080958476085461032) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1103500669115629636) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 765694407004733462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107185)) (node (node (lf 5972877333) (lf 8486421107193269551156) (lf 5972877333) (lf 5972877333)) (node (lf 12819259559) (lf 7969741112153366380552) (lf 12819259559) (lf 12819259559)) (node (lf 121510599237829) (lf 7969849211738563002400) (lf 121510599237829) (lf 121510599237829)) (lf 3383707)) (node (node (lf 6375612447) (lf 1026937269984608340) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7969714092754625363980) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 7453376409769309945894) (lf 69825498701915) (lf 69825498701915)) (lf 3195205))) (node (node (node (lf 4899282953) (lf 9060728928) (lf 4899282953) (lf 4899282953)) (node (lf 31338833158153) (lf 1103483073842315286) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013063) (lf 7969876226739257507860) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129453998121) (lf 8781623065464292442182) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14026940557) (lf 1117004865827602472) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 5460866824533992112136) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966989007) (lf 882787997316579350) (lf 14966989007) (lf 14966989007)) (lf 2007219)) (node (node (lf 5973155849) (lf 1026919679543509044) (lf 5973155849) (lf 5973155849)) (node (lf 8120639529) (lf 8191237149027105013768) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 6494001601647080685604) (lf 66526426882133) (lf 66526426882133)) (lf 3293455)) (node (node (lf 14966841503) (lf 119853210615894) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 792710507210866700) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 8781541985277836836906) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1117012562812010586) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 6493929535256949604372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603336999258325028) (lf 7674728341350577111096) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 8412490002516081475612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1103496268921569316) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 7969687076654419230742) (lf 13758980291) (lf 13758980291)) (lf 1941709)) (node (node (lf 14161240211) (lf 1117018059967332392) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 7674512142180183867400) (lf 1466515) (lf 1466515)) (node (lf 114912724066449) (lf 7010483408616565243930) (lf 114912724066449) (lf 114912724066449)) (lf 13872496543862660726840)) (node (node (lf 1286173) (lf 981894675970048072) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 6272559594774731063308) (lf 1548461) (lf 1548461)) (node (lf 136354006204616) (lf 8191246171619522560036) (lf 136354006204616) (lf 136354006204616)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 9150666050922397696102) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 927851487757353094) (lf 7305631310497920057364) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526567) (lf 8781623057767711047736) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 981870487116922908) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 1103490772168654896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 7453223278585886048278) (lf 112713566560397) (lf 112713566560397)) (lf 16175194287)) (node (node (lf 954862087519248530) (lf 1026915279752134700) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 7305631303900850290696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 936833391868379162) (lf 14698569923) (lf 14698569923)) (lf 1040481)) (node (node (lf 121506840682637) (lf 1080973870188331080) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819308721) (lf 7305586270103599759372) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253801626) (lf 7010591501604692099110) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485))) (node (node (node (lf 1105927) (lf 109960223260744) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 1103464382010146836) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 747678908983590932) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243881) (lf 8191327254005001420868) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731789) (lf 1026919677798285352) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1103500669249847366) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 8191147084731138834454) (lf 5436465227) (lf 5436465227)) (lf 132507124990128)) (node (node (lf 3825393673) (lf 954862083492184116) (lf 3825393673) (lf 3825393673)) (node (lf 16577454247) (lf 7231916385199915925512) (lf 16577454247) (lf 16577454247)) (node (lf 9003002018649834406084) (lf 882793494874718240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 4228112407) (lf 981901273442500692) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 7969732107153134878732) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 7969930279830390702118) (lf 52232909938767) (lf 52232909938767)) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 1117024658043895920) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728186064937) (lf 134700241584150) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 7969885233938512265236) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487591464) (lf 8191291228506517274698) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11879587985) (lf 1035944469373550632) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 7231754255613330292744) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040714443) (lf 8191246163922941165590) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 85231410240267290920763402) (lf 8486421110491804434490) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 7969885227341442498568) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 747687705076613156) (lf 66526426882121) (lf 66526426882121)) (lf 3227927)) (node (node (lf 53328528777233) (lf 125351037239382) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 7674674273965792755724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 8781623050071129653290) (lf 53332287299617) (lf 53332287299617)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 88521290514576) (lf 1117018059967332438) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111747289283) (lf 7969876222341210996748) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 7674728336952530599984) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1103483074513403936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936859236700815496) (lf 7969903248337021779988) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878283) (lf 8781623070961850581072) (lf 16040878283) (lf 16040878283))) (node (node (lf 1543675923) (lf 136347495612456) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 630578721601978376) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 8191264178321450680342) (lf 62127843418185) (lf 62127843418185)) (lf 2007269)) (node (node (lf 102815008792731) (lf 102263037886522) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 8191291192222633558024) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 7969786163542802956324) (lf 6510288981) (lf 6510288981)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1117019159478976608) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 7674521155976508391444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820260004) (lf 891813888269008952) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 6346382602072256233604) (lf 8412553052910864777244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1103478676869480486) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 6789122477532624715798) (lf 1679437) (lf 1679437)) (lf 15906676941)) (node (node (lf 5704687637) (lf 1117024657037197352) (lf 5704687637) (lf 5704687637)) (node (lf 1387139475112869908) (lf 6493929528659879837704) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8855378520966094717072) (lf 6789149501329412243482) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905573990584)) (node (node (lf 1279039888305635348) (lf 9150566955237920948296) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 8191327236412815376420) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 126452897726475) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1103469878763061256) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 6125057704176870785044) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 8191291221909447508030) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 85770363469852) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1103500668310323256) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 6789149499130388987926) (lf 121510062301325) (lf 121510062301325)) (lf 1080995317645164718)) (node (node (lf 5838725143) (lf 9150611975841031946284) (lf 5838725143) (lf 5838725143)) (node (lf 12416606359) (lf 6789140484234552836104) (lf 12416606359) (lf 12416606359)) (node (lf 1531272257522516036) (lf 6789149504627947126816) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195139)) (node (node (lf 8117414157133615939724) (lf 112158642536524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685025441) (lf 6789095450437302304780) (lf 12685025441) (lf 12685025441)) (node (lf 14832853149) (lf 7969822193439333613606) (lf 14832853149) (lf 14832853149)) (lf 3244351))) (node (node (node (lf 1122439) (lf 8456421387) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 1103483073708097556) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 7231952420594004721684) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 8191264204709729747014) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957257) (lf 102263037575208) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1103512764146368586) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7305766419586253045782) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 5972959253) (lf 1116991671688151092) (lf 5972959253) (lf 5972959253)) (node (lf 1107989974287270038) (lf 7674674271766769500168) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775721031) (lf 7969903254934091546656) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 12819112095) (lf 116556689047636) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 6789149493632830849036) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424395685918) (lf 7305739408983605051434) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 136347898544214) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 7969903243938975268876) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 8781541988576371720240) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 85768349745180) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 134700912672800) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 8191327227616722354196) (lf 1663051) (lf 1663051)) (lf 130857723248842)) (node (node (lf 10403094675) (lf 125351037239336) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 6051198663690790535176) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 936831192845123606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147495)) (node (node (lf 120407194820755) (lf 1116994970625966138) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 8781623031379431981064) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288969) (lf 828752498369429540) (lf 6510288969) (lf 6510288969)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 136347898544224) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 6789095454835348815892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 909828286778523704) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 8412670146501176623132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 134701315325990) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 7453205264187376533526) (lf 44535388872717) (lf 44535388872717)) (lf 13503584177088541540430)) (node (node (lf 117110136283283) (lf 9150395803058917769260) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 7453160220494521352200) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 7969759136447480545306) (lf 1728595) (lf 1728595)) (lf 1941725)) (node (node (lf 103914386186389) (lf 109959619280968) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732696719070832476190) (lf 8191020978444014092300) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 121510733373595) (lf 6789167522324991524902) (lf 121510733373595) (lf 121510733373595)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 125353386082344) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794660253702) (lf 1103490769484300296) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 40136939708425) (lf 7453223277486374420500) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 7674737355146901635140) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 837764092583575592) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 1103503967247908926) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 7453250300183650320406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856716849)) (node (node (lf 2214780949) (lf 1116987274044571692) (lf 2214780949) (lf 2214780949)) (node (lf 12416508055) (lf 6494001586253917896712) (lf 12416508055) (lf 12416508055)) (node (lf 1531272257522401300) (lf 7969822190140798730272) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3318163)) (node (node (lf 2214846491) (lf 1117004866230616140) (lf 2214846491) (lf 2214846491)) (node (lf 104466222547104) (lf 6789122472035066576908) (lf 104466222547104) (lf 104466222547104)) (node (lf 995415378645057692) (lf 7674701309857208188966) (lf 995415378645057692) (lf 995415378645057692)) (lf 3350935))) (node (node (node (lf 1122313) (lf 136348502524000) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 1103469879702585366) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614661) (lf 828743702276407316) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 936857581124190278) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9731940489) (lf 1080973869248479272) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 134704670769240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 7305793441184017317910) (lf 7449862223) (lf 7449862223)) (lf 2023669)) (node (node (lf 3825475593) (lf 98964503003188) (lf 3825475593) (lf 3825475593)) (node (lf 1515577) (lf 7453367386077380771848) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 972865487422292000) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 14966579355) (lf 1026937271729553492) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7969759128750899150860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610177917086) (lf 7453376411968333201450) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 119855223930970) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 5682272796012252938260) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 8781623053369664536624) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 42334217805837) (lf 1116978477548240924) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1103489671851704356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 5903651740395191353366) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 130857051963562)) (node (node (lf 12013723795) (lf 8456503336) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7231790284410349322248) (lf 12148170899) (lf 12148170899)) (node (lf 114912858317001) (lf 8781623039076013375510) (lf 114912858317001) (lf 114912858317001)) (lf 2023655)) (node (node (lf 8043618172539944263818) (lf 954873077937373256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 5903624713299868942348) (lf 12685107373) (lf 12685107373)) (node (lf 136354006204616) (lf 7674728330355460833316) (lf 136354006204616) (lf 136354006204616)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9150666049822886068324) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520195) (lf 6051252713483388846100) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 8781587028970692018232) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 85768350122012) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 134701583761450) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 720658410730946582) (lf 130306155323595) (lf 130306155323595)) (lf 13503584176538181550126)) (node (node (lf 117110136283269) (lf 94564443144236) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 693629116385280008) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 7453376403172240179226) (lf 14698586323) (lf 14698586323)) (lf 69826438225983)) (node (node (lf 103914654638229) (lf 9150620998433449492552) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 6493929530858903093260) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 7305703377987562766374) (lf 120410684874907) (lf 120410684874907)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 1103472078054785036) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 6789149498030877360148) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 7674755369545411149892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581133446) (lf 1116987273641295912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1103503967650562116) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 7305703369191469744150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507191877809)) (node (node (lf 2214780937) (lf 9150503893848021368884) (lf 2214780937) (lf 2214780937)) (node (lf 12819259543) (lf 8191102041038283653128) (lf 12819259543) (lf 12819259543)) (node (lf 121510599237781) (lf 8191210140623480274976) (lf 121510599237781) (lf 121510599237781)) (lf 3178761)) (node (node (lf 2080595991) (lf 1080980466318360660) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 720652913172807692) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 7674737338654227218470) (lf 69825498701911) (lf 69825498701911)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 8456503307) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 1103489670912180246) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 882786897804951572) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 8781650087062056714310) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10805715081) (lf 116554004594728) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 5534653800828964536328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040730831) (lf 7453376400973216923670) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 1269787) (lf 1035926878798266420) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 882780300735184904) (lf 1515701) (lf 1515701)) (node (lf 5973401685) (lf 6789149506826970382372) (lf 5973401685) (lf 5973401685)) (lf 3326223)) (node (node (lf 1318945) (lf 1026940568519524438) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 7231952416195958210572) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 7969903260431649685546) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1035953265466703968) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 6789077440436839301140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603338648727093284) (lf 882806689014251576) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 1103500666968145956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 693636812966674454) (lf 14698520779) (lf 14698520779)) (lf 1941677)) (node (node (lf 7748434236364146507923) (lf 125352782102568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 7969660047360073564168) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 7305631313796454940698) (lf 132505178579089) (lf 132505178579089)) (lf 136905708437720)) (node (node (lf 18143888236565) (lf 109957605933128) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548445) (lf 6493920523659648335884) (lf 1548445) (lf 1548445)) (node (lf 16644776136) (lf 8781541981979301953572) (lf 16644776136) (lf 16644776136)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1117019159881777254) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 7453205263087864905748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 999900279326097464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 8855419025868775440412) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1103492971191943216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 7969732112650693017622) (lf 121509793849485) (lf 121509793849485)) (lf 132507192058063)) (node (node (lf 954862087049461892) (lf 1116987273641721900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 7969714090555602108424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 972862188887408666) (lf 14698569875) (lf 14698569875)) (lf 991345)) (node (node (lf 103914386137229) (lf 1117002667207360584) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819308705) (lf 7453160222693544607756) (lf 12819308705) (lf 12819308705)) (node (lf 990912328639266970) (lf 7231952430489609371686) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869))) (node (node (node (lf 73735) (lf 1117002667811340360) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 1103466581033435156) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 7969759133148945661972) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 972885278631592004) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 1080962874132037672) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 134703462809670) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 792716004769005590) (lf 5436465223) (lf 5436465223)) (lf 1085498367919390896)) (node (node (lf 5972877321) (lf 8412670159695316156468) (lf 5972877321) (lf 5972877321)) (node (lf 16577454231) (lf 7969786148149640167432) (lf 16577454231) (lf 16577454231)) (node (lf 9003002018649834406036) (lf 7453376406470775062560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217)) (node (node (lf 6375596055) (lf 9150566961834990714964) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8191093036038052151308) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 936839988938145830) (lf 69825364451415) (lf 69825364451415)) (lf 3227975))) (node (node (node (lf 109960357789828) (lf 1117024658312331376) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727649128457) (lf 1103478676064174106) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 8191246162823429537812) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205353373736) (lf 936859780147445834) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027071633) (lf 1080980466318344232) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 7453115184498247565320) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 891795196571336726) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 85232590831888008332066826) (lf 954865384040333370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 891787499989942280) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 8781397866791225835556) (lf 5973401673) (lf 5973401673)) (lf 3277079)) (node (node (lf 6509830161) (lf 126450683084886) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 7969822179145682452492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 7305739412282139934768) (lf 6913040483) (lf 6913040483)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p27786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159638485648ac31c242b0455d8e1215722b1c7090ac501f6033807c86771c2c19d43418e160d0219cc70b06711c8e3828722832b023c0ca4193811e064a0ccc08f033111060368440888701b42214fcf8e263bc2764c70b1d913b0e1f28ec29d5301347544eaf809e3aba7e6c2ed1e853f2e30780329f931a7439a4fc78d321b8a7e2c39d05753f0e0ce82069ee31a9c39a41c3873e070a17bc2cb01d20bda7b2c6ab099d17762ef85dd1eca0eba222c06d08893c4623a852a8f9720343e5479b85aa018c0ec8f710f363c427e0c73307951e6e3cd88350f8d1fbe3e787ee9f7f1d843c2c83f0f093ef604280df0542010404c4fbb805e10927d5c08f03de3eaa7dcc10f00653ede0f280d69f6b0844120474d8e9a0a223b9c067009a01f205dc77301753c6602480671e313ece0268eb29f63013476e4faf80923b727d6c10109e6035a7d5c1011f5313d406b40798046007403c4083809e020a7d3c4551f4b1b3c2884fa38e6e24927d0c7db0ead3e7e02f808b0ea63e1a7c4c05f1f1117e62fc85148edf02ec3f4876e9f3b0f6c24b4f1f9e3e02ea7cdc2cf1e213e663ee87e990821fa27cbc09105b6035a3b6c05f01761db441f875700ee00147ba4f9581fa081a7c9c06b05ba035a7c8c4610a1d3e3e0ec808702161df27c6c61304813e2e01b809c9ef303942728f789f13099417d8ed71e213e1e26e805f07b61154217475b8eb620d47c2c7af05f51dc63b880ba9f071fcc28847718ee23cec03b47778eee02ea7c0c737075d3dfe2ac85a09efb17ec7514f7b9e761fda7bcc27f08b61d2e02f874a9eef1db405d4f75848e092a7b2cf6501753dce02b8ec09ee30e041d44f6f9e761eba7b6c4c50a493dae2fd85149ed307347b34f1f9e3e093a7b3c73707593d963b987c9905a1f223d3c80d0f4d3d8e03481f302993d7e0ec80871ebd1f5e41a87d69ec3084c15f47e58f9e1f927afc3a902fa1f2c406878c8f3f1e7c05d4f5d80a60ab47adc21304793d663b780ba8fdb0e0405d87ed02f93a8e05d85151d461db27abc73914713d56108823c9ea73cec3b2428587020a127a8c741135d3d3e2e98a229e9b02241424f0380ce012c7814f4980ce3d2279bc7fd0f9e1daa3b4c7a7101a1da2421c08d01e60acc79b474f8e9e1ff2404c84310111dd63ba80ba8fff210c3ff4f4b861e0c9a7a4c0f91e4d3d1e18783249e8b0f4c785c0f11e153d0e27b80d69e83140c2f7479781de1e5a3d2c33504791d3605d874d0f491e8e41f87a29e7f083c31b82509e7b20d43cd4f3b906a1d6a3bec06101761df40a447ad8f4a1eb417c476390821d8a79ccf0d05f13cde02980a69e6b21043d24f1f9e3e1e6a796c0631e593c760e781a10176026c3cfc76d107e1d823cbc08d0092029a3a9c7e50e9f02ec3a987768e8b1e5c3cf87450e9e1d5c3f18f1c8fbf1dc405d474b81761db43b887450e961d5c3ef8f1d9e3a01da799c0bb085e1dc4798c8350fbd3cbe3cf880d0fc53cb6107824a9e570f6c2b684349e53026417b87630f5b21043d64f27809601e2792c04b00f53c8e0498f2189e2035a3bec77d1e3f20d43b847b18e9e1ec278ec007085d3c2e04681b51e151de641f87788f1720b43c54f179e2e1e5a78dc83f0f2d1e1e42087868fb720fc3ed47ed8f0e1d36420876e8e9305fc3c3878b0e921d343b787ed017600242484197811e065a78cc0ef00f11dfe3bf882d0f393c5e41f87569e2b1d3c3cf42478f3e02ec3a78774847f08fc00e82469e2711fc03f419b811e066a788c20f0491066e08a819a9e1f0bdc786c0bb0f5620fc3b64f0b80a2029a784c8d70e72236203fc06700fd3c1e03582e904220962782c01f006208f274bc04f1d2d3c0e07b80789e03023c0cd4ef78e1210342e4855c8f833bdc3e0421d84360874381471f8e0a165438f41a782f2069a3dbc8430f6d3bfe385831106753bf638a8ef09df73b140194ef980a6090277bc8450f693bd629985488a3f147c36f48078e8224f2390c7050e411d563aa88070b4d3bce42288069de31c1438f47918f221ee641c87b89ddf0f3c776c30b0606035a775c6f11d1d3ba61cf87349dcf0b9414b452d8d3a171424f84ce8a47148c062852c9dcb1c1c312872f0ab93b8e00d802f083d3b8610a8213071d3b7e10982ab052d3b7603380f900f13b6e399820703ce0f2a74fc3e51d3d3b6676c8b8508a62df276ccecf1712115c5bd4ed78f2e20fc3d54ed5872e0e3a3e1c83f0f853b4e1ce87349da3031406982069d9f119c2288b7e887b01b421e407b80ce03dc03d4ecd8fc23b2e416877e9d930e5418983389d8f032c06780329d8b085410b87029d8701b427c843c9d830cd409c4ebf80ce03fc240807a9d7b140c06b4ebb8226150275cc1e90bd51c9638987249d6f03dc75ac1e5040d3ace07b8eb180ce01e2757c0f700ce11fc03d4ead866a050a755c10d02751c9e38287269d53019c07c807c9d4f143c752c7db1d4720fc3f94ea185c21b1a74fc09309f2129274ec1e9040d3a5604983df1d2917b6279806d08de0f7421f45e98bda034c2f44e9b83d213d42f74e9980ce13cc23b843e9d2f019c07d847d00f53a5625984f109493a4e279847708793a4611d823300653a3e1cf8a018b9a1cd24f1c219052d2056421881493af275c4f185751401275e2bc858513ad3a3629c853b0065) (q (ReplayFast.packedGroup 6 0x137c22a8fa10865437601b90db8956026a86cc5a509213d3614e8f4ca1af015c09f4f4d81321da47a64f7b9ef6144286ac09105ca035a869c69d0d21041e083810b17291d1e3a38758a1a3016c01950cf8c16433638b8702a1970b1c106829b050d43262768631085d431e06a80c504b2007403e487b89f221ea862c31107460cea861c3871dcd0ad615a90c181e602aa4bcc3cd03721cd24b8c3b106320e2246fc8df12e22384334897292e319cc33288dc91bf25e446f866d12e142fe2ff8618a17b14c42b88548903f207c40941438e2a1c8209ec143003604f285dc5370ab942e634c8734a16f03d4294487b87ca10fa435c87b0e7a21aa85ac6a10dc5109e30382310c4d107620e801f084d42ce07a80aaa1630f7c20f50af8dfe18aa856c5c30a6e157a30bc7ff102a185c3748546a15714dc2b150a9846e0cfa1f0c6fd0c4e189402d83e1083d429e1cd8734a14b0c4419e50a387360cea850c4150c553b561488ed4a13f180c347509d88223b9284dc607006542663a887f4a12f181c3028032a12b14dc2dc5093872e1cd2848c135067d423e18383cea11b0a44348508b8c06189a1c1c30f0705422603187e31e623c543ef800d0495421e04584e91021421604680f101ad420e00d823ca1031cc439984cea0ff17142df507d87ba11c421e507b80aa02a21d7c381075d41e619a8057048541de3b187dca0eb09fc839c3db08b641c62178fa19f4201da837c1e901fe3ea2836c0610ada20d47668148a0d71c2c3838242a0d300f4072827f08ca01da833c6090d1d41963ba87cb0751418e02480a8a0c307ac08a8192a0bf1b2c31886b0a0bb043c0f181a903253a0e1ee8e82a0b7038402184af01394166233871b0cf9403e34d900ea0af064c0cb811d0b711eb614d820d0f5941562408080a0a715a40a4505188ea41148044fcb8dae14aa73ec6111f95398e73e84e109d6398a73ece7d09be399a827c63b0c821c0a826c3c7079203f478581b500a20ad415980a9203e1724384903aa0971cc436d50498b961cd2823c5cd015541161a3835320870fa41f38702a0830224168874d0eee004c3f2842c8fdb022416887eca07f0e8c19c474d81120b441c0874ca07b3c5c125503b878e1cd281ccf1704913cbe797824ca06f0c4419c503589fe1112819c4e1102121fe3a1887ea0630f74804502f87861cd2816cf53013540ae34e8694a053006c75850278c0618927dbc0691f6d1b6636c8734a04b0e0416887850f46408c0088288a0470e040ec817ca0430ed406b4ebd83ea3af280fc13b0286044419c501d8d8e406e3048694a0330f5c21650178d76035a7e6c1f100d23f3280ac14d005e10f2809c24b002610ba7f9c5031fe5404616486330d9a1ac275ec2ed1d79403e30186949e5f3cbc219500d8d321a52741c4ff08793a0674184ef1d01402e257809aa01313cc21e500789e61492802c1bf0e69400e07a81c1098e02a27ffc8110eee1d5c3f28ffea0033b141204fff80ee001c2164ffd8e0a1cd27fdc24b0f321e843a887e510460ffc21885750cf53fe62b681489f0720447c14ff7805a09127fac6dd0a553fce17686c69fe320343594fef87ba11127f6c62f08893fae2e487349fd301dc78b8f9a9fcf3cec03b4fe58d9e0bea7f1c6351fc30f5c2174fdf89e611127eec69f05753f6e17682bd8a02035a15cc2bd0e620ae27ecc51b0dc51eb616387ad050d3f5e11e82170d293f563f9850e9fa703d426280aa9f5b0f742114fa78d3e0afa7cfc0ff040d3e760de87349f230f8c1f08702856f014c15b84cd01553e3e0ed88109f17012c7584f89873e071a794c2c904b6037c02082a11e513de607f85249ee70134758436b821a3dca1b1c3630df60daa7bbc24f1eeb3cbc217474981161d22794c0851e513dae0318f749e3f018c78f4f1d81ba3c7279fc0ed1f4d3cae0458f789e4f13947cf4edb85923e223a2c0650e890a1604482849d9f039c7c84ead89c23daa422c2cb05f521060458f9c907f0b547c7483980ca3cfa41ac4e71e5520ce2e68eda906301b47d6482f810a3e2a3d2c0570f4920b62348ece904f015c756407780be01da0bec08702f909260318248813b021404e428781120a1a0bfc08702fd060e043818288630194218442f80ca10ba04cc0850131124e0458492885b0194216443580ca10d2219c065086506060438180849b018c126425180c60942125c0630495093e031824e829301840a444918116124224ac08b0929026e042809a8513022414444978116125a412c0691e4d205e41c8816904320d44104795906a1e52408c83f1eed1f9e41f88268fa320fc3f347bf8fa21efa3d4c7d10f51200e4088802903320cc40c481f908a207a3e7c7cf1061208e3e78824901f1f3c40747fd8f9e1ff23ecc7cf0fb12036406882e9017203441147d5905a202a3c9c82d0f251d1e42087468ea321043ea40158ea200523a3c74700293f461c081d905a20ea27cdc0631f353b9e0488ee68e4b1c143924edf81223b7a749c06d1d25129604984a4815f023405740ab811a02aa313c7070c4d0cf6385833c867f1c2c19f425980d6096214bc091052d278e04889e28abf1c242af443f80da10fa040c067010102a604680a8814f023405340ad811a02b20a6c0690299189638386248c5b1c1c31646298e0e18a2315c7070c55) (ReplayFast.packedGroup 6 0x46042268f7f16c5213e53484472302033c05f806b00ce3ca429591831fea1b5c4278b59232e2d82427c223088e115c22691b504c2467c42b866b109e46de3008626a36b01ac0338b551efe2d4a7fac4471e52460c06780bf0a4a01b403580670c9a3fd48da8b5116d6467e31a919ea36b111c8c091b50b421c242ab902ea36b019c1e191a10e6a294c22b8a50a34317248bb4ff5888e3ca48c180cf017e3fd28bfd17f16b1467e1308850a2ef008400b813f02761c2c8bb519784b6467a794c50b00ce3ca42c78b849e53019c285844723023dfc703cb71089a2e22602c0cd017e01ac6ad8dd1040e0f240da819d1c0e3ca46024c958fd21e62440c73d110129a6534850b088e033c05f806d192a465c2368465234246d456e8e511cda35848bcc5252306461c8bc51b5a30201b47bf8ad31c9e35642d091830aae46ca8d0c465088e4604036806923423dfc0ab8ceea34311b4036806902ae33ea8cbc4470b1e01b4737918315be01a467f91811ce616842ab91b323413256534850b088e460406780bf00d2113c22d8459192a465c72f8ad91cb614948c185a10b9246cc0ab8d5ca32f116422d8a690a16111c8c080cf017e3dfc7428aef0a4a460c26091971ade46ce8c38734a32f11648c0844714d2116c034844f02ae325668a8f7f19e929a6534845b232e325260dcc1b230e31128d8c7b7065529a62858447019e02fc036806918f6308c5348c810a4a460c2328c730982194639a918702ae30f2326c6510dee19328d7c1d11725389e8d7846d08b2389a8d7ce2508b638ea70cce1908ca113c7134e199c32116c70f519f8e82215a68fc1bf014d2f4e6f3829d1bfd2f2e5e58d1f03462f4a5e5c1a5033e2f2a285d19f08d611a42858447230201b42cf8e72a35b01b40348cad02a230f28cfc58f00da142c0338b7d10fb111c8c0859e8a17142c8c0887d08aa114c22884472302019c5c685a12302019c229845108aa2e342248b770aaa111c8d591a51efe2c845298735230e053c8cf51ab804a005c35186a1084146a61ed849090fb1d0443e51a780da019c5908453163141c6009800520e14696036806900ce2cd42298b2ca34733fc8d0c1571ac5467e03680671682114c59e519d8d4218928cdc39d060e0f4a83bd077013546660b18cb69edf33ec0ab8d60971f01b40338b8f0c6e2df242ecf6f05f1216e42e88630b1e216a42ec57b0afe21728cbc0cf019a17c28cacb2302c22ce28c9c159161146460a78b28a31f463c0b7815702c6307a8c7d18f1872057460c518f82a205a4653518d84a21dfc0a4518b866646261cf8138a30f033405f9185873e081a8c1c0cf017e14ac3518524a3030dec0a1517da2fa1cd28bfc25b16c145f600b80230d4e1aac1224c1b80da01ac034815702c6306c6118635185945ee22d8d0ea2f3130439a4b4584ce2d128bbc3a3140145d61c983cea2e7171c39a511f824e3d2c3de8803223d31966328b1304da31528b8c26504be36128b7c6a90c5945b6300864ea2d701b40338b6504ca37fa8b4c20b0fc63c5412651678d161a343245165859242228b1c2c91ed51d163a2824aa2c307ac0a64fbf81c2076c0d185a520163efc7a6515f8b8e072a8aec3d7089610b28adc20b22b30b5c12551578a1e3f9e7f387f6a28b01248a24f13809e3c4a8aac501087d454e3048648a2a30f7c2524f4d8212068c0bf45b38b663c020bec381053a45440be800300223d328a8c78d0f161e9c3b38285000a02628a7c39914013e060f082d91f013d361638f4ca29b075c0858148a29701840ef8774a2930b3c128514783ba05228a2c0ef00f925c60a6836c92bf0e4c4b848af92be048c09388ae92bf2284092895ea28701a40a6802701ad450603582590052035a88ec3930e693f7e2448fdf09192016025807e8a9f0fdc2a78801100a20643df861d0dd60ca2373c6e50dce447289fc1e721a944f624f84d6a277180431250b18c4e189402d90b0a2730c5c097833ea26f101420980329f77006c7dd513580aa02ba80dc0930122406a899cb511b7e113c6e05131811a02443548237058140f681e8076982f049460b512f824a447a896c2270c3d44ae049808f0b8e16f25ddd12b178212a45dd512b895612b467947138e261c82894c6a10e69449e34a86970d321b1a617cc39185e06845d0512590321eea839c39d011a02441839072a2471ad44068774909b1d044265121910a21e63a0873910f13bd62c38ef4982f305c5c981a11831447e29885770a9144762a4832722331efc402488590e61cf444250738d4a0afa61dc227217d2f46272907297932f2488c8c3b03462f425e4cbc91a39429e38590a6a23710541224c318a5613525e4cc31034a2f2288cc19f03422e8a88bc1a317a944563a9842ca2270b8c10c8258a223119413c861511d5443e16e910aa21b0154055421f843e0884381510b84220962884c5f1018214a2883c1010a51441631b8432a207022c2738810a20309fc8738dcaa1ff0b540f087de970f17dc2fe8b86a1fb014487dc0f3054e02aa87cc1ed070e064a87bc0fd21eb079c06b50f381fa43c60f480d6a1df140422150ed85b60a94875c213052d43a601790cf1d1a04ea873d0e716c209a46dd50e784fa098c13d8b58a1cb12ac2548ba4a1c72eb40af8b92a1c31a5c34e84a4a1bf03fc0788baa9f43))) (q (q (ReplayFast.packedGroup 6 0x6be033806d088e216c5be837b0b3d017622380cf017e01b4033884f1096130c0db8b1d0a4a460c5a48b1b00ba2c6442b917680bb2c6c2239183019e02fc295806d00d601a403384eb00ba2c5c5a98b2b16ee20d40ef856d0c6a2cec0d78b5d0dae193443241af8c6a099c16480e9211210d4007801322c5017622384eb1636033c05f8525094e460c295806b00d2019c02e8021002e0f5c2268b21166a15b441a81df16822d640ff86d716c245dc16485570e6a0ccc59e8139160e06bc04280431e3a2cda0ffc06d00d6019c3268b7900ba0b5c31b8869108e10d479881ff0fbd2d260db84c300da019c5a44b1d898606dc0368067163a2d8c5b64b1d963a2ddc2248b8896c72dec22f8b7e96932d8c5b24b3da316347a596c06900ce2cac2248b30963b114c7944b1b80ce008400b870b0e1204fc5214b0b96561d3e2268b34836f2c2c3a78465036e01b458d8adf190220d46b14b1b8e9e11940db806d00d2055c67f4b0b8e9e119423081b7088e01b48c18e6e96070a8404e474f836e130c036874f10c7446c727474f80da130c0db8c7300d233bc56984472306055c41a8d588ca31a8489d41b78ca2116c22a844f0986111c034874f18ee06dc0ab8cf4836f2e045818c051ab6365c0db8863066a45f2581cb812306357441ac86323651d3e0368e188ca3116c22a844f0986111c06780bf0a4a396a261c84b088e033c05f8025002e1944261841f0ab21d3c22a845b0a4a32323a7c067088e009400b841f0ab2033c05f91a70a4a2c72261c84b088e3fd40338651109e01a4261856d1612116c61644c38e9e213c3288447106a116c41a84a709d6462464684c3098212cc64483db16062d2421a4b038fba29a63f48492906b019c25384eb23120334035806900ba008458e8b091622130c26084b3098a2c6c1ed8b210c6a20d43ee87e90922168c2d28b0b14d206548d981ca8e9f1944033845508a62c82289c74f0a25194603680670ca22c0c5c88c7a9607212c22385591c0d29a606680211e02293e1cc81948ca3212c223806700da033c05f85251fea2c640348c230982130c8c486509097293c4258447019e02fc29284c114d2216c0368067163e31f42278c7494d3212c3978447149e033c05f91a10a49293e425884f00da293c4318e53170d218e06680bf0372081a425c84f1096218c729806d00ce01a45bd8b7d165a17d48df48639e5a01b460d484b909e218c5818b3d14d201ac0348b6708b638546f0884b1a292d9e5348447019e02fc29284a70a561b24036806b00d20174010801718fa383467d8dd910ea03940ef8265059212cc2628e651816022c2739103006e3ce43b0809b054206747608d9a967b2c0c0368863109e01ac0348b3d1c4a338c6e38e01109715b4132884a967b01b4427806b00d211646708dc122d615a44254b0390c6213c223885b088e033c05f852500da01ac034806700ba2d7c5be8b3316aa13ac0ef8b8d089a18d41338b73096613145c18b03106a037c8b24a69888e216a431c06d00ce218c59e8b1914d22c7a59ec863167a116c22c8c90967b01b40348c2302be31f2527c06d149e2cf463e846918f52cf622c84551915293e0368067149e2c62431c84f236a218c1e18b6690c701b44318e27088e033c05f806d00d601a40db852b0dae193459e845b08b2378468a8e8b0ada18dc4324b3d80da01a459e846d1edd2cf603680692345218e22380cf017e01b40348067238206dc29586d7171e2df45968b3d0ad217dc4314b8f80d601b4326806900ce47145998b55171e15b443251c580ce159c22b88630bee2d028e0c06d00ce2d945b4845716d546d622380cf017e019c8da8b672382293436c852aa38301b47134b6780da2d9c8e0845908aa38ca8e0ce2508d2388a8dad1c1109d394e03680671e5a46d243ac8751ca211b4729487588c621d28e0cb812381470e227845b08b2397a8e0c7350792111c8c191c12386216c0348067167e2e1459985fb0ada218a8e1c06908aa11646b481571a194706223918300da2e1e60d85d100da01a40338b3d16fa2e1c59691bf8ad2218a8c5c021002e0e848c551bd841e3daa8ddc22b23730cac8d5d1250c3d3cb622c845b08aa3a12293c2cf1e59130e06780bf098646ac29351b59db22e3403680671db211445c441b78042005c19981b702712d9e036806716ca2da42288b669a3f02fc00b8d1ea33f3dfc5be519784b6458a8c5c3a50271462601280170e121c1c2114ff58ab245dc2ac8ff49703008400b870b0e1204fa580cb81095a2c0288dc46b1ca53fd6012801708461a9c20f4e07804a005c7034b6396d611345b14f7f96e611345c64e078846107c353917690eb1194739484f909e21be8c0886f0e7221d260dcc1b08d211ac7394c1b9cda11b47374b91963211ac6404b4998361cd2534c4571641293e58f84511639213e0338a692302163c4278b1f088e167a427c58f230229a4285884f00ce01b4527844716f6460c5be85a110af155c01080170e6a429c8c4484f8b1e213c534850b10ae111c8c0806716923dfc2d085571722381a794c44d16e12e468c18f2896f32e442268b789e531c24010801723161cd25a4c447019e02fc0338021002e008c5c28a5116922e342929183066a435c22681390b922dcc39a83a52235215e534806716d6111c0338a6916d2) (ReplayFast.packedGroup 6 0x24419045938b02164c4cf4d57818a17aa6a9cd531c8e17f46ab4d538bee17d46a94d559aaa39142fd8e4886430c7c1908032a2d7023c04681c8a2cb0354062830ca2c71a2438151298e0e44a28b0c205079d0c9e29786ed064e158a4b8c3b1063225c28acc64f0c96455e280843ca293014405350938d4a424a4fbc5d513ed3fd61158ff4a27b0b7436e5131942a1cf450e511b805e007c09c51178e2e183438151098bbe175450151058e121a8c2e4911c93fb177c4fe51018dfe0e2287fc5c30a6e43de02d80570ac50fb635083eca1c30ed41c4509f8d4a1b6a4dfc9bf0e7a26b27bfc96f1efd185e1fc8616a1371bbc3788648a11f15b45d7454f8b16153a845c80b0fc541d63a08a2291b308a446c44198c5a189c20c909aa0db1c5c1b448cd9c322332831c51b0db5417e35686daa0a70894487504786de1c82805c71913cd400e4a7873d127d3fd611488d09fb316144fe43ed8062007c1f6496f8e8225ba70cc7411c313efe4e2873d139d3ee651d873d1441216e1c9831907620e2a1f6c3ed07be216a7d0c0530151279e4f38f838e7a1d044f948cd919a1cf44624f7f92f61cf44b647c189e21f027b7c229217d3db6241804f09153d561ce908e9e7f19dc32f89189e5b024c2ae855f07be3ee24fbc5d713ed28b67968a2d0e761ce45154a2d9e5a28b439f8a2e9e5b1cf43a1874114813ca600f8242864f0484193451d8a3a035a793c80310353c761f683df0c49088611082130c4d3b6e1b38ed983d604540ca47ff906e1edc3ff83270dda152258bc0ff0a5527462ea85d713a120b658b882c93ff177c4ff4ec181da3e0a3e0c4fd0dbd0e0e1c187c11e8d3ab602d84d89d4708e43154e5b83c6035a729c7051da5389e18282c29c4b11d432645838b0616142b889a093cf279439c89e69c331ce4463496f8e7225ba703cc43191617ec64749678b0a15c44b34de181ce455a0bec2cb02f9376603791009b2f139483a47ed83b21fb23a6c1d90e99357607b80809ab703b47f24d5980c643fa68fc4f5221133fe0738fa099f7077c83643af85a20eba67ac4ed20bd33be2718f3e99c3039c7934c8981ca3b6a3a7c69f0e9d2c0e0208b0298fb09a48b84875a38621d263dc5c5227931de0ef905298e713b48824c3b81c2402a611c2df21ed306e0f485f0980b1a8c7ec428585a20a125c8c0eb1d5921160748844971f1394420483985a620e244dc4dd11352e260f7884a898700fc2614b8783ca05325c1c11522c12e06350908a905f036c4174b7f8d36427a2d9c1ef0b650e16172838496f30e848984b7780a2400a4f1c2e313c52d9e31b874496cb140c17380d696c713fc83e4b61870e0f3a151c22b05452d7632c8c3a96a700b400d8242969341c41264b418dfe193a59ec6030d36189a59dd0e10d212cde0268f5496630c4c1ca838a965f0f5c2184b2d81ea02b217bc29b05ed1d1683887449657082c12e8248963b083c8a4485780ae0502338c857222e34820b6c16d1611199e333867096371c5c2204b198e2e18043244b1796163b62416cb0b171220b45c64b0b9e5a306a33ac671136a19cc47546718cea19c448e45b3823a16ca57bc0ef20c52b4e109824094ef14dc2dd48a18c1a00ca44dc3d909521242444c2d51e3d221e023845f0c2a0ff2425c4fb109316d42f747958f2a212444d822911392126112822711411e564438891045622223a7c2910575155616e82588a170b2c07686d31d4506be58f815d1851033e2bb857b0b022792066c01f0879017631b9158802f02fc00b9047014d009603481af1096009402e845908b6345202ec06900ce2ccc22b8b34804b01a4033884b035e111c012805d148a2c8c066879480bb111c2278a7708b601a458b80cd196d00963a78069109606bc2238025089e115422d8a7700ba033c68791830e69033e03480cf098233d2067c0691a1d0176223845b08aa01a406780bf0a4a343a012c1f70e9e212c0d7805d0242111c06780bf00d2019c012801710922bdc0d28b0b0a4a2b4c598841f0a1615540e54b0b80ba212c034806710922bdc0d281f70e9e06bc09084471632142c5989183163613045854b1b80ce01a45228734963317340e5484980ce212c03481af0f2a019c034844710922c2a3a7c84b035e01a40338b19089e1d3a58cd18700d2019c42581af00ba111c06780bf16322c8c5958b1b1662149442484a709662bdc597803f09ca0f6c26187610fa2124a58dc84b23492c66034845508b6343c22d872d00d2111c066919894ef01a48c48a768f2b4694598422d8eca1e541164b1780d211548bd4ad380d22cb4227845519e521f638487050b4121a62e48562909721f442548658416465a431c5a30bd50e161c28ede90b708f43154857834a067c5e6484b80ba054402e815500ce06bc4258f7e909f1be4380836c909706bc223805d00ce053c59f8e5300ce294406780bf22f1212606780bf1ed920d62598524835f111c41a918900ba06bc42480cd02a201b40348cf908d633fa41ac849035e01b422388351096033606780cd017e460c10385250b9a46ca425c86308c211947374835888e01b48c48834909301744248121235a06ba424c05d02c606ba423c5c509a9142e2858848906b2b4c2328ade8987069406e809a866701147df41af80ce01b40d78b6483ff18940dbc6fd0ac5)) (q (ReplayFast.packedGroup 6 0x112c2a283faa43f180c3484a778b8629da90ec0e500ed486e3eb83fca4331bec37c85bb0e660e2a440c399071521be437874111013ba62e58ee8a42f10448ce488190de460444047478e8e01da90ac6a5060e1b720dbc1b70c55484e84682912201423634f908ca4231a84208913aa14319148eb4d5b859a356a1d7c1d9075d398e2e88e629b071a646c14c7b8d4e42823a7c3970e9d2c0e06f8b02884f1a7463d418d8b8e06321cac6a9084d0c4e1ca8312a177170c85d5169821a2e1a874c03121d141060ec90409ed30b647b4497984ee45a2269c39f12f11346269872f09a13dd631b8f7500b9483e18282ff01ad483640a861ea417016420f479181fe3d0a0d3c1a70f223d2a879c2e121e548264af83b1054a0f3a713c09f1c4d481e779830ca33f023404984d690eb21d48cf520589ce16948d4434d869a1c0a900c6f90df6047a8fec0ef015547ee302840b0c4905f606f817ca3ef190c38151e98a6615328edc7170c9d46460f18f00a213072c0e3810f21ad433e02c813e942b0c7478049d1a212274450a4e0183ce070a190c03303160c826f5c23b23d1379618890ce9673463c59c91911629361e20585390ac5360e35c8690871f023c048838e97ff37ac700829d17fd2fc604991fc97bb2f746f28bf1053e361a5eecbdd05360a845f74bdd97ba0a746c1502189ea17c232fc6770cbe24920c6c18d20413bce16d82e10d2130ee027807e8dcb030477943438c06189c8ff91da835f1a843134017873e1a843839049002d00960218c3a802f0e7c35087070e6a2e041cf80170d4217341a18205040606e47d985a10dca41cc18382bf23ee06bc01280d700d215cc0b451f781aa0b9c8fb4025860e41cc14681af004a035a372c6e5240146fe8df896c9c9305a472451978e7247ea10ac6ff042a465a372c343035a216a189c313067506be35086bb0f822dfa0b4c1af02d2054c59943438b9a0e7c35087070dca0c1c8cd83cf0c060d341a183e10e051b9637292018b9a48045c052038e820dd448b52018d42180c85891dea10700b484146e5873e1b9418383b1079d1b9637292010362216a900c313073e0ddc19d46e58c0617342e38b810d421b947ad91ff80b618928fec3df006547ee1b9837511c547b68fd8c43163e055c6144f9d8d661f3c3e646e58c061a8434886950d760fb425241c1860e0b0a00bc6e5073e1a8438381c11f3a08dc029839f0d421c1c39a839f011a173400b80ab018203141bb91c0838347b4372839f03820c4419f51fba3f22ccc0b18cb2a3f3053c0a88b3e9cc7139c73146e58e0e1a841cf90490dc93d76471873911c11b9635086e523da17348b88055083e181431346e58d4247b42e385cd1eba027c18386e4a3ef149484f4f5d80a61a8411e86071eb947b61cf91289ebb3d74029823d006247b434a51f586d20d948f9c1f1029947c65b48e0104ca371a6abc0c11aad3d7e1688f5ea3d30e8c8f451ef85d209622c1c5830b7d3d7e1c08f5ea3db02ac06284a4a3bf180c3508b7f0d2a084c8ef4189831216ea474c73d11d147a674891d523d147ae38b8fd30e0547a6095833a937326e433088f298fb1a848ef8b7e90bf217c5a38c7d1aed164e2c88592a3cf08947a351e586d2478e08c8702a3c3189c37f8338a3bf1a5435e8296a3bb04ac01951db8c061a547ad8626a3ab0c5418b80329fa70c6c8ed493b80aa3f4a49cc9411276174c49c485fa3aa217a8edc31d0065476627a85248dcb1b9437151d785d60962372c52509ee1b722a3c6e50a8d27462eb89fa932f27444cb5139a2720cfc18a8032a3ab09c412d8b50a3a704d41a04b5b96d6380c1328dca830b06140e149dd8e020d924cbc9d30bbe2772430c587132d217e6da8c7d16b5009642f80250e722182873d0e7050209f41358b4ea39f1c548e741118222044c38151d18d3e1cd28e7c31d06c928365068db504da2d6a500c3a50d3e28023a6c20f0e99408629f85ba941b099c13f8b5087670ecc810457793e215dc50651c5804e471225bc4b70e6946ae8d58324a39b08ac11488d6a3970f7422051c98cd619b433288ee90bf009442f51c7906e1c724cac3f91329471600c813f22d5470e3f487f4932b0fdc4ca4ef984263be27afc1091ebd470677683d29e731b4c79c51bf86e22452450c60b114146d688b8032926f177c49b48178cda245a3dcc05b084200c4120451d902e1ee4195832502421bac28e8562a3673cdc28751ad8fa21d82488c6550cda244288cc6a3229d1ed688c854c8b5316a43da48d9845623628d3c0bb0faa178a2a7c1270a9d3fde02b8ff691b3236449851a586f21c828d1c15119b514761f8861c8a2f145c28e42bd80da0af2821d0430889285e50b8739226146860e281c700a204fa8cbc62500b608f24cbc58f0af6265a2c5c58b0aee267a8c5c0c50be13bce06985248b533bcc2d4518986fa461e2cc87268cf7202c33d5183a26e18928bec349071145ee89887390e82285a777c3991ddd45e63008628a2ef1a848db51718d4218b2777c187035a3bba866c01d0062107a618c7070c02433224cc4f50932133a2c1c4fb0be115f60468093017a032c61845738ae6160c2c880cf13b115ce2be91710ae515f64e989e50afa26628b8c5750b12267a2b9c9ad0ae6280a724cce316d205446364e47829a0d8a190c38b071a) (ReplayFast.packedGroup 6 0x40761308fb11731143616c84e30e6e07842fa86b510561f9c3ea87f30bca14342d184a7094a321272cc8790d961b345d58b9f05be20c204fc3a5013e072a5c2cb8516e6115472c4b858892113c5c24ff580ae04ea6a7c9e7185f3dfc09488cc8cb7196c6174ca782ce056c60f4c19996217d465a4b3f98322cfc6a7815d196530668ca815f02ea329a54bc15f02d605c460c4a57953a2a5c2578a569fcf400c39c8ef38e8225026c4c01d01823ac20c4c5c7031132166c48c85095a2eaa6c4c4af09522ea26bec381051131960738fe716b131761eb90c897eb1c1c385821104852fb626f85fd08a214525f2c01f087d2f4e3a0890e96d7016c2124b5b89522d64534ca690fe9050602c814096b312a49204a2185ae09b43b649e18e0a1c243858a2113c215c42bc896093c32884382870b16b22782510c7070e0a2d6c4f08575144208a448a4b5b8e0e1c1438485710af23fd25acc57512d92d1e79b8510916301544584b438d7248da583cafb1b1e372c12f8b6a95f72bec1368261168d2bee6bb827916a109d613a8d7d05022d0a13ac27504ee2d6257ccb0716b62bec1338af896b709b413f8be4960f2fd45f68b06969f439c5068b5a914b049c09288a4964331945a78b2104ca31725a7d01d04ce2c425a2cd89169e2f4c5a24b4f9b1209cc13c8261169d2ce634c8ef30d7a1b720b2d0a7073e04f20a9d18f167205945868153164517be42385eea56b03e404152b381f20202958d0b10839499e25d85ab24cd45ae09a83a30b9645aa955c0930122403251ec671147921e643c92aaa24f02441c786ff1a36449a43fc0190052090a439c87f10e5418e3519062a03b09b413f8c54871f0e4c1c7501b8d3e406a6bac6fb0dfe1922411c0370cfe310c411875e97f340743494bd384da09fc13c8d7490ff41cc43f4bcb97a62fe2518cbcb14614abe1ce82be96831bec5a052ad973218545d24b45968a2d0a893c0cb0192024c0489126a557460444252a99e6210ba953c091011e0e361c9838c88331a9c20c52a58d4a3ff25b0c39716c20afa951c0910126403a751c6a908363a8a764cec90626015c945529d8e0e1c2c94e4797854e1e5a950cfb107a54a7e2808fb69d7316d475c50539f26192a126c20b04be09327fac9ed045224024b5c4fb0a061a3a496c8db12d6089c496493d9fea414c49e529d856608fa94dc6eb0649278638387090e16278447c822912b94a66148895ea52f1c1451652958fb61f4a753cea724494a4e262907aa52311bc56c4fad81c24894255907691631c1c3848fac914722c409388a2a51f148437152218d821b72022c04524413c360768f0ca51b1c5c1b6528b85220a54120528983c63e52943c709074a4122942c11100654a0e384928186ca0da40f891e5029949fe02880aea2ff03dc10350f38b9210542ae4dbb8a0643ca6c4cd8922fe2d326c4cdbb04ca097c6c44dbb9afa09c46dd4d1983ae076c68c527d83ae073c0ed8cb4a4f7084483c52798e12170c39a52778e5e1ccc15f52358b9648d28fec04923f93dd602990b29b0701642ae4d1b8c12360a32dcf750cb6068c68d5275897201448595273821e044c2dd52718b96158a937c6b920cd3dde04882e70f213dd60d2865a93bb1be44ee4e038c6a0b547bb4b6789da2d9a6c2c56f0e361c9c47a4c4381b601da61ec4f3088509be1378c43187a380c12d8dca9887310c13982611b69310e6c282671aed09be137827d04ee09ac6ba426f987a09741378dba90bf439c42f4c3d9b1235f41318d8e986b17242b24bcf83e617ca518ca31174d2f1e00f807c947b2eb461a81a1188528c661e81a1186525ce5d28b9b174e13b410583d708963dd232dcbcf033e2f1a329c65b147a247449386531245235e48e88e10456235a48cc225044e25ca32dca3124de246c32d8918a4df19543328920946319843368673146128f651e8a370cba28ca51ec6590cd228f2671c66f146d08b602082a1045a2c0a5f6c26517d92cce6718b3302b605645b44b3399c62ca40b98b3299c705c40b7815719c549b612c8351043949ae0158420a4d300dc04c421f843e0a5a82bc1ed070e415a933c4fb22a149962d18194a4c703441864c9b83a6326a930c37d0e4d497e13686350e89464e237903082cb05948c9525d8f6221128c9c1f7231e464c59c523f80b600cc205923ea4b70d6c1a783d09e1b0b347868d5aa4b3053c0ac8ba09e1f0224163829b1e1d495e3ec876aa0ab03ec82a4d55809a090c11e86a90c49354e6a98d54a4ab0134929c0c31d614946025813e93d3287c4f485851465493e27c83e50889493611f8fb506220ddc1cd80570675492e319915b0f42208c33c49798c6a25e42175249a11210bc923c00f00263daa90fc69b243d1ade27786b69f8b1a947e25245893e41fa921c0e510ba01da920c4dd0a2148fe02d8244a47b04d48624de58e16379291dc5c909b148e638b92378c12192a91ace8d0ab948ce2f080ba8f831f0435d868ea45b0e6c9165231894616e2917c3771dfd48b61bb9036a457016c5f850b7897242da8a7c39907161bd434e914e9e43078c04780ff1e413e960768fa48ee3017c3b848878952221a914c34506a2410a8aec4eb22b93ea607d806703ea3ea2913c09105c6035a912c4e507b610b2911c46f1d050eee1dd87349ff3077c7fc522187ae)))) (q (q (q (ReplayFast.packedGroup 6 0x20865d88821174209dc987482192122ec222bcbb108ae2084484cfb3173209cc46ac3c9173d208622b88d500f620845d8887901ee019c5d0827704fa2e645cf804d221e1dcc3238367086e3f4a46ac07b17623ecc1a78b9904ee2e8222bc07b176221e407b88d503ca115c5d28909173e0b747c9867b10620f2427c8bad174213446428d8492130bc446a807b069e242282cc2eb253d24265d088d500f62ec407b867b1d6602045d68361003a11dc38d872321422eac3708bb30d96249a46acbb100f6019c07b8909175e07a443c84ff01ae0bac5d98f93173e1b349138b9d1f6602045cc82b908ee0a6c37088d492134164484524b88ee2f1c74c505980f6422c8504909976601ec4108ba30e6e2e4c33d8bad0ad22422757cf9b0f421f942b58b2e88af3abc5d6804f01ee01f474b8473175615bc5d3407b97362ec407b807b1766115c5cf8fb101023ac45cc8447009e0984956867b24962eb436589731ff711dc5d5445788ae2e9c5d886cd04ce03dc0408fb3088e11cc63bcb99255a492a03dcb9b176203dc63b8b9f04ce115c5d3807b173a02047d9847308ee2e6495682b917560a6c46986d30c5a1a8446a44579762099c33d8bad0ade2eac74b8ba507ae115c31a82c901ee3ac47d9803517324ab41058ffa8cf72ec407b905501023ecc5d58479173219ec5d34c7787920f041b181e51d66006c0a6482190423aca33dc67b0ade4b4a4c9c6cd259d20865d882e9003a0d6c5c98259009e2e940268b9906922e8441092ad04ee45e45d3867b089a2eac475848102c22eb2410c06701ee079c43c82e901ae13cc5d5850117661b2c27c8ba909fe2ebc26d83c1173e1b8413e80ed10422eb47578479174a1344872845f1325208638d84670bea14543fb88210cfe4164317910b255a11cc4d54781888e119421f83dd174901ee28080f700ce024489f82e71746035c7db82d503d2078c5c98baf020e01ec3c08f15261e082c1248261176101ee63b8bad08f201ec00f91569fb721e431a8633174e3f6c5d9530f9f662e62986c6cd176100460ee8061231a1f7c3be8f3d002209428c6c00b001a46328a6c2510efe4532760c6cf1d814c2e0e881d326132e4c983c35b1745478e08b91e29e2f3c5c03b530582ae2bd2981c5f1175d4c0607c92ff95ea4bf607e92fb82ae2e5a97cc35b06922e4c0ae8ba0a5ef116c5d84f7d89c23df297ac1f50be14bce5cb847925e3056c5d652ef8c662ec2976d2b3173d4bae03380f901ad4ba692c8b92a5cf022416887dea5cb137c2708ba7256e2eba971cf17049d4b8627b85f09d270f9474952df85022ec2868cf9121a14b761a48ba0a5b710bc864862f0c6a2ecc5cd807923ad4b4607684490fee2d643698bb0a58f0d6c5cd509988922e9402792c6a11f18d45d8508b84222e64468807891a72e745cc8b9f05720a6c46948d1803a00c48458219044603dc07d80f9173e0ae446848d384e6234a468c219173a0a6c5d68bab172e17f45d8827311a1422e23c843d018a01f22d6c4eb0b5a2eba443c07904b119ee1eb92d509be21e496d867b0c2a2e7c07686d312f218d45cd82eb211610b484784fd17522d6484c8886a11f03dc0338fb701ae2e4c0f4908ea117185402383d70fba1d444438ba90fca1d7c3f1880b25aa429457a92db0cf613f45cf86d3211619e2852c0e700ed422e3188bb30c6a2e6c175806b0fca1d7c798887909be0194076906925a22bd407b80d7039a079c3ef82cb174525e6845842e8cf74b6c2b78bad1d5e2e941eb80f725aa137c7d88b99255a0f245d0827712f22e6c75890a5003a475c3179179085e23743f183730cf54b6e2b78bad1d5e2e941eb8bb31ab61b2c5cf8fb117324b3c13b92d987922e822b7c0f7085214142b792d90906020296cc04f1d654b5e07686d30a294b5622a845108922bd4969cbad1d5e2e92968c08b175202245ce8d5b0d162eca967c631174a4ab422690c92117422c33c50438e021be452a862f0c62410c5d352cd87b60f645d38ba508e6020a964c0630eee3dac3f78013092d46f604491bc9f0b03ec7c284470ee53e167c280e91f662e5a7c2cbb10d9a0b5c96592c91f094b2e1338bb0a59318dc2768f311e7a10bc009805ca58f111c03f52c581da0b5c132845516cd16ce07481d5258516b627284df17522eac0498fa8813f4b1c27f81f500ce295417290d5070e03dc2d98b9703a22e4c0cd90610b5a0d7c04f821ea5871b34319826705924b0400692c504954b0616480630eea20343584a218c6640f451050f98d9a18cc05b81cd05922eac6ad8ba700da13e496092c3174643e486a92c7973a149c962c7a10f9e1ac2961c1e103b22ebc2da8b94a5831b3474f84a70a22404440687faa1f32eac6ad8ba707ca01b436681cd10f20b2452a90f9172a075c0ed8b93175e16c4927814d00364afe30491eaa1f318cc05b85b5175e077c0ea8b93172e045410290f9173a149c3d087fd0f9e14542ed86b4a07b0004006903ca57b022c26e876ca57704648f552b9a1c62bd295bc1e909fe17c2920c1dd17062e4a91bcbb11ab70b3407684df00ca114c91b8d5b04fe09f4133827315ea2e845cd8b991f660d245cb8ba303a64904864800f0eee1f3c67a5241859a1f8c4068cf4a46f0b343d587e719e946563f1875d2192001c03b518f89da1a1c5d950e79762) (ReplayFast.packedGroup 6 0x2e4a510c62f0c6a3a645d3497980e61b4457a48d583e62e4a368c0c1010101ce5d8810717361b4446a80e3172e07945c981e9175e079c5d18979174e03945cf80d3018201cc4148bb308ea3f2a4bcc26d0c6a116c2b68e0300263cba46ac6d1020e2e6c13681cd11aa2e9c31a845b2492224e16a8893174523560838b9b04da1b440e688d51752022c4bc80731766224c5d182d51e3e18bc87748d591aa25e623a8828920b09b416b8a2091ab0f94069843c8f471824345864a8da3041c5cd826d110e2ebc2738ba90f46111c23286d08f4723545d980b3110e2ebc2758ba70f461d5c2738ba900ee20a401e84750da31b445d248d589de410c5d781f321c5233e05c8107173618d412747a39e3602e40838b9b0f4618bc12747c38d162ea23d1c7a311262e8c3e18baf110f07cc0f488869127079c0f8888785722e5a3e1c0b9020e2e6c2738ba910f611d487181eb172a1a2c5ce820f1af91dee322847518791b4625986e48bcf03a407285b1972e115c57a421b859a4042083c5e70182034408381e5172e086c57a834f17423ac400e82590c5e0304758804f174a0204223804d02e62eb482a867b17562e9c5d884df07ae4ab436889788437221c083c21b020e2ecc2f380c1176216c45d386311b12224a2d8cbb108ae2e5c0838bb317260184068908b04b21d4438b863f173e1b3492c8bb3059a115c5cb80e90bce073452a8349068a2e8c38188450f561f0c84383ad17521cdc5d785b10bd1086e0838bb300e62bd2083cb930bce0304068821b04b242843178ba711262bd40ab815d172e2e840f181e903ce2e540838baf17461dec7fc489397622e4c22b8eb10ea202045cb804d009e2e7c223815b174a4ab45d6905507ae2eac36984df12f1086e060801d1d622e4c57a821b15ea0ae60ab8b928437084410c8b9d0436179c5cb81e303ce05745ca839117462e841c083c9173a2e645cf82b90536233a3bdc77b0f063cd43f288930412084410c8b99173a0a1414d88d491270964850862f174e2ec4275845b262519ee06980c1019b11e4066807c8bcf179c5c980c111262bd4758804d17320d3c33d8ba09127179c5c9888783ca2e5c0b789048bcf03444438af500e6055c03a8bb3172e179c0f181e90422442c0838baf214218bc5d38ff90ada13ac3c187e50865221e44380c104aa05145d88751173e09cc7b98b98910f0304068888691230f245cb45e7973209e45d841f9975a20a457a8457172e056c0b98b93174207e41a78b9a83f32eb44148af508ae2e5c0ad8b9303d62e5404381c301823ac40268b99009e073416a820b17624ab413085e71ed607e444891791125179e4148af501822eb422b8b9702b62e4c0f58b9505aa2ec403180870102111c2fb81cd01a618bc31a8ba708ee2eac075850b1efa2e7c3648ea08a1b03040f98baf03ca2e5c0f88ba317621cdc277817115ea17dc0e680d301a202047588447003a007c0278ba50bce2e9c23b8bab0d961434317863304b22e6a2f3c56722ba179c3ea87e090532eb4871817103ca2e5a039cbb110522e5c0f28b9321c605740398ba0905305bc0b88ba1175a01ce8218829173601cc1a78b92a08713b427184e9174e2eac5d48f6988ea3b0a414c63304da0b5c0e68829172607945cb80e31442111c22d846508d62e9c5d29031175520a616b8157172e07a40f38baf1746093c3ce87c91ed101ce0ab8b9703ce2e8c0f48baf0e6e13bc0ae8ba1028a438c030931101ce01cc5d58bb1208649b44148f31262601c44798475174d4c4e2b68432a623079c5d182d903d22ebc27781e3172a021c0e687770f9e2ec4936c1e717460b640f48baf0e6e13bc82186b50d9a2352821c0d301a22954317904324d94c3e152830ca0231b3417d4fdb80da21e406b90d5058a0ba416f8b9d17362e7c1078fdb04961e843e79010a6030b5c13684db09fe13cc27c86b5175e2eac5d4846b01ce4af42ed8514a5b7039c3b8529f9d622bd2011c219173a00c4014802305a62ecc94f8ebd175e15b45d392d38c8a4b3e2808444a53f0b1c9808b9e99ff21e467f8ba31b0a2e7403c92f915e901e610c80790ea133fe16582d919fd361616382d319ff2e7c5d9810109ee3e4a5a4c45b04da18d45a448dd89f62eba3a8c0f905ba096475887171726115c5cb930b176200d4026804f255a23741a48ba319fe2e945d88bab08be115c5cb80eb00c203e40408d8508f22e9c26f83d725b61f74798875125ce0ff45ce9167190936169788b9699ff115c5cb905525e123765c9827788ae49645cb40799d2e040416e8bb106b20d3c5d0807904b233fc0268b99255a0cf48bc827711ba46041b9891c99ff0404758499387423bfa484d0a5050224161a78ba08d5f03f47db45f989be00ec23590a50ebe1ff43ab87e70fb6039c2fc8bb30d9618c428a8cff1f0e2ea427d8baf0bae1aba2fcc4df007611ac852875f0ffa039c2818baf0da217e22a0c06b06b21c0c7c881191d1a1502410c4dd07b2124a38dc6cb176119ee13b8bb08adf0f6c21744579042115c5d3807b176219ec5d6856f17563a5c5d283d70e363ecc75992ad003a0d3c5c9856b120a09648eb82dd1766264c5cf4905a2f2241238dcbb1104219ec5d68ba10e36115c5d3856f17563a5c03d8fb3255a05845c98eb306c20074391891d22f2475c49186311765)) (q (ReplayFast.packedGroup 6 0x2cae5ca874d80c61a2c3a68b9c91131adc5d784eb0fab4b3c5d346b7802217c22f2c021004e004406c85b101ae13dc5d541fd822a2e540ec8d89173609dc0828021004e00445d9888901b216c406b8bab09e613d45d38baf0c6e1cdc0fe882b0d6d07f62d88bab09ea2ebc2788ba90b4a02cc3c587d502fe17940ce81fd1da22e5a444cbb31c0604545ca808704ee07646c48b9b00c63a643ba880d11122ebc977873704ee1ada444cd891736018c08a8b95010e09dc0ec8e990fbe3cc43ba8f15005e40d45d386371d9a2e84444825116564b2c134801317322e7c57a842f088e3aa2766cd89173618dc0318115172a021c13b81d90eea3c5408c8117003629541a98b1d04a23c7c3818b9d04164b2c5cc8b9f0c064a2c8764e9989da13a45d3924f1751380e38b8119022e295430487029b13046408b8a5506c21c0c3048d849afb1dd4534c7cb1fa1191e31f86470e051e0e5d590df01f60b3e9828b9684ef35f45d98277174e0b3c05c8105004e004452a831d1b1218bc3618b2f1762046429f8b930be62ebc7fc8cfb0f062ea43f2868b26262e742298a691755362616782c51b0b00b412c4d7d859e0b1401686ad05b20b4c5d18b9d1afa0964833869f07620a5a6bec2d3173a1a3416c8ba30d5a09dc16782c5005a0d74324825884ef35f413b8ba29afb0b3c01782d925a62eca13bc2cf06b60d245c98d7d04ee2bd26bed2f9059d05260a48ecd2449321622a909915e931ce67d8b92978f0964597c63d23ed0b3e5cd82cf173a0b245cf82d517460b5c5d98a5507820c745cb83bd0d1247941af92e894d336141678b9a94432eb40ba817117420efc5cb48d5802205320fac4e30a0a2ea464281f507b229a2467c1d51ef9224e31982d704da092c3d087fd0f9e4c02443d2eb25fe035a432c2d70ada18dc8a6482980c2018c9638b928f87138c16c87de8edb099490e471b974e1c6c3188bb08e372e9c1eb84df088e10bc79887f70e362e42368cba5174e0f5c26f80650126111c2d8801109f61b445d9876d172e1f0c03380f925d63e4c7cb82df17362e745d1863703a64aa497347c38a0a121a3b6cba709be111c2d8801108ae03f457a8f93173618dc16b874504d24b62368c4fb0a0a004417092eb090d19ee96b8bb083eb16c42828ba9190a137428741078a020044170887925d503a61708f42819b0b4c14340b581f60202039c011058a0b349758b9e802301cc57a8011088e1b42039c01100e62eac03dc46b176100460398bab002213845d7807b110e2bd203dc0731756004426e8ba901d22e9c03d8bad08f23b0a03dc073175600442708baf03e62e4c0f4815b172d00460398bab0b621f0c03d8b970eda2bd405a8ba303e22e4c0088073175616c40748ba7020e2e6c0e680c102b62eb423c877325662e644328b9e816b1db457a807b172e03a45d380d3018202d45c980cd175a07cc0fa8bae816b03a45d3867b25e100460398bab0b6203a45d381071736034c0458087016a2ea45ca83e503d607b40f78b9317462ebc0088569087a11e45d6476d80f62e5c3b68087172a07ac15c476d80e62eac2d887c3020e2e6c0e68bb104da224c3b6407b80e62eac2d887c3020e2e6c0e6807b03c6079c57a8b951746021c16a850d0ed916c607380eb0b611f0e31780e9174e01cc5d587c315ea115c5cb882908e611e45d28bad0bfa03a45d3924f00e62eac5d48c8507b229a4287482981d22e9c06980c1178e10fa3e1c62f01d22e9c0838b9b039a034c41487c3087e21ec1ee8ba9174a022c01e850d0ee120a6083889317351f0e41480e9174e041c5cd81cd08e22ec45d2826d120a00f45d9877103f3022404587c3173903a60838b9b01d22e4c0f88ba305aa01cc5d581e5172e03ac0fc8af508aa137c46a87450a1b09b45d841f983f21b42218c449203107e60398bab09be03a45c981eb172a021c0e681071736018c0f28b9701d607c45d182d50fbe3cc40f98baf01a603442238f7d0d9225e45d68567086631cc31786c7176507d60fc850d176503a60398bab09be041c5cd8063039a03a45d68431172e03ac467856d175e07d40f78ba3172a0b5404387df1e62055c57a86d112f3111c23f8bb11fc62e92467c073175610c45cb80eb09be041c5cd8063039a03040ab8af5119e2e8c0f68b95010e23544bc87df1e6210cc223808092f323540398bab08622e5c4678ba303ea2ebc2fd84df01d6055c57a80e9175a041c5cd82d7059e0b245d98b9d173e25e4223847f08662e9479887f70a1e1a2c642497988622e5c0ab92b315e92356083908f1735233e0398bab08622e5c26f80eb020e2e6c16a908f002110c60398bab09be041c5cd807b03c607a40f38af5172a2ebc5d180e70ada20fa074c0731756137c0838b9b0ad6056c5cb807b03c6079c57a8b951746039c41f4073820e2e6c0398af5176203a45cf901d00e62bd422b8b97119e2eb4218815b172510c60748b9f00e62bd42188bb1020e2e6c06081f11f622e8c5cc8eb105aa082c00f8a210495233e0748b9f00e62bd424092b288631e843f28979176201cc57a81071736111c240847708fa2eb45d38ba50c6a2cbc2b3856b11aa2eba074cbb100e62bd422b8b97020e2e6c0e68267059203a44bc8447090211dc23e8bad174e2e9431a83d72492233c27587a1175e1f940f984310ad6) (ReplayFast.packedGroup 6 0x2ecc0ef808b0b621ddc3be87fd0ad22eb428b8441088e11c45d28bb10d962d6228bc35f09fe2ebc02e8b9309b6077c2798bab0b62041413b84f91752022c3be80610eee1ff43ba880d0a022ecc062801b0c5e10e403e8af5176211ac36585150bae1ad21afc02f06be10f20bdc17b17490eae132876d000b0014124435f80ba2e4c1af81df0d6e2eba1afc35f1746111c02e8b9304ee00bc1d5844515ea18bc871815702ba11d45cb8ba117562ec42d892e50a1a0d245cd435f888e01745c98277005e0774222862f07562bd4871815720fa11d45cb8ba517562ec4972803d0b620d7c2868b9f17361b4c13f86450ee21b8442a450d84da40f478f43ab88ae4bca1afc05d1726018413b802f07560b7416f82db17362e8c5ce81dd01120d7c3ef85b1175610f423a8477257112563bf8b1c875701745c98021004e0044443435f9e7a3fb458e428995ea05ee8348bb080e329a43c6405d805e01745d98e030faa05ec02e8bb305d62e6c03882e7173a083c13b801b01860b845cf80b1211e092a058c265253d01c60bd805d17660bac5cd8115172a0bb45d182e7173a0e0410782771ed501760bd8289173e0b6c16e8b9d17360d7c3cc805d0c5e149c873850d15e901761af879902f60a245cf82dd1736018c08a8b9505b62e7410780b1010e09dc74c8f5907562e9c02e90e700e22bd21d5c17b01aa00bc222435f822a2e540bd8289173e0b7c5d182db173a0e0416e8b9b041e09dc7a1428982f6035408c8117005e29541448b9b06be2e9c323844486bf041408a8b9502f60a245cd82e917460b8c5ce83810162179c043827706be2bd402f84ed01761e2c0c185a30f92113c178834f07563c3439b8bab07a23a6c5d7444f84fe2ec21afc17b018640a2144d2cb0bce02c40bd8115172a021c13b8289175e13bc2278af525de115c5cb80630bce1dd43d891bd173a0b941af8ba2889f02c408a8b95010e09dc2278ba70c6e3c7a227c0b102f60354008844f088e4052227c90517610a262f38277005e006c016828909c613b42748e9917562e9c5d4862f2012488c7498447174a2bd45d886cd20d231dc3ae87b110160be433c82991f190a26058828886bf4c3442242898bce4b0c5d840b182f603540618115172a046413b8021004e02c405b81db039e07645d78b9717463af422b8c2305d22ecc57a8b9f173609940fe8ba716ce4b14223844f17562e948ec84b320fe2f3a0fec0111fb62ec20bdc02f0042009c0088d891736125406b80d9121605ec5d9828917520d7c5d381fd172e03fc3578b9f0a2e10f422390f91761145e01380210022125406b81fd172e437c0bd8bb30d5e2e7c36784e301b236245cd8115172a021c44492c083fb0d7c5d3817b1766009c0108011092a035c01781fd09de138c5d78bab2012145c2908d1e911305ec5d98d8925de2e6a0fec115172a073c6c48b9b02f62ecc9778d891736018c08a8b95010e09dc01380210022125406b80d90eea20341af8ba702f62ecc0fe8ba30d6239645d8435f82f62ecc48580270042004424a80d701b236245cd8115172a09dc31b84ed06be2e5c0e78ecc86bf036422b90df25aa2d9c57a428985122e9c0bd8bb309d2242c01380210022125406b80d91b122e6c08a8b9504ee00bc222862f19ea4c0a144c17b176636245cd86371ef905ee48580270042004424a80d701b207f45d18d891736018c08a8b95010e046408b8277005e29547f18ba920220d7c44487030d122e741078f9b0f323cf479a87e90fbe0a240bd8a2086bf07f41af8ba2a023295408b811903fa2e8c7f18ba90c5e413c7be8ba69fc71a1c1af87029efb242c01380210022125406b80d91b122e6c08a8b9504ee139476681cf172e115c86f92d50e8a2bd2766c0871e3d33d604381db1e3d28863048ecc9217009c24a8d89173621065958bb0892b12540fe8ba31b122e6c08a81190b6217945d584f509e217044208b950b622eac2788ba909ea2ebc2d284f3176619345cd85b1175613cc5d38637121521061a58ba104d62ec224ac4db03fa2e8c6c48b9b022a2e5413b849503b6073c5d78b970a0613fc27a845717662e9c5d58af50c6e4b543a2826906962e8224ac4db1b122e6c0318115172a021c13b87750eee20343f7874d1766125427c84f1174e2eac67a8bb08a0f12ec39a4495822a2e54043827709b636245cd80630eee1fbc3a681fd17462ea45d984db010e09dc03187770fde1f7c7988775101a2dfc24a85a5175e13fc27a8ba7175618dc1ed86b1085e141c249449589b600bc00d8497092a0f6c1ec84a7174e2e94210847308e2288457a474d89b6140428184fd174e2ebc4208ba883fb36245cd8063022a2e54043827703b207f42f2874d09b6140428184fd0eee2e9c5d78ba90fde21062d288408e9b07f42f28115172a07646c48b9b010e046408b8277004e004452a874d0c5e413c5d38bb116563df45ce85f10d162ebc5d484eb0b4a4b227bec277041e0e042938f6b8f323d0e79a828896570044133826d173e4bac57a474d83fa179408a8b951b122e6c017888916561d345d44b2b805e07f459592cf174e179408a8b95010e09dc0ec8d891736018c44487770fde0f6c0088f2f90c6125a595c1fd0bca04545ca808704ee07646c48b9b00c600bc44487770fde2ebc5958ba90b4a3b3624b83db0fa9))) (q (q (ReplayFast.packedGroup 6 0x11247f0443588ae2e5c26f8503175e42642fd867a87572e9c5cd82c90b62136c91b8bb30a062ebc64283ab211e49221d5c1df03062e4a1afcb9f0da6179c12c821104322e645ce82730f590d760ef81e1261109de1ae8baf09c216c48878b99007609dc28084f917662ea45d8846b04f21b2c03b8c650ebe2e943fe83dd0a2a17d45d68471088109de13b801122810d7600884ff06ba0b7413b914086bb13fc5cf844506ba2eb423485b100620f541ee83e5174a2ea426e91d717661b3c5ad435d89fe2d8c03d8ba5088a493c01e802b17522ec415c8b9f04fe1b4c63242b980223e4c13bc0fd172e05be0b78ba1069e0ae2128c2c91e763cf41d542479ece2e8a0fccaf5028e060e01088d4828f038c5cb85e7173e2e4c0ae92d881d3004406c85b1175621e42f38b9f01d22ecc41880d7174e13c405d83db175102ee22d90c881630044035875d0f6221e406b8f9305d62e7c5d985e704fe086a038c1d52205017608080e880430d7c5d38071172a008427584e5175e2e245d44021828e2e6c05d8baf06be2e9c00880210bce060c5cf80d505c20b6c2f58bb3173a18dc58e8c9506b900861af8ba700ba2e4c0a38b9b01762ebc0108027016207440ee8b971746115c2aa8af5176607e48378bab258a0f045cf41f981aa306a058c35f174e051c5cd80bb175e02c41238bb303f2140c8478277028e2e6c01388411e3d091e0588147173602ec5d78071172a0d7c5d3805d1726018413b80210c6e091c3ef8f1f1e623cf49658251173e004c1058fab085e2e645d584551f622bd2123c0bb175e01c45ca8021004e00440458ba909f616d46ab80d6816302ec5d78071172a004406a80b1011621245d440b1848e2e7c0618147173601745c9806104ee006c3ef8f3d086a2ecc1738b9d01623e6a21ac35f174e09dc31b92cb049d091e0a38b9b06be2e9c02e8b9300c209dc17082db17662e7431b8089048e2c720a3c0bb175e051c1718b9d011209dc16e8b9f0bce01745c9806105d22e8c0ee87770fde0d7406a80110be50d760388b9506be2e9c2d185b5171e2ea20a3c0bb175e00440a38bb30a0617c20a3c14706ba0d7c5d3805d172604142d68af508aa361431784330fc23b2c8a38ba302ba4b720a3c35d01762ebc0388b9506be2e9c02e8b9304ee00b40a385e5176616b457a8157172e12545d4843519c117960388b95023a046c0168a55178d16b61af8ba700ba00b45d887511ab62e7a2aac5031835125627d8eb886bb02ec5d7805d172600840138011175641bc27a8b9701ae03ec98241838042009c00880d90b62035c27a8baa817702ec5cd818305d201745c981df06be2e9c2b68071172a047408d8277020a295424a877d0112022c5ce8ba90d1a0d743814495805a12520c1c0bb173600b40c185e7173e0b7424ac555086b18bc12c418397460d7c5d3810500ba2e4c0ef856d04ee1df40fc8bb30e6e219a05dc0bb173e0d7c5d38183176618dc21a805d1726077c2b68277020a15548c6877c886b0d7c5d3805d1726041416d8b9d092a3fe20c1c0bb173e01745c981df06be2e9c2b68277020a0b842f281f90ef902ee02e8b9303be0d7c5d3806104ee006c2f3818315ea115c5cb80bb176607e43bb815b0fca2eb44bc807e8177179c02e8b9303be0d7c5d3856d04ee18dc96580ba8307179c02e8b9303be0d7c5d3856d04ee099484780bba112491c21a4071830601c405d805d02ee48041af8ba70b5a13945d4918f0c9d16b604380bb173601745c981d703062e7c2f380710c5e09dc9658f1e83071dd45d9805d17260084013801105c217944438775176601745c981d7010e0d7c5d3806104ee136c27e850309ee1ddc5d48baf17561f941ed856d190a10b2038cb9f00e20d7c5d3805d1726008401380110d6e2e8c3a684db09be16b40c180d68e9b2e7c35b8ba30bce1dd45d9805d1726075c043835f174e09dc08280110efa15b45d78ff325c23f1a35bc0710bce1dd45d980bb173601745c981d7010e0d7c5d3806104ee00443bf8f59107e1adc3f4856d173a2ebc3a6868b17520f6c797477f86be2e9c02e8b930042009c008877e8307437c16740718bce1dd45d9805d1726075c1af8ba7020a004417682e717462e741c080710d6e060c27585a31e822eba3bac78d173e179c3ba478d8f1a03541af8ba701762e6c02e8b9303ae041400882db05be2e745d1820f0702219441c8baf0f321e1c43181828f1b0d7c5d380bb173618dc2aa877586be2e9c276805d1726075c13b808700c21ddc3f287751e2a02ec5cd86371e3e0944965801304162e7c2178b99088e01d47548af48aab0d7c5d3805d172604140108027002203642d880d7175613d42788baf19f62ea205dc02d01761e342f38555173d1e360bb878d0faa0b8c1748b9d0d6e2e8a3eac0bb1b091e361af8ba700ba0084013801109b613b42758bb3175e0bac06b831d023e14fc6ab46b780ba2e4c04381d704ee01846be40bb82ee0d7c5d3805d1726008401380110d6e0bac05d877f89b6137c3c180d6817701741af81770d6e0bac2f2863d1726075c0438ba700c209dc082802f00360084013801114aa02ec7658ff9175e140c2f9853f23d51ade9008d750c921bf408f467989e62eaa28bc3bf25f50d7e02e8b9300c209dc082802f06be136c27f84f909e614045d78ba91756) (ReplayFast.packedGroup 6 0x2ec443c80670022099c12580d709ee0eac5d5424b9762099c03c8ba70c6a01cc5d98457172e0b9c1768b9d1746149c76b884483eb01e45d38bb101062e6c31a8073176621e40338021002202d45cf86d304ce2eac27b8e9701ae2e94173844d173a4154083cbad1d5e03360a68b92816b01e45d3807317662ec443c8457172e019c008805d05c219ec5d580d7175216c426f84530a060f6c5d7842f0bf63cc43fb850f21ca027e0278eb0810701cc5d98457172e0bac88991d722164c2c5ce801d17323ac40448079174e01945d880d901f203ec5cf8bab058e0a6c13984df1e7101e60398bb300f2020c05a8b99013e2e6c46891d6813f2ec40398bb3020e2e7c03c80fb17561b4c04f40b581062ec40398bb3020e2e7c03c80fb17561b4c061910b1736027e1648267013e1fec3d8874c813f020c5d880731766041c5cf807901f62eac36985e7013e4b3a041cbb100e62ecc0838b9f00f203ec5d586d30bce21e403380210c5e19145cd82c904ce020c3d787b31e7a1ff4125820904162e640268033013f0f741f28ba51752117c5ac408380e62ecc0838b9f176219145cd8267059201e407d8bab0da61d3203cc0731766041c5cf8501176221e422b8b9700ce004406b82c505d60b9c1768b9b173a2e8c133820f00f218bc1258f3d0f5e0bdc4228b990da63fec3b9407988ae2e5c0398bb305da2e8c0e982e7173a02240838b9f17620bac5cd826700c60b142f3807917561b4c42287ab102213745d483e5259d01ce5d8887900ce0084039862f0c6618c45cd8ba700f22eac2d884e30d96027c5cc804d0422442c01980c307aa0f741f28083174a2ea42238b5a813f2ec40398631174e18cc5cd862f013e030c4688258813f2ec4039862f0c622e9c03c8bab0d96138c2d886331736444c5ce82d310f2115c5cb80110106111c2398479174a2eb42fe851503ea1fec27c87b11f262e7c139829b05f1020e03e90c717c901e607d924a80e72ec4041807317563a5c82a8bad00f22e6c04f8b9904c225ca04fc0731756020c5d384ed17623a5c5d2844d07ae10bc3f18f15013e01e45cd80fb00ce00447c28b9f016a2e748738526816b3e5c16d82a50a320c3203cc07910d6027c0418ba709da2ec40398bab1d2e2e9422683d7085e1f9407d806510f2115c5cb801122262e74169930b0eee179c5cf8f9305ba443c28c8259016a0e54186407981061ab443c80670042193403c804d042200cc30587170c9101e635680830c9a027c5d384ed176201cc5d58e97174a11341eb842f1e6203ec0328457172e019c0088b9922f202d403c9227173e14642f386cd04e6215498582cd0fbd02d65d8807317563a5c9568b99013e020c5d384ed174a11341eb842f0fba3cd407d887900222e74469820d1f260b7428c830d0532033204fc073016a2eaa039c083174e2ec46ad8b9f256601cc5d68083174e2ec46ad8b9f08a61b2c2d88457172e11fc5d285ad0e363cc45d787f70da20cb2039c09f10d6020c5d38bb108a61b2c2d884ed00ca21e422b8b9717da1fdc3fe8f31085e10cc1ed856717522ebc2f984fb00e61dda04fc083174e2ec46ad8b9f01f2114c36585b109da1ab443c8457172e00443268f93013e0f9c5d2847f175a2fb43fb8f31085e10cc1ed856711ba2ea21f3c083174e1ab4326809f176221e40088d5b173e03e47c984530d9616c422b8b970b5a1c6c7988baf0fee13ec196cb591751027e5d88d5b25d9020e5d8809f018a13cc27c8bab17520cb45cf83e708723aa40418ba509a243948bc92ad08be26421f3c09f176213cc5d586cb08ae2e5c27f8baf0bf6289404f84f30d32417a196c09f09f22ea40458457172e13fc5d781d509e62eac2fd8bb10d9616c426d80c50d5a0bc416686e1065a248442984390a26020c872432d85e213cc5d580c501aa2ec4133827317362e641af84390ee5027e5d8887900ce008452a809f0b662e7c133827304fa2e6c5cc8ba1009a084401983dd07ce0fa46aa832d0c8e48a22d9c09f10f2004407c8f9321ce2e6a04fc8790022027c5cd85b3173e03e47c945b3813e2e6c22b8b970b662ebc35a8ba303a61dd45d584e30ea11dd607d847701011d465d886cd05e21ab45d586e110aa214c78646b597621b3417886ad10f2115c5cb82e91f522eac370930b1052138c35a45b397621b34178887900e61ab422b8b9700ce004427781d50b662e8c17480d701f620a45d586e10d6b215478645b389de1cdc42286b50fce1eaa04fcbb110f201cc22b8b97013e2ebc0ea85b317461d445cf85e70d9a1dd44224751813e2ebc2d98ba30e6e115c5cb81d509de21e40398067002203e47cb8b9d0a4e46f43d085b10f9e2eac35a84770d9214aa2d9c4ef176221e422b8b97002216cc5cf82df25d5027e5d8887900e6115c5cb80110ea202dc0e981cf17462e5472c809e8ea32ec443c80730ea22e7c2f386cd0e9a1dd6031887900ce00843d787ab1e7a421c125915b175208245cc83e5009a00ca3a8c87900e6019c00880f91f2e4bac5ce82df1746149c3ce87c90f321fa407c802100221e6c1d48b9506fe3c042d185b5175213a496684968e9b179c17d46b78592137c229863525ae1fdc7988f3d202519ee27e82e125d517ce5cb801103aa073c5d7884b1729179622b8b97004217ec7b18bae80ff013403f45ad89be)) (q (ReplayFast.packedGroup 6 0x2e6c223825081d300f423090a4816b02c40418ba700da000c0398b9b0592003c57a82650bce017c00884f3016a2ec443c80d705ce2e7404480e90fbe46f479d862f20d217b45d240e9816a020c5d3806d09e6004443c80d705da2e8c0ec9241172902d65d880b517522ecc0418ba709e602c4001807317360b240078af504ca179c02f80111fb603a484387ab043503a65d184f30022078498140b581062e9c92780730022020c5d3806d1e46000c1788bb3016a0bbc38b87a2816b020c5d384f30162003c57a800300e62e6c13281fc8163003c57a818321c6136c0418ba700da00448218bb301622ebc27084e717562ea423a8f2310f61b0429540b183062e4c0418ba7001e4adc16740838042004404180b70161020e0078af50006179c0398b9b059209948478083176102c60a6800300e62e6c164800f15ea09942f38b9302ba2e8405a862f1762020c79584eb17522ebc16780b117563a6c24a85ab078a072474e40b5800601cc5cd82c9001e2bd413285e7016a2ecc31b84ed10d63c7a05ac0b11756000c0398b9b0592003c57a8265176213dc31a8f2b17521a2c5ce85271e361d5c83490e3174a11ec41a40b1800601cc5cd82c9001e2bd413285e708aa137c8478744800b017c3ef87711e7a001203cc75b20d101ce03982e3173a0bac5d980030bce003c57a8bb104fe1b3403c87ad173101e6001807305d62ecc5d8800f15ea09fc03585e700420844058922b174a41a403c875c81630844001800f15ea01cc17182eb01aa03240358021016241a45d2805b00660f8c34b40738006003c57a8073174e113c05a407380e62eac035801109e621e406b40b5801e2bd497b8073175601ac5d880030bce003c57a801110f2035c27b8bb3232a01e63d8821a80e701ac00182f100222ec443c80d706be003c57a8bb108d6000c369827f0a0a0bc40398ba70c8a10e437088ee80e7000c6ad86c31765000e5cf8003176101a616d930e804711548524003801e2bd40088879000618bc03c8023173601ac15c910f173201a45d3863117660174074406985ba003c57a82770cf1008e0018879002218cc31a8bb3174e0b8415e4003801e2bd4001806b173609b4428800300da01ac0348b410e2e008c1b44035849a00ec78b402380d22e4c007807315e9000e0078af5000609b41408b9b174205bc448400380062ecc43c800f15ea004405a80351736193416b80231f2e035c5ce81f905be02242938ba31e7a041c0c18b9321c60774821850c820f003c57a846508da2e945d68b63208635645d74035816a000c5d9887900223e4c26d8035174e35d40838bab09e213d467f8ba9175e003c57a83db01761f843e4808b08b60d743a5814706b6091a083c00f15ea116c43c802114aa16c40838b9904221c5c8688ba50b5a00f43f2875f214900d626d802109fe10ec21c8baf041600d412a8ec68417003c57a82dd10f200444188bab08d61b2c2d890a50eba1d7c40587fd0cfa145438c85f50b3e2eb205ac879001e2bd400880b517360ae416e910f1732082c0838ba7106209dc5d5420b801e07e20fac21d04b1041e0078af500762f445d484f101d317e45d540b580062ecc0078af500220b5c0118f97173a07e42938f1b0eae02d45d384ed010502d60078af50f02003c57a8077007a060c5d290e307ba11c421f402385ae21e40078af50022035426d802301062e9c41884ff09f22eac5d78ba90d9611ac95e889303b607841078b9517462e741c390ed04162e62041c45b0e89008e0078af501d21f8c78a824e800721e40078af5002201741708bab01ae16c426d850109fa2e9c5d48f870fc63c54001807917a200ec5cc910f00462e6a03cc00f15ea09b413c8b9b221e2e62001c01110f201745d5800f15ea13f45d48501174e3e1c3f2875f0fc63c542818baf09b611ac2d880231736190c001807712124b7c5c98ba100e70f2497d4003801e2bd40108a55000600f401d8ba517320844868835918e5008e0078b4915e9003e041862f001e008c05a8b9e8047003c041862f00f22e9c0398bb3176221e403380210022008c5d584f71d2e035c5d282eb05ce11345cd8b9d20aa099c0834023801e020c3178079174e01cc5d98bb110f2019c00884df08a61b4c12582eb01ae13f421a8ba90fee0f6c954400f810618bc03c8ba700e62ecc5d8887900ce008452a80f901f62e7c5d584df08a607d45cd8643001e09cc13e8b9917420134108834500662cbc86883d507d62e942178ba91e624b42007c1f517362ec407c8b9f01f62eac3698079174e114c26f8457172e003c5c985e525ae1fec3d88845260d003e0fa8b9b176203e45cf80fb17561b4c03c8ba708a6137c06c80830c5e019422b8b9700ce00840e882d325ae1fdc3fd87f31e621ec421785ad0866211400783db174a2e8c4088ba9009e008c5f842d381f62eac0628457172e00442fd930283eb01e45d38bb101f62eac22984df01f22e7c06c80c50186020c317887908ae2e5c59582c905a61ada041c079174e2ec443c8457172e020c5cd863503ea030c06280d901f203ec5958b9f17561adc16484df08a60b4e2f291af249107d603c8ba71762020c5cd863500e62ecc43c8457172e019c00881f504962e7c02e82e10cf62eac06b8ba909be114c28183db175e10bc7528b9084972e6c03c80731766) (ReplayFast.packedGroup 6 0x1cf448a4199833216fa3f3c73d141d1f864e88a1c8c1703fc30546b583c21ad23eac39f22c11f062718fa48f671a643e047af873e389a0bec1d902f90bc613282f08f5b13948d4475388ea1d4a3d5c4a9104117e608085f88863137c21847a3855a3be2066c3a1019919ee049867a8f430c1c7e2479d806e310a3ccc4f1216d070635281c08f1f170c84a43ab836a0eaa1f1c1a907c51e3634d90268f071a64937419b83d6066a3c0c0f525251dfe01590e88ef30194820432187320c823bac39d24111dce19188d885e30bc46ec476d81ca365a3b3c15523f107061ce81c08933171424c475b8636445a335c66b1e7d1d4e2798f788ea326744d485d713491d36761903109a91d2e11f8243042649da3a2c46f200d1c8e02b8efa8e3704e409e805921751b5615980728da3139c25485fb1136470c76746c1853a49a235fc057006604e486b8245081648d235bc10d23e51ad616c8f6688d3113462e445d83c21cdc89144518d7e10e458c41fd83fa2e1422c845108962dc20fec1fd08d2118c22e8b7a88d3393c2348b6c83fb07f472846978d4a4a1a33ec30b0d424a3a289c6a5060e144c0e04679891a3fbc245461b874a4a92305c4f700f507f60fe8e6c84170e7410545f989ee3f2a2f9c603002e17b6207919c8bcf16344ed458b90c2162c4cc857f13a50ba6841885683eb0d9c1b482e903e917966a38cc702ae2d422d9c39b06fa0ce437d87228b631a6c31643fb80860fec92b809a8a5b20543db929b0c310b8e03282e28a2f3bb40104513847e090c3528f6084d739f4806425d84d60972286c7191459140e36a87348a0309e423286151045109e37f831d063644dc8ce430f861e46aa053c60301d21a9c316842700a60ab40534199832606640f785b8892b2dc42558b6e88af2eec678445381c200dc83b8f86889f0074016813a883300b401890cd0832108a21fc1310256228221dc33521ad10d674f8485085f13c4252441789ce43621f5c69f1ca50fa61888de523690f9e1ce86a524f10f8e08781e303290eae07880a980a202a21afc661122d0d763a089c6865b0a0c4af898682f71cbc399817b215e0cfa17cc53f0a7a3a4217bc70b23aa1c0a13ac9d1145d09ae583826b04e90976583827504d209745a64273845209cc19542ef8c2203a2171cc5d09da1d4a16fc02d0036090216ec7a31a350b5e84b862885831a7c148839705810b4e34c8b8100b6409a167cd7b04da2d2a15ec6a5060e1b8a15cc6bd202d0a2620b886885031ae48314277873648b402b922e84e7449430d4251949e0e22125c0cf049616342c889d2849f024c27d90f0849b05cc653424b819e280c067858713b109264fc85d71425091e0f1917e843b1ccc1e6421b86322852055ce490156086c60f816b1651086e0af81551629083e068825884170c1c1e541fd970a11845be41f980d601b20c1cb33167d05ee205841b0ab644e20b7c3a1062e04ac854416d881a30d20b4c3a32121051e74b8fb10dc5041e40b8a2282071a7c148869481d3127c81540cd846a04dc19f40a7814e03d429640bf81ea029a05ac3990e124122058c6ff0dee0d92055c16902c205d40b6408389c20784408407b85da43d2039c0f300a602ac747884280430e7c1e7400789c2038425585a502fe1e3c3c587ef0ece1244003809a801f07b4700400d81d640ca005c39b245d001636384fd0d29000e25c80ac8003060c5c9800f15ea4bec001800f15ea03f45cf800105962e8c16492f9173500060c18b930006003c57a92fd000202c42828003001e4b9408140018002003c57a81831726057428b8ba08003060c5c98ba30006003c57a8005173601cc05a8ba5010600840448b9d0432022c5d48003017e48ac5cc8087172a002c0008183172603140078af50a0a00345cf810321c601ec3ab877920fa2e9c7fc8495175d01ee0078af504e2000c06c807b00ed02d60c18b930006003c57a80b525fa2e7a05ac1831726000c0078af50106000c06c800f15ea02d43ae87b1176209fc36982fa816b003c144407383062e4c0ee800301b2003c57a805f10221d5c058800d00e605ec5cf40b183062e4c3c180028107437c97d407383062e4c0ee800f15ea000c06c80bf017a008452a800d173e05745d0834506a201b45cc803b04e201ec3b8406d84224342006c003001e2bd40c192fd172500160c18b931746077400180d9018a003c57a90e302ae2e5c86f80fd173e09940748ba520fa2e9c22a80050002003481c876c802318bc2194003804200440418ba70162000c27f8baf03be0332001c0b1016a2eac0418ba700da01cc5cd8003001e2bd40088183172607740eb81df17462e545d790d5011e3af45ce8bb30d9e3222058c0b5175602c4001807317360b240078af504ca179c0838ba501d300f423080e90ee21d5c0068f1b0491041e0a38b9d012202c40418ba700da000c0398b9b0592003c57a82650bce017c00883dd020e1f7c0458ba909f2035c1738bb302de18bc81e84471d8505be0398b9b25de21aa083c083174e041c21e800f15ea017c00185e700e62e6c1648083174e13e45d4826509fe2ebc88187ab016a2eac2808fe51765051e05a8bab0162020c5d3800300e62e6c164800f15ea09942f3805f011246f43ef862f1e7603a45d283dd020e45547868bb2820f003c57a800300e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6947d6411d869204145fa8173165e047429f83910a82074413e8201147a32745e18d05000e344a13ecbb719ba336464c8361183908062fe820102ce30aa100c2cb17221fec3fc87cb0f260eb41008c17132d07466528cad196632bc65a8c970596019460c8567104505ce1088b1902e505260268211082205ca0a3c04d1d62030c885887900ce084440b8671028e18040b94147809a3ac4061910b088e11cc23f815900ce084443c88171f621c5c33881d706622fd40368105018a030478c8fb30c921c0c450853b023a14fc14083791aae051c0a281d124fa077c691414788fe01347588d570e4a3c643178fb108e6111c0a48147049638347088cfb1c25052651e81491461051e3698f190386013475881470cfa230a0a3c47f0da61c943118f190386051c45c88bf112a228c2e9827d1c710de623f8159009a3ac40618067042221e440b910b0e2e2fd4239806d066219c43248703023a14fc74b8fcf009a3ac4061910b06923ecc78c8bc903860de20a4c15502910de635c8d571aa62314447867311850a060e1910b1d2e0844026824305d63eec1bc8349094e2f242f58d5305022314339888e8ce3013475880c322161c5c43c8bf500ce01b41d3c60902210cc60a28067009a084443c88171d62030c885871717ea0e9c1b3806d06620444300927a8663019c026821117ea11cc0ac88791d62030c8858717102e3e44198916700da041423f81dd0c5e3c647d88fb31d2e111c0eb8835115a047429f8d570ce228c4459814f02aa3582459c001186631e40038c7e8ce307743388001010a22ca338c1550ce223446078cfb182123460a78d211ace001c6b648b383ba01840a48e070a16318a0a4c56b02b60522456c87917ea4afa0a4c149187d20d60268eb10186442c0eb8fb11f6611fc23984e309be20d44508d65029e320a41ac4dd09be31e473281671abd0cc60268eb1074e030c885871710f22fd40338211102e01b4239847f1f623c640a286430c7a04441b388350c464abc59b8331165e047429f840f0a763ecc78c81c30b9e1cd241ac04d1159205e18e8311226e090a321c71717ea08446ba8b190c920d9c0368fb504861bf419a92770662157c15f86ab1f7515be2ba8585120515063698c990da6337460e8ca5176e33641b0c19f000d0bae1088fb504860e8419d41d790f211fc74b8fb305d60d641b0814f03ad0d86686816719610d66026871717ea0844033834f06b201b408c8c311f6a264c12142eb9f663ec474b8c4105d6496c61342eb82b6322a0ebc1551ad105ce005824282b311fc74b804d02b205cc6468e851d66059c6b5417383ae056423f804d04223ec41b082eb0a823ed4121817305563ecc77f834f185a34540b38cb68a830d84175821123ae18f431786431f6222cc223847308fe05640eb883509be01345fa8067080a188c20788d10122205c03583510a8230b46848cdf193e15bc07687dd0ec6234c5e282ad23f9234e01f81a321b52346468804d017a3ac2468c623080a0d8410891d70c7a3ec4459847308fe05640eb8835009a2fd40338817226e4aec20291d70c7a18bc17584df00ca111c6848cdf19aa01ac1a8808b0ade03b41638c9f1e621f7c0e68f411a3122ce450836184220134459836091430f7c026806704222fc4049847317ea475c17586431fa622842079167115b05cc7da4835809a39cc6408eb302ce358a3bec4e30d9e14521b0d25304b1075e0eb815908fe3ecc62281551add0d46202808f226e04748f541d788fe05644564173a2161c5c0268bf50422019c121831107423ac478c80bd057e3e4459786ab1d1a10920acc47f03ae05cc1b08027005e044c0268bf50422019c0ac815b1d6238ec06190790f4a442c1a886a910690d860268eb1009a2fd41088067017a030c3be88d082e701345fa806702e62094086835906c202f40364173809a2fd4108806702e6495483c8f8b22160d441a28601017a0444036417383ae11fc0b9477d8e2e442a0b9cd1502e633920ebc4731e06358c74b8d6b09be11fc6b7804d17ea08440338fb11d623c646a680bd018603645eb910b010a1c5c4688105063a04340878113196e3494597856b03ae35cc166877c91a3434489b832f048522ce239871722a522b60a7815b192122ae1ce83d2906b46dc30088349153132c83d48a5820613f484648a393ae15da1c8c39103ae07440ee8d1c87230e440e781d919510e4664d8c9684a309441c8406b80d600cc12c853f1861228627e91d722a214fc597489381222d92448c0871f1d01c626e80eb00e23f5242ec0e504fe217483448898182034c295488793fa288a435c5d50ba6268a434c7091fd5219e033804b2509089e3b988e3044e08a449848658002317c14e8c6290c7138c760458793e6161c517434d9fa60d32430cbe91b6e0a746d8485783e207941e648558386457c0cd408981120b1c3ef457b8b2615ec4d647ad8f5a3e6491248318d5220c41ca913690a7164c4d0858f140521462b3856919cd212e87986fd18f50a0645588c3050222b2424c40f0f19211600c926a908313f4252483f82b62c22418c8310c4920e645288b30246258a41ac1110e4520c684b82390c5920a64a988a9025225fa411c0870b4a139c8d3417d834605f2092c8a3024a048c4b048178dfe0c748c142d185aa0b446d747ef9256) (q (ReplayFast.packedGroup 6 0x3862033c47300ce45b224cd2cf0db510267d082be87d348b4005812f0f250f868cd835590f2485415e860b04150d1624c85f0842b085439c865f13710856083865122ee016c30087170d4221e410a91fb22b209544b84215881219448bb805b0e2e1a843838879083e0f8477183dd22da30c41f48355068a082c10a44098ca245dc02d86010e2e1c1c43c840922b209540198111001608f44cec2bd073a130489445818b023f644ea48fd80ce122247dc58511f627a232ac6550cda24442c288fc933700c400f82409333444c88582ba932f13dc36b852106620f3a47dc66111f524964928998921f265c4874887910e28424ccc91f0cc228d2492c6550cda24924cbc661143d19d62528031052d19c610183cc8cd719ac33a866b0ce124b61888377245a49341b245bfa45a09dc12041998a6e170c0cc810f0b7d0da64968368932b21e43e2922101ad0d463a08350932303048c54513873a144a4bcc6990d721b6a4b9c71706ca0d9c12b814b2285041e39c8741020d25c6384878711a1254e28c852101ad23e62dc872b0e0523de47b857911f124f639486e28eff007c3bf448b89163db4758492d86220d2c0a6810d067521464968850921704dc485492d9b06157a491c72f0db9179e2c085e68b2316042c88a0492430c641d88edb10b5246e1bb923c8b5316a47a5490b825e00ca1b6cb8306d9242612a91da920b1cfc7ab4903821a0da247ac3b901ad23c61cb92128f6b043c09d46c58d8a26fa299c5330f6a3d2a362c7391ea1177e3a885d50bbe267a361c6c30d8a035a28fc30b0a3d23ae7688f79057923763848ee88ce319c44d843998e12172c1cc90b88b5305e42d448698d3a21a238dd2730e351eb60c388b8892b16943d6406d80da12540ae88dd11d612ac2548bf691d7386c2578bfa892b125458084a9095e2bfa46ecbfd1c5612b470e4285850a072246ccb8d02ba3452449c59d15dd21be4378892866321bc198411d90de0472035c86f00d51c8e4378722906321bc418434d90de0d32305c86f0c151afe43786be84d721bc13542d790de0b5a213c86f084d0be643782f8849f21bc127441990de106221fc86f087d05ee437817a85ef21bc17b43e990de0fa228bc86f0a2d0ae643782b891ab21bc79148d390de48aa02ec86f00b901ee437807a91a321bc8f548c390de425a45fc86f247d22f64378f76917321bc907479190de1e4245bc86f1e4122ce4378dba864321bc19048ad90de2fc2455c86f1bd50ece43783b2914721bc8ea48a190de44e2447c86f1fa5219e43791c090a721bc777485190de3cb241ac86f226d208e437913e8eff21bc3bf481790de308a3fcc86f21091f2e437906e8f8b21bc776479390de3a4206bc86f01ad00ce43780328f0f21bc74640ad965a02b407986de8ed31c2c1d190b88c2f185c8e346a7a24a2d7233bc30b0dc519d6336865511d919c633088ea8cdf0a448808102815f02bc89a80510ac516c6057913500a616c2333c99b132a26d2331c86f00d648c401946578e0615ee4378e7c853f15ec42941658e620592142d1910395065e1c381968083010414f820d01321da4142464990de04c48ee4643821a053231fd1e30299125624a8afc8c7b08dc35491e08c4308dc16144338d4621a219fc433067d05a609a81690e02157a2fec6a3214d17be0ab814f148517ae62a8b1304be31222d6c33523d9159e34c90a68a97170c8554541a346318a29ec5a30949115e298854a88671c042b1440f826a0e8c93883af8e020cea1d6d061022a07ac4b843a7874e0eb4519866f136d0eb6331865913690e9e478891d0cae248a10fc68f0d2a0b9c10f41ff8d4e10542e481fe8723172c2b243858dee1be42ca909c86f3181c108862686c312ac41743598e7241d21a8c93d12590d2645e88b70bbe231a198c08f1cb50bae384857315dd0a0614091c90cea26cc33b891a85030a044dd8ce3124d0a0633386750cd223c2033c06700fd09f6257804308920f5c2d6929507f909462da821b8436094478040718bf601c2100c7391131075e276843283a323d44e686691391027626e84ab0a1e3cdc04e417394761cec51b415980ca13b47994149829233dc2738cfc829313ac2728d06828f07641d783810f8a1e1c0c0411d8e0601ae29f853d0065019e0268eb10186442c38b806b0422019c8d2804d0239019e0268eb10186442c035821100ce047612186011aa9019e1bb806680db2eec22b811d177d019e0268eb10186442c07d80bd00d62fd4108806700da191431e84831aaa0c445978e8d0b3504762578d0280db01b40268eb10186442c38b80bd00d62fd410880670c7e10dc6aa8fd310ce0bac19d8731227501b60268eb10186442c58c8fb51f623ecc455406b809a2fd4108806710f23ac4061910b0e2e205c03683a7009a3ac4061910b0e2e21e45fa80670422205c2398fb11f223c647d98359023a0bac1b386210c46103c2088b1906a201ac45081c30b9e403c1c28734823b056443c804d1d62030c885835903ae051c38b8bf500ce084440b84731f6201b406c80c501823c647d9847f1d2e111c1a4814902e604740e88b2f0a7e17aa0e8cb190c863ed47dd82af0bdd05ce43c804d1d62030c88583590e2e019c2398fb11e3211fc45091670c8504761a4811d19da30846548ce719d633a45dc8851007e) (ReplayFast.packedGroup 6 0x9d64e882750fc2174c50743a38e72164211ac9a1045e08d43c9437d90921fba1b4cc910fb22e321aac57323d90cfe25a902e8677155c85c417d9c2a34fc6fd8e4b192205f460941a5834a2332197c87b22aa2dfa100c201112d096e587825b16210c4e017842282f705ec19f421f97a624720b4c355043e05a41be83130b320fa42074313a4c205a2083c601020d05a60b48a2c85130ddc926836882d3087c0b4859f06fa0a243be918685130c4c10f81690b3e1664177837d073645ac1d182890c361ee20b4d26102d10bbe2e585cd083905a6189821f07360cbc00b833b026a05a4177855e8677087c00b83130bfa1072197c313043e172c2e68317802e107218ac92307a6182c1e5431387360c5410f85cb0b32087c1899261002d0c4e1bb83e124c20c4c10f85cb0b161cbc4cd83ae862716cc10f85cb0b16171c18b831310ea3b0c3c14317874e257431a43158e1642e210fc377043d0c4e2f4859f0b1e18d472e8da722222e2a177c53900b610cc21042698aae429a10fc39b100a48b4134839b0e160bbc34c90b9065e154c2ad831306761bec37f8317062a234c1f0821e87d30e6c39087270df6156419d42ef84d2002c13b83eb065e156420382ef2546102c1f442ef84ee0a0492687b904822b4c1b4869d05de18448e586350d2a3a54416440784d21564097869f046e08bc140840711a60a7c291884508422e342bd83dd1616040c0cc8634865f09a41f5878d0b2649341b4859f065d164e1888277001609a4385869f045e164c197860920361dfc4b843eb8622002c3858efd0e2a155c2a887031d8a0fac30185be88ab11545a847519e0e443c1e5457f90863d121d7c3af134a1b6a1d7d0090ea10cbe1cd83af0f6a04dc1978233020e3b9437c878725060324885429f8afe0a7a3dad261074e42ec31a857f12b918d614f858f0bd23a222c9c39b0b3e1c8472986fb0aae0cea2bec8a312b5101e2ad84070afa242a2bfc5930afd0ebe1d785608c6716944fa416196aa2d440b08b2482eb05d46e3815f198d05d60ba815d1995150696d877101b62ff2283c5070c6618d471445079b8218c46e644c19c6a387c2578c0084d309a41aac07f245909a6916839b0e16141c85c869904d20d541be83c90b3a15cc49186e30d761ae461e8f7909821d421aac2690736141c34c83550dc615041e5435584d21ed4283835507361a6487691871a3623642ce90ef0dae259246cd21f0d221bfc4ca463d95a626b2283c507245911566e084551b89141e3da8506800b0014348450786ee09a41cd88d90c7a08cc301869b136226ac28349b181fa481a46cd1890ae6167414088d8935f0b9c14b426986ee09a2283c78d0d36180c1cd870b201e141c95849ad8d221a4c049857a93573b9c1e549a5a2ae259641686c48ea321d4362454183ce3e7a13dc27b04ca150213dcc5b02a2332a134c7510b32060a131d1f104f6098c1348b5e84f72d5413d8db891b31d4446c8e3a92bb397c5c6887508c230f474247b5801609dc3da885a929b1cfc39c894c90d7030c06882068ea30e6c18888aa86d30e6c188871706ca0ee4188871706d1177e93182068b1f177c3a8886b135d0a262ac8407051115fe2c7857f14052016402807f0681244648889aa92b7242c19d49118e7a26f2455c3390676015c75548a1a49e133a374c6e90a9915e6354870722e506de3998731036d0cfe6c3833f083622822bac57512b615e44ae428985120cea3bec40f22d6102c455412d826604b4461466b82460caa0b7cb7902de20c2144c7010511147e351851e874f19ac1d340ed81da1df2360c0db0d81097e014825e8cdf0d647dc419783da065a1cbc3970cdd05a62e58168837306e42ab813c91ff01947ff474780be1d1a431c2cd10c5214e893885288a7116c92f44198956114a12fc01d083100360ea800c806b097c01a400783b6001a1a1c69b068522ae45589a087470e8c8e947d982a23452144c31512160a2445145859f664a82159c2b321810ffe4f5866d11fd005600a87d907fd15d62c2857512c9243e2089170910f27dc443435f8b360d7a31ec3a10c7919de2908676849309242ea89fe91f720d48ce46558caa1c6447d8911121d26861d1903f068204c4451479387461924451833a830b08cc3c9864903091176277845c932b0ce419d82df1fe9102609e8c4a8577102415d48f781e20afa479c0f51f4123a609e800090ab23a447948498e7219e63a089168cbf04347b1413b822204ea039c0730a191886354862083eb0344060830c820f1bdc37f86fd0e0e07d4086814d01a207c408346078b3619e22b7c1010619035606180d50a5112662b788f6875b444c8eb869086f321e441a88c30c490d7e24c848a84b31aec8a8407380e61ce43a0835f1451085612c91d72279041e3038259016101ce083821510f21a8489d9177080a01cc11983790c92002a1bcc717020e08544248879084e1c1c30086a12276104c8bb80730466047490885cf0d42429a039c107042a0eb4350913b082611448bb921110f2109c383867d073e26541dc820300423d541e68073047a420c7ad843b06f2257c42a928c875b041c10a86a108a2484438c884910f2109c33e8995077217c412583ac8be31ae490a43ad8d4244ec33e907b242204f420991770e2e08f41bc916d251a11c41d68eb5147a))) (q (q (ReplayFast.packedGroup 6 0xdbc11a871300da05cc1ba821e82e701b41b782350e2605ca11ac2350c4218942a983a10afe0cdc26a823b0dce0dbc350867d0ae21d44098802f076e0ee44a9835e8c430e8426a857f0aa61b9c11d8625025e1882312c169074118862b88a2c8aff48b41d0455387420c441b790a289ab01b48c0866e825b104409686248713165477e4373a22647bc1c4437186e20dca22ec5d508b910fe8c08a2c886b1bf4751878686e70dcc8df440391ee0aea1b8c73d0e820dc21fac13d064632421f7c9530b510dc6495837112f50dce1b9863887d7049409e867087d3049409e886485bf1a243458c7c84c708441d6420f915a1352036c3a10c2601b401480190b5a1b9c9168873048104ee38583110e0609dc09d800a83071c5c310406d86de184c1d0922d02d20e6c11a815d001609dc18886e70b5a01b409883e10772090410b86c320da476c8b4843910cd05761f0924c82630d8c8b483cc80db08d41d086e70c260dbc03683e102620fa2036c36f046a0e84916839b0b0a002c37385ad0c261d44036923d0256199c723859b04960b7c0a683b10df205742e383eb20ba060a0aec5e904ea2e2c0ae8d1280db48b41cd87510b0a088c005816906220fa48cd830704161a94117886b1da2079c3fc9169057e083c4a9909f0d5a1a2c036859b0496098c3f7406d8e1a154c066840307de10a41fa806d13950fa6916839b0b0a002c0b4827706221c2c309824115a6266c4ca857f042e154c34c90b9201a49e42ab855b086908d63738a2c8263002c21f8717247a05a491683110e16166c09883e904690cf61d387171a360cf43c145a98d3216a2305c60b112d1b0e361873d122a196451346c39256196451f4285850a1c5c49043a187421b9c7bf444f8e2e346c4f18b4287431b9c2d683710fdd0b7e18882df13260e84107822f206d0cf6761916682671b0c09942df862204c4227833d05be47d4783910b06ce03440a6413186221b54862813102563ed48fa46e78e2a411a36ac311207d113e227820f841e47bc48191f4841f0d9c1b2820f0c851b0e3a1873b122d19e67bf812713cd19c613a8c8e87a71cc41e9466da39e391a334cb8307d5152e09c854a8ccf0e7c1dc86708cc71bf4380928089af3b0c3a684d68c9f25b44b389608c7b273c1fc89f2880f101c51f45bf8d46157c15c82930b7e1a3a31cc37511b51886836810d23e9185e36190d28c131a642af454786ea2132099c5471251028e05181328b330ae42cc45ad8e72480a2d4c2b90db516362e680a51d59162612282131fad0d762e3818d06b9060e2d681828af700c4794454d873a21a2094c1290b1a18f21a2c49f0d3a14dc206878f248a07bc1a245478e7a244a22ec5d7116910de21b854a889b0fe42a643b38c1223421cbc0ad245a465a035c5c700d505963998164870b0e1438f431d863a25ca0c2c0c703090e0e16c845c85c71134171436d81d6233a1aec36d0cc50bae38282ea86b34a7436a432d8b861c6c85643238e7220e2187c59b049638ea160c59b158d0a8e09185a885071624327418b8e221c72056cb3d015a062c39c832c83171ce430b80ad0d3e0d64141818b250e0d7433c82c1061d0a0e38c8a2d0e720d6430b80ad060e1e843a7828305460f9c18786790e3208a41c187411c3205e450b430f8e82261a151c35d054619e4160c71904520c3c1fc89e685470c8c473882912fe08a41fc91b883171a7c3a782c10f5e023405182a30766229437f857b03163b52081c103114a1292196c9250be2188433342a385220e5c1c688f109fa1eb2056c73906ba1ce41ac922d0a8e1c2438c8a2d015a0e7c2e590b8815b185c1ac80730e721dcc7798741118e025c056881d0f521efc1518f47065902b63a088c70e3228b43b990bf14521a6435c80ad0c71185e916896e8a8f0d742a380731de6402c1fc81272375151e03988e312c624c44ac83f9225a206c401858d07f2151c30b4667947219cc48f438b8c9e25d21b6c08f012616f21accb3d06b10d3618c836d07150276070809c84b3180c34d869504b2487a096c6fd025a49c2142c95f10b6444c1a641338b96006c0998284869b3b641b14253869a3d52002c253000919961cf91728643104c20283208af30e942bc464f825218f637387ff0e3918e639c8941138e245c04b822517c118d607c82c28c5b444c8be42cf859e09e41308b568c4319b433289288c371c2c800460b8cd2232a2fecf191f620afa245c59b091517162e28f708b7f126c06b45b3a49e4b3c3494301920227b433489f08567014c15942e58d4a030c18082e505760afc26386de8afb23944c6866913150ce618386a502d20e8411b867d0c4222a431640cd819a0e8419c822f0af916664a9909e8ae308cc2c544998932245448385711201164e08085248b17230c47d458385be18f21f9c9e507f227121aac3f30ccd00ee2d08354804700ec011455f85721a4221bc4371215154e351851b0947103491d44038806242a08fc18f023d01ae895806b0b750fd62ff8639103e18621f7c6f90dee0fba1d7c0c3018a1b1a124c249075d0fce1fa89ed07e60fdc4e443f587ea0fdc4e1443789460662211cf4f1431108614b800482771e1c09d440f9f7e1ce41ae44078e7a289a1f5c5830b750fa621b8f9111fa193a1e5c3b5166109261248a1b0ba6282a1d7c2491451) (ReplayFast.packedGroup 6 0x5040be87350362074c0d9867918a5074e33c8c4c83670dfc16c81a510561f241d486b503a6350a0d2c2d90d661ac439b862f1b3a0dcc31b8d7a82fb2a0c54e8a95154a05f45504141879206b4549911c8163145c10280d680c710fc18c838f10b60ec4058818700c61aec15c87c50fa9018e1c9895f052a0c6421f878306e60ec4058869911ba216c94c810f042208fc8c0837f00da1a3c3788eeb0e6a02b40d981b110a606b40d384db034a35fc6d18d9517c6351403182d5011605020d2c4db0cf231346278c47000230dc16c808b00c605060e980dd20c902c61c9895f052a0c6421f878306e60ec40d286f7028202c20d2c39312be0a5418c843f0f060dcc94c810f042208fc34c8293071e216c1d8918100da1a3c35d81a5032249e43e280d7079e03fc3fc80f7027a211c05681a7024a311c5878c4904ca1fba0d2c43f0d760e4c4af83190f064a640878211047e0a4c1c7885b07624604036821f05720cc40f783cf0dae088478c8f491d62013c26880ad034e08fc13a8d4317be06946284221887e0ec41c986bb12be0a4c42d8331079e1b5c18c838f057207bc1c9895f052a0c641b9843f0d7608440879299230201b411084330496166c30383eb067a0fd2110c23f015a09d40d38dab059e1fba10fc30b079e03fc7e34211887e043c94c8211068506be05a81ae842310fc4af868b2532043c1f683932252216c2d78211018a147c2524211887e0e4c894885b0b5e4a6408783ed06320e3c1d8821101a6129416984bb010219441978393086612d425d91810b4207f436242118c0616fc08d410f92be0a5418c838f10b605a4005837704ee3b24087858a83f708fc55181a791ae069c48c91cd125d070e113811f071627ba0d3c91d1232251a0c7c237167905061c9814082a7048c0fd81a682830c64316834c823b268c39e899e8237024c350811b1e3a047425280c501a616a208ec11b216a050408e85af02361a84383818f057a1994853911d205e40ec17490611f62054a0c7c11d0b5e1a84383911d028243fc08e85af0236024c35087070386412c27e8687242e3aa40b48665205e40ec3e29061031e04e40a941c3823a16bc894417d8e6e17ec51741418d42046c0d786870db5047630186a11e3a046c08e8a77216219f44bc86a123020d7a08fc5e70b0d04762d58b3d02361a8438386db0d16346c887811d03e640bc1b1411d89f6024c3e2411b8d421e3459e805b09e2454411086030126046c90b8521064204740a088d306ba047c939810f24320cb490f86d7104e3f0208fc6f90c06109c155814b023d050635084f10f1a454408d8b3d04421484190811d0df2024c301921708f611f40168211042608cc90f855f0dae06240a081c302fa078c12a417d8d422cf4119878d0c06046c90b802d09e2454411085210642047437c80930426157c0c48141243e1b5c118871508f6087c24c8f0902fa219417bc0730249087e04986a10442046c3c68b3d09e2454429083210c06047438a86f90426157c0c4847d0422487c36b9217046600b40a081c3043e11ec5908af903460bdc0be8d3304ce34aa17bc603242e092a10fcb3d04661e343019217005a0504109921f0dae084423d847d043e08020e1c71500da0d4c0f581e50cb62d3c100411d8f1a2cf402d870701260f7c30184270a42485c23d86a11de20bdc381811d0a7e16dc10882130462213c90f855f0dae079486b824b038605f451e807307d2227a17bc2f905ed0cb634590ed0db90c8602d910d1f4208c41ae411b8d422cf411084f10f1a454430192b10e0e14dc53b811b0e2a005c53b85c30a6e167c428823306590b2627582c882371c0c762811b11a50886110902085572ce44a9422189e21e348a885b5167a499c30180d103d207cc372847d08f6088490b86a11eaa008485382e904a908863c68b3d00b6180c35087070dae1b6434882ab1dbe0884598823c862f3d541ce84028397072c0e3810f24a10b7e626814f197102d605a81850d46146c2c68ad305a7180c2f6427b84f6221c5044185842602d40c28ad300ae014c1b482930d32024416981c32186061c28b89530d761b6a169c203040a0fba0c2c0b5042602443c6805b080a0b4c7ba85210a320da4149832112a6208c0c2823c85a702d43c6821301220b4c19090ed05be1b82169c0b50d420244109878d080a016c86186db0d761b8c15988170386192411e40b585a602d42e680170ed208fa169c0b506d20e6418b878d06e902d638283750d420da488c80b50f1a0b4c20f81691e090dd60b4823e86d3084c14b90ed0d7a0cde34c86dc857f1a94183839d057e1e8484f8693097223ca189c23f17b1037e18491c31135022606f8088800b444c00283ac859303941648452861313742548ece84f7221c2114257896a12da12ad1ed152e09543b381671645095654b883f161908d63528f1901020c24161421f9642087c11a815502d62c9c1338b24846b09ec5aa826716bd087e1b4815502d62cd20b9c01b0625057678c8635010104ee3c3856082571be433141079b8213ac6e4406d80da46042a3888480db0e84005816904ee48b411a831106de060c12b806d02ba15c433e845111ea0c72036c23506de0e84188800b030609540b48107025601b441a878c820f08d41b783a10622002c0c182550e2e01b4083813a80db)) (q (ReplayFast.packedGroup 6 0x372c18586d31ef50036004800d1b82030406180c501f637146e485fb1a8e1fe45f385f51b8e12bc14a400d8182030c06280fb1b8a37242fd8d470ff22f9c07b8b51006e03f46da8293001a370c01184a70a1212bc0448dbf1b9a4544166808b05e2490a045cdc5095e36fc6da82a1053a025c6bb8daf00b6084c1ae8b4f0dc22252011c00d1b86030406180c501f637142fd8d470ff22f9c04280f716a2017c07e8db509c20a4c011829d1b5e1a2c6e682cd0d9e218c67785db1fe21fea011c0c10186031407d8dc50bf6351c3fc8be701ee2d4407e8db5052620bc0768764801b03ec6e285fb1a8e03f46da80c1018603143fc8be701ee2d44270829307b612ac00683610eca1d8479887d1244a174c248400d81f63714255829301b2124c3f587d11e761fcc3ce82f50a21002607d8dc51b92138414980091b82008c5f380a11a8e03dc07e8b511b6a00dc0458dc30956003404e82f31bc1022e07b8b5101fa36d404580fb1b8a138414980d90112143c3fa8763105e0a74142408981fa36d407b8b51010a019407d8dc509c20a4c06c80c1095e1a2c6df8daf058e022479a87a71eb2452c0ed8cc71a4e04540a64089853a0b1c0328287219608246bb88d301da02240ed81df1a4e045466340ed9e760c2a050c08500ca03ec6e2829301da0db40508b5101f202f46da40ed811603ec6e284e1052602845a880f91b6a0b2c1638dbd1b5e087c3fb87f51e621fa43458dc307b612ac9128417092215b469385a3198e0e1c0cd40a180de07dc12a408b9b9a022c6da80f916a203f412c408b810a019407d8dc509c20a4c06c82cd01da1fcc408889103be01c66938b83198d008e0048dc100ca372414980fb1b8a03cc0788db51a8e065c6e1808b0046373416686cf06d9008e6e180f11a8e03cc6da80ef16a2019407d8dc51b92138414980d905aa36fc01184a70142132c28780710fea0b2c16387e91b7a36bc90290571a4d0b5618487f50fd21eaa011cdc3011603c46a380f31b6a019407d8dc50526008c6d782c706da02f63698dca804701546e180f31b6a03bc5a8829301f6371405e82d500460ab4109913515a602d46e58b4f06861b4c47784050f25008e5a8885f004635da16ac0fb1b8a138414980d90eae1d7c3ed87fd1f0e145431786c9075d0aae3458dcc832f03cc6da80fb1b8a138414982ab01e203bc03280fb1b8a138406c87f305aa03cc17c40099b9200240cb8dc305be2d4407c82f985f236d216fc1971b860be46da80fd1a8e0b7c0b18c5685f30b3416382851b990b7e03780c105f1065e07d8dc509c2030416f87f70fea3cec3f48763032e36d407980fd01f22f9c6a384ab0986315c17cc6430bc9065e14980fb1b8a0b2c1638dbd1b5e0be45f381971b7e0c2c1908b50832f226c01285a30b4a06740cb8d26864303141ee847308790c2e178879c85f303bc0788b511a8e058c2f286b718ad0b7e14980fb1b8a036428784ab17ce03cc1558db4801303ec6e28dc909c20a4c0048be701de03cc0788db505562d4402f80fb1b8a138406c87f305ab22442f282cf9706349a10fc29301f60aac6e2400981f637146e484e10526036406280850012331c03081df10221ddc3f9880f0a1e129c25784ab1b7e370c74f85a30bc615a483e8dc6801303ec6e28dc909c20a4c06c80c5018602f40048d4701ee1abc5a88db5006e087c03b875f0ffa0aae96b8dca843f087c5a8400d96a200dc02f8db5010a03ec6e284e10526036406184ab013a143c6f08299053a1fcc42f8daf1122020c8758d27070e36f2004c08501f637146e484e105561f440068009059e370c2558492859f017c5a88ec3249e11e46e5872500e621b2155c29301f6371406c80c50fe6143c25784ab1b7e370c83e8ec31b8e11cc0b88b50852703ec6e282931b8e119c6e5429381f6371406282931b96117c14ad07d1b7d0a4e22380fb1b8a11546e08449187636fa142c68b1b5d03ee07d8b5101fe09666a38255818208862f28163044108de2f281630cbe315a118cf3b20d2372a110c64318ad087e1788db4840b29b439a41ef8be609643c6416f82d205bc19c41d392a60af20e1c61d10061ba20d9c7f9038106c627084e71cfd06961ec84ad082e46b404d41918ab2433a0bec6cb0a2105062d0857318d9043e3c68ad280c7216c4af8293052a0c641c7929907620e4c8c0806d087e1b2434c810f042208fc031868b028205f45c481b106161f1419881eb032201cc0568433034a1e5439c81c2834b04f411f81b3034a0c8c62641b39a8a330c0a78c52832310fc0be895f0526216c1c983b10d32018c34581b106320e3c3e281911712050494c810f042208fc36482952302069c0d981a504ea36b20d9c06d152a362c39a85af1db20f246a081b3086604f40e941b3894a446c16f41b18dbe22dc1e741a586fe069416c84ef1f021cdc7ce41a585b20dfc55087350b5e3b6466081dd07521f343e781a509da138c6ce8da5096a3a7a0d2c2d906321ac40d2862f249d05f60a0895f00c61a2c3469299087e043c108823f0d920a541d883930632460403684db0f6613e427d849b094202b414281a7079209d46d681b31b2505064af80630d161a3494c843f021e084411f86990d920a4c14a8319071e216c1d88393230201b40c388dd0162136c3d984f909f6126c27880ad034e) (ReplayFast.packedGroup 6 0x42c01f8dc909c2001c3f68dc30d0a36ba01fc0e1010a00245b18dc109be1fb46d782db10de093c6e68dc305b21e7c86e402580b2011c5a880430106141422a8dc10046351c8b48c5717ce2e0c69381a303ca05340138041007e00246e58073004a370c04085070c9a050c4db40478046351c0f2814d0036011a021c447010637040118d4722d2315c5f38b831a4e068c02c81e5029a009c020803f0012372c03980251b860204283864d080e0f04336402589561064012865d0085020e0118d4722d2315c5f38b831a4e068c0f2814d020a004c6df808b08e211cc0418dc681173a0c7618dc9000e370a041c16b16a1020617084fd1f6d016600480131b7e027c5a8805908d6372a02cc081033a2f9c00480131b7e027c5a880371b6a01646bb885f1f7a3d4c8524059810206745f38009002636fc04f8b51006e36d4070805b00b2370c04983df06161d643b186c1013236bc14c808280b3008c6a38059198e07945f38009002636fc04f8b5109562d3c0124059810206745f38009002636fc04f8b51006e36d4070815118ae01646e58b4f10f211ac85287590ec63ef486e86c1013235dc6e18daf05320f7c041c2130f263d6a040cdb5017a372c00480131b7e027c5a88db517ce03840118d47141a0204235830b11161d743af87b10ffa3a746e484e10a22025c17e4081888e36d40098dbf17ce021428280231a8e00245a88a0d006e020474e8471020e081c0e681e70a820b2c6de408196a2008c6a380719b8e05d40b5916918ad01ae4eb87270aed010e0708b470135009601b90a50eb21d8c0708fc30135004e0048013088e11840408b5080272f9c25783f10a0a008c6a38013008600941e0806a804b008c6a3804116a2017c0708085078236f4012829920b61d943b18f3b0f3a01c47ca81cd1eb20b44152825c80e3008c6a383c70532416c3b08dbd00822aa410188b900e20b4416c82a91b9a1cd426988b309fa06b462b8dc91b860ccc69340719b7a0384042881103ba076403840258046351c1e08dbd00822d4402f84af01c20214004808b033a00943b0876b0fa21ff428886c9061a07d416282db1022020c0ee81d91b921eac6638d271b860454128408b8046351c0208b51095e0384004808b0fee1fd43fe8f3b0ec61e7401280231a8e0f1c55483c11b7a2d4402f80851f2a4a240e681e503ea349c3bb817503460b4416c8c571b9a140c12e8369079606e2045c5110d92177a035cdbd011e024404992a71a4e36bc268838110b1010e0098b511b6a2f9c07684af0eca1fac3fb882f0f820a746e68daf0d1620846e1401397ce12bc02180470032006c026804b1aee315c6e5861500d6022c6da826f160608b43b280132435022e2578043011602846e087d708f210042a28dc68143008c6a38765004a06740d182471a4d022e25780430046351c21483d704fa0ff428387d311661f6c6e484310ada2e1c663404189c613846e688b31b91008e004802316a20104663814f1f16315a023c0091d6100567d890fb1aee36bc0238615041a0052020cb8300462d44004804118ae059c6e390291e2636fc6938c570212067c0e7808715523d8c6e4806b088e120423c8dc51b96370408380eb0bf621e4032808b17ce01240a681f1025636f428587ed1b6a36bc7d887971aee0b5c0c480898c2a09ea035c009010101060118b5100122092011c1f700de058c0b885e518ae371c08680231b920104035814d1706060c0698d271fde493c2218dbf1b8611d42d286d11b8901ae020806f03ee05c46e380231b92058c62b85e5021a038c6e0806b1a4e028404480d90a86156453b8dbf226600f41eb80ef0272446c0288be7034206941fd84af1b86129c2178dc481df0e6c42b40d9827a0594455408983e2022409a859b0e2a0d92044c1f11102043403781911b7e44cc4ee836503121c542cd8dc107ae00f40ce81f11b7a034c0688d27020e37240ea80e300be07dc2a1855701b22f9c0e38089034a0fec1d280ef1b86129c33a40d9837e215a050c06f03ee0882035c06f03ee2e0c2f2404180de07dc0b88dc7004637240b18c570bca04340718aa90e021bec37f806b17ce00dc1ab831906360c446de81911b7e03640208dc1020e03c416780371b92075407181a1034a02846e140f181a218fa050c09302ee36f401b8dc900be028407880ef9b5e0b4407740f1810a0a5c34582991b9a026416c879e80830434554814d1706031c69381a1034a370c1f2924f0e46192c6bb868b008236ba06cc10d032236fc01b806f088e44cc2308ec31b8a40245c18dc32236349c0ce81a48143349c6e480891b7e01642ac813f11460f541ef842d1b861f742d287e9092d02266938dbd006e02146e4805f034a40640508dc280d701bc0fb81711b8e008c0b18c570bca038c02f808903d6349c04381f11b7a0344028808d1b920754086831906360c444478139027e0f540ce806b0ab203646d782d1070203bc4c085a51b860f946e0810722664452077c381010e17741c080870302051c3c5923281b307dc14b82a707a1022637f86fb0111028679892e70fbe36bc16c82aa813b045c5c3408b895e46cc0124089955218fc2f240239a8e08dc5a8400d89c605f2004c99101f6371406280c10186372427080090bf6351c07b87f901fa2d445f38db5001a0a4c07d8dc501b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2017c01316a2008c6a38009000e3714012820703ca331c0a88c5703ce21ac0088be715521b944448169094e1a8c10581b9207644746da802f105e2c0c14e8d7721d636ba017c0231a8e00240038dc5004a081c554801316a20794663815118ae05a40dc88890dca1a8c81d8db5027a15646df82310ec900960038dc500222f9c0098b51006e036c004819d004a00bc295852309e613c427b84a71b82370c6e6809b07b61d9479880bb1b9500be0038dc500262d446e5802f08ca116c6df91931b8100be012819d0046351c0038dc5002200bc01f87530b9a1a8c26b403f9b9a372c43c86c900222f9c0098b5101b6017c04280071b8a008c6a3864d0a0e23b45a783c11b7a0e0c6e483030f9500be0088be700262d4401b80db000e37140118d470bf213dc6da8f790616129c816402580222f9c0098b51006e001c6e280231a8e0024223847508f621e401286c90a36146401786d700f636d45a78dbd0596490c14c829d054236bc0c28d76805f1b246df8dc11b96111c0ce801117ce004c5a8803701b6008c6a38dcd0a0e13b423487dd0fc61f943b1880d0ebe0264185879d053236d457d83c1016a36f416886b0804b001c6e2847b1b7e11d46e083d71b9621e4223819d0046351c0088be700262d4406d8085001200bc185879d1b6a2bec1e0802500d2080c6de8d2705a201740d481ad1b9a315c171815103c2331c01f8dc8805f00445f3801316a200dc06d80071b8a00243ab87590fb61d8c864809b1b9a129c27b8528804b21e46e0801117ce004c5a880db010a001c6e280231a8e0f041018dbd00ba07646e6850705b20562009c0071b8a41540118d4700263c0c62b4015827a04e4089855c8027371c0038dc51d2e36fc0118d47001204840aa8545198e079475b91850722004c2e685c7035a349c00a8dc30126235427880d50f8a0c5200ac01117ce12b44e085a50bd23722009c1210046351c6e38155198e3adc00481e5230a00445c181c88023001c6e280231a8e00440da81bd0376315c00984a7014a12e426484c51b8636fc1ec801516a2451475f844708ee371c0b68dc109ca01143e987db1ffa033c2164015800e371400984b91b86132425380231a8e00440d58d27036a315c08481bd033a2aa40a88cc7008200fc1dd903b1b9236f46da84e70b4a0b2c07287488027008c6a38011036a315c0dd81bd000e37140048aa900262d440b580391b8e1d4c6e080150a4a148c27884f70db2370c6e68dcb1b6a18c43b640158046351c00881bd036a315c0098b5102a2331c0b58dc7000e371401f8dc90ea607940468dcb002a01741e082b31b9a141c7128dbd04ba3e8a00ac0071b8a008c6a38011036a315c0098b5102d6371c3a98dc108f636fc1eb8dcb088e06f40a88cc7007e041c0d58d270082079401c8087021202346da8b4f01ca1d1c3b89071058a1e4428340138046351c00881ab1a4e021c0da8c570212001c6e28009228a012474b91fd088e120423b8dbf0722371c6e58dc10a8a01941eb80151b6a0f84294806b09ee1b346e640118046351c00482071e322d4402f80071b8a1e046df80231a8e07340f181e903ce07946938dc91b7a331c043815118ae41341d58db5094e12e407282cb1b860f64273876f082d001e0038f19002637040118d470012009410381e5198e07a46e4856d03c6349c04381e71b7a0734768886b09be0194003850516a21154073815118ae0eac785904d094e082c6da8863059637343ef86c71e620042012c0131b82137c03280070a0a008c6a381b5035606f462b8d27004a2d4422a81510072331c020802f007e37240de803f03ca14140a6818d090e163a01fc1e5007d01060118d4703ca076c6e4803f9ec6046433485e8805f2d440738087155200bc1dd903b1b7a36d41658b4f25b500be02a8009056e13346bb910d056a0ac46da885f1e1e36ba012cf19000d004e0038f19000e008c6a3802518ae06d40048eb5000e008c6a3802518ae0eac78586ab16a2004c2828009155205d401784bf1da500be7858051036a0eac8408f650aae20cc421901e804b2d440098dbf08c2039c0118d4702a2331c5c38b83005e349c6e58025206a493c9678dc91b8637342d284a91136470c00640258046351c5a88151198e07940098dbf013a2e1c0128dcb00e62aa40958007011a14140048439063a413c40b8dcd0dc22d3c3658143124d00965c18d27155204ac2308ec3202a04746e184ff1b9217042d289a90bae037a009c0070046351c55483dd0026315c0a8816b198e371c2388b63170604ac7618b1b1b92349c2e08dc30b4a372c039846b0e42269a009c3ab1e16132c2668ed2800f004c6df8025000e034c0238b5102ea41f45f380231a8e001c0f18d2703d237246e080470a0a11540128cc70ada010c6e181e71b7a0164063804100c203840428dcb007e36f4693868b0ef236ba023c0131b7e002404f404389561252003c025198e01640098dbf17ce008c6a380071b8e05d40aa8b5118ae3c946e5844708e6010c1e08dbc808737042b5887900820184070808503ba010c6e488b31b9a141c3e18f3103ad010e6e080e1010a17d401f867b1b8612ac753403f9b9a141c3658382800f01640118d47004a331c5548009002636fc7898b5102a2315c1e08dbd03ba01845f380e1040e06740d484d31a4e) (ReplayFast.packedGroup 6 0x19146648ec304da012c2238f16800f001c27584e11cda139c73d83e509de3a1c719834b25a639146ee8e8504da2e0c69d879b0d1637e2003c4e709c2136c14c800700263b0c21e800d1c55004e27584e109de388c0098e70800f13ac2708167000e388c009ce6306962e0c7218d39069e1a2c6eb8df10f3609b4737400782ce111c27384e1016611c40098e2b1c6a38741f2924f007a4b4c317800704da01dc3ab8f1b0a4e1a2c6f4401388e2111c27384e1016602e426d80130c5e191401a8e570362376c01e826d25c601da01ac471088e136c27084e70026191431d86410c5e2e0c1a580b30d161ae43c681770de6046431f8b87006a377c6e88d491b9e36cc694803d1fa2058c3e38c591e76154403b843b04f235e201ac03502f634f469a8d2d04da00f478b8b1c82f701bc496823f03ea2d146c8879b1b0105de1a384db09c2139c009904f0e121c142cd416789ce13ac27084ef09b62bac71b8e7100260d1c0b386472471059e37c86fd069e192a0aac3e501260cd486b86bf2176084c10b8b3a8277058c64140fb853a0a6c5e1809f197d006600c80fb177d04ce65e8cf10c52444468440fb927633c423a8d0901d3119442a401988ea0a64150829d197a333c8c98d0919e2043c00c8be481bb03743458ccc81bb0a6414e829b177a32ec04fc05302d9025604a8bdd053a37b485d90690eae1e1404f8865021a10ea04fc5a31e9a2e0c697409b812a2f7414e8037094e12cc0748ded20d21d643b1809b033a3b641b58d2f03462192042ce651c1a0214605829d0d1637ca042c29902da014c3458d9b053637ca025c5270d16334200cc4650d722442009d24f088a0036571904480030e742c2869f073a3c6409d83051d62012c1a0809f026602148c083e100024154006801911be048c093801301f60e44056802e803335440b38e3a8027004c180400d98de30e46258a6718da0984126800706b6087476940019e3204ec1828eb10096007404f813302aa0214223918107c20a6400c8c6f1872312c633800118d6194c130861520b60374257862f000e09f43b58c690ffa42840068c7080333c641ce813b060a3ac40258019013e04cc17f8155010a05dc26883cd0772126c9754177873a0d048c080ad02ee363c2608957045227220bbd18107c202b41ce834111be048c093830102ee11e41c8802e82ef0204241413b873a04ea0aacf19073a4acc03f813b87a60b0a099c3051f62027c8b7408587c204ca02cc39f076a061c02c81c5038e453c87e838c80e34a8c0388411010a08cc11d8081027502160db817a80e301c451640618c060c1c3d98b3903a60af441892150e0e02141ce8b3d0d3201840bb867d04c60ee40a58f5502aa046c42789971d3a170403541779a3617c47ad41758cb23dba0b0c1610e7205843a08876819b257c42d827706ee002c56980cd0f460abc1f18b6080d7180c03585ed0b9d05b625c90b282c34604441873d10e1040e2f482491c7d028e83980c880671bf429d85370a7204d408180a3006505761d1818b140905663a08739122e01cc036815914521c3c5ae88191076164438e41598e32018c5168299089d055608380b081b30edc47a40cb81b2023a064c091012603240658bf8828f3d84161413580621a7c30881348287024408e41378d3e090c10b8135851e0472096c6a5060e0c5a08ec69110821a52089c325011d042e486890111ca14cc47041078406008207dcc35081a30ea079ca670e6903c65f58b0504ca2fca077cb751ba6099470440d58692175c06a40ed827a3c6478181ca81d708a41fc83290f761ef440c81c281cf2dac7ef40e39e323dcc16140e196a610ea06fc2c3009a1d2a06ccf4b010d03562e988c0819f17ac12d827104ca311a066cec921d9031e188870b13261dfc06640c38052006411e40bd8e82021a00ac0150ac9028e1d280a281774aac304400381ea000a05ac60d121102be17682e4814b08ec2b840a182ea058204ec283007d026603f8234811f25bc8c0896c811b1a84096801681171a643838603035e19940f74087810e46044c240878e72261a041c6d705c215ba040c595010244c404185c30ace16547bf83e72006170c29b87090d3201ac85c834511ba447433780af1f7e23341158097024600040cc848f010e141425887f100da1472043c59520063dfc035866f04561a6404386b9080e3dfc11583710fde1a9c19540878dbe0f0c1b88312810b0e748e840838b2a28b2040c595145a1654040873d0106168c507827500da14d40318699131e237415188cc81071c247bf839b0676002a040c6990b2a02044b682690015020603685950d32280c29a85a304ea237403188c505462612038c12f026e15c4487406b8c06485a034c06909ce13bc73540699cce13a473b406582d20dc2030d1ff0c4d0176302862a80b30ed48ba4055844e247c4a4822512e901260d38a92808f04944744045a28a072a021c031003e0912020c07f02b900fe8c089e6805f182c464402586a2069a011c0c305c2414a009c67307fd00462ba864e8013095c29440078046351c0098b5100e200445f3801316a2036c02f8085000e37140118d47001200941038e9d039a079c0f28dc91b7a331c017844708ea11ec6e58dc1020e36fc2b683d7085a3cc43f287df0ebe0b6416582d10f3a37346da8afb0dae)) (q (ReplayFast.packedGroup 6 0x298204dd0d7024e03ca04ac7050e121c2c53e82f714b9024e38387050e1607ea048ca4d02ae2a1a043c1a714c502168c086c48087010c07340838f6e1d04089406f9e8e021a030c59705d5010606a834908ba22ea01dc30720e60f841bb803b180a018201dd07307c2485415e84f7072a460401d839d0d521c1c00b8b3d0472180c85c878d133a173c7bc91fb086a094a01dc39d20e61aa438385790e6a01bc057803b0772074a01dc3e10af21aa4383839d0e6a01bc0b783e7077e0dec1a58041027a00ea037c39d0e0e17142bc812d1eaa41cc037883102360af490a853f05ce265c2aa85c080df0e7438385c50af223ac7aa405d88160172035c06b00d220dc3db806d04222cf41118f47017901ae4b7816906ee009a003c85b019a001a034c74100e601b439c815c80cf0ddc1f0404b82c223fa018c1610ee100ae0b08810804f1e3438b8721080a21e4209888f0e2e1c1c300802b016a2cf40338c310c460de401384110b3500ae38b8b3d00ce101443c8413111e30c4300870708e2009c0fc9280804f046408880aa80430fe4114806d01d61bac376861d1e4e113200cc73d12ed004e0359128801b451406f400992d227ec4c1911f13bd001e5a9819480070a6400380130012020c27384eb0532174400680191ed21a2c0018ab5157a00ac14d809f1531000e27585d109ce003400c8f69004e0d1c1a7868b0d0e0d4c018834b0e062e0c5c383cf09d60a64010800310c2012c2a88164809713ac518804b04ca378c6988e051ebe3182025c88d0bc22262018c2990036045c08c816d0e0600ae52d8ab5053a2af2013c68b1bfe0a646f38bcb0536027c6c6401980de0064710919308ea1dec70d8b4f01d238ba00cc0191c1600ac013801b020a045c08c81151a6e0d4c56d82990e061a246f7829d181203d449d80bf1f9a39340ce8e41204639a43c48f3b20d100ae00c8e0b15b60d2c720802b00622e0c1a38b871a6e357c1a783531baa09940b1879b18f237bc21d86891b321c0c1508ebb18122ddc2de4035a34204f2018c0190696390456d8b83068e2e1c69b8d5f069e0d4c6ea826502c61e6c63c8def0aa2458a015c01915b600c4015801f006a1e1c1a383530cad00d600c8299003e00c41a58e4117062e1c69b8d5f069e375413281630f3631e46f7813f166226ba00cc47510fa4142006c4e7001a384426d82990032024401a8c0f0542368410980371ace012c0b18c87021a1afa025ce2d066a058c643403783ca22f201ac68305ce024457280f51f6e359c0b18c8716ee40148a440198532403c6fb829d0536303c6d080531eea1a7481585890dfa1bdc30d400d8d021a1c34584eb09ce021426d80350032003401b40198d0e1a2c04980ff03ca006415c8528806f2f745ff8d4b02c62194086836b0876172c5c18f88806b1a2c9278d1b0f31003605b85d117fe00d4609800d0966127c60390690eae00645ea8037179a04540f5834b043500de5f78bdd02c621941a5836b180606748124019812603fc0f28617249d00366098bdd05323a7c2d18b83179a29dc00c8c070f1a41a4006875710ca1e140b1810902fe2f540ce80ff1d6900d605980b70ba20a746fd809b1d3e2e0c04a8a77003311bc95840098026001c27384eb09de174401a8019006e002471e8e751c2e012c60a829d00d237f46b8868503ca0f1439a82571f3e171c74f406989de38f42758e7509b60a6414e8163054237f46498da9021a055410988d280970cdc3cc400989d613bc7b48e0f066e136c00484ef1ed213ac7148d650532058c6419275181a0a741508df51b3e084c3d2400981fe07948c28008806f13bc27580070026174427380350032136c14c80371cea012c34c8e790d9238a41e483c3077a40bc6b282570236164c23d8e55027638a493a8557001a30346cf80ad0a01012e00984ef09d600dc71480070ba2139c01a801909b6012a01bc4ef09d6001c00985d109ce00d400c84db05323da471e803700970f0c12b9106806f3da427784eb0032012c74586990d92040401b902f1d3e36a42e3874500060e5c73085011829012e7b48101006e3a7c02585c71d6a0dac6b881631925012e34c902e806f1a6419f40359d0238c40348ae720a100665788f6915c1004e27584ef0026340468b84e71a163da40034013800e139c14c85d1002634140a484750106336401a829909b617440a484e701063364684827f006e3c443648018806f139c14c85d10292020c66c80ff01ea32bc5df8163053a309466780572326043a01accbd05420a6c5df8ccf12761a240994013800e13ac14c801301ba020c66b4013800e136c009887b08ea012c66d80370069012e36b8ea0806f0a6407d4013800e02cc14c862f0c8a00dc01c80131a2a332c0258ec3088e01dc3ab8f1b0a4e00d2009c6450c82001c26d847500260b7458b4013800e00dc322862f233200e400382990096058c65080130d16328a009c0b30532149c78d875700ee1194655893b176a004c14e8ca4809709b413f8083198900de14c8f69185249d45e1801319b60a7401ac68b19a5004e14c8082801b10ec19a8ff6800f139c27584e109de02cc0038d0d1a06344467c83e50026309c927800d006e00f45e08cf3097a11c42ac920a801b0034687401389c213bc68884eb19f2139c6818d0f016600e4927800d8c5e) (ReplayFast.packedGroup 6 0x2441c40118e561cb43948009012201cc10240098e12000c395872d0e16006a001c04f000613d4000872d18364bd41e740038e0a1c2403e8003010a0024008857315ba116c17540118012000c042807d002201640244011a326013a004c87d00071c14384859b009e000c004807d091200043828709003e12640088a9104fe2a8a004c0230006013c94b851b088e002403e805f00021c1c384870b15da2b045668add01ca0b2c0f084eb00561d5c2448aef1f7609fc164807700962ab401c856d219e0d3c52e4023809e4a5c28c852100fa000439488790dba3f3403d80610061000e03e804f252e000c01187050e1200bc1258aee805f000439486dd05da1bcc28c851b0a421cac43c807b12a607b42dd8e9f005e2b0c5398ac1150a29fc55f85690bee18ca017c27f005e00c653c8157151900be38487050931008e03e80010e0a1c240118ab9159a00bc56840238002013c237807d0e0a1c24011929115762b54017c27f0931008e03e800300462bbc0af8a7c8047000438287090046092c560402380fa00f494b804f0006008c0f086f300021ca436e851b088e1b2439587070e121c2c072827f05962174018829909ce1ae4021924f153616e4044402394f6057c5764003a52e0004027846f001201f4364834b00062b0c56b8af3159e039413f82cb00f1000e94b86c9009e01f429080010e521b7404a846f0a32000c5658ab915122b44072827f20d2079475a88790eba02c43d882c505f5000e94b86c9009e01f4004852100021ca436e8095028a111c1b781e1013600f40118ac115de039413f82cb2486000c0184023a52e0004394804f0dba148403e86c90e561cb4384870b00462a3c5628eb5006e471455b905919122aba011c07d007a4a5c0008729009e1b7428d8521088e21e404f8a85006e41640118ab1154e0eac01780351fd1027e01e81e10d92039413f82cb20d200c43ae880b0d721c1c3828709023e19542ec83f30cfd026e237800115762a2c43c803720b22acc6448aaa812b11bc04a817115a90256000817115822bbc13f887920d23f343ae925d15990246384870b027901f63828709013e018638287090495013e94b8001127901062ff8272806b000407280db14b100be000826d04ce292a011c00102d6299200fc05b00021c1c39687090e521c2c11f857b20d6109426281468003008c00f80010e0e1c141d386b90501007e01a8001010a1c1c3828041074e294c07c92b5228a3aa403e8ad9003e110456f802f08964154577404180021bc4394909b1d861a3a01ac0350082464c0274041800200d4761872b0e52018402084d680c300043838709083a013a01ac001010a1c14384803515be116444940358e120004042870508da116c01a405988da118c56c404f8002021438287090ae61674024cad508ca2bba020c8b1099d00d62ce8adc805f021439587070e121ca45748a5308922b6420e817304be013c107402380021c143848060800321e400040118e0e1c14384870b002212644f082290b02281a00dcf190395000600083c900131c1438583710e12092c1604001801200040398a8f015e1cac3968729029a190c00d82051dba058c52940098e120004385872b0e5a1ca4379800900e62a3c011813d040a02bc0f581f3150216ec579819f0081008e3858073151e1cac3968709004646840f580ae804701cc547814b015d002606980d10dde1bd400440018dde1bd404a80d101a60004004c3c907821abc1b34001812a1c1438583710e561c1c396870900020c1c11f8049034e00245248faf01da072c0928a6280132a0c385872b0e5a1c240b180b314c607ac0a580348003025404d8705016e1c2c1b8872d0046002400083cd03e20242004c7070e0a1c24180870b11be049c329872b0dea1cb41de8009251a00bc076813d016a01640668f4b0f7a200c0558a6f148e09e40af80b881571c1409380cd1e961ef440187070156291413c817101732474483861508ad02ae382870902b6055c04fc59b14a100be38387050e120c0438588df024e298452e815b0b3629aa004c7050e161c1c384830111be049c39586ef0e5a1bcc1a781eb03e6052c1a691a10b7615f409e802f14be05e4004409b8e0a1c2c395872d0e121ca454780ab14fa07ac0a591a1027a049410240958e0a02dc383870b012a069c18382ff01ae026c32980bd15e602e413a409b816e1c143848439213613dc24540958e0a1c2c1b8872b0e0e1cb43848729018a0c1c04a83c915922a4c46f830116a6026a04ac7050e12092c38280b70e561c1c39687090e521c2c060835916a63dcc86b9109029a0254092809e81831c1438480c0818b1c1438587070e1208fc12580c18b362a7a05bc7050e160dc438380c1018a03e407e8305016e037402481a71506292405981630c86298a06ec70b0e0e0d4406ac0731545033638387050e16262c4a8822911c900be3838705005d008e38386f10dde1c140fa9165061a024c0118652817f1c1c38281d0817b1bc4394896a81731bc437786f50de6128447c40b78e0e1c2c43f88b9047d02d638380b5148a291c524927b0bdd02d638380b314de2a0c0a8927b14c102ce38387090e16058c0ab8a5d01c229c2048c09114e902be53e80ab8e561cb43948157029e294c7a4820480931c1c382870b047e012204fca4302ae))) (q (q (ReplayFast.packedGroup 6 0x7a00cc07900bd004e278853c802310ac04240098b860022007c02b001500363648a2c800b46040464003870a01c2000c007000605a4042803b0cde0e7435280650b4215cc04c802f0002353c09e8b1f00ea3d74002854f07ee088c63a81c109961072000c39d0d4a001c00185730b420264017806502d2021401d866f060e000400882ef00ce2dcc03a8f5d000a153c09382230e9e01da003c3e700061a5c00385e900c200240b4803b073a0c1c352802f001a3dfc03680850b3e0a7c00980751715000e01b801b051a013403d803700360a3402680d320e60c1c00180d9020d000e00781c1006e006c146804d01a60a442f8839d00720c1c35280191eaa082c19881e903ca0dbc02486df1332038c345884f0b8200240018015027a353c06780131eb9000e45480a90b9e000c2b0401380b2004c0a982008093003c0e0839d0072131c57b801b051a17c418386a513322d141be4019803600dc146804d01a641cc06c400f806e006c146804d060e0ab402480570032003c083404da0e6166200cc30700360ab4024805b180a0a342f8910b009a015c037803b0cde00641f3800900c217a47bf840f06fa01cc07880ef02ea158425688130a5e1d5200cc03b0be20c1c602801900dd010632c837c803319bc0368d4f06fa014c32c801900d60102029cd4f06fa196439e808f00d20102024c01b055a00ec289401b806e0e7401c9073060e00ec3528fa71fba014c024807d0576000400d407d80a612fc5a9826a8093012403dc3b906ee082a024c037073a00e483986a5057202ec15f909f0d26183c00085cd0a32129201bc6a50ced001e01b803b12be216c1d8828b1eaa001c76881e30365000e001804880f3000c3f34071800601c203bc003021501ce0018080808f000c023406f8006101a035c0030c7901a600183f280cf000c1aa4061800609d202fc00314050166001891480ab000c495404f800624fa01ac003129d00ce0018a2a803f000c520401d8006283a00cc00312f5004e00188e4800b2404001c035003a000c38c808b0a19000e00e8033000a25bc42480130032007c11280050b5a000c457832b0f7e20f4034401f8032004c02a88490b5a000c4a1889d126a198409440198026006400188068033001439f8013047e0e5c00c8069106e1edc00188490b5a08948f3832b220a048c453401980d220dc3db88490b5a000c4a2806323ce2622009c2111092004c11280050b5a0064034401380260e5c11180050b5a01a40318019906e1edc00c40138b5a25340348063106e1edc4048013167a172420a91df014e0c9c027848f0b4e0022009c94d000a0b4c04280730b5a007a002c05900aa004c34d8603031e01841cb8233000a018c1cd8377001610841db813080b30164009c0030e32017c1cd80130d3201cc2d6871906ee429c2e1830e80271a64030839702d209dc009899b15a60904308811c80c314340b480030e320b4c337405f831e19ba02cc00312090156035801c808b09b45b44035803a00ce38c804480331d0400c401d8e32000c337401980de023a001c06d00e601a441b881500b200641cb82230c3e0fc485f805f00aa00d411780028033017c00c805900aa14dc29c86fd0d3e050c019400790b6170c3ba81e3000d00660398069106e205402c80ad0446187c1f8805f217e01540318019003a00d4001c067000500d602c80ad00e601a441b8815044618643758082803b00740168135045e152a00cc2230f6e184c2e5891b24e201840908035019646c400c400380c60ddc34f80a3000610dc0814061a1ee090a02fc50d00b202b4805822300aa019c02a805900e601a441b920d07f21edc40a80630be242fc4be8f4712a90166034883700e6016402f82230a59017e02a86ab073a143418381c10096131c371405992de05a40398719002a0ddc18740558e72015201ec39f0b9a00f2011c0230011015603488370f6e01b4309815900c624cc02c80551e8e24c202cc05902b21a640348837102a01cc309922d04ee088c2c186b9217e252a02cc1591299014653b8008809f002449c85d5126d012e351802e809302042cf4001873a1a940004045807628b2021c1fd090a0212000c00122e500f60008fc88073000485c40378002424a01ac0010eb500c6000911c805f000439a4015802a0e2428d8a2c802b153400a402b86220ddc0c14015881a172434e84a3099e3c6400a802b090e493c68d8a2c805710342ca848c802b00542e4840d0ac61be42b2869d099e1a3434584a31e32018c4f1864b00550056000840d0b921a74267919f0946127478c8051002a3bdc1d9802b8056121a00ac0010d3a128c028840d0b92467c2a88787043204ac017805106ee0052017c1bf1f9100ae20685c908ea2282011c0010cc9007e38c8f7f013a386200dc57b026d00460008a00801346048bd40038d3e0324063400180061c1c39687290e160004026823f20d6084c2fe40018022002400180010e561c1c39687050e521c2c00d848108fe1b8c78c82c309b2024c0d38a57017d006e030800900060004383872d0e0a1ca43858a9f034e3c6416140118022002400180010e561c1c39687050e121ca4385807f228a011416181250122021a008cd5d00050026001800901ee3ecc39c800300021c1c39687290e16038c02a80d480131c2438580110e72) (ReplayFast.packedGroup 4 0x7b40c94009872600c40168008801728b403780010006001c012866f0bfe0104000869911ba01b4001866f0c3220743df8f7f0cd62332001c00102d20e6c00a8003245a002c1bb8277025e00ac019899b04822b4c0148a2d0b0a00e434c826b0012156c2ab85b30025000600689e70042049c0078f7f003600741b7800106fa3f9c4f3822506561ef440180270036000434c808b007a008c33791e91dea01a2013c00f1a9e233400d89e7003a003c7bf836f00023f9c1be822506561ef4401912f0031007e7f388cd012e103a00ec00f0036000400e823f0036003c0008027003a0ba46a7806d02823f9c46682d30b62007c20740278036000400e800f011608fa010c00f1efd00760078f7f06fa006c000801d044a3f9a00ec01b003a00841cf85cd00950086036800f13ce30bc204401d86fa01b4007801d0cf2312a00ec12113ce103c0108b3d0cdd003e916801b06ee092c00581210002007401f804f00b2017c01385310cde49340078548803b3e0c005812100021cf401a8055003a009c85e866f249a003e400881916ba003c037402782d2002c890806d07361a8411980a5004e043410a859b0b0a0c3c02280a080670a24916402d805a0c7c770821321c24992009c013008500be27e853c80570004516401f812e011a00dc0330e7a)) (q (ReplayFast.packedGroup 2 0x420c02b8005027100360058a2d0002243c006859f10950036516800b0002243c00b86a100ba1104004806f24fe006400880031fce0df47bf8225003e2f6a004c003001a030c004400d967a002a004ca2d0016000400186a10f1a104400b841b03fe47ec84188bf1eb600241a1921f0d76046c01792f500a2) (ReplayFast.packedGroup 0 0x4604516806300060004003844e800700ac0058003000228b4004800d0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27786 : (runProg 6 (evenMask 217) (s27786,get4 s27786 0) p27786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h91 h96 h107 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u32 32),(R (R Z5799 u107 107) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1738,(R Z6999 u116 116),Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z7693,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4730 u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z990,(R Z6286 u116 116),Z990,Z990⟩,⟨Z1862,(R Z7156 u116 116),Z1862,Z1862⟩,⟨(R u117 Z2748 117),Z7837,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5155 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z6726,Z1212,Z1212⟩,⟨(R u71 Z2022 71),Z7277,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z623,(R Z5551 u107 107),Z623,Z623⟩,⟨Z1461,Z6869,Z1461,Z1461⟩,⟨(R u12 Z2252 12),Z7507,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5841 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z7044,Z1761,Z1761⟩,⟨Z2596,Z7748,Z2596,Z2596⟩⟩,⟨⟨Z288,Z4946,Z288,Z288⟩,⟨Z1088,Z6390,Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z7189,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z2809 126)⟩,⟨⟨Z440,(R Z5184 u84 84),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z6746 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2075,Z7303,Z2075,Z2075⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z654,(R Z5678 u107 107),Z654,Z654⟩,⟨(R u126 Z1544 126),Z6891,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7553,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z5872 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z7077,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,Z7776,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),(R Z5035 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z6518,Z1127,Z1127⟩,⟨Z1961,Z7212,Z1961,Z1961⟩,Z2858⟩,⟨⟨Z491,(R (R Z5297 u112 112) u127 127),Z491,Z491⟩,⟨Z1340,(R Z6791 u116 116),Z1340,Z1340⟩,⟨(R Z2131 u107 107),Z7402,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z696,Z5709,Z696,Z696⟩,⟨(R u96 Z1640 96),Z6912,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2347 u125 125),Z7590,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z6110,Z974,Z974⟩,⟨Z1831,Z7121,Z1831,Z1831⟩,⟨Z2675,Z7814,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z338 7),(R Z5086 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z6650,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z7250,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u12 Z556 12),Z5380,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u91 Z1387 91),(R Z6837 u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2186,Z7470,Z2186,Z2186⟩,Z3372⟩,⟨⟨(R u7 Z725 7),(R Z5768 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z6957 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,(R Z7628 u116 116),Z2418,Z2418⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R (R Z5806 u107 107) u127 127),Z811,Z811⟩,⟨Z1744,Z7016,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7709,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4905 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z6314,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1868 u116 116),(R Z7161 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2758 117),(R Z7849 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z6731,Z1224,Z1224⟩,⟨Z2044,(R Z7281 u116 116),Z2044,Z2044⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z629,Z5574,Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z6876 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,(R Z7520 u116 116),Z2256,Z2256⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R Z5846 u112 112) u127 127),Z879,Z879⟩,⟨Z1765,Z7049,Z1765,Z1765⟩,⟨(R Z2610 u116 116),Z7753,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z295,(R Z4978 u127 127),Z295,Z295⟩,⟨Z1106,Z6410,Z1106,Z1106⟩,⟨Z1925,Z7193,Z1925,Z1925⟩,(R u126 Z2816 126)⟩,⟨⟨Z459,(R (R Z5191 u84 84) u127 127),Z459,Z459⟩,⟨(R Z1312 u58 58),Z6754,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2080 u112 112),Z7327,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u126 Z3204 126)⟩,⟨⟨Z679,(R Z5686 u127 127),Z679,Z679⟩,⟨(R (R Z1574 u27 27) u32 32),Z6895,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7563,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4094 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u27 27),Z5974,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1819,Z7084,Z1819,Z1819⟩,⟨(R Z2660 u116 116),Z7791,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z5045,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z6562 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,Z7222,Z1966,Z1966⟩,Z2878⟩,⟨⟨(R Z519 u27 27),(R Z5302 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1372 91),Z6802,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7418,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3320⟩,⟨⟨Z703,Z5741,Z703,Z703⟩,⟨(R u96 Z1649 96),Z6923,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2391 126),Z7594,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4654 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z6142,Z978,Z978⟩,⟨Z1836,Z7130,Z1836,Z1836⟩,⟨Z2679,(R Z7821 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5131 u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z6682 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z7259,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u12 Z560 12),Z5395,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u91 Z1391 91),Z6844,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2196,Z7479,Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u71 Z740 71),Z5774,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6964,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7647,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5817 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z7031,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7719,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),Z6358,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R Z7168 u116 116),Z1893,Z1893⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z5173 u84 84) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6735,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2053,Z7286,Z2053,Z2053⟩,(R u57 Z3021 57)⟩,⟨⟨Z641,Z5657,Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z6883 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2261 12),Z7534,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5854,Z897,Z897⟩,⟨Z1789,Z7059,Z1789,Z1789⟩,⟨Z2619,Z7758,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,Z6450,Z1112,Z1112⟩,⟨(R (R Z1948 u46 46) u54 54),Z7197,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2848 u53 53)⟩,⟨⟨Z483,(R Z5207 u127 127),Z483,Z483⟩,⟨Z1325,Z6759,Z1325,Z1325⟩,⟨(R u57 Z2086 57),Z7346,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3208 126)⟩,⟨⟨Z685,Z5693,Z685,Z685⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6899 u116 116),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2332,Z7571,Z2332,Z2332⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u27 27),Z6014,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1823,Z7092,Z1823,Z1823⟩,⟨(R Z2664 u116 116),Z7799,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5066 u84 84) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z6594 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z7233,Z1972,Z1972⟩,(R u64 Z2895 64)⟩,⟨⟨(R u12 Z548 12),Z5338,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1376 91),Z6808,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2166,(R Z7451 u116 116),Z2166,Z2166⟩,Z3327⟩,⟨⟨(R u7 Z710 7),(R Z5753 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6937,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2401,Z7607,Z2401,Z2401⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4667 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z982,Z6178,Z982,Z982⟩,⟨Z1846,Z7136,Z1846,Z1846⟩,⟨Z2683,Z7826,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z362 71),(R Z5136 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z6698,Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z7266,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u12 Z564 12),Z5405,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1408 12),Z6858,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2243,Z7485,Z2243,Z2243⟩,Z3385⟩,⟨⟨(R u71 Z748 71),Z5786,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6988,Z1712,Z1712⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7668,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5827 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z7038,Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z7741,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z268,(R (R Z4920 u84 84) u127 127),Z268,Z268⟩,⟨Z1076,Z6374,Z1076,Z1076⟩,⟨Z1899,Z7177,Z1899,Z1899⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5178 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6741,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2062,(R Z7290 u116 116),Z2062,Z2062⟩,Z3071⟩,⟨⟨Z650,(R Z5665 u112 112),Z650,Z650⟩,⟨(R u126 Z1536 126),Z6887,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7546,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5861 u127 127),Z909,Z909⟩,⟨Z1797,Z7072,Z1797,Z1797⟩,⟨Z2634,Z7763,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),(R Z5026 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z6498,Z1123,Z1123⟩,⟨Z1954,Z7206,Z1954,Z1954⟩,(R u117 Z2852 117)⟩,⟨⟨(R Z487 u76 76),(R (R Z5284 u107 107) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1336,Z6783,Z1336,Z1336⟩,⟨(R u121 Z2117 121),Z7378,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z691,(R Z5701 u127 127),Z691,Z691⟩,⟨(R u96 (R u91 Z1585 91) 96),Z6908,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R Z2342 u125 125),Z7584,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z6058,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,Z7102,Z1827,Z1827⟩,⟨Z2670,Z7808,Z2670,Z2670⟩⟩,⟨⟨Z334,(R (R Z5072 u84 84) u127 127),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z6622 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z7242,Z1976,Z1976⟩,Z2920⟩,⟨⟨(R u12 Z552 12),(R Z5372 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1381 91),(R Z6816 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2177,Z7461,Z2177,Z2177⟩,Z3352⟩,⟨⟨(R u7 Z719 7),(R Z5759 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6949,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z7614,Z2409,Z2409⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4672 u112 112) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z986,Z6218,Z986,Z986⟩,⟨Z1853,Z7152,Z1853,Z1853⟩,⟨Z2689,(R Z7832 u116 116),Z2689,Z2689⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5150 u84 84) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z6718,Z1205,Z1205⟩,⟨(R u71 Z2016 71),Z7273,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z609,Z5415,Z609,Z609⟩,⟨(R u91 Z1424 91),Z6862,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2248,Z7496,Z2248,Z2248⟩,Z3422⟩,⟨⟨(R u12 Z769 12),(R Z5791 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1729,Z6994,Z1729,Z1729⟩,⟨(R u64 Z2462 64),Z7678,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z787 96),(R (R Z5800 u107 107) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1740,Z7005,Z1740,Z1740⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7695 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4731 u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1023,Z6294,Z1023,Z1023⟩,⟨(R Z1865 u116 116),Z7157,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2749 117),Z7839,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z386,(R (R (R Z5158 u84 84) u107 107) u112 112),Z386,Z386⟩,⟨(R u96 Z1217 96),Z6727,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u71 Z2023 71),Z7278,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z625,Z5564,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z6870,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2253,Z7508,Z2253,Z2253⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5842 u112 112) u127 127),Z864,Z864⟩,⟨Z1762,Z7046,Z1762,Z1762⟩,⟨Z2605,Z7749,Z2605,Z2605⟩⟩,⟨⟨Z290,Z4950,Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6394 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),Z7190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u12 Z452 12),(R Z5185 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1288,Z6749,Z1288,Z1288⟩,⟨(R Z2077 u112 112),Z7304,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R Z3120 u128 128)⟩,⟨⟨Z657,(R (R Z5679 u107 107) u127 127),Z657,Z657⟩,⟨(R u126 Z1545 126),Z6892,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2295,Z7556,Z2295,Z2295⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u84 84),Z5958,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1816 u107 107),Z7078,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2657,Z7777,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z5039 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z6522,Z1128,Z1128⟩,⟨Z1962,Z7214,Z1962,Z1962⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z492 u76 76),Z5298,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1368 91),Z6793,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2136,Z7408,Z2136,Z2136⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z699,Z5715,Z699,Z699⟩,⟨(R u96 Z1643 96),Z6913,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2380 126),Z7591,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4594 u107 107) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z6114,Z975,Z975⟩,⟨Z1833,Z7124,Z1833,Z1833⟩,⟨Z2676,Z7818,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5087 u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6654,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z7253,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u12 Z557 12),(R Z5381 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1388 91),Z6840,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2187,(R Z7472 u116 116),Z2187,Z2187⟩,Z3373⟩,⟨⟨(R u71 Z733 71),(R Z5771 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z6958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z7636,Z2423,Z2423⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5810 u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z7018,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7712,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z6318,Z1051,Z1051⟩,⟨(R Z1869 u116 116),Z7163,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u117 Z2761 117),(R Z7851 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5167 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),Z6732,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2047,Z7282,Z2047,Z2047⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z631,Z5575,Z631,Z631⟩,⟨(R Z1496 u125 125),Z6878,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u12 Z2257 12),Z7522,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5850 u112 112),Z882,Z882⟩,⟨Z1773,Z7050,Z1773,Z1773⟩,⟨Z2611,Z7754,Z2611,Z2611⟩⟩,⟨⟨Z296,(R Z4995 u112 112),Z296,Z296⟩,⟨Z1107,Z6418,Z1107,Z1107⟩,⟨Z1928,Z7194,Z1928,Z1928⟩,(R u126 Z2818 126)⟩,⟨⟨Z472,(R (R Z5192 u84 84) u127 127),Z472,Z472⟩,⟨(R (R Z1314 u30 30) u58 58),Z6756,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2081 u112 112),Z7328,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u126 Z3205 126)⟩,⟨⟨Z680,(R Z5690 u112 112),Z680,Z680⟩,⟨(R Z1577 u32 32),Z6896,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2323,(R Z7564 u116 116),Z2323,Z2323⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z5986,Z940,Z940⟩,⟨Z1820,Z7085,Z1820,Z1820⟩,⟨(R Z2661 u116 116),(R Z7792 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z5054,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z6570,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z7223,Z1968,Z1968⟩,Z2884⟩,⟨⟨(R u91 Z531 91),(R Z5306 u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1373 91),Z6803,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2160 u58 58),Z7440,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3322⟩,⟨⟨Z704,Z5745,Z704,Z704⟩,⟨(R (R u96 Z1654 96) u128 128),Z6925,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u126 Z2393 126),(R Z7595 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z6154,Z979,Z979⟩,⟨Z1837,Z7132,Z1837,Z1837⟩,⟨Z2680,Z7822,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),(R Z5132 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z6686,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z7261,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u12 Z561 12),(R Z5397 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 Z1392 91),(R Z6846 u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2198,(R Z7481 u116 116),Z2198,Z2198⟩,Z3380⟩,⟨⟨(R u71 Z742 71),Z5776,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6968,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7648,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5818 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z7032 u116 116),Z1754,Z1754⟩,⟨Z2560,Z7727,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),Z6362,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1894 u53 53),Z7169,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z5175 u84 84) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z6737,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,Z7287,Z2054,Z2054⟩,(R u121 Z3046 121)⟩,⟨⟨Z646,Z5660,Z646,Z646⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6884,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u12 Z2262 12),Z7536,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z5855,Z899,Z899⟩,⟨Z1790,Z7061,Z1790,Z1790⟩,⟨Z2620,Z7759,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),(R Z5020 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z6462,Z1114,Z1114⟩,⟨Z1951,Z7198,Z1951,Z1951⟩,(R Z2849 u53 53)⟩,⟨⟨Z484,(R Z5234 u127 127),Z484,Z484⟩,⟨Z1326,Z6760,Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z7349,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3209 126)⟩,⟨⟨Z687,Z5695,Z687,Z687⟩,⟨(R u96 Z1581 96),Z6900,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2334,Z7573,Z2334,Z2334⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4177 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z954 91),(R Z6022 u116 116),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1824,Z7094,Z1824,Z1824⟩,⟨Z2667,(R Z7801 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z331 71),(R Z5067 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z6602,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z7234,Z1973,Z1973⟩,Z2897⟩,⟨⟨(R u12 Z549 12),(R Z5339 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u91 Z1377 91),Z6810,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2167,Z7456,Z2167,Z2167⟩,Z3328⟩,⟨⟨(R u7 Z713 7),(R (R Z5754 u107 107) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6939,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2402,Z7609,Z2402,Z2402⟩,Z3632⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4668 u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z983,Z6190,Z983,Z983⟩,⟨Z1848,Z7145,Z1848,Z1848⟩,⟨Z2684,(R Z7828 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5137 u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1183,(R Z6702 u116 116),Z1183,Z1183⟩,⟨(R u71 Z2010 71),Z7267,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u12 Z565 12),Z5406,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1410 12),Z6859,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2244,(R Z7488 u116 116),Z2244,Z2244⟩,Z3386⟩,⟨⟨(R u71 Z749 71),(R Z5788 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6989,Z1723,Z1723⟩,⟨(R (R Z2453 u107 107) u127 127),Z7669,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5831 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z7040,Z1758,Z1758⟩,⟨(R Z2584 u58 58),Z7742,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z269,Z4921,Z269,Z269⟩,⟨Z1077,Z6378,Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z7179,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u65 Z430 65),(R Z5180 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6742,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2068,Z7297,Z2068,Z2068⟩,Z3091⟩,⟨⟨Z651,Z5670,Z651,Z651⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6888,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7548,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5862 u127 127),Z910,Z910⟩,⟨Z1803,Z7073,Z1803,Z1803⟩,⟨Z2651,(R Z7764 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5028 u107 107) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z6502,Z1124,Z1124⟩,⟨Z1955,Z7208,Z1955,Z1955⟩,(R u117 Z2854 117)⟩,⟨⟨(R Z488 u76 76),(R Z5291 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1337,Z6785,Z1337,Z1337⟩,⟨(R u121 Z2119 121),Z7388,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z692,Z5705,Z692,Z692⟩,⟨(R u96 Z1635 96),Z6909,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2344 u125 125),(R Z7586 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z6074,Z971,Z971⟩,⟨Z1828,Z7103,Z1828,Z1828⟩,⟨Z2671,(R Z7810 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5081 u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z6630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z7244,Z1977,Z1977⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u12 Z553 12),(R Z5373 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1384 91),Z6829,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2180,Z7463,Z2180,Z2180⟩,Z3353⟩,⟨⟨(R u7 Z720 7),(R (R Z5760 u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6952,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,Z7618,Z2411,Z2411⟩,Z3642⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4707 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z987,Z6222,Z987,Z987⟩,⟨Z1855,Z7153,Z1855,Z1855⟩,⟨Z2690,Z7833,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z367 71),(R Z5151 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u32 32),Z6720,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u71 Z2018 71),Z7274,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z615,(R Z5417 u127 127),Z615,Z615⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6864,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u12 Z2249 12),Z7498,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3424⟩,⟨⟨(R u12 Z771 12),(R Z5794 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1734,Z6995,Z1734,Z1734⟩,⟨Z2463,(R Z7683 u116 116),Z2463,Z2463⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z798 96),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1741,Z7011,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z7698,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z6306,Z1044,Z1044⟩,⟨Z1866,Z7158,Z1866,Z1866⟩,⟨(R u117 Z2755 117),(R Z7844 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z387,(R (R Z5159 u84 84) u107 107),Z387,Z387⟩,⟨(R u96 Z1222 96),Z6728,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2030,Z7279,Z2030,Z2030⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z626,(R Z5570 u112 112),Z626,Z626⟩,⟨Z1475,Z6874,Z1475,Z1475⟩,⟨Z2254,Z7512,Z2254,Z2254⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R Z5844 u112 112),Z875,Z875⟩,⟨Z1763,Z7047,Z1763,Z1763⟩,⟨(R Z2607 u116 116),Z7750,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z291,(R Z4951 u127 127),Z291,Z291⟩,⟨Z1103,Z6398,Z1103,Z1103⟩,⟨Z1919,Z7191,Z1919,Z1919⟩,(R u126 Z2813 126)⟩,⟨⟨(R u12 Z453 12),(R (R Z5186 u84 84) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6751,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2078 u112 112),(R Z7305 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3121 u116 116)⟩,⟨⟨Z663,(R Z5680 u112 112),Z663,Z663⟩,⟨(R u126 Z1546 126),Z6893,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z7558,Z2310,Z2310⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z5962,Z915,Z915⟩,⟨(R Z1817 u107 107),(R Z7080 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z7787,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z5040 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z6526 u116 116),Z1129,Z1129⟩,⟨Z1963,Z7216,Z1963,Z1963⟩,(R u117 Z2864 117)⟩,⟨⟨Z493,Z5300,Z493,Z493⟩,⟨(R u91 Z1369 91),Z6795,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2151,Z7410,Z2151,Z2151⟩,Z3318⟩,⟨⟨Z701,(R Z5736 u112 112),Z701,Z701⟩,⟨(R u96 Z1644 96),(R Z6915 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u126 Z2382 126),Z7592,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z6126,Z976,Z976⟩,⟨Z1834,(R Z7126 u116 116),Z1834,Z1834⟩,⟨Z2677,Z7819,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),(R Z5113 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6658,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z7255 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u12 Z558 12),(R (R Z5383 u107 107) u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u91 Z1389 91),Z6841,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2188,Z7473,Z2188,Z2188⟩,Z3375⟩,⟨⟨(R u71 Z736 71),(R Z5772 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2425,Z7639,Z2425,Z2425⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5814 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z7021,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z7714,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4912 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),Z6334,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1870 u116 116),(R Z7165 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u65 Z415 65),(R Z5170 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),Z6733,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2051,Z7283,Z2051,Z2051⟩,Z3018⟩,⟨⟨Z632,Z5584,Z632,Z632⟩,⟨(R Z1497 u125 125),(R Z6879 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u12 Z2258 12),Z7524,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z5851 u112 112) u127 127),Z887,Z887⟩,⟨Z1787,(R Z7051 u116 116),Z1787,Z1787⟩,⟨(R Z2612 u116 116),Z7755,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z297,(R Z5005 u112 112),Z297,Z297⟩,⟨Z1108,Z6434,Z1108,Z1108⟩,⟨Z1931,Z7195,Z1931,Z1931⟩,Z2825⟩,⟨⟨Z473,(R Z5201 u112 112),Z473,Z473⟩,⟨Z1316,Z6757,Z1316,Z1316⟩,⟨(R Z2082 u112 112),Z7338,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u126 Z3206 126)⟩,⟨⟨Z682,(R Z5691 u112 112),Z682,Z682⟩,⟨(R (R Z1578 u27 27) u32 32),Z6897,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2325,Z7565,Z2325,Z2325⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4164 u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z941 u27 27),Z5990,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1821,Z7086,Z1821,Z1821⟩,⟨(R Z2662 u116 116),Z7797,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5056 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z6586,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z7231,Z1969,Z1969⟩,Z2885⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5311 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1374 91),(R Z6804 u116 116),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7442 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3324⟩,⟨⟨Z705,Z5750,Z705,Z705⟩,⟨(R (R u96 Z1655 96) u128 128),Z6928,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u126 Z2394 126),Z7596,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4665 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z6162 u116 116),Z980,Z980⟩,⟨Z1838,Z7133,Z1838,Z1838⟩,⟨Z2681,Z7823,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z344 7),(R Z5133 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z6690,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z7262,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u12 Z562 12),(R Z5401 u112 112),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u91 Z1393 91),Z6856,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,Z7483,Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z5777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z6969 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7663,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5821 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z7033,Z1755,Z1755⟩,⟨Z2576,(R Z7728 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z247,(R Z4918 u84 84),Z247,Z247⟩,⟨(R u117 Z1067 117),Z6366,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1895 u53 53),(R Z7170 u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z5176 u84 84) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z6738,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z7288 u116 116),Z2055,Z2055⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z647,Z5661,Z647,Z647⟩,⟨(R u126 Z1533 126),Z6885,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2282,Z7538,Z2282,Z2282⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z907,(R Z5856 u127 127),Z907,Z907⟩,⟨Z1791,Z7064,Z1791,Z1791⟩,⟨Z2623,(R Z7761 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),(R Z5021 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z6466,Z1118,Z1118⟩,⟨Z1952,Z7199,Z1952,Z1952⟩,Z2850⟩,⟨⟨Z485,Z5271,Z485,Z485⟩,⟨Z1328,(R Z6762 u116 116),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z7372,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z689,Z5696,Z689,Z689⟩,⟨(R u96 Z1582 96),Z6902,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2336,Z7578,Z2336,Z2336⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4179 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z958 91),Z6030,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1825,Z7096,Z1825,Z1825⟩,⟨Z2668,Z7802,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),(R Z5070 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z6614,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,(R Z7236 u116 116),Z1974,Z1974⟩,Z2908⟩,⟨⟨(R u12 Z550 12),Z5368,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1378 91),Z6814,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2173,Z7457,Z2173,Z2173⟩,Z3341⟩,⟨⟨(R u7 Z714 7),(R Z5755 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6942,Z1659,Z1659⟩,⟨Z2404,Z7612,Z2404,Z2404⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4670 u112 112) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z984,Z6194,Z984,Z984⟩,⟨Z1849,Z7148,Z1849,Z1849⟩,⟨Z2685,Z7829,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z364 71),(R Z5146 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,Z6713,Z1195,Z1195⟩,⟨(R u71 Z2012 71),(R Z7270 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u12 Z566 12),(R Z5407 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1414 12),Z6860,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2245,Z7490,Z2245,Z2245⟩,Z3388⟩,⟨⟨(R u71 Z751 71),(R (R Z5789 u107 107) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z6990 u116 116),Z1724,Z1724⟩,⟨Z2459,Z7672,Z2459,Z2459⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5837 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z7042,Z1759,Z1759⟩,⟨(R (R Z2585 u54 54) u58 58),Z7743,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z4931,Z270,Z270⟩,⟨Z1079,Z6382,Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z7184,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5181 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6743,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2069,Z7298,Z2069,Z2069⟩,(R Z3095 u58 58)⟩,⟨⟨Z652,(R Z5672 u107 107),Z652,Z652⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6889,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7549,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z911 u84 84),Z5866,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1813 u107 107),Z7075,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2652,Z7765,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),(R Z5029 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z6506,Z1125,Z1125⟩,⟨Z1957,Z7209,Z1957,Z1957⟩,(R u117 Z2855 117)⟩,⟨⟨(R Z489 u76 76),(R Z5292 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1338,Z6786,Z1338,Z1338⟩,⟨(R u121 Z2126 121),(R Z7390 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z693,(R Z5706 u127 127),Z693,Z693⟩,⟨(R u96 Z1637 96),Z6910,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2345 u125 125),Z7588,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569⟩⟩,⟨⟨⟨Z88,(R Z4486 u112 112),Z88,Z88⟩,⟨Z972,Z6102,Z972,Z972⟩,⟨Z1829,(R Z7105 u116 116),Z1829,Z1829⟩,⟨Z2673,Z7812,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z336 7),(R Z5082 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z6638,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z7245,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u12 Z554 12),(R Z5375 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u91 Z1385 91),Z6831,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2183,(R Z7466 u116 116),Z2183,Z2183⟩,Z3357⟩,⟨⟨(R u7 Z722 7),(R Z5761 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6955,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,Z7623,Z2412,Z2412⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4722,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z988,(R Z6226 u116 116),Z988,Z988⟩,⟨Z1857,Z7154,Z1857,Z1857⟩,⟨Z2691,Z7834,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z368 71),(R Z5152 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1208 u32 32),Z6723,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u71 Z2019 71),Z7275,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z620,Z5537,Z620,Z620⟩,⟨(R u96 Z1433 96),Z6865,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2250,(R Z7499 u116 116),Z2250,Z2250⟩,Z3425⟩,⟨⟨Z773,(R (R Z5796 u107 107) u112 112),Z773,Z773⟩,⟨Z1735,Z6996,Z1735,Z1735⟩,⟨Z2472,Z7684,Z2472,Z2472⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5805 u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1743,Z7012,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z7707,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z6310,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1867 u116 116),Z7159,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2757 117),Z7845,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5163 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z6729 u116 116),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2042,Z7280,Z2042,Z2042⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z628,(R (R Z5571 u112 112) u127 127),Z628,Z628⟩,⟨Z1487,Z6875,Z1487,Z1487⟩,⟨(R u12 Z2255 12),Z7518,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z5845 u112 112),Z877,Z877⟩,⟨Z1764,Z7048,Z1764,Z1764⟩,⟨(R Z2608 u116 116),(R Z7752 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z294,Z4973,Z294,Z294⟩,⟨Z1105,Z6406,Z1105,Z1105⟩,⟨Z1924,Z7192,Z1924,Z1924⟩,(R u126 Z2815 126)⟩,⟨⟨(R u12 Z456 12),(R Z5190 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6753,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2079,Z7322,Z2079,Z2079⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5685,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z7561,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z916 u84 84),Z5970,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1818,Z7082,Z1818,Z1818⟩,⟨Z2659,Z7788,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5041 u112 112) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z6554,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z7217,Z1965,Z1965⟩,(R Z2876 u127 127)⟩,⟨⟨(R u12 Z500 12),Z5301,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1370 91),Z6796,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7413,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z702,(R (R Z5737 u112 112) u127 127),Z702,Z702⟩,⟨(R u96 Z1646 96),Z6922,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u126 Z2384 126),Z7593,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4619 u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z6130,Z977,Z977⟩,⟨Z1835,Z7129,Z1835,Z1835⟩,⟨Z2678,Z7820,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5114 u84 84) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z6670,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z7258,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u12 Z559 12),(R Z5388 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1390 91),Z6843,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2194,Z7475,Z2194,Z2194⟩,Z3376⟩,⟨⟨(R u71 Z739 71),(R (R Z5773 u112 112) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6961,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2426,Z7645,Z2426,Z2426⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5816 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z7023,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7717,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4914 u84 84) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R Z6342 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z7167,Z1871,Z1871⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u65 Z418 65),(R (R Z5172 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z6734,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z7285 u116 116),Z2052,Z2052⟩,(R u57 Z3020 57)⟩,⟨⟨Z638,(R Z5586 u127 127),Z638,Z638⟩,⟨(R Z1498 u125 125),Z6880,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u12 Z2260 12),(R Z7529 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R Z5852 u112 112) u127 127),Z895,Z895⟩,⟨Z1788,Z7058,Z1788,Z1788⟩,⟨Z2613,(R Z7757 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z298,Z5015,Z298,Z298⟩,⟨Z1109,(R Z6442 u116 116),Z1109,Z1109⟩,⟨Z1937,Z7196,Z1937,Z1937⟩,(R Z2846 u53 53)⟩,⟨⟨Z476,Z5206,Z476,Z476⟩,⟨Z1322,Z6758,Z1322,Z1322⟩,⟨Z2083,Z7339,Z2083,Z2083⟩,(R u126 Z3207 126)⟩,⟨⟨Z684,(R (R Z5692 u112 112) u127 127),Z684,Z684⟩,⟨(R Z1579 u27 27),Z6898,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2330,Z7568,Z2330,Z2330⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u27 27),Z6002,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1822,Z7089,Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z7798,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5059 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z6590,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z7232,Z1971,Z1971⟩,Z2888⟩,⟨⟨(R u12 Z547 12),(R Z5312 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1375 91),Z6807,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7449,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u7 Z707 7),(R Z5752 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6936,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2396 u112 112),Z7600,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R Z4666 u112 112),Z141,Z141⟩,⟨Z981,Z6174,Z981,Z981⟩,⟨Z1845,(R Z7135 u116 116),Z1845,Z1845⟩,⟨Z2682,(R Z7825 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z361 71),(R Z5135 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z6694 u116 116),Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z7265,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u12 Z563 12),(R (R Z5402 u112 112) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1394,Z6857,Z1394,Z1394⟩,⟨Z2242,(R Z7484 u116 116),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u71 Z746 71),(R Z5778 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z6978,Z1706,Z1706⟩,⟨(R (R Z2451 u112 112) u127 127),Z7667,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z5822 u112 112) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z7037,Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z7729,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z267,(R Z4919 u84 84),Z267,Z267⟩,⟨Z1070,Z6370,Z1070,Z1070⟩,⟨(R Z1897 u53 53),Z7173,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z6740,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2057,Z7289,Z2057,Z2057⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z649,(R Z5663 u107 107),Z649,Z649⟩,⟨(R u126 Z1535 126),Z6886,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7541,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5860,Z908,Z908⟩,⟨Z1794,Z7068,Z1794,Z1794⟩,⟨Z2632,Z7762,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5022 u107 107) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z6486 u116 116),Z1121,Z1121⟩,⟨Z1953,(R Z7200 u116 116),Z1953,Z1953⟩,(R Z2851 u53 53)⟩,⟨⟨Z486,(R (R Z5278 u107 107) u112 112),Z486,Z486⟩,⟨Z1331,(R Z6777 u116 116),Z1331,Z1331⟩,⟨(R u121 Z2115 121),Z7377,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3231⟩,⟨⟨Z690,Z5700,Z690,Z690⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6906,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2339,Z7581,Z2339,Z2339⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z961 91),Z6046,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1826,Z7097,Z1826,Z1826⟩,⟨Z2669,Z7803,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z333 71),(R Z5071 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z6618,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z7241,Z1975,Z1975⟩,Z2914⟩,⟨⟨(R u12 Z551 12),Z5371,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1379 91),Z6815,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2175,Z7458,Z2175,Z2175⟩,Z3351⟩,⟨⟨(R u7 Z716 7),(R Z5758 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z6944 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z7613,Z2407,Z2407⟩,Z3635⟩⟩,⟨⟨⟨Z164,(R (R Z4671 u112 112) u127 127),Z164,Z164⟩,⟨Z985,Z6202,Z985,Z985⟩,⟨Z1851,(R Z7150 u116 116),Z1851,Z1851⟩,⟨Z2686,Z7831,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5148 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u32 32),Z6714,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2013 71),Z7272,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z599,(R Z5411 u127 127),Z599,Z599⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6861 u116 116),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u12 Z2246 12),Z7491,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3390⟩,⟨⟨Z758,(R Z5790 u107 107),Z758,Z758⟩,⟨Z1726,Z6993,Z1726,Z1726⟩,⟨Z2461,Z7674,Z2461,Z2461⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5838 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z7043,Z1760,Z1760⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7746 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨Z1082,Z6386,Z1082,Z1082⟩,⟨(R u117 Z1905 117),(R Z7186 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z436,(R (R Z5182 u84 84) u127 127),Z436,Z436⟩,⟨(R u121 Z1279 121),Z6744,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z7300,Z2072,Z2072⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z653,(R (R Z5673 u107 107) u112 112),Z653,Z653⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6890,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7551,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R Z5868 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1814,Z7076,Z1814,Z1814⟩,⟨Z2655,(R Z7766 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z5033,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z6510,Z1126,Z1126⟩,⟨Z1959,Z7211,Z1959,Z1959⟩,Z2857⟩,⟨⟨(R Z490 u76 76),(R Z5296 u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1339,Z6789,Z1339,Z1339⟩,⟨(R u121 Z2128 121),(R Z7393 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z695,(R Z5707 u127 127),Z695,Z695⟩,⟨(R u96 Z1638 96),Z6911,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2346 u125 125),Z7589,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4506,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z6106,Z973,Z973⟩,⟨Z1830,Z7114,Z1830,Z1830⟩,⟨Z2674,(R Z7813 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),(R Z5085 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z6646 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z7246 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u12 Z555 12),Z5376,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1386 91),Z6835,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2185,Z7468,Z2185,Z2185⟩,Z3359⟩,⟨⟨(R u7 Z723 7),Z5766,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,(R Z7625 u116 116),Z2413,Z2413⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4724,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z989,Z6250,Z989,Z989⟩,⟨Z1859,Z7155,Z1859,Z1859⟩,⟨Z2692,(R Z7835 u116 116),Z2692,Z2692⟩⟩,⟨⟨(R u71 Z369 71),(R Z5154 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1210 96),Z6725,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2021 71),(R Z7276 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z621,(R Z5550 u127 127),Z621,Z621⟩,⟨Z1447,(R Z6867 u116 116),Z1447,Z1447⟩,⟨(R u12 Z2251 12),Z7500,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3427⟩,⟨⟨(R u12 Z776 12),(R (R Z5797 u107 107) u112 112),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1736,Z6997,Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z7690,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27786 ok27786)
