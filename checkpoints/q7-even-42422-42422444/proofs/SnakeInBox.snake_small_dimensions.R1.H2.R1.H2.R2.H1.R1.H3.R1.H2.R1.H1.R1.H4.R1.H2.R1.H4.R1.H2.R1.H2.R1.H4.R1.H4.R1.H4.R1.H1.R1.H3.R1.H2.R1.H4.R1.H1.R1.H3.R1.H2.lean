import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s24613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080300084) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 837769591081353270) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098150412) (lf 7305739390291907379208) (lf 182524098150412) (lf 182524098150412)) (node (lf 3309873) (lf 828755793683021866) (lf 3309873) (lf 3309873))) (node (node (lf 79174032212100) (lf 125359358771296) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 9371981919621785370682) (lf 3691421747) (lf 3691421747)) (node (lf 190221619118106) (lf 7969759128750899150860) (lf 190221619118106) (lf 190221619118106)) (lf 3457381)) (node (node (lf 14161240211) (lf 98961818288168) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 139646433149000) (lf 66524816023593) (lf 66524816023593)) (node (lf 61030076604459) (lf 5903651740395191353366) (lf 61030076604459) (lf 61030076604459)) (lf 16643981323)) (node (node (lf 12819112095) (lf 837764092986343468) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 6051162634893771505672) (lf 14161600707) (lf 14161600707)) (node (lf 3260675) (lf 972865486348222496) (lf 3260675) (lf 3260675)) (lf 136347495432203))) (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1144014369366474806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 5903624713299868942348) (lf 6107619411) (lf 6107619411)) (node (lf 3162431) (lf 101162452189232) (lf 3162431) (lf 3162431))) (node (node (lf 112711552868493) (lf 1008892084880736284) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387139475112869908) (lf 1117004865827602496) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1843417) (lf 7453160227091591118868) (lf 1843417) (lf 1843417)) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 1053944574500093992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550758555) (lf 8486457149184428113996) (lf 12550758555) (lf 12550758555)) (node (lf 974931) (lf 972859988790083606) (lf 974931) (lf 974931)) (lf 9060286504)) (node (node (lf 123156108132496) (lf 9150539918246993887276) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377247941) (lf 7969660047360073564168) (lf 125908377247941) (lf 125908377247941)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535)) (lf 10469310492))) (node (node (node (lf 1409392645) (lf 15033172032) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 9371972910223507357750) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 6051225687487578062860) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490121) (lf 891813888671662136) (lf 3490121) (lf 3490121))) (node (node (lf 1433745) (lf 1035913683047809052) (lf 1433745) (lf 1433745)) (node (lf 31339772698647) (lf 1035947767908483136) (lf 31339772698647) (lf 31339772698647)) (node (lf 15772442787) (lf 7010483405318030360596) (lf 15772442787) (lf 15772442787)) (lf 112159246352395)) (node (node (lf 85232590957989897410068490) (lf 125351037042728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 9150621005030519259220) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121147447) (lf 7305631313796454940698) (lf 8121147447) (lf 8121147447)) (lf 1053936879865249836)) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6789122469836043321352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3244315) (lf 7010591500505180471332) (lf 3244315) (lf 3244315)) (lf 11543085096))) (node (node (node (lf 73735) (lf 136353133035596) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 954865381221662778) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 7453205258689818394636) (lf 66526426882121) (lf 66526426882121)) (lf 3424599)) (node (node (lf 1187981) (lf 9372062967922403770396) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 1144042956669141056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029808136231) (lf 765693303735009300) (lf 61029808136231) (lf 61029808136231)) (lf 1105984)) (node (node (lf 86322065875085) (lf 1035951066443415592) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356228145) (lf 8486529217773582450784) (lf 35738356228145) (lf 35738356228145)) (node (lf 16712130745) (lf 7969822186842263846938) (lf 16712130745) (lf 16712130745)) (lf 1116994970222805003)) (node (node (lf 1026919682631049348) (lf 1026919677798449204) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99739700883462732043010058) (lf 6789149491433807593480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3408169) (lf 882796790993518630) (lf 3408169) (lf 3408169)) (lf 98967589650476)))) (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 8412553067204515938358) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 7231979435594699227144) (lf 112713499443340) (lf 112713499443340)) (node (lf 3473717) (lf 7231952432688632627242) (lf 3473717) (lf 3473717))) (node (node (lf 221195) (lf 139653010145376) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 116553870278720) (lf 12282405043) (lf 12282405043)) (node (lf 14698569883) (lf 972854491231944716) (lf 14698569883) (lf 14698569883)) (lf 3457383)) (node (node (lf 10182836931262867980292) (lf 1116991671687872552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 1026943867054456904) (lf 136351858475188) (lf 136351858475188)) (node (lf 129207851638955) (lf 6125057705276382412822) (lf 129207851638955) (lf 129207851638955)) (lf 810733698323546123)) (node (node (lf 1302683) (lf 918828887084367916) (lf 1302683) (lf 1302683)) (node (lf 8338874188302428700867) (lf 6789032397843495747592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 3178761) (lf 7969822190140798730272) (lf 3178761) (lf 3178761)) (lf 136348770959432))) (node (node (node (lf 1204363) (lf 116560715481146) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 1116992771199664182) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 666609713886167052) (lf 14698569923) (lf 14698569923)) (node (lf 3408193) (lf 972885277557686320) (lf 3408193) (lf 3408193))) (node (node (lf 7526974222789667537028) (lf 810733699665920028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 1008922871206674496) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859683) (lf 6272586620770541846548) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 10256632915856606773254) (lf 112155286831144) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1532085) (lf 9150566957436944203852) (lf 1532085) (lf 1532085)) (node (lf 679987) (lf 7305766419586253045782) (lf 679987) (lf 679987)) (lf 123154362794024)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 675614714117668872) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 3326223) (lf 7969741127546529169444) (lf 3326223) (lf 3326223)) (lf 102265050841116))) (node (node (node (lf 4630683653) (lf 16643981376) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 9372062982216054931510) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 117112082825364) (lf 7010456379322219577356) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293515) (lf 7305793463174249873470) (lf 3293515) (lf 3293515))) (node (node (lf 1433735) (lf 954848888547246108) (lf 1433735) (lf 1433735)) (node (lf 105015777091763) (lf 1026943867054456896) (lf 105015777091763) (lf 105015777091763)) (node (lf 195719848542244) (lf 7969714097152671875092) (lf 195719848542244) (lf 195719848542244)) (lf 327691)) (node (node (lf 8043618172539944263818) (lf 139646433034280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251522628260181950494) (lf 1117012562409111638) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7986798647) (lf 6272640667264605274138) (lf 7986798647) (lf 7986798647)) (lf 98960341893131)) (node (node (lf 55528894341157) (lf 98960878862388) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436669062) (lf 7969714090555602108424) (lf 15436669062) (lf 15436669062)) (node (lf 3490077) (lf 7969822192339821985828) (lf 3490077) (lf 3490077)) (lf 524328))) (node (node (node (lf 1122439) (lf 136353669906516) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 1116994970222919738) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 6789140486433576091660) (lf 66526963769417) (lf 66526963769417)) (lf 3277145)) (node (node (lf 1204243) (lf 94562832187432) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1035940071326974024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007335) (lf 909808493555744788) (lf 15504007335) (lf 15504007335)) (lf 14228185172)) (node (node (lf 10805813389) (lf 1117019159478976552) (lf 10805813389) (lf 10805813389)) (node (lf 35737953509409) (lf 9150639026026098540640) (lf 35737953509409) (lf 35737953509409)) (node (lf 17114783935) (lf 7969885237237047148570) (lf 17114783935) (lf 17114783935)) (lf 5771886603)) (node (node (lf 88858040197222780681601030) (lf 9150503893848021368884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 7969741112153366380552) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195179) (lf 7010591501604692099110) (lf 3195179) (lf 3195179)) (lf 11543429164)))) (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 918834384642506806) (lf 31338833158153) (lf 31338833158153)) (node (lf 1843405) (lf 7969876220142187741192) (lf 1843405) (lf 1843405)) (node (lf 3473719) (lf 7305793452179133595690) (lf 3473719) (lf 3473719))) (node (node (lf 1269899) (lf 128658296356966) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 125351037042752) (lf 12550856883) (lf 12550856883)) (node (lf 17114603679) (lf 7969822179145682452492) (lf 17114603679) (lf 17114603679)) (lf 3441003)) (node (node (lf 117110136283283) (lf 981884780365135912) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 1035953265466703944) (lf 1531963) (lf 1531963)) (node (lf 129207784521898) (lf 7231862349700968775702) (lf 129207784521898) (lf 129207784521898)) (lf 1116978478823964700)) (node (node (lf 53330676293661) (lf 1116987273641459756) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 7969624018563054534664) (lf 55530505183301) (lf 55530505183301)) (node (lf 3293449) (lf 7969876233336327274528) (lf 3293449) (lf 3293449)) (lf 1117012563684425818))) (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 8265096208204882935862) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162439) (lf 7231979461982978293816) (lf 3162439) (lf 3162439))) (node (node (lf 253969) (lf 9150404801462079504412) (lf 253969) (lf 253969)) (node (lf 12416622757) (lf 1144030862041055296) (lf 12416622757) (lf 12416622757)) (node (lf 15504023779) (lf 7231817312605183361044) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 86871553228934) (lf 126450682822696) (lf 86871553228934) (lf 86871553228934)) (node (lf 1482909) (lf 9150621000632472748108) (lf 1482909) (lf 1482909)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603)) (lf 128651921014824)) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 7969669054559328321544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 3277077) (lf 7453250307880231714852) (lf 3277077) (lf 3277077)) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 704584) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 102260353269818) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788950) (lf 7969687071156861091852) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3375445) (lf 972881980499361854) (lf 3375445) (lf 3375445))) (node (node (lf 1140957193) (lf 1116978477548617756) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 1144037459110920256) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789637) (lf 6272640663966070390804) (lf 15369789637) (lf 15369789637)) (lf 12080701492)) (node (node (lf 18143888236565) (lf 119852807929896) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 1117021358502264918) (lf 140200551866543) (lf 140200551866543)) (node (lf 16712130743) (lf 7305676349792728727578) (lf 16712130743) (lf 16712130743)) (lf 1116991671687872523)) (node (node (lf 125906229436579) (lf 1008905279020466228) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 738665108900970504) (lf 48933166964745) (lf 48933166964745)) (node (lf 3277089) (lf 7969849213937586257956) (lf 3277089) (lf 3277089)) (lf 704552))) (node (node (node (lf 1122313) (lf 15301640278) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 9371900854828492554298) (lf 12819226795) (lf 12819226795)) (node (lf 15034163412) (lf 7969732107153134878732) (lf 15034163412) (lf 15034163412)) (lf 3473755)) (node (node (lf 10134659219) (lf 1008900880973791272) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1008922871206674504) (lf 31339772813353) (lf 31339772813353)) (node (lf 127008828350631) (lf 7305739396888977145876) (lf 127008828350631) (lf 127008828350631)) (lf 15033491552)) (node (node (lf 2214846491) (lf 810742495222071340) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 1040449) (lf 7969732118148251156512) (lf 1040449) (lf 1040449)) (lf 123151745286151)) (node (node (lf 127005338427555) (lf 1116991671688151092) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053954476615417994) (lf 828737101985349640) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3326251) (lf 7969822193439333613606) (lf 3326251) (lf 3326251)) (lf 126455380754476)))) (node (node (node (node (lf 1106053) (lf 12214517814) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218129416) (lf 1008906378532094006) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15034056848) (lf 7969903241739952013320) (lf 15034056848) (lf 15034056848)) (node (lf 3440955) (lf 882806686598234160) (lf 3440955) (lf 3440955))) (node (node (lf 42334217805837) (lf 139654620758136) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 139646433034304) (lf 12550824083) (lf 12550824083)) (node (lf 139653010899102) (lf 7969885229540465754124) (lf 139653010899102) (lf 139653010899102)) (lf 3244399)) (node (node (lf 810733704834072708) (lf 1116992771199516712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 1117019159478976584) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13503584176538449985582) (lf 6789149499130388987926) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 98959536488459)) (node (node (lf 88521290514576) (lf 1026915279751938092) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681079912863791333380) (lf 5903624711100845686792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 3244301) (lf 972865487824945184) (lf 3244301) (lf 3244301)) (lf 1144039658134208523))) (node (node (node (lf 872488965) (lf 13690830912) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1144014369366655030) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531272257522401300) (lf 5682272791614206427148) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293511) (lf 7969876246530466807864) (lf 3293511) (lf 3293511))) (node (node (lf 81605370723245044590002182) (lf 85766739329052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828761849185206420) (lf 126450683002944) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15772475619) (lf 6125039689778361270292) (lf 15772475619) (lf 15772475619)) (lf 3416479)) (node (node (lf 1269787) (lf 116553870278696) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1117009263874195540) (lf 35738356244535) (lf 35738356244535)) (node (lf 135255098540210) (lf 6272613645666841002010) (lf 135255098540210) (lf 135255098540210)) (lf 136348770959400)) (node (node (lf 15235080355) (lf 9372062976718496792620) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 7305604282303086018568) (lf 47834058006599) (lf 47834058006599)) (node (lf 3277079) (lf 882795691481890852) (lf 3277079) (lf 3277079)) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 15704342600) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1035930175722225722) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 6789122472035066576908) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490133) (lf 972885279034245188) (lf 3490133) (lf 3490133))) (node (node (lf 3288473609) (lf 9150611967044938924060) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1144039658134208576) (lf 105015642841239) (lf 105015642841239)) (node (lf 125909249589412) (lf 7305658332095684329492) (lf 125909249589412) (lf 125909249589412)) (lf 12214951990)) (node (node (lf 1279039888305635340) (lf 1008926169741606952) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019321196298414) (lf 8634112174264247173210) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144050661371723958) (lf 972862187813339162) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1144014369366392843)) (node (node (lf 810742502000967812) (lf 1144013269854847028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460469257547055112) (lf 7453223270889304653832) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3227943) (lf 891802893555384356) (lf 3227943) (lf 3227943)) (lf 15435874344))) (node (node (node (lf 79791760605864921497911300) (lf 17046683734) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 9150593969139103825978) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007636) (lf 7969741114352389636108) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 10403111059) (lf 819754091852234792) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 1117009263874179144) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040039) (lf 7969876226739257507860) (lf 2040039) (lf 2040039)) (lf 15436144742)) (node (node (lf 4228112411) (lf 8043591158634331406380) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (node (lf 3162371) (lf 7305676353091263610912) (lf 3162371) (lf 3162371)) (lf 125353654517824)) (node (node (lf 1035923583015338118) (lf 8412724202890844700724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 972852292208689160) (lf 1679437) (lf 1679437)) (node (lf 3506477) (lf 7305793449980110340134) (lf 3506477) (lf 3506477)) (lf 12080119860))))) (node (node (node (node (node (lf 155653) (lf 119858847760436) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 7822257256844736544822) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980293) (lf 7453313342881852227592) (lf 13758980293) (lf 13758980293)) (node (lf 3375413) (lf 855777391849898026) (lf 3375413) (lf 3375413))) (node (node (lf 9664798854) (lf 126458870415456) (lf 9664798854) (lf 9664798854)) (node (lf 3959857203) (lf 9150639005135377612858) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 828739301008605196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506533)) (node (node (lf 7748434236364146507923) (lf 981883680853491752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 1026940568519524424) (lf 136901614297269) (lf 136901614297269)) (node (lf 1630363545429098570) (lf 6789095455934860443670) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 16644137080)) (node (node (lf 1319071) (lf 837764093523214380) (lf 1319071) (lf 1319071)) (node (lf 15235342531) (lf 6124949611188743929864) (lf 15235342531) (lf 15235342531)) (node (lf 3318163) (lf 7010591498306157215776) (lf 3318163) (lf 3318163)) (lf 139646432968715))) (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 954863182198407222) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 6051198665889813790732) (lf 14698586323) (lf 14698586323)) (node (lf 3244351) (lf 891817184522125360) (lf 3244351) (lf 3244351))) (node (node (lf 112710479093893) (lf 1116978477548240924) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387137825643986964) (lf 1144026463994478656) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272225) (lf 675621315348185108) (lf 15101272225) (lf 15101272225)) (lf 3359091)) (node (node (lf 954862087519248516) (lf 1116994970222805032) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 974899) (lf 82470754451478) (lf 974899) (lf 974899)) (lf 112159246352424)) (node (node (lf 123156108116112) (lf 1026915279752052780) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289221) (lf 5903633718300100444168) (lf 117111747289221) (lf 117111747289221)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303)) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 15301640256) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9150620988537844842550) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551708356) (lf 6125012663782550487052) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162443) (lf 7969903268128231079992) (lf 3162443) (lf 3162443))) (node (node (lf 1302667) (lf 1053928081825726492) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 1053962166686400576) (lf 30239992635415) (lf 30239992635415)) (node (lf 8634112179769926238370) (lf 7231844334202947633172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 10470088732)) (node (node (lf 120407060603027) (lf 126450682888232) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 9371981933915436531796) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523800679) (lf 7969714100451206758426) (lf 8523800679) (lf 8523800679)) (lf 1053936880133685292)) (node (node (lf 29140078370853) (lf 9150404814656219037748) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 7231844327605877866504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3277083) (lf 7231952429390097743908) (lf 3277083) (lf 3277083)) (lf 12080021544))) (node (node (node (lf 188423) (lf 14227783764) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1008908577555415098) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 7969714092754625363980) (lf 53332287332425) (lf 53332287332425)) (lf 3473751)) (node (node (lf 10805715081) (lf 810742494416699432) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1144050653250650176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219110) (lf 7231889370199221420052) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 524299)) (node (node (lf 10537361557) (lf 1117015860944044072) (lf 10537361557) (lf 10537361557)) (node (lf 35738356228129) (lf 9150612004428334268512) (lf 35738356228129) (lf 35738356228129)) (node (lf 16711884985) (lf 7305793443383040573466) (lf 16711884985) (lf 16711884985)) (lf 1116994971498381370)) (node (node (lf 1368103) (lf 1035926877187407924) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7010510420318724866056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3457321) (lf 891803990382477350) (lf 3457321) (lf 3457321)) (lf 100067101294636)))) (node (node (node (node (lf 155659) (lf 128654940913716) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 8486340043499488362550) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (node (lf 3506485) (lf 7305739408983605051434) (lf 3506485) (lf 3506485))) (node (node (lf 352267) (lf 126459138850916) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 5771952192) (lf 12550840499) (lf 12550840499)) (node (lf 14698504347) (lf 7010591487311040937996) (lf 14698504347) (lf 14698504347)) (lf 3539303)) (node (node (lf 10182981046450943836164) (lf 837769590141796392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136351858475188) (lf 1035951066443415624) (lf 136351858475188) (lf 136351858475188)) (node (lf 15772434634) (lf 738672805482364950) (lf 15772434634) (lf 15772434634)) (lf 85766202163211)) (node (node (lf 12819095703) (lf 1008900880973955116) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 7231754255613330292744) (lf 1613893) (lf 1613893)) (node (lf 3211529) (lf 7305766425083811184672) (lf 3211529) (lf 3211529)) (lf 1117004867103031372))) (node (node (node (lf 1335435) (lf 12482953274) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 8412634131997808754742) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 6789068428839538032652) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 972886377069330480) (lf 3547567) (lf 3547567))) (node (node (lf 7527046280383705464964) (lf 8486313007608072929308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 1035944469373550656) (lf 101716973740181) (lf 101716973740181)) (node (lf 6913040483) (lf 693635709696950292) (lf 6913040483) (lf 6913040483)) (lf 3539315)) (node (node (lf 10256777031044682629126) (lf 116553870213160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532077) (lf 9150593979034708475980) (lf 1532077) (lf 1532077)) (node (lf 1666396739890462770) (lf 7969849206241004863510) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123151745089547)) (node (node (lf 3422871587) (lf 8412724198492798189612) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 6789077433839769534472) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 3178773) (lf 6789167521225479897124) (lf 3178773) (lf 3178773)) (lf 10469507100))) (node (node (node (lf 9463472261) (lf 17046683712) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 102259413745722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551593620) (lf 7231817308207136849932) (lf 118761551593620) (lf 118761551593620)) (node (lf 3342667) (lf 7969876249829001691198) (lf 3342667) (lf 3342667))) (node (node (lf 1433759) (lf 1008892084880998428) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1035951066443415616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603336999258325028) (lf 720657311621971988) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1138728)) (node (node (lf 8043618171440365453450) (lf 981896874993221672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 1117015860944044118) (lf 105015911309487) (lf 105015911309487)) (node (lf 7986667575) (lf 6789149501329412243482) (lf 7986667575) (lf 7986667575)) (lf 98965375156276)) (node (node (lf 88255274378863047984037892) (lf 918833285130879028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457193447558) (lf 720650714552205320) (lf 126457193447558) (lf 126457193447558)) (node (lf 3178785) (lf 828752498772082724) (lf 3178785) (lf 3178785)) (lf 589864))) (node (node (node (lf 1237127) (lf 139652204838996) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 9150503897146556252218) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438565960) (lf 7010501415318493364236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3359067)) (node (node (lf 1543675923) (lf 954857684640038952) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1117004865827602504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781959) (lf 81371242823700) (lf 16577781959) (lf 16577781959)) (lf 1106006)) (node (node (lf 10537312397) (lf 1144040757645852712) (lf 10537312397) (lf 10537312397)) (node (lf 4362477601) (lf 9372063005305799114848) (lf 4362477601) (lf 4362477601)) (node (lf 17114775742) (lf 6789140497428692369440) (lf 17114775742) (lf 17114775742)) (lf 9328836672)) (node (node (lf 88859811084653856798556166) (lf 981883680853770292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 747672312316477448) (lf 129207314784459) (lf 129207314784459)) (node (lf 3244331) (lf 7231952430489609371686) (lf 3244331) (lf 3244331)) (lf 119858310889516)))) (node (node (node (node (lf 548883) (lf 12214337590) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 954863182198341686) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101173905) (lf 882780301137838088) (lf 15101173905) (lf 15101173905)) (node (lf 3522871) (lf 7969876238833885413418) (lf 3522871) (lf 3522871))) (node (node (lf 1400971) (lf 136354877866086) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 126450682888256) (lf 12282388643) (lf 12282388643)) (node (lf 17114554527) (lf 7305766414088694906892) (lf 17114554527) (lf 17114554527)) (lf 3457387)) (node (node (lf 117108525670533) (lf 1008906378532012072) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1053967664244621384) (lf 34638576050203) (lf 34638576050203)) (node (lf 129207784521898) (lf 7305649325995941199894) (lf 129207784521898) (lf 129207784521898)) (lf 1144000075715018763)) (node (node (lf 10625612834976808796176) (lf 1144008871808335916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 630578722004631560) (lf 55531042054213) (lf 55531042054213)) (node (lf 3326217) (lf 7453376406470775062560) (lf 3326217) (lf 3326217)) (lf 1117015860944044043))) (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 9150539923744552026166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522516036) (lf 7453151215494289850380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211591) (lf 7305766438277950718008) (lf 3211591) (lf 3211591))) (node (node (lf 253963) (lf 837755296893321244) (lf 253963) (lf 253963)) (node (lf 12416622741) (lf 119852807929920) (lf 12416622741) (lf 12416622741)) (node (lf 15772459235) (lf 7305604288900155785236) (lf 15772459235) (lf 15772459235)) (lf 3473785)) (node (node (lf 100065692762246) (lf 136347495432232) (lf 100065692762246) (lf 100065692762246)) (node (lf 1417373) (lf 9372062994310682837068) (lf 1417373) (lf 1417373)) (node (lf 1859795) (lf 972859990266806294) (lf 1859795) (lf 1859795)) (lf 128652189450280)) (node (node (lf 15235063971) (lf 9150620983040286703660) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839556) (lf 675614718278418440) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 3162391) (lf 7969759141945038684196) (lf 3162391) (lf 3162391)) (lf 10469687324))) (node (node (node (lf 10000375941) (lf 14630469704) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 981886979388473402) (lf 11611234445) (lf 11611234445)) (node (lf 12618104419557713690646) (lf 6051252709085342334988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3391829) (lf 7453376426261984362564) (lf 3391829) (lf 3391829))) (node (node (lf 2214731789) (lf 9150566931048665137180) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1035953265466703936) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789605) (lf 747678905225494548) (lf 15369789605) (lf 15369789605)) (lf 12080734260)) (node (node (lf 18143888236557) (lf 125351037157416) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 1144050653250650198) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114783975) (lf 7453250302382673575962) (lf 17114783975) (lf 17114783975)) (lf 1116991672963498036)) (node (node (lf 125906229502117) (lf 1026919677798383668) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 6789140484234552836104) (lf 48933166948361) (lf 48933166948361)) (node (lf 3195173) (lf 7305793448880598712356) (lf 3195173) (lf 3195173)) (lf 14630469672))) (node (node (node (lf 40134926016521) (lf 15435874390) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226791) (lf 1116994970223034426) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007636) (lf 738667312084975628) (lf 136354476007636) (lf 136354476007636)) (lf 3490139)) (node (node (lf 10403094675) (lf 1035922479140667432) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1026937269984591944) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108012517094375590) (lf 7969822183543728963604) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15033171979)) (node (node (lf 2214846487) (lf 810742495758942252) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 991329) (lf 6789149504627947126816) (lf 991329) (lf 991329)) (lf 123151745286155)) (node (node (lf 127005875298467) (lf 8412697181293080428596) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995018) (lf 882780298319101960) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3375405) (lf 828753598283710502) (lf 3375405) (lf 3375405)) (lf 136350985551916)))) (node (node (node (node (lf 1138821) (lf 123157516910646) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1026920777310011446) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 972852293685411848) (lf 1728595) (lf 1728595)) (node (lf 3473723) (lf 891813885987192880) (lf 3473723) (lf 3473723))) (node (node (lf 80999653353768227677749252) (lf 819740897712603164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1008918473160097856) (lf 1482805) (lf 1482805)) (node (lf 17047486622) (lf 5682272796012252938260) (lf 17047486622) (lf 17047486622)) (lf 3285391)) (node (node (lf 954848892909928580) (lf 1144014369366392872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 1144040757645852744) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13503584176538181550126) (lf 7305658333195195957270) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100059182333963)) (node (node (lf 1008894837821505680) (lf 1053936877918814252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 6789068426640514777096) (lf 117111747289283) (lf 117111747289283)) (node (lf 3260685) (lf 6272640672762163413028) (lf 3260685) (lf 3260685)) (lf 1117019160754192486))) (node (node (node (lf 1409359877) (lf 14227767360) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 9150566945342316298294) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307530437) (lf 6789077436038792790028) (lf 119311307530437) (lf 119311307530437)) (node (lf 3342663) (lf 882806689416904760) (lf 3342663) (lf 3342663))) (node (node (lf 1187979) (lf 918820090991345692) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 136347495612480) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (lf 3383707)) (node (node (lf 50031738724379) (lf 5771952168) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 9150566961834990714964) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023543) (lf 6789122479731647971354) (lf 2023543) (lf 2023543)) (lf 810742494416699403)) (node (node (lf 12013887651) (lf 819754092523339828) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7969687068957837836296) (lf 56630151028807) (lf 56630151028807)) (node (lf 3293463) (lf 891802890870849572) (lf 3293463) (lf 3293463)) (lf 128653330300956))) (node (node (node (lf 13221666949) (lf 16643981384) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1053944574500143162) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 7010483400919983849484) (lf 66526426882133) (lf 66526426882133)) (node (lf 3539285) (lf 7969903275824812474438) (lf 3539285) (lf 3539285))) (node (node (lf 3288604689) (lf 9150620974244193681436) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1117019159478976576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 7453232284685629177876) (lf 1892455) (lf 1892455)) (lf 12483354682)) (node (node (lf 1279038238836817932) (lf 1035947767908483112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196298398) (lf 9150621008329054142554) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2039929) (lf 7010591495007622332442) (lf 2039929) (lf 2039929)) (lf 102258876825611)) (node (node (lf 1026919682631049378) (lf 954862082686779444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1477229061188648968) (lf 7969732104954111623176) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3260711) (lf 972867686848200740) (lf 3260711) (lf 3260711)) (lf 15704342568))) (node (node (node (lf 9740205152083120300038) (lf 125358956118106) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11215908654132681342992) (lf 9150611983537613340730) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 6789167508031340363788) (lf 1794139) (lf 1794139)) (lf 3375461)) (node (node (lf 12013723795) (lf 98960341893160) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 123151745466440) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040037) (lf 882786898207604756) (lf 2040037) (lf 2040037)) (lf 15435874315)) (node (node (lf 4228112407) (lf 8264952087519248678956) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (node (lf 3187075) (lf 7969759139746015428640) (lf 3187075) (lf 3187075)) (lf 126453166161984)) (node (node (lf 1035927981061849222) (lf 9150593965840568942644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 74774173057032) (lf 42336231399437) (lf 42336231399437)) (node (lf 3522861) (lf 7969876236634862157862) (lf 3522861) (lf 3522861)) (lf 12080185396))))) (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 837769592020877366) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 7969822176946659196936) (lf 13758980237) (lf 13758980237)) (node (lf 3391797) (lf 891806189405732906) (lf 3391797) (lf 3391797))) (node (node (lf 9664798852) (lf 128657893703776) (lf 9664798852) (lf 9664798852)) (node (lf 3557187603) (lf 9372062984415078187066) (lf 3557187603) (lf 3557187603)) (node (lf 1558295504352788506) (lf 855760899175481356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539301)) (node (node (lf 1220629) (lf 1008905279020367912) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 1053962166686400584) (lf 12416630964) (lf 12416630964)) (node (lf 1630363545429098538) (lf 7305604289999667413014) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 17046757502)) (node (node (lf 10671579287) (lf 9150422824656682041388) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 6272523563778688778248) (lf 14161633475) (lf 14161633475)) (node (lf 3547567) (lf 7231952427191074488352) (lf 3547567) (lf 3547567)) (lf 139647305891904))) (node (node (node (lf 1335431) (lf 12482773050) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1008906378532159542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 6124985642184786214924) (lf 14295916739) (lf 14295916739)) (node (lf 3309887) (lf 972881979022753840) (lf 3309887) (lf 3309887))) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387139475112755220) (lf 116554004594752) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1843361) (lf 6051225691885624573972) (lf 1843361) (lf 1843361)) (lf 3391859)) (node (node (lf 1237015) (lf 1144016568389681192) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1117004865827684428) (lf 105015911211163) (lf 105015911211163)) (node (lf 811091) (lf 7305739397988488773654) (lf 811091) (lf 811091)) (lf 9060401192)) (node (node (lf 2617548835) (lf 1116987273641639980) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 6051207670890045292552) (lf 125907840311429) (lf 125907840311429)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687)) (lf 98966515908636))) (node (node (node (lf 4630618117) (lf 15435874368) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9371981917422762115126) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708308) (lf 6272586616372495335436) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195211) (lf 909828287181176888) (lf 3195211) (lf 3195211))) (node (node (lf 1433739) (lf 1116978477548437532) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 1117012562409111616) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 7305631310497920057364) (lf 1876069) (lf 1876069)) (lf 10470121500)) (node (node (lf 6862900449933387776138) (lf 128649974579240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 9150639019429028773972) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523800663) (lf 6789140494130157486106) (lf 8523800663) (lf 8523800663)) (lf 1116987273641295883)) (node (node (lf 55528357437477) (lf 837768491032854580) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356253318) (lf 7305631303900850290696) (lf 13356253318) (lf 13356253318)) (node (lf 3293467) (lf 7305739405685070168100) (lf 3293467) (lf 3293467)) (lf 12214255656))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1026922976333332538) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 6125057699778824273932) (lf 66526963769429) (lf 66526963769429)) (lf 3490135)) (node (node (lf 1187977) (lf 819749693805658152) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 954875276826345544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400238163494748198) (lf 882786895388868628) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1105992)) (node (node (lf 10537361549) (lf 1117018059967332392) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 9371972933313251541088) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905708208312) (lf 7969876230037792391194) (lf 136905708208312) (lf 136905708208312)) (lf 112159514787904)) (node (node (lf 56628540153895) (lf 1116991671688036404) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 7231871349203642138632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3522857) (lf 909818389160394790) (lf 3522857) (lf 3522857)) (lf 11543248940)))) (node (node (node (node (lf 286731) (lf 136351522422836) (lf 286731) (lf 286731)) (node (lf 31339370061861) (lf 9150422830154240180278) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731147) (lf 7969849198544423469064) (lf 7449731147) (lf 7449731147)) (node (lf 3522869) (lf 7969822195638356869162) (lf 3522869) (lf 3522869))) (node (node (lf 614411) (lf 136354743648356) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 119852807815232) (lf 12148170915) (lf 12148170915)) (node (lf 120410617757850) (lf 7231952416195958210572) (lf 120410617757850) (lf 120410617757850)) (lf 3359083)) (node (node (lf 10182981059645083369476) (lf 100059853537320) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16644513974) (lf 1053965465221333064) (lf 16644513974) (lf 16644513974)) (node (lf 15772434602) (lf 6789140491931134230550) (lf 15772434602) (lf 15772434602)) (lf 85771235622940)) (node (node (lf 1302679) (lf 1026915279751872556) (lf 1302679) (lf 1302679)) (node (lf 46734143692867) (lf 7305541231908302716936) (lf 46734143692867) (lf 46734143692867)) (node (lf 3227913) (lf 7969849211738563002400) (lf 3227913) (lf 3227913)) (lf 126452897726550))) (node (node (node (lf 1597579) (lf 123157785346106) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 9150503894947532996662) (lf 129205167038635) (lf 129205167038635)) (node (lf 981901281160872082) (lf 7010429357724455305228) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195205) (lf 108859033698352) (lf 3195205) (lf 3195205))) (node (node (lf 7527046286980976582794) (lf 9150395794262824747036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170917) (lf 1053958868151468096) (lf 12148170917) (lf 12148170917)) (node (lf 7181475939) (lf 6789095454835348815892) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 123151745286184) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1532061) (lf 8486529206778466173004) (lf 1532061) (lf 1532061)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651)) (lf 125351036780555)) (node (node (lf 11208532131) (lf 8486511174787770613804) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 7231799291609604079624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 3195157) (lf 7010528450110397169700) (lf 3195157) (lf 3195157)) (lf 10469572636))) (node (node (node (lf 10000343173) (lf 13690830920) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 918836583665762362) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48934106488855) (lf 7305604284502109274124) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457357) (lf 7969885257028256448574) (lf 3457357) (lf 3457357))) (node (node (lf 783713206245867654) (lf 1026906483658915868) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 105015777091751) (lf 1053965465221333056) (lf 105015777091751) (lf 105015777091751)) (node (lf 1603336999258325028) (lf 7231862348601457147924) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 11543830572)) (node (node (lf 8043618172539877081226) (lf 1117004865827602472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1117019159478976598) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114800375) (lf 7305658335394219212826) (lf 17114800375) (lf 17114800375)) (lf 98965106786356)) (node (node (lf 88255274414891845003001860) (lf 98961818386484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 3211553) (lf 7231979450987862016036) (lf 3211553) (lf 3211553)) (lf 13690830888))) (node (node (node (lf 1368199) (lf 14630469718) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 9371864826031473524794) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 7305649320498383061004) (lf 136904298930389) (lf 136904298930389)) (lf 3391835)) (node (node (lf 1812111379) (lf 94563771711528) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 116554004594760) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 7010591491709087449108) (lf 16577781927) (lf 16577781927)) (lf 1138774)) (node (node (lf 720662262378037388) (lf 1117021358502264872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238511067168) (lf 9371981942711529554020) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1040505) (lf 7231862355198526914592) (lf 1040505) (lf 1040505)) (lf 119852807749643)) (node (node (lf 88859811120685952419553286) (lf 1026919677798563892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 765686706665242632) (lf 129207314768067) (lf 129207314768067)) (node (lf 3260715) (lf 7305739406784581795878) (lf 3260715) (lf 3260715)) (lf 123156845821996)))) (node (node (node (node (lf 548899) (lf 12214403126) (lf 548899) (lf 548899)) (node (lf 10920724719606218145828) (lf 100061330014262) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679505) (lf 7969885227341442498568) (lf 1679505) (lf 1679505)) (node (lf 3359035) (lf 7969903260431649685546) (lf 3359035) (lf 3359035))) (node (node (lf 1663115) (lf 139653412798566) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 128649974579264) (lf 12282388627) (lf 12282388627)) (node (lf 17047486682) (lf 7305793435686459179020) (lf 17047486682) (lf 17047486682)) (lf 3539307)) (node (node (lf 117110136348821) (lf 1026920777309929512) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 1117018059967332424) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69826438324327) (lf 7969732112650693017622) (lf 69826438324327) (lf 69826438324327)) (lf 94567060045864)) (node (node (lf 10625756950164884652048) (lf 954857684640268332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 5534689829625983565832) (lf 55531042086981) (lf 55531042086981)) (node (lf 3178765) (lf 7969885240535582031904) (lf 3178765) (lf 3178765)) (lf 1144037459110920203))) (node (node (node (lf 7158066364012550996100) (lf 139650460008506) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 9371900852629469298742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522515988) (lf 7969660049559096819724) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227975) (lf 7969849224932702535736) (lf 3227975) (lf 3227975))) (node (node (lf 385055) (lf 8486340029205837201436) (lf 385055) (lf 385055)) (node (lf 101716973625493) (lf 123151745466432) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789635) (lf 7969687075554907602964) (lf 15369789635) (lf 15369789635)) (lf 3187075)) (node (node (lf 100066162565254) (lf 139646432968744) (lf 100066162565254) (lf 100066162565254)) (node (lf 102266662387868) (lf 1008922871206690900) (lf 102266662387868) (lf 102266662387868)) (node (lf 1859763) (lf 6051252716781923729434) (lf 1859763) (lf 1859763)) (lf 136348502523944)) (node (node (lf 11476983971) (lf 9371981911925203976236) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 5903651732698609958920) (lf 1630279) (lf 1630279)) (node (lf 3211543) (lf 828752495148138532) (lf 3211543) (lf 3211543)) (lf 119857237147676))) (node (node (node (lf 11074117765) (lf 15033172040) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 1008908577555349562) (lf 11611185293) (lf 11611185293)) (node (lf 1777753) (lf 6125039685380314759180) (lf 1777753) (lf 1777753)) (node (lf 3424597) (lf 7969885260326791331908) (lf 3424597) (lf 3424597))) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1053967664244621376) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909316706469) (lf 6789149498030877360148) (lf 125909316706469) (lf 125909316706469)) (lf 12214919222)) (node (node (lf 15944730714125) (lf 126450683002920) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833759) (lf 9150593986731289870426) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114783927) (lf 765696606430642202) (lf 17114783927) (lf 17114783927)) (lf 1144013269854748683)) (node (node (lf 125905692565637) (lf 1035926877187342388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 7231862342004387381256) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407)) (lf 15033172008))) (node (node (node (lf 9740061023700435124228) (lf 15704342614) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416605737) (lf 1144016568389910586) (lf 35737416605737) (lf 35737416605737)) (node (lf 16644776148) (lf 6789149493632830849036) (lf 16644776148) (lf 16644776148)) (lf 3539291)) (node (node (lf 12013707411) (lf 1053936877918584872) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1035944469373550664) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 7305793440084505690132) (lf 1892581) (lf 1892581)) (lf 15301640203)) (node (node (lf 4228128799) (lf 7822230229749414133804) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 9372063008604333998182) (lf 5033746499) (lf 5033746499)) (node (lf 991297) (lf 7305658338692754096160) (lf 991297) (lf 991297)) (lf 123154631229504)) (node (node (lf 127005875364007) (lf 8486484157588052852788) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 891787497708060680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3440941) (lf 7305766428382346068006) (lf 3440941) (lf 3440941)) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1035927976698970166) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 5534689831825006821388) (lf 5839167571) (lf 5839167571)) (node (lf 3506491) (lf 909828284765110320) (lf 3506491) (lf 3506491))) (node (node (lf 81000833945388945089052676) (lf 85766202261532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 1035940071326974016) (lf 31339638579237) (lf 31339638579237)) (node (lf 17047437470) (lf 6124994653782087483412) (lf 17047437470) (lf 17047437470)) (lf 3309935)) (node (node (lf 954862087519248530) (lf 102258876825640) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325099) (lf 1117021358502264904) (lf 12819325099) (lf 12819325099)) (node (lf 110621361574202983892762670) (lf 7969741119849947774998) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 102263909990440)) (node (node (lf 123156108132508) (lf 1116987273641525292) (lf 123156108132508) (lf 123156108132508)) (node (lf 125907840311491) (lf 7231790284410349322248) (lf 125907840311491) (lf 125907840311491)) (node (lf 3293453) (lf 747687701318516772) (lf 3293453) (lf 3293453)) (lf 1117021359777448042))) (node (node (node (lf 2483101701) (lf 704576) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9150593966940080570422) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 7305586270103599759372) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408201) (lf 7453376419664914595896) (lf 3408201) (lf 3408201))) (node (node (lf 1187975) (lf 1008892084880932892) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 139646433148992) (lf 34638441930791) (lf 34638441930791)) (node (lf 15504007331) (lf 720657307461222420) (lf 15504007331) (lf 15504007331)) (lf 1105931)) (node (node (lf 85231410240267290920763402) (lf 119852807815208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 9150593983432754987092) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495)) (lf 94562295316491)) (node (node (lf 15235113123) (lf 7527091336166825705524) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 6051252706886319079432) (lf 56630687899719) (lf 56630687899719)) (node (lf 3162395) (lf 909817289648767012) (lf 3162395) (lf 3162395)) (lf 136349911810076))) (node (node (node (lf 13221798021) (lf 17046683720) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1116994970222854202) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 7231844329804901122060) (lf 53332287348809) (lf 53332287348809)) (node (lf 3359063) (lf 972886378545872966) (lf 3359063) (lf 3359063))) (node (node (lf 9731940489) (lf 9371981903129110954012) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 1144040757645852736) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808365607) (lf 7969741118750436147220) (lf 61029808365607) (lf 61029808365607)) (lf 12482723851)) (node (node (lf 88521223397525) (lf 1117012562409111592) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196232862) (lf 9150639022727563657306) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1693419988264353848) (lf 7231952423892539605018) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 102263910039610)) (node (node (lf 1026915284114751620) (lf 981883680853655604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 738665113061720072) (lf 1663051) (lf 1663051)) (node (lf 3309863) (lf 6789167522324991524902) (lf 3309863) (lf 3309863)) (lf 16643981352))) (node (node (node (lf 79174032212100) (lf 136354072559706) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681310224) (lf 9371972912422530613306) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 190221619183690) (lf 7010528436916257636364) (lf 190221619183690) (lf 190221619183690)) (lf 3391845)) (node (node (lf 14161207443) (lf 98960878764072) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 125351037157448) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644882660) (lf 7969885233938512265236) (lf 16644882660) (lf 16644882660)) (lf 16643981319)) (node (node (lf 10805829787) (lf 8486313016404165951532) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 3195139) (lf 828750296124882976) (lf 3195139) (lf 3195139)) (lf 128649974513675)) (node (node (lf 1035927981531652230) (lf 9371981916323250487348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199620) (lf 7010591485112017682440) (lf 182524098199620) (lf 182524098199620)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801)) (lf 112162266251316))))) (node (node (node (node (node (lf 548869) (lf 125356405981236) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 8264979114614571089974) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758931085) (lf 828737105609293832) (lf 13758931085) (lf 13758931085)) (node (lf 3424565) (lf 972870983906361386) (lf 3424565) (lf 3424565))) (node (node (lf 106507) (lf 136354475212896) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 112155286896704) (lf 3959873587) (lf 3959873587)) (node (lf 14698569931) (lf 891789696731316236) (lf 14698569931) (lf 14698569931)) (lf 3359079)) (node (node (lf 46732801187861) (lf 1035926877187244072) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 1117012562409111624) (lf 136351858475188) (lf 136351858475188)) (node (lf 1630361895557480490) (lf 7305631311597431685142) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 17046683659)) (node (node (lf 12819095707) (lf 94562832351276) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 630578717843881992) (lf 15235375299) (lf 15235375299)) (node (lf 3383707) (lf 7305739403486046912544) (lf 3383707) (lf 3383707)) (lf 125353654517832))) (node (node (node (lf 1597575) (lf 12482838586) (lf 1597575) (lf 1597575)) (node (lf 96218878664867) (lf 1026920777310076982) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 891820483057057840) (lf 3350935) (lf 3350935))) (node (node (lf 6346382602072256233604) (lf 810733699129049116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622771) (lf 981901273039798336) (lf 12416622771) (lf 12416622771)) (node (lf 15101272225) (lf 6125012668180596998164) (lf 15101272225) (lf 15101272225)) (lf 3424627)) (node (node (lf 47832447049751) (lf 4832362536) (lf 47832447049751) (lf 47832447049751)) (node (lf 855786745484361882) (lf 8486484170782192386124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811059) (lf 7969822184643240591382) (lf 811059) (lf 811059)) (lf 119855827861544)) (node (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 6124994647185017716744) (lf 125908377182341) (lf 125908377182341)) (node (lf 3293455) (lf 7453232293481722200100) (lf 3293455) (lf 3293455)) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 15704342592) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 9150639002936354357302) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 972894631594852500) (lf 6789095450437302304780) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244363) (lf 972878681964478520) (lf 3244363) (lf 3244363))) (node (node (lf 1302663) (lf 1144000075715313692) (lf 1302663) (lf 1302663)) (node (lf 93696104730989123407855654) (lf 1144034160575987776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 195719848542276) (lf 7453205263087864905748) (lf 195719848542276) (lf 195719848542276)) (lf 1105960)) (node (node (lf 8043492070650799079562) (lf 136347495497768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 9372062998708729348180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7986798679) (lf 7305649328194964455450) (lf 7986798679) (lf 7986798679)) (lf 1116987274916986924)) (node (node (lf 55528894308389) (lf 9150422829054728552500) (lf 55528894308389) (lf 55528894308389)) (node (lf 126457193447558) (lf 7453205256490795139080) (lf 126457193447558) (lf 126457193447558)) (node (lf 3375389) (lf 7453313358275015016484) (lf 3375389) (lf 3375389)) (lf 12482723880))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1035930175722291258) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 6272631652368769122316) (lf 66526426865737) (lf 66526426865737)) (lf 3178841)) (node (node (lf 1319057) (lf 94562295316520) (lf 1319057) (lf 1319057)) (node (lf 9076626847213796245654) (lf 1008918473160097864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007367) (lf 891794094777827348) (lf 15504007367) (lf 15504007367)) (lf 1138760)) (node (node (lf 10805813397) (lf 1144039658134208552) (lf 10805813397) (lf 10805813397)) (node (lf 4362592305) (lf 9150621011627589025888) (lf 4362592305) (lf 4362592305)) (node (lf 2089087) (lf 7453376403172240179226) (lf 2089087) (lf 2089087)) (lf 116553870213131)) (node (node (lf 30239724199971) (lf 8043699249423435006004) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 7305658325498614562824) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162411) (lf 972868784883105830) (lf 3162411) (lf 3162411)) (lf 11543314476)))) (node (node (node (node (lf 548875) (lf 139650057355316) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 100060390490166) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 7305793433487435923464) (lf 7449731143) (lf 7449731143)) (node (lf 3408183) (lf 7969849217236121141290) (lf 3408183) (lf 3408183))) (node (node (lf 1155211) (lf 139653278580836) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 123151745351744) (lf 12148170899) (lf 12148170899)) (node (lf 17114603739) (lf 7305739392490930634764) (lf 17114603739) (lf 17114603739)) (lf 3391851)) (node (node (lf 117108525670547) (lf 100060390408232) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513972) (lf 1117015860944044104) (lf 16644513972) (lf 16644513972)) (node (lf 15772237994) (lf 7010501420816051503126) (lf 15772237994) (lf 15772237994)) (lf 1008892084880637963)) (node (node (lf 1564831) (lf 1035922479140831276) (lf 1564831) (lf 1564831)) (node (lf 46734412161093) (lf 7453115184498247565320) (lf 46734412161093) (lf 46734412161093)) (node (lf 3260681) (lf 7305793446681575456800) (lf 3260681) (lf 3260681)) (lf 136348770959446))) (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 9371864823832450269238) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (node (lf 3227973) (lf 118754638495792) (lf 3227973) (lf 3227973))) (node (node (lf 7527046286980775231620) (lf 819740898383806492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 1117009263874179136) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181492323) (lf 7010456383720266088468) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 84023517546408279781031942) (lf 125351036977192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482925) (lf 9150611993433217990732) (lf 1482925) (lf 1482925)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635)) (lf 126452897726504)) (node (node (lf 11476967587) (lf 9150593961442522431532) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 7305586267904576503816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 3227925) (lf 7305676355290286866468) (lf 3227925) (lf 3227925)) (lf 112160655638556))) (node (node (node (lf 11074084997) (lf 14227767368) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 954865381221597242) (lf 11611234469) (lf 11611234469)) (node (lf 12618104419557713788998) (lf 7453178237092054122508) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490125) (lf 891817187206545470) (lf 3490125) (lf 3490125))) (node (node (lf 1187857) (lf 9150503880653881835548) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1117015860944044096) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848296484) (lf 7969732111551181389844) (lf 195719848296484) (lf 195719848296484)) (lf 11543085067)) (node (node (lf 1286173) (lf 1117009263874179112) (lf 1286173) (lf 1286173)) (node (lf 140200551866551) (lf 1144040757645852758) (lf 140200551866551) (lf 140200551866551)) (node (lf 16712130791) (lf 7969741122048971030554) (lf 16712130791) (lf 16712130791)) (lf 1026919677798285323)) (node (node (lf 125905692565667) (lf 981883680853590068) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 6272631650169745866760) (lf 40136939708425) (lf 40136939708425)) (node (lf 3244321) (lf 7305766427282834440228) (lf 3244321) (lf 3244321)) (lf 14227767336))) (node (node (node (lf 1630343) (lf 15033172054) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 9150539925943575281722) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 7453223273088327909388) (lf 136354476007636) (lf 136354476007636)) (lf 3440987)) (node (node (lf 1812127763) (lf 981879282806915112) (lf 1812127763) (lf 1812127763)) (node (lf 35737953558581) (lf 981901273039798344) (lf 35737953558581) (lf 35737953558581)) (node (lf 15503777959) (lf 7231952420594004721684) (lf 15503777959) (lf 15503777959)) (lf 14630469643)) (node (node (lf 1302559) (lf 1144050653250650152) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9150639028225121796196) (lf 1597507) (lf 1597507)) (node (lf 1040481) (lf 7305649331493499338784) (lf 1040481) (lf 1040481)) (lf 119856096297024)) (node (node (lf 88859811120685952352403462) (lf 1035926877187522612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 7969759126551875895304) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3309867) (lf 7453313359374526644262) (lf 3309867) (lf 3309867)) (lf 125355869110316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560447045686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 981884780365217846) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1843345) (lf 891787500392595464) (lf 1843345) (lf 1843345)) (node (lf 3391803) (lf 855785088431358000) (lf 3391803) (lf 3391803))) (node (node (lf 1155085) (lf 136355146301546) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 136347495497792) (lf 12550824099) (lf 12550824099)) (node (lf 15034171550) (lf 7969876222341210996748) (lf 15034171550) (lf 15034171550)) (lf 3162479)) (node (node (lf 117110136283269) (lf 1053942375476805672) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 1053968763756265544) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13503516619794991923246) (lf 747680004737122326) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328481320)) (node (node (lf 10625756967207516225552) (lf 1008900880974020652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 5682263782215928414216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 3195149) (lf 891800694532128800) (lf 3195149) (lf 3195149)) (lf 1117018059967332363))) (node (node (node (lf 1089541) (lf 589888) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810634) (lf 1116992771199778870) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531270608053633044) (lf 666609718046916620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260743) (lf 7305793459875714990136) (lf 3260743) (lf 3260743))) (node (node (lf 647199) (lf 9150422815860589019164) (lf 647199) (lf 647199)) (node (lf 12148056213) (lf 125351037157440) (lf 12148056213) (lf 12148056213)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603)) (lf 3219847)) (node (node (lf 819742003734659206) (lf 112155286896680) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1026937269984608340) (lf 1564735) (lf 1564735)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691)) (lf 136347495235595)) (node (node (lf 12013854883) (lf 9150638997438796218412) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 6789095448238279049224) (lf 47833655337027) (lf 47833655337027)) (node (lf 3227927) (lf 855774093315014692) (lf 3227927) (lf 3227927)) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 15301640264) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 1026922976333267002) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287348821) (lf 6272613637970259607564) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473749) (lf 891820485741428804) (lf 3473749) (lf 3473749))) (node (node (lf 2214731785) (lf 8486529180390187106332) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 1117018059967332416) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369543845) (lf 7231871355800711905300) (lf 15369543845) (lf 15369543845)) (lf 12214255627)) (node (node (lf 18143888187405) (lf 136347495612456) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 9150612001129799385178) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577781943) (lf 891797393312710682) (lf 16577781943) (lf 16577781943)) (lf 100059853537291)) (node (node (lf 125906229436549) (lf 1116991671687970868) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477220814650114056) (lf 7305649318299359805448) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3211559) (lf 7969885242734605287460) (lf 3211559) (lf 3211559)) (lf 15301640232))) (node (node (node (lf 9740205138888510980100) (lf 16643981398) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91880723694654925561987088) (lf 9150566947541339553850) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16644833497) (lf 7305658327697637818380) (lf 16644833497) (lf 16644833497)) (lf 3318163)) (node (node (lf 14161191059) (lf 1116987273641295912) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 1053958868151468104) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711999717) (lf 7453367392674450538516) (lf 16711999717) (lf 16711999717)) (lf 15301959780)) (node (node (lf 2080595991) (lf 810742496698466348) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 9372063010803357253738) (lf 13356277955) (lf 13356277955)) (node (lf 794689) (lf 7969741125347505913888) (lf 794689) (lf 794689)) (lf 125351036977163)) (node (node (lf 819750800901554310) (lf 9150566944242804670516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 909801896485978120) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3457325) (lf 7969849215037097885734) (lf 3457325) (lf 3457325)) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 128655075131446) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1116992771199598646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 5682263784414951669772) (lf 6107603027) (lf 6107603027)) (node (lf 3522875) (lf 972878680487821360) (lf 3522875) (lf 3522875))) (node (node (lf 81000834017446539126980612) (lf 85766739132444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 1053954470104891456) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1843297) (lf 6272568606372032331796) (lf 1843297) (lf 1843297)) (lf 3342703)) (node (node (lf 954862087049461892) (lf 102259413696552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325083) (lf 1144050653250650184) (lf 12819325083) (lf 12819325083)) (node (lf 974947) (lf 891795194289455126) (lf 974947) (lf 974947)) (lf 4295294987)) (node (node (lf 1008894837821505680) (lf 9150503889449974857772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182403) (lf 7305577260705321746440) (lf 125908377182403) (lf 125908377182403)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383)) (lf 1144050653250650123))) (node (node (node (lf 4630585349) (lf 14630469696) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 9150611981338590085174) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 7969669056758351577100) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457353) (lf 7969885253729721565240) (lf 3457353) (lf 3457353))) (node (node (lf 1302673) (lf 1026906483658850332) (lf 1302673) (lf 1302673)) (node (lf 34638441930775) (lf 1026940568519524416) (lf 34638441930775) (lf 34638441930775)) (node (lf 15772442819) (lf 6789122476433113088020) (lf 15772442819) (lf 15772442819)) (lf 9060024331)) (node (node (lf 85232590831888008332066826) (lf 123151745351720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 9150611997831264501844) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121147479) (lf 7231844337501482516506) (lf 8121147479) (lf 8121147479)) (lf 94567328645164)) (node (node (lf 8338730055520019054755) (lf 8043600170231632674868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 6125039683181291503624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3195163) (lf 972867685371478052) (lf 3195163) (lf 3195163)) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 116561923440716) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1144016568389730362) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 7305631306099873546252) (lf 66526963769431) (lf 66526963769431)) (lf 3408215)) (node (node (lf 10805715085) (lf 9150638988642703196188) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 1117021358502264896) (lf 135801968320663) (lf 135801968320663)) (node (lf 56631493189671) (lf 747678909386244116) (lf 56631493189671) (lf 56631493189671)) (lf 12483387450)) (node (node (lf 10805813403) (lf 1026943867054456872) (lf 10805813403) (lf 10805813403)) (node (lf 1144019320927797406) (lf 9372063002007264231514) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16712130777) (lf 7305739400187512029210) (lf 16712130777) (lf 16712130777)) (lf 1053944576715079738)) (node (node (lf 1026919682161262724) (lf 1008905279020531764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 747672308155727880) (lf 58829979623499) (lf 58829979623499)) (node (lf 3326247) (lf 828753594659766310) (lf 3326247) (lf 3326247)) (lf 17046683688))) (node (node (node (lf 79174032212100) (lf 139652607492186) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 190221619183642) (lf 7453250294686092181516) (lf 190221619183642) (lf 190221619183642)) (lf 3424613)) (node (node (lf 12013756563) (lf 954862082686615592) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 136347495612488) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925227) (lf 909808495971876884) (lf 1925227) (lf 1925227)) (lf 16644104312)) (node (node (lf 10805829783) (lf 9150404810258172526636) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (node (lf 3227907) (lf 891800691847594016) (lf 3227907) (lf 3227907)) (lf 128652189450304)) (node (node (lf 8486322024707295297670) (lf 9372062981116543303732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 7231952413996934955016) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3211569) (lf 972868786359828518) (lf 3211569) (lf 3211569)) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p24613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187e315861e8c1b18ac30645fb8c5617ea2f2c62b0bc919ce33c86728ccb19e433246598cf21962327c6790c9d190633c86408b9319e42e446938d421a4a344c6a10d111936350864c8c7f1a8431f46818d421a022c0c6bb0b011a3635d868c8d0f1aec34346278c4e1a7a33bc6770d3919a634d86688ba31a6c2e8457d8d6e15f2316c6b70c59174e35b85d28a571aac29546a38d5214aa2c0c6a30a55005e2c080168aff15fc00b457d8afa005a2bcc579002d3c8606b80611e413d56189817904ca0d1a76ac0ef00c63b527a8c1711ea13a5e0498e969d33024c74c4e8f81263a3a057c08f015d02ae04780aa83ef01b40fb43f1812a0fc21fac09507e907ee03681fa83f301b40fc41fd80da07f211dc093047508ce0498232846b024c11a4237812608da738c0931ce108e60498238826b01ac09a413780d604da041c069010502a604780a8814f023c05340ad811e02b2099c06b026504c603581309cdf024473741478122051a0a2c0910289052e048814a879301bc1e44f5386fe0f120ffc06d03fd3c8679080749ea30224076815102793d3e25f80349e9b18242fbc6a10bed3bee06c8efa9e97129473f4f49894606721e5c06f07953d1e0c1849c9e8b158c23b46258cee1892760c0d91d9d192e313864a8b7b1ad42de45db810e03541228043013516960758128876300c41d840b98b4a02e22dbc04b00d2176a2c1c583013d021602880848b631a6c2d845a380c202e403085a30d5a16dc76081289e870d940c94f4187be24f279fc6310b113cce0368f329e7b0dd47984ee19dc202e2319c6330c8b1adc32243f3812a0fca771c0b91dc604aa79dc2c51d9d3ce601c809e8b4f02e42d38f378cee1a7428d4f358172168c2c680789e6713bc1e445a98b5202e2798c50107c93b0615d81f68b3f167c05c46b9847a09e2352cec103d5177635c86a50a5516762ce85dc92170cec4854e8380b23a0a797c061040a00f403a4f2d81ae082412e8ece84fb0d9413e4ecf80c23bbc33b85dd03d200440028ece9ddf01842c885bb1ddd3b8677081ec9e573b942e045ef8cee17ba794c06b031a04c2317c6ad0c5d18ee313863a9e4f3ad478845838b0602e2792c05504a23c8e0d781d88b43168405c4f219e0a064a78fc1ad1dad3c762c68598843f0c4c10f4f1b8116087a30bc6b90c2d3c6603080d702e6064c0948ee50b9d3c5e2f7859d8cee16722f1c6a10bc53bfe14181c31dfd19b635c866c9e2b169c05c46538d72194a789c28305413c46141829e96ef15d45bb45ad8b5a1adc2c5457b81ba15ea787c13b1e153c3615a81d89e170a0c77f45e78d6a179a784c5751325013e027807e9e0f01a407280828bb31ab42ec4f058b9e1636356858c9e0705440c94efb80ca082477d4f0180c602e4771812e9dff0a7c75583168c2b1aec30a4efd81ce129c0d04eeb95be15b457045978b2e3bac13c4efb807601d277cc6b70b2d17f62fe82789def1324762c52b1d8a19ea2f4c6b70bd13b8677085d89de301947784ef582e2054c2eac0b9013a160e2cf86b50b2915ee047804b014d001e2ea85dd0af6160c2c48639000d3bce2d180b8800f001c03c46358d5a18d2778c1a903d53bbe03a800302513bb602780809dd71adc2ff407d809a01f273ec04d1cf93ba604a80cc9dcf3b8c05c4edf9dbe02e2772c6ad0b6d3b8e2db8ee18d5a168a76fc5a509ce04a276ec0b90b4e09ec300c5830c01001e00383c08b671ad42d94edb80c600f406b8ed980ea3afe05c8ebf0b113b5e139806d059a07da2e1c69b0b853b2e76585d49dab05dc0944ed38d6a17522dfc6b70b7d18c635a86309da3172c0ca4149812205222edc0dd00f916e62dc869b0bb53b3e09480751d9b16cc765c6b50b113b262e68ec78d6e16b2762c6bb0d45078604981e087ef02541fb4ec38b061772347c6b90d1d3b062ee80b90b06169a0f0c271046d076e0ed801f03c1053604880f9029909de13b85fd817217f475fc6b50b3d3af60368273035a07da75dc06d04e606b40fc4eb9804200cc0ec461380a201fa1adc09102990d661ad80cb06b116162c286129d573aac30a4eb7836e06e429c4eb58d5e181635c86049d67039c0cf4eb18a8e0ef42274eaf831e126a756c1b100693aae35d86029d53107c21a46a78d4e14aa32ac6b10ca919ae2a6856a8b0f161c335847c9d4f11fc18b8ea58ce619e430e4ea38ca23a8635d866a9d3f11fc295866f0d621a9a74ec6510cbb1aec32e44c3898614e2303c6b10c0d3a6e210847e898700bc01884c29d3309c41194e9784de08d274ac4591d2710742194e91803a00c41d54e8f835e093c1194e8d86fe0fba745c09506fe0fda744c0f102313a1e08c802f03bd3a1605f84968c431ad431044e78d3616e21e3c3c709ce13ac29c41b1836206cc29c43c580de0f12741c2b502313a0607b842c9cff060c24b4e7d81c6020273dc0f10235068e05e80c7033d06760d180bf033939e62a68564810301a404043ef812a0fba73ac09506f239d273bc06f06ee0f1a03fc06901ca01fa73ac40307dd39ce0eb81d1006939c60da82328cfb1ae433e4e6f8202051a736c425084e00d2735c28706720c520ffc1b504de07fa734c42108f9399e22e8e5e9ccb399422f8461151d399654584691569398e55d8acf08ba2a5a730c1e505ea085272fc3bd07a9) (q (ReplayFast.packedGroup 6 0x13403f5065888a112c21283aca0c70e4c818c4ad098d14862908523206141861c884c683030604800505f87d6102282ec4ab098e0ff482dc64f0d05416625982290a190ec600e83b0a0af071413a824ca0ab015c0574e3b9c76301c1e78e40a0a72f846f583cf1bd941466ee8def0a0237ca827c4ad209b13247eccfd90d09368615f8da0a097154c2b55049838a133a351c6a3208f196421950458cb21a8a657c1c91e2132b60f28d4a98b732fc65681531855315e657860a9873315c62d83131871410e26490418d02182281fc281054140f665b8153184530e604780911872316a642c243047e321281dc6051e2136de63582411b6d32a60e28d5a98af024c6548c5702a6055465d4c579952023c0498c2702a2315a81cc4ad043a141281bc3df08f9326e04a8091193540d6256821d07be141a818c43505423406306865a9937108c2464c39a0620b1464d8d0102ae30e2819c03900e940c604780911a6e329c0ab8c42a05b1a042634d39838a3f92654c08f012602446228d3902ae32a26adc4ad099134f604a80930a1d33068168d5a98b7023c0488c49989240c4660815518b5183e30b860e9893312469e4caf8cb210d23bac5730ee931266578157189140c60a88153185940be0aa8c62a05b322c0a98d82a05733cc6b08155192140a613781b503f13b367668128a04f015c05550258c2a0c520ddc1bb037a14e2811c08b04b63c52810c1ad03f1407e7ed901d866602a21f2c40b06ea0f0c31983e4a037128c24d457980ca06942bc5019881a0dd427083c2a02f03bc771501581aa036c5bf5013830e0c940a2501189fe08d2807c183019940360d78232a01700c47f98e6d0235402625684cca00f01747b84f1b84ba098466f4f178482026c78b8f1aa00b14041f150039e3a026a79ec0491e7914662808518a003024c13880cc9fff143474545ad87a610c42d680769ffb03ac0778c1e8b5b16b40854ffb84aa0762771c0631dc53fe612081a91e353fde02e80349feb069c1218f1a9fe712ec7f8c5570a713fbe12d81a7047e0882773c18501f204da096c1731dce04b27f6c187064a09c41ab4feb864a3a627f4c551060615927f3cdf1057e34727f2c4ab09913f8e20e845708693f86343867a9def12ac77b412381e6051208ec123003a04727efc42308853f762368fd687670dfc1e543a9875200841d94fdb81c202aa7ecc60d053d3f5e21184449fab108c224431986760c627e9c28905713f461d084d89f9f3aac78946558caa18627e6c4b30a153f2e08984489f9312dc25a80349f8f041c0ad4fc58bf6092a2e3c6150b8d3f0e116850c8c9b19343384fc185060c6a7dfc1af04693eee046808b1f7505660448087032205627dec41701993eee25685069d87107c241463980ca18e431a8ec31de600340f54fb9811a10342cf4fb7803a07627dac05701510d2618983489f670ad402c81de9eff039c7bf4fb187823cfc03c4faf8306039c0664fad8082018c0698fab0b4a16cc2ca4fab82ae026a1a3c25f06ca0d1a7d4c4b90a153e9e12f83651e2a18941a34c61978e38ac1e98e26978f0f3c1e88e28971f2e3c5e380d118c12e3e06b80d3171d3e9602580a89f47024424780cd0046051a7d0c18501f20512737c4891cdd3dce04d8f7303293e7e0bd82c502513e7619881da9f370ddc1e24f4f89823d3a7ccc56709393e5e1c183810a713e56198811a9f273d5c18a4f918cfe19bc23e4ecb834a3cbc76581e89f1f12940d04f8d805e04627c5c0771f133c7404e4f8785760cac1ab4f85803a0202768c5b31da13e0e06581989f03099c7794f7f894a067a7bec18f06ad3dee189817902793de61b883be9eef3bc42ef86270a2d3dd60ca809d1ee73be42e64f719d0e0eba7b7c47b1e953db625985109ed716bc2cc4f059e0a06527b4c5bd027d3b062c685af1dca3b0403b4edb81b6055c0208eda9ecf0a0c18a4f658aee064a76dc2411db53d8e15481de9ec313ec0ed4f5f85760c1a7aec03307593d6e0d881dc9eb33c2c0844f578c3e14aa79ec43102153ce60b580a69e5704ac795813e8b63042c2d880169e5b06a476985e703d23cb41124f3189ae0eba332c6650d453cb615d831106ad3c3626b81da9deb038420380aa9dc30ddc1d74edb81363c5c1104ec18216116409546b78d6e1642743c37d06f614e2741c0751d9a3b52731c04d01011aee07384188b2f165c04d46b78c0209e2174c0f11d050b86170853105d1168e03685a28b07021c2c146a580ca1a9235ac0651dc11ac60698ef4878f01bc1e346ad84123b02003c067000d1aae0b98eda843f022c10f427d84be09f2354c08d1e611a9e0468f3c8d430164743469f9cca398a2d2c1730b491a760b98f2c8d37021c79c469780b23c3203cc06100f101d6030807480ef018403b407b80c201ea09ec089027907a603281e8813f021c04f42218116088209fc089027d050604481408783019c1e0409b810e026a1f1c08d07c50efe03383be8787019c1e141ef80ca07ba0f5c06503d507b603281ec825f018c097412b80c604aa096c063025904a6031812887c302341f0409d810e0272112c08b04490f9604683e48447022c111407d80d601f233fc6b10d4d198635886608cf31ac433f457f8d5a15fa2d7c6ad0b5d167e35a859e8af31ad42bc46438d6a1a5a315c6b50c85) (ReplayFast.packedGroup 6 0x31dc01e82450d363c7403a45fd841242ea096c72900de01ac034812d18022eac5c78c04825b42a42c18729214e2e8460c806f00d204b42fe8cab171a0f345c545fd80de01b40348027003200941d68cab171a2e0c2ce84f5170e2e4c8588b80825b3064252806f00da01ac034805f004e006404385fd17ce2e9c5df83cd089a034c5f28bdf17d60acc1d68261081e13ec7af812c8bfb3064252806f00d2009c00c80250d2e0eb426285fd178a034c2ce8bd717ea06940218201048a09740e582790ba617fa2fec019004e0eb425280250b3a13d45d9844d0f1a021c034805f077613845e58bfb17ba05cc069825d040209142fe4697894a01bc0348baf05661a5c60784e118251a5e0378069079a1a5c5fa4baf894a01bc03482b3175e2fcc5dcc3cd17e92ebe04b808700de01ac034805f04ba405434b8c0f175a2f0c609844d02e6103c771874100260f0a34bc069012e4054037806b004a0f340228baf178a05cc5dc8f73047a091434b8bd69773031c0378069004600640a7815302422ee4737844298331294063806f00da01ac034805f004e30545d88be9179205cc6558b91010e034c65d8c1106e22fe485a8c1b04ba103c2d085a90b4e191431385670a2e13fc24e83f108f630641fd83e0997701a40368be9004e006401283ad0b3a13d45ed8bf9216a42ba655c0bd0032407a651c0bd00323ce2650c20121192e8620890a8973f008c00c833302311ca62c190a9215611b437cc6ff0aea1b822c1c06900de160c5cf80bd00321be425084a519fa0f4c67a86eb08c2116437f86e91fba2e643948b95880e407a394c06f196633140b68ba118611be6853858300d201bc5cf806d19b21ca46734583972a0f3c37c85828e5308243944c9d89ae425237ccb95079e0f44037806d094233e437c8c9d088a14bc29984f2993f0cb40a34c9d80da3cc466786c69743054c3614b95a15201a40358b95171e12845d04b8f889a1baa3a0c6370c6a139c779800b02551ac6159830e8587069412e803d01ae1a7403a82c30b12162c1508ed30ba6073485f81ea8b8b09a479d459d89ae3eca2c1c0bd08320fe40368019004a160c66b8cfb19ca103c2ce85c519ee1014617832d06560ca404381a30e8209140ec8ccc8b8b01b466b84e104d6103c05e841907f2032401283750b8a13fc280908719c516760368cd719f61384135840f07f20324012859d19ee0dd42e284ff0a0208ec671459d80da335c672820901b233ec13583f9019200942028c2f010e1ac41198ce304823bc42ce869a8b070fe42018407193e160c64e8c3319fe021c2078b8e993b327c046840b171f1ac48528b8e8d63031c05e805f004608f41998145033e1d0465e8c2919d632ac01c826b0d611d06035805f01b2082412e85fd04f217fc77c869b184205cc60e4583818e02f4036806b00be008c6698c9d19b6309406c8f1b081600e43a0823d0666160c0a2819f02ee05cc69b474180da337c66d80c9004a08cc2878cd1048214043a04c9f818e02f4036806b00be0cb4195819f171e32e46698c9d19b6309406b81731e36023420580390b061ac41208ca7064233425c7c06b00be2e3c6518ceb199633fc61b80d9041209740b9808d081600e476c4b8f80d601a402f840f193e2e3c6638ca119d230cc0b98209010e00e48654c9f89c209ac20780c900d6017c012808d06ea171427f8501046a327c6138ce1197600e4068820902e6432e03a858d20f93cc601380191e61428e85090a2a13301bc03690991bd93dae0ab8f6a9a83432c6a0815518bd432e0ab8151189943260a78169013a3262863c3eb0a15431621d846ea02f0dd41f04bb582ee405a5ccc0c70046051c196835a972f0324063835e8b4f01b40348be900be306c85a826b0b4d2dfe0e38f1096fb2df45cc8b7902a62e5a5becb7d16fe05545da4b7d82ae05445be50c38392133a7b5c09d1ed6042a74ec41d1d3a3ac2860c015000a3ec285fc4ab098d337620e8eb0999f33741028ccea13b1544181909ca17b113468450bb80de01b40348be7217336941078de2a16f08041028bf89fb33f647f250b580de01a460d84e1182942ce14081c709563f942a48ec48de31bc4372845d0dd52ece037806b00d22ebc5d28bb3175242c627090af84021cba856c5510ac942ae0118019023616e6198811e825f07bc2dc812ea1531bc4853c5770dc13a7674e8432a14b031c05e81a08df31be437283bd0dd5428e036806917c2377c1078d9e9d3f152474f50a1841208146da509f84121b1a84ec06d00d60a24173509b8da21b1c17d86e0a13301bc0348c01212f082470d5095803200940ef9093865e0772848cbe504263782331c63f0cc519962a386651d61423e2308720868f05d41a3508d84ba1a92003c00703d5422e2998537037d422611d9087865608d2223c021004e00b40198e6d088d42162779020a1070de41f7508181da055409f507f8aaa15aa83ec26101aa3bca83dc0f70846046a83cc48906b53c5e75b81f68b8b0f8c28b86770c91087e1898241043e04f400180111e2d087e2e285c30bde166c10f800501353c5e12d8f16a0ef0e1c29c507589163a32839c3a700b21362838c163024519c63498670a0df009c00c8411075941b636186e9020e1b42835c06b026200a4066506980da07e401580cc9d3f0a1c09d8e9ea0cf))) (q (q (ReplayFast.packedGroup 6 0x103c2708261041209e47788517047a40447044109894a4292013c1090dd204b405e81a3004e0434134c4a5083104360378579190e03440368de307f204342c58f2f193a36ea086c0d100de01ac68f80eb00da378c01d80231df23b1c04e809f021a053c0aa85fd1b76355c12182691c0a3b2c80982c51c45009e1c681a3021204b43748579063d006601380190cb7100c73a8fd707550c7e32d810500de009c00c831f07560eb427d8fd709ae134473a85fd0a161c9439187350e4e1cc484783df1cb50c7e18f8c9d0bf90c7e1fc80eb01b200ec03780c9018e01d42c4858b0b663be4763810d0d2e09747cf831f192631b47658f7f05761c5218fc06f004a027404f81550e5208f4120831f1a8e3fac6d7410d8032009479884d703be10bc14d810c8cb7036401d806f00da01ac00c80251a36082403a858b0b223be43008579187a1ae41fc809f047a091432d8d128d7301ac037806d1a3609740138019075a135c13c82451a2515e605e801917290eee122809a871b0eec084431f80de01ac6898dcf01d63e7a0d1c1090dd2068c09642538ac61be20d1c03b00de01b41dd8c6101b2094c6fe8efb0b163be4252806f017a10640d183f92191094e06c803b00de02f403683d31bf23bec2c58ef9094a10640d183f9029e02740b48c94821301bc1298d7f025a01bc03582531a0e03ac0368d750dd2031c0118efb04ba16242f385b31f3e362c084814f063e317c6a09013028a35e41888ff8863f04b4374825300de04240a7806d1aea3bec2c8860104ba082406c80bd00321ae4053410980de01ac68380eb00da35d477d85890b163b1c77c80d90076017c0858109085e0a6c18f8d8f071e0e3404e8b9718be35e47928d6f0af2023436084051b250c7e037802700320eac1fc8407013a317a134c06f0046097413482631c46404c702427d9df6097475f42538dd204b406480c7017a01bc036806b0046094c0b9817102ea346c6828d2917320c7c1ae8145091e059420c83f904f9094e05e825308320fe4374812d01ae00ec06480c700de01b4035805f0032009437f8b9f04fa346c6f68c771bc6055c5c986970326166415883651dca07646fa8f870b4909f6037806b04fa426410482050bfa321c68f8ba1212a0ac411e84fb1ebe3eb213ec0d700760324063806f00d6017c03a85890b1616442d985bd1df218045c98c3d190e169413e82bb19260d5c18f83111ea231325d0c06f174236ea37fc6e90d8e426437f85fd8bfa01bc85d8b83840a36ea129c0bd0032094c5c18b9f8dd204b406b803b0b9e163403a85cd1df201bc5cf8fab047a42645d085fd21763cbc6dd4ba18032009415881d8973f01bc0368c771df6321a129c49f0dd204b406b80c700de008c0ca8197029e055c1298d41028a0c7c6498365190d094e0a780bd003202a42038405017a053c00c80a702a2035c01d80c700de01b4035805f0046094c12a832b028a359c6a38d511ac6353468283731e5e03ac5cb858a8dd31ba43754b9382ae2e4a5cbc08b035215f25c9c0d301392e360ab8f748dff006401282b11ff51bc602080d31ed51ba609686f1020a1284208806900de006460a846108b21bfc37484fb20c91bc6034806f0de230025c5c53308911bc6034806f0de23d1460a4b838822407a3c6c2c50d391cbe78280748e53091404f4715865a0d5a32dc4d703b9167610e8e6a8b07196c30682a48777129c852426b84d630041e98e3684d70f441e68bfe83970364104825d0b3e3b8c2c4800300e904b68548729025a09ac1e883cf0192031c036806b094a072c6c88d2f1bf62f1c06b81730d3a082412e8f3b0576392c1ab831f063a39646b28e13081e1384044832183521a920e5c5830e5204b413583d100da01ac01281cb1a4e348468e82b30b3a082468a8b9f194630fc12287148397160c8548729025a09ac1e884a5214e031c0368027003200941dd8e1f1bce3604159859d01ae05cc6df803d040a069479785890b16163c2f385d30ba20654190823d0656072c83884c51ab20eb40a9840719110c860a7806d1bce328c19a8c890622054c6ac83211c0e098c7fa43bb8b0642a4394812d04d60f4425290a700da009406c83bb1be235dc2ce81731b5200f410780750b1e17440ca819706ca37dc397832b063e328c6a7815318f11cbe06480c700da41c41ab8d4f05763a0a1ddc729025a09ac104825d17420eea35fd041099d0eee1e8802700320eb427a84d70e5e1afc1dd84e11b321aac6ed42c384c63bc2135c12d0e5201bc13590a9094a365406b806d1bfa429c1618e55007e1e3403a820918c11e36035806f1a6212946ca817301ae01b46fe80c9018e02f402f80270b12163c2e88195032e053c715825d0d3a0d9415d8e4d06be123c7d18e5d1ad23ee40a98e5b193210141f742c38e5201ac037826b1a6242a42c1812d094a36540368dfd1c7e00941c5859d07aa375c31e82050cfa18141618e2a84d709ac84c86c68d630814765426b825a0f4c85485830e521294135878d20de13ec358478d81b2104425280c9018e01bc036806b004e363c6968df91cae1a74162820904ba32ac15d8e49192a2e5c1ab8039091e0c7403a83ef1c22162472985011e5909ae037806d004a31846f18d7f1c5a167483780d704d60acc6dd84fb040a3d7c76546978bfa0364037806d1b4a) (ReplayFast.packedGroup 6 0x369602980a691e307244784d93926615dc4b14d9196aa15dc5624d8f8062008408c4d798aae12f625e85389a9f14cc2978d4e91df07244774d4f83e613ca266c6070cf20a8c6a784cc82b704140ad4d6f8846110c7eb8d6786f2359602d83ac91ab15dc46a4d63954602644c94d598aee221a6abc5750ff1353e1c581050891353622a84449a8f108c6a1c05d00b211222d3c5a70429337e66f8d5a9a630a441934d2d8d0234e2694c39320c6411c3414d21883a2d2268fc1c9038e239a68ecb630aee2b5a68dc5730aea2b2268ac5730fe52d962b98b649a272dc42b88ad69a0b01741d74cff872a336e66d8657086533f608282a499f715d45514cdfa082337a655ccab0d0533de1ca84c687ff02641ff4ceb8c121a047f24ce98ae221aa673c281053d33962ab82e698af315c81f4ce38ae22262670c1911009337e14082ef053d336e340903099b301540574cd7870a41da478c1c711e1334e2b68f0899a30fc4063c0330042031a667cb710ade2d8a1ffc64f07fd031e1c38379018d332e1d584d89947328c45ec5730aea22f2650cca1179715d45e54cbd8d061a143068659197a0a8a663c1c7126932f62948436997703840544cab8cb210e2626c2f112652e8662685731741328e46a857711892cae550857716553286470857111892cce5508571166532760e38fe499330e547494c9386fe0fc2642c5770ade1e0a2e3cfc70b8e1b0263cc191110131de0c887ba98a30e8c7e54b5f81e60462563cac70ae215b45624ac7958e15d45af4ba39d4a0c6a5cacba30ae22e525d1cab10aea2d1a5cbcb9717452dde775857116ed2dae5b58ad18ae615d42b68ad096d731442b8857716d53146571856f159d313656f857716d130fe61f819b8aea066a61fc9ff0ae2275a60ccc19187b15cc2ba89d0983327ec2bb89d6982b00840ef4c0f9d563d9a5fdc6590d052fde2a984f285431abc3028653054214a421a458385f6160c21a4bef8ac62f023dfc1070f7d2fae20f8ec31d4610ca5e5c56d118d2f1e08387aa97873f047558f10977f0a0c8224bbb8cfe1a442834bb387263a525d8c2830a8e12ac7c94baf85de40fa5d6c1d509b12e8e59e857515512e862ba8acc973f20f41de884497330bcc17f87c4972f15dc2b98aae966f2cdc22e8af2972b15b45574b938ada2b625c8c46308ae2a2a5c7c1b504de08ea5c6c57710752e0e231846508ae2bfa5bdc46308ae214239ac5731019066e2b689d882fb05f40cd421f84be087a398c0d31ee504e606b813884a7036c129427981a609e2397cc851b6d1ca6043907c8e4f0e4482e434984ca0d22392c25b1db51ab612e86ac8e47010c394471584164282382c18320351bfe0208faa890b108424246a9881a1aa2353c40b0d4d04260c481088dd701045c946e982fe04c236dc0e1203d1a6e068869a8a2f062428b40c984e20322368c1891cdd1b361378e708d87138400346c18112022c7e046bd8d7a2f641048dbc8d7b08041028bf68d7307241254695835a07da2fecfbb03923f1434a45f5849617f42fa469785220b8a321c54d0c0311b42b245fd8cf213222ebc33720fd174e10b8fe50b4f19f42f045a5805e00740ef4591835a07ea2bec53705cd15e607080ac800f4304003412180b20482012c025205e350a0f3c03903cd145e0809078877703747d243b9809a39ea1dbc1af03b9048e0c48122871b12f401a431f836a3a5a0f3c0d1200601d20e6d0b904122e0a071c0e3010504e60bb8ed11da904b606b8074804f06940f481cd0ba6175a00bc06b03ce01b400b8027025a04e41e88d1d213e348209cc06b00d22ec41e68bad0af22dec5d490a900d601a42528ba3193a055c5d281390d85094e0ab83ba8033162403a40178032094c00b427d883e10ca13cc041171905a60d28ca082730ccc12286cc824f11ec24b41098916051a064c31d1d1d031e0ec84d8817b0aec7f6405f885a14e200bc6eb025a005c01381090d7a0f3c1e8806d00be0ee405e8dfb1b222f1c06b817304f902f601383b9077a42a4096801702121af41e8806d00be15e437080bd18c635dc0688d811df6082412e85891da6167c09381ec817b041424f803b017a2e647eb848f0e0a031c36d832d065241b2063c13902e6035c0638023062205140a7833106661cbc36886cd06763bfa05ec10502da1b0c012c15702a2314200bc017171e009a00bc027002e0ee4375401780d204b400b86bd179201b45f4802505760b14606817300da01a45f480c700be2fe412e80db0172174405e849b0ace169a05ec0c9018e02f4034849f032a053c0a8835f1f462eea012c6bd02e601a4075805f004a3b7c06d8bf8804b01b40348be904ba2fe200bc069004e031c05e812d094a067c0b48b91010e01040368be901d6032402f80251e9611ec0af8333065a2eec119817721022fbc2e085c303523b9400b83b70255068e297853705d5043604b8408803342a4034806b00322eac0138b8f0942301200cc01900e61b1a00cc12d0032009c1e7806d021a37ac77d8e18821b04b401d801900ea32748514019821a04242c485b30b1604b401d802707a20414036806b00be1af40f38d891a4e37c400c85a502e603ac721840b06ea068c2be41e7894242a20d1c1e70b3d043601383cf00da37ac2c886010b12190c76980c900de01a40128e3b1c32)) (q (ReplayFast.packedGroup 6 0x32c40a98cc2994f33140a98cb298b3329c0a98cb8988f31640a88c46a1eb00f487a42b5856a1a82880c02d075943fe01c809a825703bc09550fd837608ca75ac4610a7e0bfc2ae8eb51b9d43ee0dd8e98a1f313a429c50f7875a00c408c50f5841e01d2235c44d08d543ce01c80769beb00746fa4317850e0c5a878c189028943be0c68134a16b022c0448c449beb00c41d64d099a1a0af468442bf857e37b41628e32857f0b0415f8df4937b06d413781f6802b03e485a400f801e005435246b781e204ca17ec6b714220bf44de46b785ee0bcc4e5407981b21adc03c50ed8a6612341c383f09d4b3a9423f4f3580c23cd2875ceb703f51c5e049808f04ae1c5a874c4ef1ced439e0ec83291d31439601d80ed02a2035c09f8a3100ed01a60728069031e0332871c09304de0332870c40b06ea0efa86fc0ed02e204fa7c5c3d307f63e2a0dec237046606f428550dd81f204222d6c03b0b59436e0708405015200841f750d98966143231ec6530c79435e1628e349f8712e47e14e9b82763a6a86ac2830b01434e5f084e118013f867f084e4a1a30a1c19c82c6a19f2e2c26c42538082094a1a4c17906911ab616086ac8e47035439146ff81a61bfa374c0f10dd1402e019900a9dbf018c76f4fa782ea3e9a3a0c0630e8143360b990a4976b02245da50cb80b63a4408d50c98cfa133a860c1071e2542ee02d83aaa157015c02d816ca14f143436684f2a03f023c04a84089b1b024404a848c81bb0374055436386c638941b48d8c843f035410f4e718a6a14b41724a318b7e162a408c33b1021119e2338a30949329245714e07896e429a626cc4d150b2a14738901e9c071f2417c881285ab0b5429c4249843a0922700c56d205d36ce1de8b529b5b272c1c789c898fb0e7c212844898f738046d5824518f51cbe3978e0318fa09146d64c89812a42aa640cc711c0e32241218dbe98e331c411f8245190131c663882411b6542e605f8418a16b061409850b19c2e322c1228dc0a15f06bc11c4fb7818210625a4c02f1f6d2c965a48b2516a142ae1bc8034a1530fd425a837909b1429e00f803319954296075812aa14709c411d50a18a02088284fc38507dd288e17382e3031604c2233c46708d2288a84ccc051c3e08246f85095817e1272847c27303f12a1673887f894932a1419c8a48a10f0c043ef491b86020bdc48d4e6184ea3982840c42b02860fc42464d219672348459d4a23944628942328a28a0fb251c4a7846312c53fee2ab90650a7127ee7fd89faa0db41b42b68571109141b644c902f8aea212a492ca5f043a2b82486c91b124a0ce449a490ba0da242c48647159f9a08e222fd02f17a61c546cf429988be0a6210ac1c30429383e7128dd1047e383a83cc1c31e2141de173907181fa14e2837c28d051e00d2832c29320dd3bd602b8ef4a05f4194817506f852a00d2836c33f068a24720e5c06503950586211848d02c23f5a4fdca5d068a287a4e8c9fb13a14196107820117c141767f68848a09b10847584a0586760cfc5024a31946228ca823ce351c3e0d946c4436386c20d8c6c0503f867220d2431cb7b10c540be6ef871517e131364068c4d1091407e18087c2a037212480ac82105ea1f72808c2f706021f12801ca4f068a284a7fdc33f067628327fcc0f501ee14e259ec2fb1095281e1418281140d27ee59e8acf05fe24b24e8c9fb120a0c044e84ff592c607945b34ff1861e39aa5ccc9bb068a271247ccb9911f13fb641d845b10793f2e434885b08b221da35fc6bf053d3f16256906083cf09140f34fc18ae227fa7ddcdab1b9614046e34b2587be2c927dcc41d12a13eb61a7907e9567107c20e8ab29e770e5479d4fab93223e962b889b89f472c7c7cfc571152d3e4e0e2896e9e373c6c1264f879a723c6c82b4cff883a33fa79dc39315d50d461a8856a9673107c2108b388827104c06644bb9e760a7a1c6c4bb07193dfe1cd84489eeb01741d68f73806607727b5c05d08913d7e1ee847c9ea315dc4c84f459a0210da761cec30c05114621084509e7741048044f39872a3ce2228c45108fd3ce61c98ae69e6315342b282ed2099193634285e51cc10ff632683fc8b0f161c33d4ecb8a963b2a266c41b099923be0e388ee9e5b19043414f2589561772729ce5305de0bec3e24f1b8bf61a12784c1c50f853c160e4904e8ce3079427144518cc21142281c6710a053bfe019842c9df70f7c1fe4ef18392339a775cbfb099d3b6e2ba8a9a9da315342388e089d971074351486390c6213a437c86f10a93b2619b866a9d873a8423f486f88b221ba431c45d10c53a8e20f847e97d70f7c5f54e97803e00cc1d54e7b89623fc247cc8f905ee1fe247cc8f9060226ea518ca3d08c628a2233ca3108ce2892738c2fd05fe1f22626c2fb0fb92e0e62687f70ff20bdc4064b3d85fa0bec4b146e5802e1b9259acb351706117c4344b35966a39ec7384b35966a2cf42308af09cf7116c2338afa989b2e647098c4c9ce32c3c22c8b4a9cdf349c6f88c051c3e36243c68e349cd704c4170485188ee110a22fc45f08d2214214cc85508c221ba14bc297053200d272dcd7106ca36fa729c81305e21f22709c2fd05de2082626cc4d143d38461fb84089c130c142b2410b82163b240ca4de386f20fc26e7c1c3053d36de0d881d8889f113c330c6610cdd) (ReplayFast.packedGroup 6 0x5bc06680cf00ca30b42788c2501f2307c74184e1081e039c610817101121ad415d91048bd30f1c618422589e2170c61240d9844a03645bc422581c6308406d8c2880cb008c014816f22b630dc032822500620f2c61890ef09e2309427080f9183e0224741817905761ad42e1d13718510896207840d227501960b780650aae04d2032cc3701f2307c0bc84f1184a019404480fd01f63a0c0748031005e14e425c9089184e06a418985e9044a1404619914f0172170c0a0847b07ed453e01885ed881e0f1461845e981123a0c07485ed0bd2170c2d08141081e103423d8c311d1630ca278c0f9183e022407e80fb1d06454c15d82df05b60b4429c8c2d185605e42788c3100ce455c25c8c37229e2e3c2078c2722ba3c543128f5506c230a28aec023005205bc8adc0cf019913c68a980fb01fa0b7c29c802f09e207e28acc16f02693a0e7418c36a2af00bc0fc515580620f128a9c02f03ed453e14a80f905b63ff6195831f064d35e60b781309a9f0a4c6a78d789e4305cc07480031ffa3fdc79042d5852a03f416a50a181ae01da133c267214145368148c24a2933d4c618416f82de454c5bc416f82de45320c3c03f1db105be8a78187184a05bc1048c2882df061c612816f0b8a036606c8c288d57100c85c45a381b6036461080e316f1061e0c69153183a061c0c18c20830f30dc5bc80d70b4605bc8a486ab030e00040018edf1d07098461441878b461aac06b816f030e01d40058ecc830f01842d1816f01ae1aac7418ed9183e09b40c38c2c8b47168c8a9c0bf010545462078c368b47168c8a7c18d1839168e0c781830b4630828a6c18f1859452e1c08448a293103c2068c31228f3d4c61946ab857626f461382670116032c0fb81ad1846007c0fe80bf01022de4355840f09de30c22d1cb790b464216611820f1851168e5bc80d7185a032c0d69085186230dc136840f0b46062460f5145937a022c61345a381de02240b780cb0b45450e2868384a047136c1378c27011630a461b806304b2408c2cf86770b96146c0f7c0cb0ace126c24f84a518420d940cb412f82f6018c162812f1de63c042ec801103dd04be005800d025d450612b823f041e23a289fc3650b3e172c78a862505760b441a38f55183a0c4460f8edf1dc603a47fb513d82e605d460e82db185941c607d9070a27730cc1d98c30a273006c05d8080a1eb0f442508c34a07f0c447fbc14f028917fe0ba825f0b3d14667438ff6868301b487a8075184600dc0d6803f006a3a1c617432186c205ec61582d1183909ee09b8c1c84b7140412d808b1fde08fc2f885e90c4e17fc2d08519068209ea16cc08b064101ae02e816f02ea05cc0b88c2d183a307c250806b012203e424d84971dce15a424482d9036240fa89bc2010412308c0278b78a26b100c6f1513382f2122c60f5105831604d281fce8700693d462708371081e0f0a69fc8871a3b15dc4244c5b8ae64412623cd1b1a3926be7a889ae9503311c62d4a7d9a7e2a0419c8a449483290456c833914f928265048a1b068a295a504c33f06762822505cd3f067e0cec5054a49902240fc42548119022208a4fdc9fb1491411e25584e49dc7035c0c94abd8842140a1b1c363208d2ac62b987bc94eb05fc77e4741952215d458a451984ce1462009cee30e82004c1df48119022204a538c7d50f9206443d040ff81fe051251aca3514e20ce45584a3994ea28e419c8abca26323ec68f892e90bb21742b88836996b15c43ef4c4588221dd23bfc77f0e7d1dd62ba87748eff1c343bf876f0eca1d743afc21d012a023c0498091013231fc62283df02761d7a012c025196940f62ba8d3d0efd34d61d0901e996f006c01581de8a070f7c281847c880302642004ca5a07a3292629cc531a6a055465b512fa0f2329e7a6824898ab055462a4b879a82329a5c2c08f01262e065c2912f170208fc5c3512f8482090c5e8512d818a030c1ab512b812602441a78d30a253054c0ca4bed88820eba5e7c7330e2e087438e4b85970a2f3c1228bec97170e845c58fd0897b154c25e5127806210a4878d0f109193db604980951ed92eb61d38baca0b712dc0e78fd09e3b15dc51e469b9e3a1a6a4fcc353019927063fb8817020e1e9a4d5c573138125ee2b987d48357122c73f41a5834a06ac14f495f920a27e40e2897a91e323c44d581c312bd1a2e200905b099d149e293829e8b0b16143454f3f9e7e4382762cec5098d449677c86eaa2472bc408388caa243101c7da4e9f89563a7a88fc5751fd9447640681c9111911962328882a23715dc50f51198ae22d4a88bc577169544562bb89328ce3152433844e3850215240f282f11b9e138c3438602a22703cc0845111831e125a78bc4f31e2e443e16b85389e2f09cc78b510d86aa04c21c2c385090e0fda83bc2e305ce062c83b8130a217048c2464f5d803e3d72884c053015d441e27c8887220b15d442051038742110a163c1e5050e0b1a085c0eb02e6042a06ec04b01b9161e20f84ad072a131c1ef8586a1a3016c22150cd868a0a1c18a5037884240da69dc4b90a19311e8668c4702aa34ea866c157188d310e0ab8151188534fe56e8a59068a2872361c40f0d8532e622690cc98bb15240f290d09897312c0aa815118b9312e62581571a7d329e6538c3098b331646124cb5986a32d40a98cc89967)))) (q (q (ReplayFast.packedGroup 6 0x249a0cbc143186e103c1378c27011609cc6168259018a01b461485a31e0e2de426d84ed09d207d40f881a918660994617803f06e20f3c0cb8fb084cb34ec89a41a9986e103c613808b1e0e2de41ee850106ea144c0cb8917128a0f3c61781a91846095c11f88f48353168c7838b7900c2003c02e84d70a3205a40ef81dd051630ac11e892106c20d0c13b419789b6103c2d18f0716f20184007816f041e084c6118c2b02d230bc1e783c10c6a04c4779817b183905a602e84d71ec614620a1c06d1852168c7838b7900c205bc7748c33011a05a4618814308160dd41078213184630ac61b90211e3e1a5416882cb05a6098426d84e9185a307429c817b1de618d41e083d1079e30d461790f50ac643120b4c06d02de033401684ef0795050e036816f07ba438c0668c27186e1404287873282830aec162827a827b3adc0fc412f84c23bca07dc13d028903660078d78804730a4132821b011644f406b82bb00da0184007816f01b2083c0118c23227e06b407d814300ee04bc617805d0281050e036800f006e00fc6178141991243a4619840b186103ee1b2858901f6188409ec311068d04be1e781019e6630c207dc00f02de16242c786210ba23d547718ff7183d036689e82bb1852168c007816f01f630b41b2810101b2008c16882d3059630741a08f211d9904066168c270122307c69883130e3903ee89e85a3001e0b6c16682dd05ae3074615836901f61b2c1a040fb857605bc2c4858f0b66174409481971e42127c1a7849a81b344f415d85a3001e0c4414883470c4618942c68eef06820b7c60e4023985230ac1b482130f91004e2078c3504c2168c1e88023184e022c0098c25226e1b0a009cc3507a23c7c2c88c2d05a23074226817b0025008e13085a3004640a489b8c2480cb0ecc1e583830a15018e25984d880470f44361914c801f45546189151186e30a48aa8c310202309427080d922ba018c0328c1d1d06008c0149137001e05cc7d78c2081b3018c0808c2522aa30c40328c1d1d0603ec06c8c3709c204bc61682711852309c89b82c30bbe18ec80c8f51186639d461740fb986e036407d8c1f091630cc23d8063020230948aa8c3100ca307474184e1025e0f94616850104e2309a031c0d922aa30c40328c1d089a30d407d8c1f004600a4031817318423ebc25180c11cfe050c0be4063820230948aa8c3102d230b403182711852309c61b808b0352138489b908c80c7018c0a08c3680c7019460e8101184a04f415d8169185a455461880631d0605bc2d48627044a0d2461b422589c230da0b4c065183a040461282c5027905068aa8c310202309427080fb183e00c4011802902de022c04686fb184e30cc24583f7019a42542848bf6827b040461280fb183e4554618803102de04f4045808d184e30cc24583f7186e127428484e117ee1bea09ecc29020230940328c1d00c63a0c77985d9186e45546188e8309c244dc0f64101827a019460e81011852168c1398c2d02f6408a09ec10104de309c61b808b1d0630a42d18065183a018c1398c2d02f616a432581410b3e172c0b7813d18420d940bd8497093e065a0a0c0fb183e4554618847b09161a9c619413d820209bc613808b1d0630a42d18065183a018c1398c2d02f616a43258c3701f6307c8aa8c31027a113461a84a3035639fc619847b0d4d04f60808c290b46019460e8273185a05ec1378c2701163a0c074802f0449040607d8c1f020200c400e8023005200bc0fb81f909d23fea007c639001e0f0a07dcc3701f630940328c1d02ee02248aa8c311d061384207813d1852168c0b4814116f20b142f48c2c827b45740328c1d01f630940a082c5185a4554618840f02ee3a0c04480631e2a19dc09e84e102de0d261af81ef8ace146a0a0d1551862103c0a0413da2aa30c42078065183a05dc0448e8301d20aec8ae8ede81f7036409e81ef005e16fc1378273184e30b461480fb069116fe09e91568a3b128424b41efa2aa4544618413da2aa30c4017813d04e645740fb82bb22a205060328c1d02ee022474180e91dbd04f606c8c2900ca307426d8c2d186e13a40a0806322aa30c420781771d06022478a86250b3e172c0f78677005e0d24613813d062208cc5c7823d09fe14748aa8c31081e019460e81770112018c741833b1db904f68aa8c3100ca3074044817701d23a0c780844d186a018c2d085bf1f4e04f4610814f1e910d268aa8c3100ca3074044817701d23a0c780844d186a018c2d085bf1ef60c4c0a78fa71e9230820f7c17704de309c61481ef069105068aa8c31186e103c0328c1d02ee02240318e8301d200c40b782bb1852168c4de85a11e2a309c2df86770626050423d850d07ee30cc2808f990a3917a61388c29184e168c10482d889e330b48008c26844b3c0407dc2bb03f5019661b8c2901f2307c0328225184a09cc616826f184e0c4c2788b79005e03ec07e85e9064e17b46158361123917b616891588bd3084c61582d103f613b487c44f180ca03047c24225a26e08920b4c5a309c205a40278c22844b00c42f685a3044a03e460f80891d0600c40b783c51862138435a82bb0269089603280f9183e03f407d8e83006205bc058817102f2308461680e304e630dc5bc8c29184a08241e38c310d860f4477e8c3480cb03f407d80310bd230dc11280290046) (q (ReplayFast.packedGroup 6 0x19de14181408c4f189c421467189b2018c87646618aee2b4a293c527110918e60a9859686fb10e4680837c8c6b340415146278fae0bec4034625941229022ddc1710b75188e0b890e487cf0f9c893462185ea31722f7c1831f1d087e0bc821e85b7102c80b422585b608922f6c0d121e517a60a890de830b021c85a414d830a05322efc0e122411776016900a8bb303ac76045cba23e3f2a2e2d0112029170e1bb914a81bf037c7da40fb891603ea2dfc0591d5916ee0699128825705dc09545ad848243fa2d4cc63048a35c22cbc0d50b2d15f6297857c8b47044c087838c8b0b09cc0fe44c98956116c264452b86ee0eb2293cc77108d13c67968e66858f152416344c989923a4a276c4fb07511326816865688cb108c6a38f5a836706cc2698fb2887b041c21c43fd8aaa0b8c88682e687cb218c43788648787059c0ce43c1894e1aea1c1c05b17d904865a48120823f016c2208e91023d0df614182a286f7071c67582a486c30b94173827302790d7e297843d056615921a4c9870aee265a1a3c2870bb90d0e0e483418cfa181429384c88643115c64c43139b3e37041628d0c86230bd43fc419582e6065216fc4ab0a8e14aa16ec2830d7d01d6259807500c6417c02a825100dd0016206800485b3025c1208c7a85a7205417a883685873e5c1e2428b803e00bc08d427b84e63df213bc0c11f0509be02d8f7084cb09141208d9a84b71ee44338107101108960c5827306ad07de07685ac833f02ec061819e83eb0b1c2c2867081e703cc0a341f180a632ea0f7c053015107b621090370cc23ac20f5c42b085239ca0f4ca051429050e0e381430549072e2a9854d09f906d61f5850e835b0c9428b41ab805e00740ee41a99e3613220cbc495031e412a0c3c9f3120625e469c89f482f714cc0eb83a709b105be1d18448828741042654141838e413a097c46510cd040604a900e81f7062424b40d98a5e14dc17240bd819607e2036c3df07fa40da009c06d002502de1238f4d053d02ce0778f2a80f70874866407587d61442037c0e1014d01ae05183a30811008e29a852d05c5003e06d812e801b340c0a98c3a80172044524833f068a2092003c4051fb600841f8400586e64012001c405015900067418001000630cc8a891488007103461b40019e0e2de40008005184a000c00382cd1856084c61440079e0e2de475e9084800701ac0008005184a002c06c8c1d000e033c7838b7900c23b64001803d1dbe308c15d800c8017003c0458089184e307c0da901306663faa002c5c30002036460e80070016008c002406b800e036460e802382e6039c61040059852170c06c8c1d000e033c7838b7900c2167c7798ed9039616242ec800500f607ac1de84db079230c2005c0d9183a001c0678f0716f2022c04480b3184e307c05e8ece800330a40058f0716f20004107820900de308c0d68c248003001c0678f0716f2036460e8c2d02f600042e28c248003002c7838b79000200f4611800d835a001c06081f68003036460e8c2d02f63c1c5bc8061000e033c76c800b185a036460e80070182022c000800d184e008c61181af00de01ac2c48ed300ea1a546124075858a07a2037c00701823c1c5bc820903ee3092035c007019e3c1c03a8b788047002c06c8c1d185a3c1c5bc820f00463094162871a80474514005c00b1859006625181aa801730a400c8089183e002c15d80d9183a05ec0038f0716f2003c0b780e718420d940948f190b76053c31280fa80330aec06c8c1d02f6001c0678f0716f201842cf8ef30b963b9406c8c1d02f6001c0678f0716f20184007816f01ce30846148ed506ca3e9c60f903f1dc5004e0d68518800f001c618801309b60f22009c023186630dc0038c3102de01bc05b806b2002309c2808013184a0064614825d1e0e2de41048f76816f008c619808d000e30c400c806f1852004c612825d1e0e2de410485a302de040416c80b709e104066148013184a09742d18023186602347838b7900c200640038c310412136c73b8187185d02de00c8c290026309412e8f0716f208242d1800f02de050435a406b985a05bc0ba8c2107921294825849a8047001c8a44019800e30c461b840d228d001e007816f000e02dc00c4007801e05bc03582bb04f6008c7838b791852004c612820904ba08942d1800702de05cc61090f5034101ae0098c25044a3c1c5bc8c29041209740f685df0c4e008c2d18c37000e0f3c61783d1186a1ac4611806b184207bc3824023801e05bc00cc131186e006426d8f0716f230a40098c25183a1ab412e82090b4605bc361840f07a2005c16c8c35184e128424d9001209500666148013184a09747838b790412168c0308c3709c2103c37d86a50b3e001400c40138202050c1378c27011609cc6168c3704b230a42d18f0716f201842078013004630cc89a8379080639d427f90d9075a44cc02e8f15184617bc7f74023828609bc6138c370026065c2078273185a031461485a31e0e2de4030800f0046096c611402380da06b402e84d70b2200d427e81df06fa0dec2a882890a71004e7838b79185e0f3c0cb814304de309c61480130b22450461140139e0e2de461783cf007e065c0a18c37081e09bc613808b04e630b412c8c29004630840d4820f0426308c61580130ac6129c23b41a98b463c1c5bc8f350642) (ReplayFast.packedGroup 6 0x2ec4092410d90ae298433781251af20c84247837d132e13e41a48457083a15dc54a8927152612b42a38cdb071628944c3821d038a34e433d86850d1a17ec283824b07ba0432512c32f19ee2efc4e44997824a29846bc88570642123c5c8837d951e2c3457d841d09f22c2c49f8a630c32265a190c85714c219bc0928d79091e368427c8a2506420d262bb8a8a86430df41a48577150e249c549832117f634e21bec457065e15dc5438927117227241ca8107038e0df2512ca8f15f62b9c79c8b0b083a42fc58c8a630d0628944ef86591fd2115464c466f824a19bc5448bb1891e1d02337cd79024a0ccc530848f0cde38547168331069215dc5458a9509f2107410e8ec917612e462bb8a8715162a545c88cfe9c5b04945308d79091e19bc70a833306620fac27c8577150e27245458a9317220e54141841d0a8e12ac3514e15951e0cc427c8afb13be10745314da1802e34f40da83eb092608a420a80cc87d70fac0da90c7037a14b43c344f39ea613ca6bcc125091e19fa67bc8b9065e27240838fe31515265e4cb832f13bd313e1098be494c30494525848f14c121562bb88548d4b12ac3524b1385f6243a587c577127d1a9614385491eae1a92578c13b0c410496092841115d9298e1418b0b127e298c57d4aed90aa15dc41b4a6394820b7e30682de94c315dc53149f9a08234e24f1c5310a6a0a342b58e990a1922a6257904490a708ec3c3c2710ad519fe33c8a970aee2c3a33cc5750ae62a3a32ac4b9214d0c5e32a83168c0f181c6ad466f9b962a42092c1251099186669c81c504ea181e627868488ff005c7de445184e206f459090fa824b19fc23f8aef15e6049457b8a611512114430384f915e9181e1ef893908fa19bc3038679148234e44ed832f132904965308aef0a9a36842b58af5031e1ac4138902906ae0494228c42115d90496255854d0ad60cdc30c827f0a460a0c4ed8fe906061154173812515da114409d83311191186630c854715d91d062bb8af088ff19fc3a0847f10a6161c42c447f872a15346d0856b066e063c358821b04e20d5c41387870cf61a0c23f86150cb23d9c4ee83151fd214a422a84328f0f0e5467b90bf099e12a44a181c70a1635e44f1447f883e086c33d86831d42185432c847d08fe3d9c13e83dd027611540de8fe9066622a23a0c4f9002e29945488b03083e1e1c588874116260f7c257866b031e15dc5848afd0a8e3e44143841713f2289a3a0cb1116061ac410d90290e82151c57e4dcb8aee2c223a0c54d0ad6063c19b8a65083e1d046e58619062a12a430e850b0ce63d7a6e5c27f050627847f4830308aa0b9c0928afd08a204ec19888cc8d63143c358850c8e830cdc5328a2706ae0a1c13886190952143233fc741150e15d457546198cfe3e4430c83dd062a086c2874b1989560a1c2a48ec48e831d04583857515191d063a08b1915f2107c1ca8dcb152e2a547f68cda9b97161c2ba8b1c96332c6457ccaf90aea2a2258ccb191b43154c25c8fa920963a345908f1696331d041ca8b19152e2a4c2648a8a96330e542ba8b19217e1a0c32c85cb04f9366e7af8fa89af30a2459085389a4700bc77f4bb1949627245498bb11515345e1d3907308912c5657c8f3b1629343e26885389a131fec0e488569a07064442a4d01802e3d3a358c4bf07dd02d606886b11e5e02d47664ceb8736110a612c0f102611d36838813086270c4c6128d091a1d1c861b883968df30a0c7ec46e589c2391a370c2051a2d1b5623d83ee8d8f02c403b40178df21b84363909d002e1d3439082fb0dc9005e84d80168d8f1b8436a86c705ea1b9265dcd231c5a11347174bb997e62ee45fc4ca5840e2f4264fc54f0ac931de6e28d9f09c2372a631c20f17d131766da85631b7d0f6625583d898a70d3c2b54b658ae624fa4afc56d16c923c6478895e98833294629815702a23102627c5fb049116a62d48d80987708fc6344c379fda2aec22c8aae986b021c0468c4e9643121c84f435b96420d6a1aec0c306520d72619ce6d089130c6847907e954f10845534c2f8062042248ac539085710ac214803485ef0bdc51f89150602286a17bc2f712ca0bd456b42f785f20bdc497489b913630bc45782f9118930be17a83011161226e44d88a305ee2272616c575125130ae2b5849c8c7f022c0468e1487b31a0431f868909960f6410284e494630b3483f45e9877a2e1a096c5e9146204b2596c4c104561432590cc9f064d040e215810295d32ba45908393165930a625581c70995309e793855c984b0b046d04513897e0fb4289412d807604b2611c29910b518ce16d863321c106a613a81c50351308628b81230889307e0e38ceb148118f622c8e950c7a0f5260ec4ab20c12fb61f58fa8975f0d4c8254b7f858613ca5bcc3330f79292688185331fa1199622e84210cc9290617d8b7e941304ec75149f39a023aa2490c9cf114e04ec4e249178ff215dc40246218d4a183e307862091eb2ebc75586a490df15dc53c4867838e24b2431c5730aea29520a4c1890291205600d910090230ce43614733811e095a38dd02904ad1c1601481188d8704ec20f86c28d7f1afc2e746c39d4a0c5a2bec0d904e615f235fcee502551ad606890328d5b15c43d546a790d21ef4083880c8d4b0ce418b46958a6a0d82261c571111103fe07f84c30289))) (q (q (ReplayFast.packedGroup 6 0x7944ea407b8a82156c585892905ee15743578617161e2c4458983290aea22fc52b8a6700f60a1c18d8ad90276123c55f4079841201e258bc2091c2d2c4e68d89298aea2c442a08b0d0aba1abc33e8d5b0ae62c4c20884dd12523f140e289889627262c0e2892c96230cbc5854b0f86622c2a586c2f90f912c2e2ba88430a8223e42ae86af0cfa356c3fc81c70f9124a64948fc5124d2c2668f9131038a25c2582c21d14a92c0e2b68aa295f733843d249dd9fa234d44ee8b8a95f31edc63c884295ef0e042214ae581a22b922d6c0d10b59257e4af8cce8bdf039c2f74af380624202577c089186907d62a481f495db018476c4ae7835e439a572c0451f15176601d85d88bff036c2ff49c98ada272254bc57513950aae29b82ab152d2a9e1f8893c90bf0e4c1c8885e954b14e4743843f21752a66230883c86bb03141ae4a979efe0a343f3816f132d2a565538aa494fb032c24b4a6d8aea417203cc25d00f128be0058e349417282c53e499398b2310c62a8d36924b28bc551833914d9165e49289928087010c2cb4a918ade212a48dc91b126a0be45104a8d82762faa544c5750ada2882543c09918d1276e14389da94d324f47eb407b931a2b5403d8a5694cf263456a821d14ad299602d811a932b03c479444d589aa26524f7c53f0a7a27ba525c53f0a7a15d455c4a018aea15cc4c549e19ff2046a07ec0fd05c9277e1a9907e921f0e7c48749dd896a12dc3f3499b8a5a14d4299836101e204c4065818b1335243e25883a7121d27262ba8d631795266e25b81f9004526663dc81911105265621d8538930f42e47594983882a03324b9c13105c925162ba8b92928715dc4984941806600840ee40d981b204f20dec1bd0a1d24f6211910a927723bc4814937817e126a48fc4230a71243e1b58a6291d309b41308e24919b06ac216434b86960d3406645dd80421772092c2910249232e2b68575126923262b689348fcf045c3f3489f8936062424648798a66168c222469785221a5c092c1251ff921ae868844490b321e422d886a90ab063c0664827932a3c4a3f3c11100691d06148834f05d6124400a8131064e00bc84446b181e20b9a31ac41d020e18d421a46a5909a14e2310c41f1e8a3c4a2c1c10d09ba3e8a279c56d0999137e1f6850a89bb15b408684cd8aea2a62241c4f31f5108e61438215843a120a0ddc1bb04710436337854d042a314c26682150cde153408684dd03b63824236832d10ae1f9c41b819d060a1d0458781c51ad6340c3d644dd86520852266c32b04290d2617d87fa842b20dc42a8215121e0434337854d08da123c27c8e7905da13747f48827082211441a489dd151627245498a87152a261c2c182830a8e13321a4c66f1cf20bb427c854d08a2277426f8621038a09d4303880b162e0a0c1a4462192e619dc4cd44df919223a226ec66f021a11b42a68e09121e085433784f909ba123c20883310d4a137c45c8a8d1526188450746a58cde243c10a84f909ba123c358833109be1f9c0e282750c0e216226fc89f127a04ec35244dd9496280448f89830c9a299a10aca911b962a444878999128209d4532866f021a11b424784f91cf22bf45818b1107920bb42108547119a0c0c0ed89e111960a0c83c86090c06178c2c0821509ba137c6ec48cd8cde04342368a910a9a251446683311c11243e086866f10ae24dc57646218276188474f842115151a96493890f1276250c21086a48d6315342b5818f06ae09c4358493788da123c1978e7905da209c51389dd082224da4eec93d13ba19dc5824937891e11b427c8a27104e39e417689df05060d244a18141162d0d262558f31038e24ec49b854708420d247c84a278a9a1a462b5818f0d21277e19787fa8d23104469e856b0d6209c423f44cd843a12b481a83df0d2213345dd49db843a2eea241c3df084204ec5d1848288a315ac22886b0932b04ec7614945891e299457e8a2716060a1c19c893f884204ec753493986d611123a0c7410ff523f65348a97067228a2465c1c3038a2782464c94111fa247c4a282831e091d061778b128b07347c4e444578e9a0baa126c5330a6e2dfa086c24d15121d0422b810d065a0ca4208848f049a043457988c90b062bdc57289db1272071c5448aef07e60f7c465899503b609d46de48cb865604322c1cae51512123c11684f9132a2bd449c84ab013206a222bcaf9049b093441b437ba08230a2126c24d021a2b9c2c184551cf213e4176832d08ae15dc5848b0b127e232c4ef810706f519360e28d3904ea19322c1c24d021a115c19685771612277c8918afb127e10740e3858295cf093433f4017802e30ca48ac017122910ae00b842a8b7f005c2df45a3802e168a0f5c01703d5040600b8100871b005c1c64a8f802e3ba228cc0170a3105a600b816894c7005c7fd4a61802e3f22512c0171911265e00b906e8827005c209484d802e419214bc017052d060600b81808bbb005c2ee4439802e40021bec0171ce5033600b80cc806b005c01a436b802e39b2116c22d0d61093641b841108ae265c086866f065a047442b83a9109a15341ca8c5306fa153470484550872195c2fb84a30656330c3f3836b013234241264997821a0cb43d6466f906e15d442d4457865204321bec1070ff50d267a0894486430e544264125802a0b92086c10d1512) (ReplayFast.packedGroup 6 0x1ec61c48d391a613f244dc89b1321234e2088923020644244bf848f00f6406c4308dfd04721fcc1f9889704ea387464183df11a525fe081848f11b6420c15b806292470acc08148d391a6026459446198c3226ba46fc2f51e3908e611c88f68c1f183c49946198aee29e430c8b68837307ec4de81b90a19236e287850b0a5a1e1a467d0d91f6e233a468c07b1b25233e8068e070465204603d88108c332d9c30c8b62916f1144296850d0a160fbc24b8033019608ca408c60f11aa21bc2bb8b55147a2bc45b3423992ba25b445189571232248c11c894c8c1f25744a788a31232204449143ab9c0e42a40fd8214850f234c46788d1116e236c45888df16720f7c2a389da842b229413a83ab12fe264c14389850b3a183c10a4993945228b451b8a3b148e0e3c22c8a8c930b2d745788b7292ff29fc5068a7714d62a0c0f283df1bc9229647b889b92fe26cc4c288a515e226a21d5cb3b14662d044a78af114dd040e4c983ab061a0ae42478103196606ac0ce859107d6336424981451932351c2398b351922009444d4c9983563262081c2b9091e07440eb8cb31f9a137c87780fb020532460ce8c911be233cc6c48a7102ae2b9e66187a693270244015801b011e02ec06181fb0332020418686cb13261b124edc4af13b50eae18682b907562b9c659c07b1a7d2b9e27e8ab39ac643621d5c30d05720eac4a08c7d156601ec80d804f09ae11d42e5885b07922e42559c3ab061a0ae44a08c7d006204cc25a80210b221434573900d08ea172c13b82bc875732cc55984fd00f6406c18682b903ae11d42e5804f079610441d58b9110b52ace55984fc99670c3415c8d8b1a6d2ace1868ab30571312e69d904b0452379a5d1ca731d96283206fc0df04ad2aa62118aa9193612f43f34b1f8f6e222c2f48870936336cc58f405f80be136219ccad713622e8a18bc97f130a22944c8899d134226944d483391d2a04ec18b47878f0e28fa5a6c3f122152cc659983911f452c5651a8b148ce319c426c809114c1085610a8a7e947f3df42b549b194f60ce451f493d93622dba10ac8db169a2d6c598821513651e76888866a8f1714cc25f83ad08911d7e5538cd712791d1e2aa8f2905c91c463ce87110ec61d1c3c5875f0f2130e66ac8dfc8db31b643628c390dbd00066258cb3000137f64c888c5143e2a8455d8a5d158a08e456f4de789220d5a0f0c1e10ad5372e6e588489bb308cc74c80cb1855372e4198339104136662ba88429a6710fc29c478d9b3237fc60d8d331c5e1e34728405f9d0e017a6dec50b1b43123c8414a9b8ab615cc2ba8b97188e2ad454d84c9159536760828ba1172e2ec46234c79805a0ebc80f44df98f2024c68084df0069362e2088d630a1a14b46bcd1110ad5358e53e900c9a6f11441f78d6280df0e6c66b806f08112cfe64d8b3e9a6b108c08a910a9a5715d44124d03843a225a534cd6f14d12cfe680891e95d72c7457583df160d2c8e297824c90af12e4241484f9a6a1ef2190c84f0642215a51ccb23147234aa591ce4918120f447254abf874e2afa51cc3d3079a302a1b4cd8b1c460da47194a058aea28424d8ca7b043a26c21c4cbc11a0636121a2c537071107a651c81e9068a2814528436386c615b47cf4a35964634dc59f4a03994215c44c8809915410cee51a900306760cfc5014d638a5a142a69bc38f07262cba591c39107262c8a69ac88703222122671cce31091340e1e78d86899b340c41b4363899a2c7a15ec363057a204a1f6c03107da43c24ccc999108934ae60683cf1c992e8e5d18b3e9a3f0fa42884b7d89ae13f24c9ca8116fa082c4c94d098882432a66dccdb16f92eee5dd896c986701746194cff87a62df2661c1e50f712ac6558910699632e1c5be83cf189600046618153196133161d98fcc9987330c1e78cc499ef00c41d74ce792f61f72559c1d109ae2aca670c4b709b1336e62082051325333e4de90d8984701741d64bbf977e308a655c4431a6a0daa5dfc299177d2f965f383cd17c932661db8c789913318c64087c098f3143428780951a01318e63190b717b608246df4c639bce318c6d44c5980b6278262ac56d128d310e26b8c32986b42645f4cbe9040e082c5fc4be997d2084c6f34bef97de2fa215ecc35057a435c69342bd85820af46954c359fce37da5a2ce1b1c320f3c5f846c391be2d1454186c316b930ce7b983ae97f700c4010811a97df37ec1e78dfc97d7084c108820b1b392f2622a83d307a231841078dd2977f221c22e8876871314d41c44bbb929a0f7c4ae4b91972238e25d8c3931956418a5d1c8d914f628fc3618b5691533f8c20e854b050e22a25c8cc05079e38fa5c5c3931dd62eca5bfc5e1043118f61c7863c8ddb2fbc5e446e78dda11843734113874e044c7ea4b19971634d41d08c7d1c22015400b905b00dd2c4e14883e710990e367f9838d14c52c4629e853f15712aa623b8fd695372a6c1ca8aa8961f09d4303452588de37c221bc525086d2ace0eb8016952b2acc54a4b0d87423f5203dc57500f62a6654c883680f701ec2ba88469617071c673407b80f615d44094929853e148c2ae407b8aea01ec2a089290aba1acc34487c9106e13d442284af03ca13941de883c95b315cc4964abf873e265a533cbc7107524a62ad85c5161922fe089810f14c10c6e7db81fc85ef)) (q (ReplayFast.packedGroup 6 0x43416186e709422e4464083010c1d098e0138099051215540df875f0222277c0ee81f9005607b41318355092d098e14482b30e8d07b64ef81eb892211fa0eec0990512155401381110566288a036c06d0a7106fe08b8111167e0c5a023c2331d32011c175417b89663164031404781963092013c329065e009c0238533062602642aa82890a1a10440bd904b06fa0e141aa81f30f0e125c48f83e709ea07746828055081105ee013817b008e14cc189850d0822316c6c98619109105ee04c80470a66277c2aa828902f6011c29983130a1a009c208828f09b20e2c62d8b351126216c4348e9d10ed009e1978047004e098c29980990aaa0a240df86d103d607b40ce8b3506fa1e1c66c802519450df61618bf683db011c2478511090507ae01381bf04c6112c7ba8482837f13d4013c32f004e13f2036c1bf06d5009e0368047004e07b40f587750e0507b604c89df00da011c29982890aaa009c48f842904c60c4c7038ccb09b207e4028823e804f011c29980990aaa0a2401389df03da05ee81082b120ed009e0368263008e0c4c212842721b22efc01386c306f9009e0bd807f098a026415d878718c6009a036c4fd00da02642aa80470a6612443a6848f051207b40e8857d01320a242aa80470a66123c03682b103db017c74884d880db13f404c8555008e14cc248874d00da0744158857c80db011c0bd807f04c6112c1c58099092215e44ef8313097a123c0f686b710c221dc43e806d112d1ade373847e83db320435b899d136e26cc4cf89a903da269235bc60f18c6105c83445119282233225ec53316421442131c477065e104413184bd0356250402386b704c6336404c8491097a06ac0a28555008e14cc0e08313051210ec286804f058604342518cb10f421ea43d187bb0f6e2c3c3d544bd89ea12f235bc48f085912f60238263097a11d22bec533051241dc2be81f8897b02642aa8289084e13f40e889df03f221ba131c263090702640238fd30132412c1668b2284c7011c35b84fc808f026442b804704c6277c8258355092e36344c142638822011a11fcb35033a318c53888111ae235ec11f8d80808f0cbc04c885720960d541318483008e111425e8b35033a33640d58145004a2ac225ec32f10ae02645d784910512098c02384bd03ba006c23f404790ae120c189832f088a011c59a857919023454883404789060264222832f1fa6215c1898491175e15e482582cd008d21be1588a2290af098c27e481191ce15d447b4787813228c47e9448388ee1244247851c84c7026414485550a7239ec25b8c3101320a242aa853909a6098c04c8483088a2cd426283130576009c7838b3518c5009e0ce829b14e233246b88d77004e35ea131c48301320a242aa8539096e39ec2228263211e15aa131c4d301321244197831313be10442bc80478b963c1c6318c810e2e11fa013c263008e009a361c7750e21183e2ba88e68907026414485550a72134426990cf08e9115e43e83df10c10c4e1978329062602642aa81e086271b3404c85550512183c2998313035e403474c80cb08ad0c4e18980990906183a189c0990c1e1b0c247842306251b0e29980990aaa0a246ec802f00be3f4422844838a661b3404c8555090613f235bc53309b210ec23a460f8aaa43ec83f45c5a022380a04cc329013116fe0e68be704022fd22cec55310ad15265978b5707be2dba1f5c1c515ad0eae5508adf07be2b1204cc33101310ce62a481e51fc234e218bc32f08a102661978098855f312c03d4099855e02642a987871a7613d418b8b9700f6311c59a858307262e8481884ad1a5219ec294841d0c2a2e8c51b89a50b3a2aea18bd04b0aa61e1c69d807b09ea0cdc24783390c1e0eac690858307d60c5c0e282751ab6181c3418a7314de19645d9431793420e4c18b43eb955e30dc69443ab8d86207a15ec53303d61362157c0990aa6412c0c78357018209ec89684f5055e0c3480d824d01061f7422f8941035606c42df8f6b00690abe03d80990aa61e1c69d4099865e0262156c41f1f710aa62b98912851b21bc52e409989fa026415482ad05190a3e5868b18851b0a3c14685350a6e13641d2839d144a265c04880c30822123424b42a981320ab41548099051e14d429b89e3055e136415e8de321e10af603d88111bf90abe03d853509b22afc64d871085530264147848f02960af415482af19b20eac03d8711047237f41be889b18fa171414385cb08ea40aa1d5c9e301310af604c848f0a6a0af403d8711047237f444d84d9157e0eac14342bd8a6a36f403141039eda2afc0314099857a026446988b71a7e01ec1f58a9a81330af445b88d31246040c082831300f6234435b809907ce0f2c46f846f166a1adc03d8e3f0aee19fc5b383bd16951ade03d8acf143e2b6c55d8a5d155e22a456f409980f6234446f807b2212234446a86b704ea2cac04c8c828d6f01ec4d7431387d6233a15ec8d31a7e040c49188d3116e34d415e86b7022e044403d81b9167e32642b485750ae6346c496898b1432071418942bd833a1adc64d81170222298415b891f13ba13646848bbf073e0fc40dc8569057922de27e897f11a6040c08288b711b601ec59a8d91172e3aa43288ea1102223145048a5c91b7236c559840300c522de46988b692ff234c08188b7056e277427e48b7916e) (ReplayFast.packedGroup 6 0x1a14340860d0d663c4c08285210a7e20f2290d0d50aba106c6a645118aea144404c82af0ab614841418559209e071c44e857d20621a1430690c1125515f61ca892a8ab32e8455688c3091e0e5408386211585148652d88b3149e12b41ca810702862472288c575055e02642b68a5f15c20a0c663904e813315d4026855b0e9615b404c42af8aea13fc026803d0ab60abc2b6903d0132071c29885210a2114c62b68a5f0a43132416e451189fe40f42b981ed14a90abe27f804d0ae640f4464855513be15ac1aa847f125902664ec81ed183101362ad82af009a23e417c8099151101362ba804d055e2c0c508807b0ab6009c4e581c705023f6425e8a9c809b15d4026428f9f86312a026c28f055e00f402681c706fa182434084cf09930e4426e404d80f600f42ad804d097f13f425ecd3b137a1672026c55b0ada27643c28329065e0132147c2af00f600f42ad856d1442009c18389bb038e15cc50c8a0f072213f41478dc2855f0abc47c855b0132232a157cc2d0aea156c25e829b060e00f42b689350ae624b425f82af09f912fe44e913111ce15e454344bd8aea156c47d809911910abe19582ae89070e4457a432190be0c8222dc44510d643dc221433989560ce21f6c42307d90fae1d08caa86fb0bc458543138a66450a150c4bf1a3d0a1e2128cea84730874812422b895e2af2089c59d0d9a34ea06fc45b0541017e5e983cf1b8900f627a812501be0ccc02f80df06fa00f426c8775062500f6143823901be08ac2aa837d022642a402f832d13be08dc14c855b00de0c3c1d3807f073e08ac73b842f00be037c19682390aaa053c3ba884d08ee18fc6e48c051c86383471f84d100c200f40d383750a722a9428b8cf31ac203b42d8411395e6326c0898a610ce2247c1cf884c86fb017c06f832d00de156c59a855b0ae615d460c8a0115b22b2c52a81c30a7a309a143c0df045608e4259855513be43642b5850b069e2c8419990fc8457156c5b5805f9c0208e424889df0d6e017c06f8e010472156c037837d04561abc30b828713be0cb42488613061e07b4015802903f20ff47f8845f04fe0cdc38e8bcf06290df611c8e0109221554037855b13be11fc00d802d0176332c83583ea8457292c2ae405f80c6017c70040df81be04960378a8481bf316c037823906fa3804115855b091e0a1c1d3812502920cd418781ed012600a404780df02322a04362423193be11fa092c9df0aaa0d3c3a0830f024908ae11c8e010aaa0df47b6806309660e9c1cf884d0a72247c1b590d9046208ac22844358ae63b6a143c30f050d10a623b8fde87d70c3c15e43b1883a43521bec06f0ab63134037855b06fa2cd41d8437d8ab629b4037857507d62c44247855d0d5e194c54a837d10750fae2ad8c3f172a0a845e543b1983222f41508b9686fb10cc21a8dad020e22e41c788ba86c329c46c4433b9642142a18fc3bd062f07342df8bd6862714cc45f8448857b14cc34a42a9831a41aa131c2631fa909362ab831f049a06ea143c4d91336433a11cc23900de0af414389ab05fe0aa2143c06f057a08e417982f9050d08e615e823912f50af62ad807b00c60ade836805f891e017a11cc06f0ab601ec1838063199e08e2150c1070a420a842ae428f9b423ea2143c5731209098e6c78aa6847f1a6c35a42398c26117a112c05f00c507a6013906c83bb156c01388ca80df15b4037417b8ab6009c08bd0871095040e6028dc9041e387a037c55b004e40ba02fce751f990136026810300de009c02f8a030ae2045c5988ad6809b01bc026802706b20c3480d89fb08ea172c71a404d809a14d455f84d8822f0d644fd8c6b20aa3732081c06f004e2262057cf530ca901be03d806f009a14d428585311ea6195427e406f809a009c1ac807b0b8a0c3408184750b9628ba026c04d00de009c80d830d06b227ec44c801d015e280c645406f822e01340ee807b02f60ec427e906700dd05ee8658062822f013408881dc80df0c3403d85c500c63ea423a85cb0b063d4c5c8404d809a009c1ac830d1c0227ec80d87f3111a37040e287dc809b13d4026405f80be15c449983eb1321017e5b88f93137101360ee80270ab2017c08b806f0099046e2b8896e809b0d64884811b05160c3402681fb02f627ec80d8dc11bd22ff410287dc82f717140fd830d06b207a46e08de917fa0814858881080df009c2ac805f03ba045c0bd8e0700de008402d82bd169905ee013855900be07740bd8117822e247c680875e83d3189419d81e90ada0e5449241e98c4a282c0f484c9067508560138b6a80bf13f40ee80270ab2089402f807b1bfa08e470388a5215207ec10a8286844b045c5308d3309b1077618682b8837f1f5c1808842804f0cc4013405f8966017a023c08f18c6011a037ca611229011e6408716804f0ca401382b70132277c0138555051201bc5fd828b008e07e419782331a7613a429c85cb1d02123c27a8d9d0219011e19781bf004e01bc14580990aaa0a240238473004e419c11f41bf804e02642aa82890922309415982e680df026401385550512044408b81bf065e0acc03783fd0e8e0d54112841103ba2aa424b41dd81320a242aa82b306c2108c24b41bf804e045c04c8555051206fc3af82632096177427a835503ba07cc5c782cd0fce023c05d8497065e02043bf8711075a))))) (q (q (q (ReplayFast.packedGroup 6 0xa2414540fd8aa206fc2ce828905da0ae4269813120ee3aec07e40178afa04442a88289057207440eb801709aa1592156c2ad0602009c689430186022e4a156c9670ada25920dfc59d01420bb405e81bf111902f61448551055a02f414482b9065e0ff209dc8d914f62d5c2a4893d0276354a2cec59d0bad189e0008025079a2e1a25bc4b7039e1362300c533175a0daa223cd8f088d175e05086268763155426883b081fb03f429c459d89f631322c1c957129a257455e896c8afb154430045458aaa15ac86c8fcd06aa0d3c243d0fb090e125a231c4231a8e36da21dc4b3218d0fb62318b36874b108c259891f07da345c426439d873a0e9442643b1874e10ec1cf86a48143049405083b10987009c671411b823624ca13ec27d0fe510ce654821d0cf6107e30a85d71ecd0ec60508c4c84fb340c41940a1814200a400d802b098a0bb413e8349212616721a4c5510c020d2213ec0a10176006c04080c50056131465b827d09f207e4101434999360b8e061849684fb1b2c050c551098a0bb4050856508da09f427c82ac84fb107c05082ed0aa21594236845509f2194c1a4839304fa0ccc1d8880105c620221d8c1c705f615145e38cbc84fb107c05082ed0aa21594236865306920e4c27c827d08aa19c4824867b086618d419683b1091e18921d8c3b1087b15c43fc43b185f6211441e88250956150c1d84433872641243418659038a10f45c58800883f0bb42a880a10aca11b427c84550f9e1f2c3ec8393217e19ec32e8cdd0fa109f617685510142159423684c509f20ab413e84c3083e0d261a48836883f107c22a83930866195c32886810cba0f642a28801209a20222a2c2fb18522112261c2ed098a1544050856508da13e4156865304f90ab619784c284fb0bb42a880a109f215942368455098a1954156827d021a0e4c21986570d02151451383330b0515162be8fe50cc909f617680a10aa213e432a82ad0aca11541ec87cb0fb218941c984ab0a8a10cc13e8651120219748264665920e430c479465585da15442b2846d0f9d107e20f841d10d9194e3ff82fb10750f663e9880305f620fa171cbb3077a151c1ec423f8aee2752050c2e3065e0b8c32a863f0656277c27c83c9014208fc4008333033a131408687f910122bec1de8f07178a084c6bf423f89f2131408682fb108a209441e84ab09e20a0c41c8665107e124c4c140a18c7e02842bb88fa81430ccc53884f9033a18fc3e883c9098a043411e87d90f8e186425583bd09e20a0c7838665178a1f4c11f849318be028406645458a8615144aa46258fbe2cf440743d987b2195a2bec57d038a072448088ff0c2e241a2bec57d038e25d44be861712ed15f647688f30c2e23aa272c93b11de07144bc44c385120cc414582b907fb06ac098ca231d76408417280cb02610b8e32982e3098a0bb41fe84c310810b8e17682e30aa211c42b242e38aee0b8a1fec4f90512277c31281ab20420ff2171c2e30ca61a54198855109f21314548883d0f5615f419483c90cf620942728ea11d36119441f469586be1f52329c2e309f213140ed86530ce2195408683c90d2a0bec13a880110120ef46dd4695898a076c272c4c5021a20f42be88450a8e19ec25583bd0d0e13941058f0717ad19c63f282fb0fc1195631f85771521194e1af863f8faa210417d88048c6b1eac17d87a485c70bb40e084f905c618960888fd286bf15dc3e44111851215442b28471017b02f4088835f1d6e288a171c4c50c490a2e14580bd817a423c3588a22817b0b9417180bd1849189627486218aee23c230cc7d50fa21f643e584f10f9903662a880d905c1160e3e187cf0f421f2c3ed81071761080e1018beb194a2f32101c20d040608445ef44cb8b061f040e387e087eb04ec4fb429d99ae0fd213ec41f0d4609f414e86570d02132a30bc3931d3913c61c884f11839183e88c8aba890718d44704395898a2ba41ca84828bbb26c45ba45b18aaa314c228459d9f2a3f4a2c1c1c91e1115f63f287c91a7221122acc555069e1a5a057c0af1f5113a62628b0885ff1f6417f880887d30d544c142a1851200a4061835d12e5008e1ae84e900450946150839b07d2094420445318ad6063c4c1452181261cca25fc4bf0a230ccc06f44bf81be0cb403d84c50ab6380408984fc886b00cc60a42fd843634ea06fc0df00f6156c26284be81bf156c5b58411098a037c197855b01be009c0268cd90ada272448d832905620d640058c8a81bf037c21a80df05fa01ec288804d0382281414085751fb22a740ed856d051e2a8a288ca9701bf15d447c807b0ada144402681c10a4215cc0ed853101be28641408fd9097a2b2a06fc07b03b60a3c0e08b2d0676077c02c805d089215641408fd91556037c55c45599426037c50a453180f62a2429882811f863f6456e452180f615b4026855b13b226ec60c848f03b6169418388fb097a08b44ea85911242052c6564511914e1444453856d009a070445788c705023f6446088bd00f60a3c0ed451185e61e9a264c55b09910cee299833a809b15d402644c9804e2512026c03d009a210a0bdc56d02f501362b6804d0ab605ec62642af8ada33ea026c04d046315d441c4099892234f4118404d8ab601340138e00809b02640268fad1c0102662ba851101320abc42384ad007a209426490310cf6) (q (ReplayFast.packedGroup 6 0x27404d81930e5237bc6ee83f9047a0d942078b21201a37a46f6832306fe0f1a04fc58b1df216241c18deb1bbe09840728be100c2038463a8039010e039c6b980cf0bb617fc2cf8de902e6346407c809f07f637bc24590dd029a053c2d683251bb9027e04f809d0482053c8098ddc8bb702fc06080bb081e10346f68def20ea122c2098e8484a7162c77c8ddf1b3e094c39185db19aa0fec0a781531bde17168898d4a8707377c13080e517c201840708c750072021c0738d73019e3e6c6f6840f070637c41e890a10b121a5c2cf43839f3637b42078ddf04c203945f0806101c231d404380e71ae6033c34d85a11df21a8c02e803909ae0e0c4a0823d013e1bfc1fc8cd508821712351c08717c200e409c8aec8d37039c6b9869782e205cc6a580151a310e0e1d6838307f21bac66a469590ca06443d846718a9a28fa332cca71e21169e2d38d388cc7158c715465d831a126a32bc48d0857422c2154655887230aa21bc659086d189e05088190fa20bd441e462189f60432279c55b004e13ca2e2c4d7075116fe1558c628b53122c1f745a3803e3e322cec08b1f01165e23d84948af3303c78944dd860600a222fc45f1515114e13a845288bf137422f84fb15f913a635781c1207513762ba8afe88bf13140868b010ae22a2a229c1c3225d10ce310818a86231fdc18887c287ef2f441cdcdbb07a236fa1c3c1390fb90b8e0ea81cf00690b161828551061d0a5e0508e52826b0a5c193400d801a436416284d7096604dc2b5854d004e412c2aa81ff0a5e2e0c18382e3094212942488443026a172c73742e3a172125c35d842908de2cd409a8e6e858b0034259813721b2412c1d984d9007a420c247838b0ad61534013904b0aaa07fc29d8307027225a44a3891912ae0b141de8e5f057e198c22942c5928e0a764ab845d12c504de027861309b100368258c9307e200c41bc838709b213ec1f9802719a2122c249848f0656095400689df20423fc2006c0272096164409b807b17060c1c1fe8b79009e1aec66088fd20a60e24162800c849b13ec836421f8142171480d418b89d244c44e981c3131904e6101845e822b0c0c7e9406b8af201ec2ab833106660b8c196855b0af201ec05084c503b60c3c1268dab00d615cc2ba8a01160a2e82035c57900f61314035811503b6156c187832d049a04e42b68575014236ac2cb848f21063eec423413980f6028426284491faa370c29b829d1f7615d426e8391153d04562bc807b01420aec262814f0ab60454199832d02c605ac0b381db061e419c12682e317a636ac6348d451ad60e6c24f81391a1a062c6e0821f1b690e6e03d855b0ae615d45b58a0118322e84496843314a90b8e2ba84e88317062c6124237865a08da035c5790ab601ac2118c9b18a201ec1cd8a6308220b8a035c06b073714cc2548c4510f2168c224838b066611542bc807b01420cc426386850d021834359855d0aea148c29f84e9053e2732035c55b00d61044171877518a2298c25f42e387362142035c4250a6e15e420882c307ee01ac2ce82e306d516766a784be8af30cb425f8557066602ba2a4cb5b147607944ae4465902e0bbc3ff41af8a9211940d7832d1f6e08ca2a4cf9d08ca15240d7832d087629f41194465882211940d78f9d20da0cc41968eb90e2a123c1f74549865a42ba232c4fb1f390dee1bd8a4087fb0f2448c8a43145228dc1de832f060e2e0c27e833307fa164470d8ded009e082460043fd945228dc19783071706246427a8a43077a0f2427a8dc507fa37b40fd86350bbe12da1fec2011c350e8e3f9821d106505a640a8df51eba05a21abc0c1017e0d5a180cd2303610aae1558301074608042df844d174d0e8e5eb844d17490c060e6820f041242f2155c3fd089a342c3708ba884f7242c486419984f619aa014c30d09f200a2036cbc907fa0f345f94029866201b40618329018a0d5c0148133005607ec05d819905661b62036c2b100d90a9e197846480db0cc4153830d00da419c3098563089501b61868563054e0acc2258fd71cea0ca4180830d09aa0e8c155832f088a14bc299850b092a0ab40f0806c86030a9c32a830d0b3a11b419784110a9237d47ae81fb05660ca47ee814b0af20f242f78301163e336c3d187a70f721ecc1de83388a930acc22542a786620a9a26ace8508310a9e783832f0caa167431383e508e20a9c1e484d50bbe067418685611ee2007c0fd8c6314e216a43e044d588e20f94194830d0a920ab426a4627861a158c19782b3065219542ce841107920ea42bc85490396123c2f784510292189c58f87b10f5e1ed42c387ba8cab1674329c10d10b919464938571129118d64de82568bd3007467b45d799ae0fba2cec4fb0619160e2b887c88a930d640058a3889ab318c34a43fd8b7e36ea180c7cb0fa21f642f487a0855b161433542a18aee1f52135c5771035075e1358b9083a3323c5c483cf191906fe6788b9b079e33ba0bdcd8f02322134358405f80be370a07ed11d0fe5028607e859d02f6028401382ed0aae0a82050c17b09ee02820bdc0fd0142031406180bb00520bb48348e6b06ba13ec01340a181fa028437b413189f607a207ec0fd09ea02842ce80fd09f2009c15640fd8b3a0cc407e411192d225b4257858281fb03f42ce817b0986167207ec1bf0b3a03f41768551002e) (ReplayFast.packedGroup 6 0x3354020809d1ae6034c0ab800f1a96122c73a8deb0862014468c810b093e03ea028c48b023e4372007c09d1ae600c466a81571be2033c0c6800f0b5e0142007c5cf001d02766f8803119aa054c5f080d11ea637b41e885ed0302352c0aa81f7013a03cc6f5418189163d2a0bfc0d701a62f840bbc5b718e905ae5f08d9f1bbe04e40f34167880603d209fc09b010902760188cd502aa03b42c4858b0b7a3be404e813e82bb00c466a8d4b02aa2f840688deb03ee0f046f8409d806233540aa809b02f237a40c0809c825705fc04d81a0823f0cb40a64119806233540ab80d31a3205cc08c83f90dd609e42cd85d11ec9046668c8173006233543098deb07f609e424f836e821310140848c750b36174408f81191a95047e069803119aa055c0b88f650b7504660c4848b0a3903d604d84a1083101460188cd502a203b46f880f51e7a2f840288dea821300c466a83f9080a03de3758c74801f377c0188cd501da05c42e0813f08f6026c5478df3007237a4138800f1bda0dfc7458fff09720f2a007c1710112019c207800e80a30de4028865a81eb00c466a80d703ee37ac7cd8e751bda11ec1e88622819f05c40188cd501da34640678be101ae17640fb85c11bd604fc079c47b1ce9033e0188d1919aa03b43098deb1e7a16ac2d98cb900a73d4c6f6403981b63d0a018c0cf1bda00e401880f501ee0f1a01cc1091bd6047c6f8809b00720f4c24c403981e6352c09583771ae604246f58039050e127c04d803f0b1e17442dd8c7500a6369419781188257129414340f38212047c01c86d10246110c194811c807f00fc85040cf821237ac08f8df100720a1c24f83cd01e610bc22180f702ba3464226846b0cce18c42d990e10256033c6f7415d81e6042408f844301ee3ca2079c0f308220a1a079c11f1be204246f583cd0072026c0f78c7502ba37bc1fd81671a320ee45f08ae50bda162431586e905b635cc0c680f282cf05746f7809b007207bc63a81091bd6047c6f883cd089a1a9424c415d813600e40f78c75023e37c4143849f02ba346422684a51ae6171435f85ba82bb047c6f881091bd600e41dc8be121ba0572084c11f1be200e47cd8ded0bbe31d40848def0c262f8434d859e82133e6c6f6811f1be2184c5f083d10c262f841bc84030072177c63a8f9b1bda17b42c785d10cd2042421790ba8213047c6f88039050e127c2358d1901e21ba40848d4b0b7635ca08fc4a1050d00e601c816a8167184c5f040398072058c6a5409d9bba01162d68dde8073059c6b9906717c200e406880451bd6016c143814f093e16ec2e785cd0662163477c85ed013a0fe408f8df107a237b473b84f50a5501f66f982611bbd011602280d101a617fc5f04045850e01f46f889951a3201140a7849f094e35cc0b987310c92377a03ec09b016634640b1807d02bb352c143849f07a617b42c785d10b7603be2528d7280fb01f45f040b388aa01140a78287093e02cc2268ded01de05746b981950b9a3be404e83f907f641d46f740ef808a053c143849f01de0fe404e859b0ba206540b38d7281df352c0778177050e01140a7849f077e02742ca859b0b7a174409f819508f635cc7a38e79046221821dfc3fb0c6502ce022814f078618dc2cd83bf013a37b41fc83fb1bde3a3423d81631a9605dc05943c3829e0a1c24f84e70ba204ac0ca8d4b02ba35ca1dfc371079a0efc2078df2870717b40688f8886ef1ac45f0416b82d631d2143c287078635ca143c09b1cc60e0c1bb828708be133482984f917f60f2a266c45f099a1eb222fd06717c2035c0b583771bd6419c5f0803f029e0e0c04d8c7508be02742cc858d0bda414c27c84190766102222fc09b07f20fec85c8fb7151e37ba1c1c383050e11e21c1cdf1050e0f921bbc377050e016c35a4325864a13f21bbc28701e234641bb8ded00b60e0c2388df08707026c226845f07a20e0a1bbc05b050e3b841bb8a651cee12c47fc854f166a14921bbc5b9050e016c77084d106ee3fe427583ca8b730a1c02d85b88d6b16e453246b18136398a34dc44d132a3462319cf531bdd12667318be0850f026c143841886df026c20c428786de12646f68287078912661b782871be212646f58fdf0d3512661b78df1074212643098be107a2043432e459f87a21a9224cc4031bde0e841b78df107f2026c68c849907a2167a24cc44d021a4384319863708f6126427381890256352a352cf3f0bd90f0e04d818303410dbe1fc842f08820f0c6f5906717c235cc1b7905308ee1a8e27c83c88d370f146f683cd08be113468c818d092d0dbe06b803f00ee162c3168721072e37b41b783c48c9308f412082451bba06bc6cf45ff9cfa35ca2edc11d023203dc221459f810a2f821c1c08117c1054e04d808281e7054c23d80f31a95027e04f8398864b135c09c43238b1a17b2129c6131bd5033e0848d4a813f1314086409b9be603945f080e118ea00e406783830136414c03b809b1bda103c6ef826101ca2f8403080e118ea021c0738d73019e162404f859f02e2352a04dc09b1be212841c18deb1bbe09840708c75017e0f241e2851d1ea624dc26d836f08f637bc2b3840d07f60f840c9cf370c91026e06780e501c231d40738d73070637ac5f0803907a64284129858f0ba2162c77c858d00c2377c060809f1a96054c0b88ae50b5a))) (q (q (ReplayFast.packedGroup 6 0x63410f8051002d034e27d8033004e1272028c4fb009e034a019c4f509f6105c20880b107e6129462680d7060e01ec449824d09220f2423f802f000a138470d8d871c7a0eac1b28e330872382c280896d03ca207a017c4f509f609cc0ff81fb0b22007c017803319c206dc04086db06b604d431a80510fb9035e27d81ed20d9034e26b84f5066a009c15883630792075a068c75d0e1a1dbc787874a819f2b7c5628ae3154212bc28a8502819312d426c4017882200f478384f501920c3400b8e0703f2046c2e58c62819300f40648e7105c213640fc80171d2d03260fe8386816707f48148d308163104427d906d016243647e680c9001902c625984d909f60ada056c4fb08e902ae58b8bfc8153224c4ab83bd128d00462658010814f250c4b0409f8036326c63c409d990226ba04dc0cb093501f659a8cf2807f028401f4055985e16a2004c6d300a6015403e880d097e201c27a88090fee0c2403d8cc5199e1f0c0f2800880fb1fdc27c880900aa1f0c15681e5060a001203bcd5710190156050831080a7277c1f4907e802f130c18184f70692005a028c4f50fe60c9481490d904fa31ea020c2ed00820144022803e80a30bb402989bd0082014402a832904f6383c19787c080ab0144176821f00a626f402080551c1e01dc12b85650a5e153c0fd81fd003e030419980a9080a1044025405585da014c020827b00aa0144176821f00a626f4196832b00ee007c64080a70aca03042a781fc80ef238c47282ef11cd0156176821f193e07ea028c21f05da0142029c21f05da014c109821100a236fa029c2ed00a6327c0fd81fd003e0304040405385da2fe41068bdb00a3327c2c8404586520d62020ce79004e2e0a01fce53062100ee60382091c4100c68698c0680430f4c73b8db8803324040e2897680231fbc40381c30fad003e44982ff04b604bc6794005801200146b98031078a0e0425280191be200c422283e48013003c0028d7302560022007c00501dd00267838d191bda003c6f7803119aa2f8401d8009002200848704011801200fc5f08d19001e37bc6f6840b000a35cc1e88df1094e00146b9809b04d2101c03e8c7501a22ed46a5815f02f9002601f8be1002234640078def1bda102c0028d73089a37c40c184a300120ef47a5849b08f6159c03e82db032637ca004cded000a35cc0078def1e96002423d840705b631d41918646807f00c466a8be10076004468c800f1bde37b41ba840b000a35cc6f59053007e11340c18df109463d2c24d847b05b6191c317809e807f01247bc80218c6e18ec27385930d8e4292008c3f9001300146b9809b04d100160078def000a10346f940059be600146f48175001e37bc046803119aa09b40048deb002231d402080d3007e02cc0308020807f00246f580511be200fc0228be0807f00241294011801200446f540219d7e4282008cef50666177a004c0051bd209b40ba80511be2003c6f7808d00623354218801117c20084004817707f61bc2010c00f1bde02340288df1000a37a40ba826d00222f840188cd50b6e31d406983fb224a1682008c06107a6035c75f803e800b01446f8800f1bde00c466a809b031e10e46ee80111bd601242188373000a2f8403083d301ae00fc2c4858b0b1a18ac316839707f631d40478df30b3a1aa40b8817308f6352c68c814d01f20d2c09940059be600440c7809b0872003c6f78ddd0a0237ac0188cd51bbe013c6cf81a71fde1c942f88c750c9600141fc8020802302cc0288df1002201161e88f9b1bd900460188cd50076063c04d84391bba42842c58ef9002231d40ab80448023162c76385890bce163406b803119aa00ec030818f013610e46ee8337001e37bc0478ef50bbe215411e814f1be6414412c8ddf04ce16741118fef002205c47ac405180a6003c6f780511bda102c033808d0062335404d84a108320fe403b90530d2e377c6f980db04c201542d040778942026c20c83f9001e37bc0288ded06ea102c0188cd5080e31d40ab86eb0b2a18ac1f18613001e05ac828805d09ae093c1db40538062335404d8053013a2f8401d80d700ee162c77c84a108320fe420380f6813b04fc029c17f001e37bc0288ded08160dd46f584a100a617342da803119aa019c046809b0d2e168412c82a91a3203ac094809d011e033442a81891bd2352c19e8f02813b026c0188cd51bd601240078def00a237b420583750942014c2c5807717c2019c04686970b420964154811918e9015677c86eb02ed014e316864500623354024800f1bde026c20c83f907c20e6423d84c5021a1252028c0310031012e44f8494803312841e283c90b8613e4237400f803235cc007810901e900861dd833301b90066007801918ea10141e0401980423c1c00c8f5320a50066018802119aa00646a581551e0e2f846f5804907060fe40ae40198032003a010c167001f003c63a8405006233540288d4b01da003c63a8df1013602746f5804b015a02ac06e814f00422f8479e81f707de16ac058847b1ed1012e0188cd5013a37ac02480511a9603b4044800f18ea37c404d823d019e0084025805507de0fc45f08d9f08f613fc03083d30c4635cc0808259045237740d382210bd615fc1b88052819f003c63a809b203902760078c750136409c1998fb480a3003c63a848b02ca436a007cdf10062) (ReplayFast.packedGroup 6 0x1534044808d0116354c0f08271037906b6335854d010e02340458c7f15de06b487d420d8aee1d6a105c7730ae21e520d4c3330662082c3a4873b010e005c3a784f90df612ac0d4871884170cb4043808b0d9e1b74360861b0bee1ae400b86f4840f021c04585fc84033f3c36041ab865e06aa0fbc0df03de0ccc50041ef95a215cc25f8027100a07242ad89d103de15542ba88bd03ee15ac7d68337105a3c4414186031fb2185456582fd062907de3b88773004e20141968acd105a036e06a80da83df08f4262814f01be02842b98ad1004e201447883430d5e04bc050855d1252147c821401b80361c120acc1590e1101e61fa89c680930e246c28bc1197e35f4024807883cf0a7c40241dd9266228c0c8896283b31a9c65f41a7900a3c4441641a1804e0cd20cac6d110d62d7c222419389c239520c4c0090af204ca012c4d7200d00060008cff004905ce3099067089500660b9801913d905ce0e3817283070794178800483032fbc5f283d307a237e20bfc17f1cba39641e78c1a82ff05fc72b83d1182505fe1e683d3182d05f61e88dc482f32d3c5228b43163625ac20e845905e2315a0bbc8dd020e2d0a0b9c1c3134504be2ba8a98804f009c26e812e82e308045ea416b8f461f940c887ec82d32e34432416782ce2fcc1058de082cf081c627412f804e13ec27c8f0702320ab40b4832f025e04e40b38c3282d3009c27c82ad02d2009c73c8f070cd6063c77e84a109f20f2427d8621025e04e40b3816b02e20e4c198883b0d2a0bd41c441719116210c0f282f5000905ae0b582f5108a0794848416b968a00141048bfe82d3009c73c84a104d6204a0b3c0270cd6063c27d8e790a9a0a9c28e415f98c22ee209ac02b00360762099c15f02ce20bc41285770ae220b441a81530266137427c882b106204d432188288267059c4178153023e002409981c710522e2c415416782ce13ec41941678ae6005c41641338266057e69588328267057c41a86df104a15dc099882c82bf15c4412415784ea07142d341558bb6112a0a5c15302960a6c27c87f1023e132c0ab87e9053613140ed84f907920ef40aa85631b89055e05082f10fc505562a383bd1e0e375c5eb83d3062e30a40f1867b0d0e411a0a5c29b007e055c19984c5082211b427c832b053629a422d852f0a6614dc21384250aca052c182811f038e0fbc285815508960ad42ed899503e2007c12b871b21460baa0aac4c5071635947ae81690bbe055412b8c4104ee08ea0abc33302ae047a0aec4350795055e0a981c7098a10441d4885f0536047427c815719de33342b1804f086a33e45ce83d1079633d20abc4f902a6104442f829b14ce096c1bd832b10521ea41c98143820e050a0aac2dd0f51050e0e382a5028610dc30541538ca613ec337414d838e432209fc139023d04ce236854d092211fc095c9df1c11047e09f87dd02661f3409587d7023e13e43ec413f8aea1f22099c35f08221f52097c331026613e409741338fb203b409987cf02561f5c3e8813588b2185a099c1dd0f921f7426e81330afa0a82099c7dd0f8a13743e480ed09f21f443ec83bd196a190c15690ef079206745388d071b0e0b046ba412f83ba1f72095c01709f6339a094c1db1b89047e3e883f909b6047c0768c1d0c3219ec24781091d421f4c81b87da823f160c3ef411b89f2046618180bc807305d401c41118b2218d2085c52d057904262478a2682030284169400381c2000a073c0e704d103e60508e12808f024c02340f789661e2a07ac05d188503be11c860281db1944310894718aa2524086801716c903ae7fa8a3c81ab07242568283043a3c445e184bb0c12180c02485f70d26185435c82490a0a141c7b380d502aa0fec136840d02f2175206dc21d01423c4c20f860281af158c5f840d3838e09d41a18b7e81a3009c18340cf8506283205dc0271831002605d880700ee002448b40bb802e201427d873480ef10f4407400980ee123c0048a271015002600484f90ffa1fec4048391183a1a0c327848f1df6200a00bc24d091e005a058cce91075014622b8896805f2ddc59983df158d005e25084fb005e124420880b1031e129427a818d017e032c1e4801700a200f403d856d09ae3bb4810878d0346110c42c40519126033c3078cbb00a215c42ee40519b2e0d94727402f805e1272019c4d7068a0b8a017c03300a213ec01384f50792005c20880b1082e07b423f807b07fa0c1c5c1802f1126390400281e50151014627d80510176009c10f8017082202c41f980d1164a0c3c72240d18162104400b8051017613d444980cf004e087c06884af01a62af44ae89a913ee114c2718a771f5a28ea069c4af004e25344f4899f08a6138c5358fad1459034605d84f5079202c400b80511126009c10f8b1d077a0c3c72040cf95be2b1455d822b154102ee058841100a2005c27a81110792224c307849d031a128465d80bb019e108456240bb84ea3e92028c55b20da02c403d803303d9005e00b80338186127427a801b0056104425280b109f6009c01981c103b20cac1998027189a014403d907f066e15d40684051805a0f1404780910f361e443c787890ea62de43b18421077a35044134033818a00ac0fc802d078a02ec00d8081007a1e6c3c78739063e1e2200bc4a109f600cc013833106520cbc06980cb031e)) (q (ReplayFast.packedGroup 6 0x11044f041b9878a0a247cb81b78aa207a20d6c30303d1065e55d8187802e445a0c2c10713e60a8a080c9ff16a6120c5a340f581ea0be4028803f020203d417a84f91086054c4228b9f06720cbc3f24167802e2daa080c0f505f213ec02840f5820203d40cb8567052e01da07ac21f1e0e0ca40db8203030a06dc0d6846d030e03d40c280170142059c1c9838f082228aa0dbc185035a11b42af84f901420bb42c881fb21d6007c0db83311a4641ec15c41ad832e159c050835905da189c2b2852f0a9e06b42218e770016204c40e83bd0bde0da20d6c6270142061c22c804117d103d619780f4832f02840cb803e830b0a5c00481850142065e0138822830b15bc0c241878142205a0c2c0a1103504362b8887e81a7009c0044021830a159c0868027098a13e406989cf12f2065c4df80a103b613940c389030d0a09d42f280210431065e013818509ca061401380d312f2273c0cb8fe50d0a1794730890281a7034c013818509ca065c0d68fe50d0a183426281db07b20c147788db5142e09d448840d3837211542b3810d09f2009c0c284e5035a02841e484c503b620fc3e982750736034a0dcc027030a13940d680a1098a076c62e883f04ea1f4a0d6c1850fd5065e27c802713ea06142b3810d004e131456089a70392076c4ad82fb01a609d4010c0711b6a158c62e802107ed06162a68185031e15aa0c2c1850822125a0c2c185047a009c0a58008830b125c2b3810d0a9a009c0cb81d9038a0f6418281b903ce3eb40e381ad0d0a1834788818514a5079e4f5880513ea13c44f341d992a225644a584f112b5071673c866b031e14720dcc0cb0ad608b41aa8a3e835b3f940d68391164d06b68048fe516b1043643f81ad021a13ec58340fd8ae61abc30280fc835b043400b86788313076c196804c830b15dc416415b802e11da06bc0d717f1056612082451b5d045663d82d9048636d2089c403217501f6239807c81fb201450381e681f328dc4f8818312ad036e013830480a3014442440d58012047c18581b90305014626180090ae215dc44c8887091e005c43e888d01b6014404c887710420a3c210889321661f72028c577110e1044261800901f2208414080d50f7a15c444c8577110e123c43e805101fa0d440998dcb127e21da028c571113215dc443848f00a2130c00480f910420a0400b888d112e12b443e853b10ee10847c840fd8ae222642bb8887092215dc443870308fd03e62bb88870ae2226438181ec81b7000c2bb8887002e22342b888990986002407c86fd0fe603f4089889719be208408a80db026504561878558822715dc44384c3002e03f444685711132123c43e8009022621dc7d6842110420a042a58ef7097a224a06ac33301aa0cb4089c571113215dc443848f10fa21dc21084c3002e03f4446800901f204cc08982831e220b7c44940d58006130c2bb8887002e0ccc07e87f3111a002407c86fd112e0cb409983a301aa19941b38188816f0cb4099408da1b23f3418e800c8117005c4274089823a067442781d8810f1b9471f4003800615d40ac80890e16045400b8777016e1d24046875702b6021c04586b91e9a3bc2046c003011a061404c8114830b02dc3a48115002e1ddc044870b0efa081c0adc3330e79056600180a10eae0be438f411582b2000a044c0030112022c05b8749022a056c0c28bc30eb63eb40464185816e1d241088773002e1ddc0e3871e82b7053c00180df0eee005c0acc5730ee5045600180a105e61d5a05bc003004e02362b6878280071b8c001815b0d9d000e3648003011a02dc36b408d8012009c0d640038e0213ec08a8003011a07240e1872c822b000c0e087010aa206140138303051204547f484fb09f205642bb872b08da0a2a0acc1c502b1000e38080870116000c01384fb09f21bec0ac84ab0be905662b887988007000c043808b0e3209d40468247098a17e42e48158811b1c64043820b0df63e1c3a740038e02080427c829b02b6076c046808701161bec0018c6718de40a46328c7309c20ecc63640038536056c0ed8185011a022c2bd80031b6240a46d386bd0d91000e0ad8185000508062bb80170de502de1778281010e022c13a81c3016d06a673484210a8e0ef422e844e82b7056c044808d035219d424086ee835306a4013832b0c3e04cc360800883531c1c0ad8201011202342b8832b03521da430e8673090908062b8876c82b708840ad848f04020cac416420182b60cac106415b82b6061437182010e26123c2bb870e8403056c37187010422088c11487951fba04141098089040223d405087588453123c3794223842202240438221004e123c40285c710c908860ad870684270cbc3aa42118aee1b8a0adc567190a1c040c28089010e15c4385877306560cbc3ad87490d8218742e48fc70ece056c7ee4159830a1d240ac874f002e2012105c4f90e0106a63ad86c1065e1d220c2c185035217cc30a820b065a1d820d4c18506661d140d48781010e005c3cb90570e6d082e3c0808901161b0418c8751004e1e7a0d4c1850f0215dc3c94185835206120d6c5710e0d06161968185190a082a0c2c66b04220ccc0d68213030a001c0d683330422084c04580891aaa1434044808b0972130437d83b31aa213848478d4884271534335818f090d084607d81ad866606b40b2866b0666) (ReplayFast.packedGroup 6 0x7047888603050613d4449803d0666135c26981cf03aa005c2bb8b69095e15c40c380490a8e01d486a842116a901d61f38429203e213408085551229012622a83eb166900f627d800f03a6313427a80170b220c1c002803d00f6224c075911b03ca445201ec32b007a012400b84f5001e07040e984fb189a15d450e8a5913aa2a4c565854108d2309a01cc03911f50126007832b007a13ec0e98c4d002e070429e80fd0532157201ec333001e135c03a81d3065613d42c884fb189a0c1c00281c1002e224c2a48049007a01f414080ce807b005c27a84fb0666003c2c881d3189a0c1c002803d09ae134c128819d026e054c1e5838880fb01f40c188b108ce0614519407da0fa228c0c2894e8093270c0f28908807b02a40ee400f89f6059c02484fb007a02345248017066613d40688027189a022408e807d001e01ec06a89c0809300f42908052807b0ccc024803d20fe093201ec01709f62dac05684fb0092005c1a780b9011600f433f408b8aaa3db47e683a5210500f6024834f015a022c00b803d154e135201ec4f509f600f44498b79032e0ef405c80ad01160f2c0248017018e039404880dc81cb0e9c1d8893881bb023c0cf8b86818f02e426880490aaa02b400b8293123e135205cc0b9015b012400b84fb007a004c044404989f60c3402440a9912603ac0f28a1f032222c2024c01709ea0c6c02486130666005c01e84fb09ea0124056832503ba39dc4c380a91b0d02b627d801701ea364a024c4f5096e07ec26c84b509f60cbc6268307015a08f400b803d066616dc0028987079607c409c81dd009102b600b84b700c6095c1958fb7047502760bb8178810f004c19880de80730bdc4dd400382ea097c01c85d10005017627d80ad13be005c2aa8087004e2cd427a80c701ba039407680c9013a134c5a48eb90a7210b420a805c813b031c00b89df010e2cd427a80e501da03244c1809c81db009c015813503f2011a072d139018e039406440dd8a6a04dc2aa801709ea0f2406e84d701e203b429b8087166a277c09e8c35059241fa078c5550142075c164856a81bb031c00b8087166a14dc29a84f50aaa277c09e80dd019213641ce809c81bb009c09a80468193277c06640c786aa41fa05ec573034d02b600b808708e5017600b841909f613d400680c1013a07042698fbf00ba0142044cc4d061e022202ec087002e13ec59a8027189a003403d80350d5e1814056805d05220d3c29c84891a6102b6291829f13dd02760608087002e13ec59a846f09ea0034703803d03f208d405680bd01ba027205ecb3508de318a056c0ed129e255c4a680a90c79022e1cf80c8810f022c0438017004e02b423184d4815b02b405cc4fb002e13642998850815b009c006808b19a213ec00b808d015a415481381611d0902b627a83c916fa134400b8137007a224c05690290cfe26bc640829d19022e0434f83d104ea321c70282431b7502b601e867f015a27c44d289571576070c13a83f6815b0ef418b8d92811b13ec0ad408b89f60e84043801710a2005c2118d78810f005c297854d010e0e8442840878aa60f24006855500f615342978027002e3344043848d1dce15a418d8307189a224c07c800501d6022c05483bd03ca28a2045cd25057e446a043c027001a33442a9852d0aaa153429783c9060e313403d8017026e021c26b8850810f021c6e38e3d180602a41078e1c810f224c5928aeb17760ef46e28c01041e386a02ecc3d184e218a006c05d002e021c1d0854521b23f340068271011a3df2043c05d004e3f3406390d909663db426c81af1e4601646a383ef034205bc117852f0a61017686c84b3004e021c26c81af02420172043c0271f9a031c089805d815a009c00b854509f60c1c86c84f503fe31340028fcd076601744498b35010d017627d801700ba2cd405c405d80ba022c21d803c8173436427a80170a8a07fc7e683b30ab6009c5428307000a38fc72384e1001d022e112805d835e436201ac573006a02842ba8ab50a7e39942ae40358aea028470089df025e157429f876b03d5000e00180b8805f000c2bf402380063b72009c1ad00ba004c0138fa309e6004e00982b100260c0c19880350822004c18182148027004c05081b90046075c017847700bb13e427d80bc805f12840eb40259abe35741e78bb68047013c7e99067065e0cc400981b90142008c012802f082200941988035809a0142017c19d02d60e22012c11b0047004c05081b903ae0cc426c84b1021629d41c484fb00de022a009c01309ea0462009c1190aae004c0dc8289004e00940178fd300b603c4137843f0a72008c1c6402f823200d425c91350372004c08c802506060a242ab82d11d0e00d425c85330c2600bc1d783a90652015c1978411037611e459a8c88805f06e40098119004a0cc401a84b9095214cc2ab83030716009c1598329088a3e84197848d037611dc208804d0276131c3418ca11f562ccc01783fe806b004c16a8f28804b01742ab82891d0e06ac6a7802500690466098811909f9004e0d6801282d7213c0b581ef15f1009602e802b2125004e1448027036e155c67282e503e60d740098e8705720cc402d87e713c200d425885e8802707cc2ab82890026009448781aa836f0a240e281b705c907160f4810b05121544173908f1d760cc400f82b91fd2)))) (q (q (q (ReplayFast.packedGroup 6 0xcb42ba89d303163c4452b406780ba01ec01389df00ce1244208804d196e11fa033c05d00c3346c016c02d00c202842884061805a1444030806b00ce0132035c0350d5e19f403581c10176133a039cd4303bd01c67ea802080d70184157857500c200b401389cb066601c40358a4c80e300b42628333017101ae03080df009a13a401a4061897e00d4357806100d607041a0406b80c20a6c2ad830f00ce3c1c2088477033a2efc081836080c3021c2ad8c1900c212fc2ad8099187d019e199802c80c312fc01a86af0cfa202c818838b203e13142ad819b187a02a427e402d80ce00b4669833100e212fc0508343033600b603080710cfa009c0448073193601ac047802d082238440f7838b20621d0a039c4bf098a07b4045406b897e028403884c5011615d403589890686272a030c4c50116104419884bf014201c40308073091e1554228407383360d0c6694071898a1abc01a807c80d701842ad868f00e2009c044848f00d6087c010883d1622108403989c512e2275481a84ab10160d1c2d889ba80e701841a18981131e0a0c79240718c0a0184038856d19a6045c6578a5e80e30cc40cd406780c201bc19a4061865a131405c8cd301be156c10f80350d5e0d0c0378c3e805f02244af402389f62d82001c0f502a6071c1c884cf0d0a000c341864107b611541fc860d0c9e131401184fd005e0ea403380211cea018477d8fa908c2225a033ccfd1fad01860108e751df63ea40978b508047054c0e383910006008c017cf0717a9008e0a981c70722133c341864100060f6c22a80f50d0a179410c821704ba078c1eb806707f2033430684c50c260ea46fa8bd30ac2008c41e82a5053e0694082827f050a3f5c7438e75075a2f6401b857108160dd401786990126146c5ee40239e520aaa001c003038e054c1c884cf0d0a183434086b301ea031c1e889290046370c2b180508047000c03883f9098a0ea47ae802309fa158c23680d10271008e27c81c702a60e4426786850c1a1a0435980f5018e0f4406d400382a6031c1e8807300c201c40e383f90722133c3418641019a193c07a84c50056318c6df8dc91eba3b5c6ed88e91ba2103c0738d711cb605d400184010045031e0a98071038e0fe41c884cf0d06190406684c51ba60f547ae84551b760c5c072809701ba13f40fc871b20523edc0ac80c70fe103960a983910d15037607a8dc509f20a6c18740cd82a60ed41e48f9b07ae13bc0668db881b724a402840d19f6e07e2066c2091b45031e26d83c9038e03d40638dc902fa2f4a063c4c507f2071c1c8802b0752133c342860d0d06193c07a829b058a0fdc152829f020a09fc7ee84450042175c2998efb0a16024c104814b02ae211a049c0f517ba2f5c27085d28057024c5ea40018942031c33583530002124427d8411102a11fa000c1531e0e000473c8027060a12444ef84f90792105c335802b0199024e6e983d11ba9011e5eb83cd17b500ae0af802b0126023c76b804700da1c5c5c283d107a6056464a40018002009c7b0400181a2095408480d1004e128427d866b031e123c7a5854d01b610d42088c230b4a10d4010815301ba0164225842d0666051c00040dd83be0c0419981548003110c00040db809e0346068854d04ae105c24784910ca9000608e80010f761edc3d885870f5d035621c866a81a31284068406d8302318c18b806d17920f340b840d18a42124407080cd0a9a009c09540c781b639e205dc39102a501e62ba8a1b0992274c14081530176263403c8ab6817715d450d8333017500360068166817b0f2c73b8af68053004c0144021818e014405e883f018e008402840cf8726054a063c575107d0086010810c817b13ec43d40b99f5a02e205dc2bb017315d406f8842811b028423240898ab602240468ba10112023405c807b006a1abc33e855b004e356c60c85730aea219a05cc0b9011a017603d800f00b9023600680891a3602ec0138a85011a022406f80350d5e18147d6857310ca20b40d390c1038e228205dc0890ab602ea05cc0891a350236044808d03ee01ec0068d1a811b0ccc044805d011728040f78d1a811302342478017011200d43598693066615d40458411225640f43ae87790e7e1d9481a876e815b3c4409940a9975e1244209408d804e005c0458411196e0132045c1ed0113123c044869100f5022603a8017039501f625f8d9880f33ad449740758aaa01d40fb854d188e01d42aa807b001b003c00640758a9a014201ecc7b022a30ec641403391e2069a007c32b002e13ec00781d3189a0704019803d00f600d43578605017900ce199803d09f613d44498033001e074c62684d70382005c60c8ba1095e065c2a38d1d105a069c14186030b021074210886504c62d52024c45d1d6100f6007824f21b100ce019832b20b2003c01984d31d1e1432019c033002e13ec00781d3189a070401e80350d5e181419580bc80670cac27d800f03a601d44eb8fc109f6003c0e989d713ca0ccc00b88050ea613d4449803d09a6073c0ea85550792061c1de8049052a2c4c01989f707ba06a2024c049066622b43a989150a72052403c860108de35a203ac4fb002e0a3427d803d0666003c0e98c4d09ae134c0e781d50382005c1418f110c063a8403e8acf0ade005c46281970d3e3a6c03a8ac480fb13ec00781d3189a) (ReplayFast.packedGroup 6 0xa6014800e80e3184c833807080fb15c45cc4001971a21940168001016101ee1e48dc51b8601445e9400f801e01e600980270652002a022c04500f2302c0238e4c80f301040288c0c808b392c60480491c91003e0098027008a004c007404f81ea047a00ecbfd1c6a01240238e331cee38c2007c01d023e00b407a84f90b220014027800e803b004c194802706b2007403c8075023d01e60098027001501d607a8bfd1b82083c70b401d80fe00741948331010602fc0a280c1003e038c833804f0b6e004c0138359065e08cc0058c490e5e1e8a037c4ed005901ae351802c80b313ec016405788220cbc02c802d000211b427c84fb08b63d746fa852f0a6e005c1b585191c12015c794871b00d6068a02cc02d065e0cac236844b02aa110c22385a3132a07c402c852f0a66005c36a84f91c121c6c28582572146068a033c09100cd01b66028e3900a238fa035c18f006d01a66b2844280cf025401040619756349c0248d2480bf15c441e405d802e111202ac5711129014e0e6804918c501461e7815280930f440a9404787a6054a020c3cd02a500f61de8152806f11ec24e4021891a008201ac4fb1eb900ce0508040805f03d4163402b81ea085a012c0f50431008e07a81f4801f03d4055400d81ea040a003c00d000e00b427d800d009a00d401380a1001e0cb419988f10066182434088811fca220a007c577005a003419981530a9a13ec006804d006a009c0ed800f0142277c011818b005e009419b8355006e34f40de80650192011c52b89d315923c44301860b0c2a19647b3821b062604f40158c770716158c74281b51ade0fb401e4047801e008c01784fb004e062c05080d3008e1be448e4047801e008c01780a109f600d40138047006627e44c5404781a6013400684fb001e277c011802f004a00dc0de83dd1a7a009c0c580a102a61c9c02380531311011e1a18d390cbe1a143068dcf1e2214a40248a50806f0cdc013818b0142076c11b80371fca19ec342868d0bf6011c4e289711016087481c86071b56092c166809704ca0f24270805c808f009c0c58fe50d0a183405080ac806f295c4e9898d15aa0a0c0778f10805f003c01180a109f60134013818b13aa1dec5698a5905ba02ec0298a9c80470cb4006400f801a001e1968006801b013401a800f014e003c0268035004e00dc01a804d001a003c422802f006a01340128337005a13ec007802301ea0d0c314827513320db2011c661004500de11f8804805f15dc4d6400f804e00fc01684fb001a009c01a8433009a0f24016800d09f6009c0ed804d001e0ab41828c76805701a402f856302fe00ac023818109c20f4c6eb4025806a01d42b5400f801a41fc1a781a0801b01341e4806100d634f40338053067600d42b584d51f5a0154006910b001e1424887400f80c2019c7d6806b001a048c02a824f1a7a014c01a856b09aa054c4ef885501c21aec02880a1165a003c11e910b1ace14247fc853909be0b2401b8139004a38ec1c481d1168a098431c400d80aa093c030806b0ad634f40338053006a0144006850b164214e416482d7027d003602a824f00c2019c69e8053006a01ac2b584d50d76277c42a80511f5a003c02685330a6a1424878848d003a3e8407b813d1bea03a40a980e1057600d4173806d166a0034237802f1bf6304464b80b51a5d01b62b1806d023d015603080671a7a014c01a806b0ad6135423d815313be215407086bb00a23eb4050800f009a009c28682570a1e144c29981c12042308c02a8079089232c403784fc80f306cc02c817a80df01bc45a88ab11ae0e5416e406f8752054c050806f0ac606040bf83e50f6e0c840c9406f800a00940188389168a06fc104812c80d71554033406180c2019e195800680c300b4033832b006a06740a980270142003c02683c90266002408f82830cee01ac440888b00c221c2035caf9028229c2033c0a1009a00d40a983c9033a149c0168885112221d4030c3bd08ba010e6c385631b2900f60b48e9310e1001e01680350f3a00b43358061005a13ec04f802d082a009c0378335009a01ac03384fb006a19c40cc825903b6001c01e83850856145c20485ef215500f61e485ef004e076c19a803d01f610240428305027d00f60a9816d091a44d4731802703b6053c01f830503a200f409c805f00862d12003c165000e028c32b406f80de00b4199854d009a01ac03384fb006a0ab43388493018a01e412b80a5080a10ac07f865680f315340138079084606c40394079804e3b42037c035005a3edc338406b80ce00b42a681e110a6089c3384067805a1534249856b00ce0d5c06a4067805a15340da856b00c300d41ab841880bb36bc63682411b7501467db8068805f054c1d4802f1a2236e46d18bd50d3a35b2026c4f9005900d6000802c801b003458a402f801a28d2016c00d00a1005e2118020801b00342ad802d09f9003600b855b001900b627a802d00f200bc1488557002e02bc026841109ea0182017c035005e155c27a801700de06240574035802e12e42ab8539083600d4357866d1f522fb41ee847d004100be0178411009b005c69d8333049e0132017c01709ea00b42ad802f0972155c29c841b006a1abc336891f1b36008200bc55b00ba2dac00b805d005a251202ec027005a0174033833300f600d43578605024a)) (q (ReplayFast.packedGroup 5 0x18619c803d107900d614d82bb003d001601a8004809f013c0a1405f85d20012021c04f1e2100fe168800480770b2c002403381260012018c04f054900961678004803f0c14002401d809e02b4004400f81160012006cbbd1ae2011c6b64005800e0074026865d000a026c7578096801715c44094005809a003400e8f070016003c00f811f0ade001200fc56f000e2882007c01d001a3c1c2bb800b8016210408f881b001e00fc00f88828017047c005881a800b003c01f80051096211404f8182800b003c01c89d9013e0012005c00f0012001c44a81830b0a1644196800b00e9007e0f2833f004a0012006c01d003e00340418071017e049a006c04d001e003400f803f003a067402c80330b46363c22086a103f60f2c021807b000a29c44cc8205006100ce02c8007009a003c01f801d033a047c019800515ce00ec0e081db0656003c004813300160d647858ced02a2360a01dc13f00670074003804d013607f200fc01d003d00962c2859100e9007e238800c803b1284006c087011e0f2404c8f0721de047c03080a5003a1134006401d9e0e047c00e8087011e0f240078e1b1802083c02c8128801b017c006401d8132003c01f8f07011e007c04a800f0792009402c808900de14bc20883a91eba0cac0398359027209ec00e401f80760264007804d01120f242db81fb0a5e0ccc00f86db0bbe10442218033004900ee04c808f022100ce31f803316f6023441d4025814601b2006c08f00b2003c04a800d13fa2b74312811f011214bc048802504ea26d4199832b013a0d6450584430c260072012c089012a00345b6811f001e27f40488a4500d60df430485e3038e189470f807f0049003601d80a7018202540078625023e0164035808900de024420881fb0b223d7400f808101460032053c0a700773c1c04a811f0272003c312803b001e01640ae403b800a00ec01884e1212d029e04c81fc80df3c1c053800f00b20134044852f01220f2405180ab063601bc7ae886b03be04fa055c0a7009a0f2405180890a5e0254201804a814f029c047c08f0111029e04480911e0e047c052cc350b220032051c0a31802011c71b40a3808201245ff403585da00d405380a3014902a60ed811f002202a2051c051014502a618b8c63009201045ea40a78082011c5fa403597e6389c0248e28805b00d401640a581ae00b2051c663005902860a5802c813f0ab40164099a15a00b204bc0d90059025673c802c8127158401640918aa200b2047c54f0059022e2b1802c811315940164069802e01a402e4087801e00fa042c953039223b2021c02d08aa158c02186ed00a2361203fc0491c35) (ReplayFast.packedGroup 4 0x6c02b800c800b003c00184431f36111401d802b1e0e004c7868005021e01640268597006e3ca420880cb1eba07e408f85bf00a621cc00c803917b9001600983348007000c7b7803a800700ac01d80130006001419a400d900a018444440058b2e00dc0618056800700ac04885370586109c01d83330b2e3ca401b800f0822004c02c81db009a3c1c065818f034607e40168005008a0044783800d00ee047c1b28843000620e201dc02b002e003c02e80350042058c6104035802e003c435844300ce02441bc8403109a343c034402f801e127c01a8017005e110a01ac49f0b2d00be24d86ab009500ae014801e801700bc00584db0ace004c01a806b00a2016478381db00ca047c03b8011007600e45eb81e3007a010401585e1029a21c201dc01303b600cc00780470092374c18b803b20523a1c28780f3080601a41d4401980260064042806c80a301ac01a8013001e136c02c8f070022076c5ed805100ca375a028c00f09b6138401e80511b5237548148ef51b7e31c43f4406d80262402035c23d0026159c03b806180b215c42b788430142210201ccbcd09c22f5a01ac5150ae2211a017c0290ae200d428a880b00b2274c15d854309b6159c47d803900c225c4596832b03f60d6403e89c5005e003c3088df70d12411c0248f0717c5))) (q (q (ReplayFast.packedGroup 3 0x1efc4258c1f016d003e007832d0022002408f81c7003a15c43048d2d0fc90046199800f8012003408386ac801b002408f8c9d0012047c0e386850c1a00c2000c0030001001625580228007000c007804d0179000e001832d005200342d18003003e0a44002800f0022009401f8015184a3a2402f83270656032c02d908900c602a2008c0110052007c003800f006e065400b803500410046014800d0b46000c00f82910066032c1a682eb009a07e2006c029001e0654006818d000600a400f834d01960a4401982eb009a02ca006c00f00ba001c01b4005801e05ca001c007005600bc009800f00061114002823d0666) (ReplayFast.packedGroup 2 0xe00580048003016402680070006000402a4003809a00340078003000200240068011038e20ec1968a590086182434080cf20920ccc4c74011809a0004498400f800620ec0678001001224c402788c0801b00040268ad280030004006800700b2223a006c57100b2210c000c001000e003c004800d023e)) (q (ReplayFast.packedGroup 1 0x47c42188450266212c0018812800f01e40004005809a0014000802700a9001608f80590ae2001400080270026208c326832f0fe900160008027111d) (ReplayFast.packedGroup 0 0x140008329004e004c02c804d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24613 : (runProg 6 (evenMask 217) (s24613,get4 s24613 0) p24613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h100 h104 h107 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s24613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R Z5419 u100 100),Z971,Z971⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6841,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3550,(R Z7633 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4883 u12 12) u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1239 57),Z5580,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6978,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3780⟩,⟨⟨(R u65 Z431 65),(R (R Z5079 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1412,(R (R Z5679 u100 100) u107 107),Z1412,Z1412⟩,⟨Z2735,Z7173,Z2735,Z2735⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5222 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6717,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3323,(R Z7440 u88 88),Z3323,Z3323⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4811 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5442 u96 96),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3606,(R (R Z7696 u88 88) u119 119),Z3606,Z3606⟩⟩,⟨⟨Z289,(R Z4914 u84 84),Z289,Z289⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5606 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z7047,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3830⟩,⟨⟨Z491,(R Z5111 u84 84),Z491,Z491⟩,⟨(R u94 Z1481 94),Z5712,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2940 57),(R Z7244 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5275,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1755,Z6744,Z1755,Z1755⟩,⟨Z3384,Z7492,Z3384,Z3384⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5498,Z1079,Z1079⟩,⟨Z2177,Z6918,Z2177,Z2177⟩,⟨Z3658,(R Z7753 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4986 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1349,(R Z5627 u96 96),Z1349,Z1349⟩,⟨(R u121 Z2551 121),Z7073,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3931⟩,⟨⟨Z625,(R (R Z5132 u84 84) u100 100),Z625,Z625⟩,⟨Z1563,Z5781,Z1563,Z1563⟩,⟨(R u57 Z3022 57),Z7300,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4238⟩,⟨⟨Z864,Z5320,Z864,Z864⟩,⟨Z1788,Z6783,Z1788,Z1788⟩,⟨Z3445,Z7522,Z3445,Z3445⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4857 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5522 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z6940,Z2250,Z2250⟩,Z3719⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5056,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1388,(R Z5649 u96 96),Z1388,Z1388⟩,⟨Z2632,(R Z7107 u88 88),Z2632,Z2632⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨Z683,(R Z5173 u84 84),Z683,Z683⟩,⟨Z1611,Z5838,Z1611,Z1611⟩,⟨(R u116 Z3106 116),Z7358,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4415⟩,⟨⟨(R Z916 u84 84),(R Z5357 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1893,Z6808,Z1893,Z1893⟩,⟨Z3509,(R Z7580 u88 88),Z3509,Z3509⟩,(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4794 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,Z5425,Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),Z6848,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3568,Z7644,Z3568,Z3568⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4888 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5588 u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2334 111),(R Z6988 u88 88),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3789⟩,⟨⟨(R Z461 u12 12),(R Z5086 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5687 u100 100),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2764,Z7202,Z2764,Z2764⟩,Z4059⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5236 u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1706,Z6721,Z1706,Z1706⟩,⟨Z3351,Z7449,Z3351,Z3351⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4816 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R Z5452 u100 100),Z1053,Z1053⟩,⟨(R u121 Z2126 121),(R Z6890 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3615,(R Z7708 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z295,(R Z4940 u100 100),Z295,Z295⟩,⟨Z1316,(R Z5610 u96 96),Z1316,Z1316⟩,⟨Z2507,Z7056,Z2507,Z2507⟩,Z3840⟩,⟨⟨(R Z514 u12 12),(R (R Z5116 u84 84) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5730,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u57 Z2947 57),Z7258,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z6753 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z3390,Z7497,Z3390,Z3390⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5508,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6923,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3668,Z7769,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z328 71),(R Z4992 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1368,(R Z5632 u96 96),Z1368,Z1368⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7078,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z649,(R (R Z5137 u84 84) u100 100),Z649,Z649⟩,⟨Z1579,(R Z5794 u107 107),Z1579,Z1579⟩,⟨(R u57 Z3033 57),Z7320,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4263 u96 96)⟩,⟨⟨Z882,(R (R Z5340 u96 96) u100 100),Z882,Z882⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6789,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z3456,Z7527,Z3456,Z3456⟩,(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4866 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5530 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6949,Z2259,Z2259⟩,Z3729⟩,⟨⟨Z387,(R (R Z5061 u84 84) u100 100),Z387,Z387⟩,⟨Z1392,(R Z5658 u100 100),Z1392,Z1392⟩,⟨(R u116 Z2643 116),(R Z7122 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u94 Z692 94),(R Z5185 u84 84),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1623,Z5848,Z1623,Z1623⟩,⟨(R u111 Z3256 111),Z7379,(R u111 Z3256 111),(R u111 Z3256 111)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨Z938,Z5371,Z938,Z938⟩,⟨Z1903,Z6814,Z1903,Z1903⟩,⟨Z3519,Z7588,Z3519,Z3519⟩,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4799 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z5432 u96 96),Z984,Z984⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6859,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3577,Z7660,Z3577,Z3577⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4894 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5592 u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2437 111),Z6997,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3805⟩,⟨⟨Z476,(R Z5094 u84 84),Z476,Z476⟩,⟨Z1447,(R Z5693 u100 100),Z1447,Z1447⟩,⟨(R (R Z2770 u118 118) u125 125),Z7207,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4116⟩,⟨⟨Z774,(R Z5245 u96 96),Z774,Z774⟩,⟨Z1724,Z6727,Z1724,Z1724⟩,⟨Z3357,Z7464,Z3357,Z3357⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4821 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,Z5466,Z1067,Z1067⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z304 7),Z4964,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 Z1325 94),(R Z5616 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u121 Z2535 121),Z7060,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5122 u84 84) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5745,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4174 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z6760,Z1763,Z1763⟩,⟨Z3417,Z7506,Z3417,Z3417⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5512 u96 96) u107 107),Z1108,Z1108⟩,⟨(R Z2212 u47 47),Z6928,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3707,(R Z7793 u119 119),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z335 7),(R Z5027 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z5637 u96 96),Z1375,Z1375⟩,⟨(R u116 Z2589 116),Z7095,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z653,(R (R Z5157 u84 84) u107 107),Z653,Z653⟩,⟨Z1594,(R Z5812 u107 107),Z1594,Z1594⟩,⟨(R u121 Z3048 121),Z7336,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4307⟩,⟨⟨Z899,(R Z5345 u96 96),Z899,Z899⟩,⟨Z1827,(R Z6795 u88 88),Z1827,Z1827⟩,⟨Z3472,Z7535,Z3472,Z3472⟩,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4870 u12 12) u76 76) u107 107),Z141,Z141⟩,⟨(R u71 Z1169 71),Z5550,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6955,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3738⟩,⟨⟨(R u65 Z415 65),(R Z5066 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R Z5665 u100 100),Z1396,Z1396⟩,⟨Z2655,Z7130,Z2655,Z2655⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5195 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7407,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4441 u96 96)⟩,⟨⟨Z956,(R Z5388 u107 107),Z956,Z956⟩,⟨(R Z1920 u103 103),(R Z6829 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3525,Z7593,Z3525,Z3525⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z996 u52 52),(R Z5436 u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6870,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3593,(R Z7689 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z267,(R (R Z4903 u12 12) u76 76),Z267,Z267⟩,⟨(R u121 Z1280 121),(R (R Z5597 u96 96) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R Z2451 u103 103) 111),Z7018,(R u111 (R Z2451 u103 103) 111),(R u111 (R Z2451 u103 103) 111)⟩,Z3821⟩,⟨⟨(R Z487 u76 76),(R Z5100 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5700 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2849 u56 56),Z7217,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4127 u84 84)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5252 u100 100),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1735,Z6733,Z1735,Z1735⟩,⟨Z3375,(R Z7485 u119 119),Z3375,Z3375⟩,Z4691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R Z5480 u107 107),Z1074,Z1074⟩,⟨(R (R Z2162 u46 46) u58 58),Z6901,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3649,Z7744,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4979 u96 96) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1338 u122 122),(R (R Z5620 u96 96) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2544 121),Z7069,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3875⟩,⟨⟨Z599,(R (R Z5128 u84 84) u100 100),Z599,Z599⟩,⟨Z1554,(R Z5759 u107 107),Z1554,Z1554⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7295,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5312,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6772,Z1770,Z1770⟩,⟨Z3427,(R Z7514 u88 88),Z3427,Z3427⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5516 u96 96),Z1129,Z1129⟩,⟨Z2244,Z6936,Z2244,Z2244⟩,⟨Z3713,(R Z7814 u119 119),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z340 7),Z5045,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5642 u96 96),Z1379,Z1379⟩,⟨(R (R Z2611 u118 118) u122 122),Z7100,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5165 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1601 u96 96),Z5828,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z3069 u107 107),(R Z7349 u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4367⟩,⟨⟨(R Z911 u84 84),(R Z5351 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1842 u52 52),Z6800,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3501,(R Z7551 u119 119),Z3501,Z3501⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4875 u12 12) u76 76) u107 107),Z164,Z164⟩,⟨(R Z1205 u56 56),Z5570,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6967,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3763⟩,⟨⟨(R u65 Z424 65),(R Z5073 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R Z5670 u100 100),Z1403,Z1403⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7148,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z5200,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3317,Z7427,Z3317,Z3317⟩,(R Z4448 u96 96)⟩,⟨⟨(R Z966 u84 84),Z5397,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z6835 u88 88),Z1924,Z1924⟩,⟨Z3533,Z7605,Z3533,Z3533⟩,(R (R (R Z4786 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4791 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,Z5421,Z972,Z972⟩,⟨(R u104 Z1951 104),Z6842,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3563,(R Z7634 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4884 u12 12) u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u57 Z1242 57),Z5582,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6982 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3782⟩,⟨⟨Z436,(R Z5080 u84 84),Z436,Z436⟩,⟨Z1424,(R Z5681 u100 100),Z1424,Z1424⟩,⟨(R (R Z2740 u54 54) u61 61),Z7178,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5223 u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1701 65),Z6718,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3326,Z7444,Z3326,Z3326⟩,(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4812 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,(R Z5444 u100 100),Z1047,Z1047⟩,⟨(R u121 Z2115 121),Z6887,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3609,(R Z7698 u88 88),Z3609,Z3609⟩⟩,⟨⟨Z291,(R Z4919 u84 84),Z291,Z291⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5607 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u111 Z2487 111),(R Z7052 u119 119),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3833⟩,⟨⟨(R Z492 u76 76),(R Z5113 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R u57 Z2941 57),(R (R Z7247 u88 88) u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5279 u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1756,Z6749,Z1756,Z1756⟩,⟨Z3385,Z7493,Z3385,Z3385⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5501,Z1082,Z1082⟩,⟨(R (R Z2183 u110 110) u122 122),Z6919,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3661,Z7755,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z324 71),(R Z4987 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5628 u96 96),Z1355,Z1355⟩,⟨Z2556,Z7074,Z2556,Z2556⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z632,(R (R Z5133 u84 84) u100 100),Z632,Z632⟩,⟨Z1565,Z5782,Z1565,Z1565⟩,⟨(R u57 Z3029 57),Z7303,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4240⟩,⟨⟨Z875,Z5325,Z875,Z875⟩,⟨Z1791,Z6785,Z1791,Z1791⟩,⟨Z3446,Z7523,Z3446,Z3446⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5525 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z6942,Z2253,Z2253⟩,Z3721⟩,⟨⟨(R u71 Z365 71),(R Z5057 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z5652 u96 96),Z1389,Z1389⟩,⟨(R Z2635 u52 52),Z7110,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R (R Z3999 u12 12) u76 76) u96 96)⟩,⟨⟨(R u94 Z684 94),(R Z5176 u84 84),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1612,Z5841,Z1612,Z1612⟩,⟨(R u116 Z3117 116),Z7370,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4416⟩,⟨⟨Z917,(R Z5358 u100 100),Z917,Z917⟩,⟨Z1894,Z6809,Z1894,Z1894⟩,⟨Z3512,(R Z7581 u88 88),Z3512,Z3512⟩,(R (R Z4769 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4795 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,Z5426,Z978,Z978⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3569,Z7645,Z3569,Z3569⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4889 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2336 111),Z6992,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3792⟩,⟨⟨(R Z462 u12 12),(R Z5088 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5688 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7204 u88 88),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5240 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6723,Z1712,Z1712⟩,⟨Z3352,Z7454,Z3352,Z3352⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z5458,Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z6891,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3620,(R Z7714 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z296,Z4947,Z296,Z296⟩,⟨Z1317,(R Z5612 u96 96),Z1317,Z1317⟩,⟨(R u57 Z2509 57),(R Z7057 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3841⟩,⟨⟨(R Z515 u12 12),(R (R Z5117 u84 84) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5736,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7261,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u1 Z825 1),Z5292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),Z6754,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3412,Z7502,Z3412,Z3412⟩,(R (R (R Z4738 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5509 u96 96) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6924,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3670,Z7772,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z330 71),(R Z4995 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5633 u96 96),Z1369,Z1369⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7081 u119 119),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z650,(R Z5140 u84 84),Z650,Z650⟩,⟨Z1590,(R Z5800 u107 107),Z1590,Z1590⟩,⟨(R u57 Z3034 57),Z7322,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4264 u96 96)⟩,⟨⟨Z887,(R Z5341 u96 96),Z887,Z887⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6792 u119 119),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z3469,(R Z7530 u119 119),Z3469,Z3469⟩,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4867 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5540,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u12 12),Z6950,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3733⟩,⟨⟨(R u1 Z389 1),(R Z5063 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5661 u100 100),Z1393,Z1393⟩,⟨(R u116 Z2647 116),(R (R Z7127 u88 88) u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R u94 Z695 94),(R Z5186 u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u64 Z1626 64),Z5852,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7401,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z940,(R Z5382 u107 107),Z940,Z940⟩,⟨Z1905,(R Z6817 u119 119),Z1905,Z1905⟩,⟨Z3521,Z7589,Z3521,Z3521⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,(R Z5433 u96 96),Z987,Z987⟩,⟨(R u104 Z2071 104),(R Z6862 u119 119),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3579,Z7663,Z3579,Z3579⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4896 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5593 u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2443 111),Z7002,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3806⟩,⟨⟨Z484,(R Z5095 u84 84),Z484,Z484⟩,⟨Z1461,(R Z5694 u100 100),Z1461,Z1461⟩,⟨(R (R Z2771 u119 119) u125 125),Z7208,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z4119⟩,⟨⟨(R Z779 u12 12),(R Z5246 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,(R Z6730 u119 119),Z1726,Z1726⟩,⟨Z3359,Z7468,Z3359,Z3359⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4824 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5471,Z1070,Z1070⟩,⟨(R (R Z2157 u46 46) u58 58),Z6895,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3644,Z7734,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z308 7),(R Z4966 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1326 94),(R (R Z5617 u96 96) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 Z2538 121),Z7061,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3862⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5125 u84 84) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5752,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2961 121),(R Z7289 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5305,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),(R Z6763 u119 119),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z3422,Z7508,Z3422,Z3422⟩,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1110 94),(R Z5513 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2214 u47 47),Z6932,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3708,Z7797,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z336 7),Z5034,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5638 u96 96),Z1376,Z1376⟩,⟨(R u116 Z2590 116),(R Z7096 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z654,(R (R Z5159 u84 84) u107 107),Z654,Z654⟩,⟨Z1597,(R Z5816 u107 107),Z1597,Z1597⟩,⟨(R u121 Z3055 121),Z7337,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4308⟩,⟨⟨Z908,(R Z5346 u96 96),Z908,Z908⟩,⟨Z1833,Z6796,Z1833,Z1833⟩,⟨Z3489,Z7539,Z3489,Z3489⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4871 u12 12) u76 76) u107 107),Z160,Z160⟩,⟨(R u71 Z1172 71),(R Z5557 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6958 u119 119),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3739⟩,⟨⟨(R u65 Z418 65),(R Z5068 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,(R Z5666 u100 100),Z1398,Z1398⟩,⟨(R Z2665 u119 119),Z7133,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5196 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7413,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4443 u96 96)⟩,⟨⟨Z958,Z5391,Z958,Z958⟩,⟨(R Z1921 u103 103),(R Z6831 u88 88),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3527,(R Z7596 u119 119),Z3527,Z3527⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4806 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5437 u96 96),Z1023,Z1023⟩,⟨Z2083,(R Z6880 u119 119),Z2083,Z2083⟩,⟨Z3594,(R Z7690 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z268,(R Z4906 u84 84),Z268,Z268⟩,⟨Z1288,(R Z5601 u96 96),Z1288,Z1288⟩,⟨(R u111 (R (R Z2452 u103 103) u107 107) 111),Z7037,(R u111 (R (R Z2452 u103 103) u107 107) 111),(R u111 (R (R Z2452 u103 103) u107 107) 111)⟩,Z3823⟩,⟨⟨(R Z488 u76 76),(R Z5101 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5701 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2850 u56 56),Z7220,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4131 u84 84)⟩,⟨⟨(R Z806 u76 76),(R Z5254 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1743,Z6738,Z1743,Z1743⟩,⟨Z3376,Z7489,Z3376,Z3376⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5486,Z1075,Z1075⟩,⟨Z2164,Z6907,Z2164,Z2164⟩,⟨Z3651,(R Z7747 u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z318 71),(R Z4980 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5623 u96 96) u107 107),Z1341,Z1341⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩,⟨⟨Z609,(R (R (R Z5129 u84 84) u100 100) u107 107),Z609,Z609⟩,⟨Z1557,Z5766,Z1557,Z1557⟩,⟨Z3018,Z7297,Z3018,Z3018⟩,Z4191⟩,⟨⟨(R u65 Z854 65),(R Z5314 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z6775,Z1771,Z1771⟩,⟨Z3428,(R Z7515 u88 88),Z3428,Z3428⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5517 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6937,Z2245,Z2245⟩,⟨Z3715,Z7819,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z342 7),Z5049,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5645 u96 96),Z1384,Z1384⟩,⟨Z2613,Z7101,Z2613,Z2613⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5167 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u96 96),Z5830,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z3071,Z7353,Z3071,Z3071⟩,(R Z4371 u96 96)⟩,⟨⟨(R Z912 u84 84),(R Z5353 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6802,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3503,(R Z7563 u119 119),Z3503,Z3503⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4877 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1206 u56 56),Z5575,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,Z6972,Z2295,Z2295⟩,Z3775⟩,⟨⟨(R u65 Z427 65),(R (R Z5075 u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1405,(R (R Z5673 u100 100) u107 107),Z1405,Z1405⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7151 u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z5201,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z3318,Z7430,Z3318,Z3318⟩,(R Z4452 u96 96)⟩,⟨⟨(R Z967 u84 84),Z5401,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R (R Z6838 u88 88) u119 119),Z1931,Z1931⟩,⟨Z3534,Z7608,Z3534,Z3534⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4792 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5422 u107 107),Z973,Z973⟩,⟨(R u104 Z1954 104),Z6844,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3564,(R Z7636 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4885 u12 12) u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u57 Z1245 57),Z5586,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6983 u88 88),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3783⟩,⟨⟨Z440,(R Z5081 u84 84),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5683 u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7181,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z5233,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6719,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3339,Z7445,Z3339,Z3339⟩,(R Z4468 u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,(R Z5447 u100 100),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3611,(R Z7701 u88 88),Z3611,Z3611⟩⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5608 u96 96) u107 107),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z7054,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3835⟩,⟨⟨Z493,(R Z5114 u84 84),Z493,Z493⟩,⟨Z1487,(R Z5723 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2945 57),Z7250,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5283 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6750,Z1757,Z1757⟩,⟨Z3386,Z7494,Z3386,Z3386⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5502,Z1088,Z1088⟩,⟨(R (R Z2185 u110 110) u122 122),Z6920,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3663,(R Z7758 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z325 71),(R Z4989 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5630 u96 96),Z1358,Z1358⟩,⟨Z2560,Z7075,Z2560,Z2560⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z646,(R (R Z5134 u84 84) u100 100),Z646,Z646⟩,⟨Z1566,Z5784,Z1566,Z1566⟩,⟨(R u57 Z3030 57),Z7310,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4247⟩,⟨⟨Z877,(R Z5327 u96 96),Z877,Z877⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6786,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3447,Z7524,Z3447,Z3447⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4861 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5526 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6946,Z2254,Z2254⟩,Z3722⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5058 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1390,(R Z5653 u100 100),Z1390,Z1390⟩,⟨(R Z2637 u52 52),(R Z7120 u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u94 Z686 94),(R Z5181 u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1614,Z5842,Z1614,Z1614⟩,⟨(R (R Z3120 u122 122) u128 128),Z7373,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4428 u96 96)⟩,⟨⟨Z926,(R Z5361 u100 100),Z926,Z926⟩,⟨Z1897,Z6810,Z1897,Z1897⟩,⟨Z3515,(R Z7582 u88 88),Z3515,Z3515⟩,(R (R (R Z4771 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4797 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z981,Z5429,Z981,Z981⟩,⟨(R u7 Z1993 7),Z6852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3570,Z7648,Z3570,Z3570⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4892 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5590 u96 96) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6993,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3801⟩,⟨⟨(R Z464 u12 12),(R (R Z5089 u84 84) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5689 u100 100),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7205,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R Z4072 u96 96)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5241 u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1714,Z6724,Z1714,Z1714⟩,⟨Z3353,Z7457,Z3353,Z3353⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4819 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,Z5462,Z1058,Z1058⟩,⟨(R Z2131 u107 107),Z6892,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3633,(R (R Z7717 u88 88) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z297,Z4950,Z297,Z297⟩,⟨(R u94 Z1319 94),(R Z5613 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u57 Z2512 57),Z7058,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨(R Z518 u12 12),(R (R Z5120 u84 84) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5738,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5293,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z6756,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z3413,Z7503,Z3413,Z3413⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5510 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2198,Z6925,Z2198,Z2198⟩,⟨Z3675,Z7778,Z3675,Z3675⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4996 u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1372,(R Z5634 u96 96),Z1372,Z1372⟩,⟨(R (R Z2585 u54 54) u58 58),Z7087,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z651,(R Z5146 u84 84),Z651,Z651⟩,⟨Z1591,(R Z5809 u107 107),Z1591,Z1591⟩,⟨(R u121 Z3045 121),Z7325,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4266 u100 100)⟩,⟨⟨Z888,(R (R Z5343 u96 96) u107 107),Z888,Z888⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨Z3470,Z7531,Z3470,Z3470⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5541,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,Z6952,Z2280,Z2280⟩,Z3735⟩,⟨⟨(R u1 Z392 1),(R (R Z5064 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R (R Z5663 u100 100) u107 107),Z1394,Z1394⟩,⟨(R u116 Z2648 116),Z7128,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z5188 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1627 u30 30),Z5856,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7403,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4439 u96 96)⟩,⟨⟨Z942,(R Z5384 u107 107),Z942,Z942⟩,⟨Z1914,(R Z6818 u88 88),Z1914,Z1914⟩,⟨Z3522,Z7590,Z3522,Z3522⟩,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z992 u52 52),(R (R Z5434 u96 96) u107 107),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6865,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4897 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5594 u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 (R (R Z2448 u103 103) u107 107) 111),Z7009,(R u111 (R (R Z2448 u103 103) u107 107) 111),(R u111 (R (R Z2448 u103 103) u107 107) 111)⟩,Z3809⟩,⟨⟨Z485,(R Z5096 u84 84),Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5696 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2836,Z7211,Z2836,Z2836⟩,(R Z4122 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5248 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,Z6731,Z1729,Z1729⟩,⟨Z3372,Z7470,Z3372,Z3372⟩,Z4671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4825 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,Z5472,Z1072,Z1072⟩,⟨(R (R Z2159 u46 46) u58 58),Z6897,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3645,Z7737,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z314 7),Z4974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1328,(R (R Z5618 u96 96) u107 107),Z1328,Z1328⟩,⟨(R u121 Z2541 121),Z7064,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3866⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5126 u84 84) u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5754 u107 107),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u121 Z2962 121),Z7293,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5306,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6764,Z1765,Z1765⟩,⟨Z3424,(R Z7512 u88 88),Z3424,Z3424⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1119 94),(R Z5514 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2242,Z6933,Z2242,Z2242⟩,⟨Z3710,Z7799,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z337 7),Z5040,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R Z5639 u96 96),Z1377,Z1377⟩,⟨Z2596,Z7097,Z2596,Z2596⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z657,(R (R Z5160 u84 84) u107 107),Z657,Z657⟩,⟨Z1598,Z5821,Z1598,Z1598⟩,⟨(R u121 Z3057 121),(R Z7342 u119 119),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4311⟩,⟨⟨Z909,(R Z5347 u96 96),Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),Z6798,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3498,Z7542,Z3498,Z3498⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,(R Z5558 u107 107),Z1193,Z1193⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6961,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3741⟩,⟨⟨(R u65 Z421 65),(R Z5069 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1399,(R Z5667 u100 100),Z1399,Z1399⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7145,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7416,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4444 u96 96)⟩,⟨⟨Z961,Z5392,Z961,Z961⟩,⟨Z1922,(R Z6832 u88 88),Z1922,Z1922⟩,⟨Z3530,Z7598,Z3530,Z3530⟩,(R (R Z4783 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4808 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5438 u96 96),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z6884,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3595,(R Z7691 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z269,(R (R Z4908 u84 84) u96 96),Z269,Z269⟩,⟨Z1290,(R Z5603 u96 96),Z1290,Z1290⟩,⟨(R u111 (R (R Z2453 u103 103) u107 107) 111),Z7040,(R u111 (R (R Z2453 u103 103) u107 107) 111),(R u111 (R (R Z2453 u103 103) u107 107) 111)⟩,Z3824⟩,⟨⟨(R Z489 u76 76),(R (R Z5102 u84 84) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1475 94),(R Z5703 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2851,Z7223,Z2851,Z2851⟩,(R Z4136 u84 84)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5256 u100 100),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1744,Z6740,Z1744,Z1744⟩,⟨Z3378,(R Z7490 u88 88),Z3378,Z3378⟩,Z4716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5492,Z1076,Z1076⟩,⟨Z2166,Z6910,Z2166,Z2166⟩,⟨Z3653,Z7748,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z319 71),(R Z4984 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1346,(R (R Z5624 u96 96) u107 107),Z1346,Z1346⟩,⟨(R u121 Z2548 121),(R Z7071 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z620,(R (R Z5130 u84 84) u100 100),Z620,Z620⟩,⟨Z1558,Z5772,Z1558,Z1558⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u65 Z856 65),Z5316,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6779,Z1773,Z1773⟩,⟨Z3441,(R Z7516 u88 88),Z3441,Z3441⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5519 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6938,Z2247,Z2247⟩,⟨Z3716,(R Z7829 u119 119),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z361 71),Z5050,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5646 u96 96),Z1385,Z1385⟩,⟨Z2626,Z7103,Z2626,Z2626⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z679,(R Z5170 u84 84),Z679,Z679⟩,⟨(R Z1603 u96 96),Z5833,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7354,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4372 u96 96)⟩,⟨⟨(R Z913 u84 84),(R Z5355 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z6805 u119 119),Z1871,Z1871⟩,⟨Z3505,Z7568,Z3505,Z3505⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4881 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1207 u56 56),Z5576,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6973,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3776⟩,⟨⟨(R u65 Z428 65),(R (R Z5076 u84 84) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1407,(R (R Z5674 u100 100) u107 107),Z1407,Z1407⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7154,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z5203,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3319,(R Z7434 u88 88),Z3319,Z3319⟩,(R Z4455 u96 96)⟩,⟨⟨(R Z968 u84 84),Z5411,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6839,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3545,Z7614,Z3545,Z3545⟩,(R (R Z4788 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4793 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,Z5424,Z975,Z975⟩,⟨(R u104 Z1963 104),(R Z6847 u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3566,(R Z7639 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4887 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5587 u96 96) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2332 111),(R Z6985 u88 88),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3784⟩,⟨⟨Z459,(R Z5083 u84 84),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5685 u100 100),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7195,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4047 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5235 u96 96) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z6720 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3341,Z7446,Z3341,Z3341⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1050,(R Z5448 u100 100),Z1050,Z1050⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3613,(R Z7705 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z294,(R Z4939 u96 96),Z294,Z294⟩,⟨(R u94 Z1315 94),(R Z5609 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u104 Z2498 104),Z7055,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3837⟩,⟨⟨Z512,(R (R (R Z5115 u84 84) u96 96) u100 100),Z512,Z512⟩,⟨(R Z1499 u125 125),Z5727,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2946 57),Z7253,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6751,Z1758,Z1758⟩,⟨Z3388,Z7495,Z3388,Z3388⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),Z5504,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2186 u122 122),Z6922,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3665,(R Z7765 u119 119),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4990 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1363,(R Z5631 u96 96),Z1363,Z1363⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7076,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z647,(R (R Z5136 u84 84) u100 100),Z647,Z647⟩,⟨Z1574,Z5788,Z1574,Z1574⟩,⟨(R u57 Z3032 57),Z7313,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4248⟩,⟨⟨Z879,Z5338,Z879,Z879⟩,⟨(R (R Z1814 u100 100) u103 103),Z6787,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3451,Z7525,Z3451,Z3451⟩,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5527 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z6947,Z2256,Z2256⟩,Z3725⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5060 u84 84) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1391,(R Z5656 u100 100),Z1391,Z1391⟩,⟨(R u116 Z2642 116),(R Z7121 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u94 Z690 94),(R Z5182 u84 84),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u64 Z1615 64),Z5845,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z3211,Z7377,Z3211,Z3211⟩,(R Z4431 u96 96)⟩,⟨⟨Z928,Z5365,Z928,Z928⟩,⟨Z1902,Z6811,Z1902,Z1902⟩,⟨Z3517,(R Z7584 u88 88),Z3517,Z3517⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4798 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,(R (R Z5431 u96 96) u100 100),Z982,Z982⟩,⟨(R u7 Z1996 7),Z6856,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4893 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5591 u96 96) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2430 111),Z6994,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3803⟩,⟨⟨Z473,(R (R Z5090 u84 84) u100 100),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5691 u100 100),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7206,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z4095⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5242 u96 96),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1723,Z6725,Z1723,Z1723⟩,⟨Z3355,Z7461,Z3355,Z3355⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4820 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,Z5463,Z1064,Z1064⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,⟨Z3635,(R (R Z7729 u88 88) u119 119),Z3635,Z3635⟩⟩,⟨⟨Z298,(R Z4953 u96 96),Z298,Z298⟩,⟨Z1322,(R Z5615 u96 96),Z1322,Z1322⟩,⟨(R u57 Z2518 57),Z7059,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨Z519,(R (R Z5121 u84 84) u96 96),Z519,Z519⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5741,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z6757,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z3415,Z7505,Z3415,Z3415⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1107 94),(R Z5511 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2210 u47 47),Z6926,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3677,(R Z7781 u119 119),Z3677,Z3677⟩⟩,⟨⟨Z334,Z5010,Z334,Z334⟩,⟨Z1373,(R Z5636 u96 96),Z1373,Z1373⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7091,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5155 u84 84),Z652,Z652⟩,⟨Z1592,(R Z5810 u107 107),Z1592,Z1592⟩,⟨(R u121 Z3046 121),Z7328,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4291⟩,⟨⟨Z897,(R Z5344 u96 96),Z897,Z897⟩,⟨Z1822,Z6794,Z1822,Z1822⟩,⟨Z3471,Z7532,Z3471,Z3471⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5549,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6953,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3737⟩,⟨⟨(R u1 Z398 1),(R Z5065 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1395,(R Z5664 u100 100),Z1395,Z1395⟩,⟨(R u116 Z2649 116),Z7129,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z705,(R Z5192 u84 84),Z705,Z705⟩,⟨Z1659,Z5858,Z1659,Z1659⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7404,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4440 u96 96)⟩,⟨⟨Z943,(R Z5385 u107 107),Z943,Z943⟩,⟨(R Z1919 u103 103),Z6825,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3524,Z7591,Z3524,Z3524⟩,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4803 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z994 u52 52),(R Z5435 u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6868 u119 119),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3591,(R Z7688 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z247,(R (R Z4899 u12 12) u76 76),Z247,Z247⟩,⟨(R u121 Z1279 121),(R (R Z5596 u96 96) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R (R Z2449 u103 103) u107 107) 111),Z7012,(R u111 (R (R Z2449 u103 103) u107 107) 111),(R u111 (R (R Z2449 u103 103) u107 107) 111)⟩,Z3818⟩,⟨⟨Z486,(R Z5098 u84 84),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5698 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2848 u56 56),(R Z7216 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z5251 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z6732,Z1734,Z1734⟩,⟨Z3373,(R Z7473 u119 119),Z3373,Z3373⟩,Z4687⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z35,Z35⟩,⟨Z1073,(R Z5479 u107 107),Z1073,Z1073⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6900 u119 119),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3647,Z7741,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z315 7),Z4977,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1331 94),(R (R Z5619 u96 96) u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3868⟩,⟨⟨(R Z545 u107 107),(R (R Z5127 u84 84) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,(R Z5755 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5308,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z6769,Z1767,Z1767⟩,⟨Z3425,(R Z7513 u88 88),Z3425,Z3425⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5515 u96 96),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2243,Z6934,Z2243,Z2243⟩,⟨Z3712,(R Z7802 u119 119),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z339 7),Z5042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5641 u96 96),Z1378,Z1378⟩,⟨(R u116 Z2602 116),Z7099,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨Z663,(R (R Z5163 u84 84) u107 107),Z663,Z663⟩,⟨(R Z1600 u96 96),Z5826,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z3059 121),(R Z7346 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4319 u96 96)⟩,⟨⟨Z910,(R Z5350 u96 96),Z910,Z910⟩,⟨(R (R Z1841 u40 40) u52 52),Z6799,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3500,Z7548,Z3500,Z3500⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1203,Z5564,Z1203,Z1203⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6964,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3756⟩,⟨⟨(R u65 Z422 65),(R Z5071 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1401,(R Z5668 u100 100),Z1401,Z1401⟩,⟨(R u116 Z2694 116),Z7146,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5199 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5871,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7419,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z964 u84 84),Z5395,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1923 u103 103),(R Z6833 u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3531,Z7601,Z3531,Z3531⟩,(R (R Z4784 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4809 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5441 u96 96),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3596,(R Z7693 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z270,(R (R Z4909 u84 84) u100 100),Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5604 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2454,Z7041,Z2454,Z2454⟩,Z3825⟩,⟨⟨(R Z490 u76 76),(R (R Z5103 u84 84) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1476 94),(R Z5707 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2939 57),(R Z7241 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R Z808 u96 96),Z5266,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1746,Z6741,Z1746,Z1746⟩,⟨Z3382,Z7491,Z3382,Z3382⟩,Z4731⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5497,Z1077,Z1077⟩,⟨Z2171,Z6913,Z2171,Z2171⟩,⟨Z3656,Z7750,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z320 71),(R Z4985 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1347,(R Z5626 u96 96),Z1347,Z1347⟩,⟨(R u121 Z2550 121),Z7072,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3903 u84 84)⟩,⟨⟨Z621,(R (R Z5131 u84 84) u100 100),Z621,Z621⟩,⟨Z1560,Z5777,Z1560,Z1560⟩,⟨(R u57 Z3021 57),Z7299,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4204 u96 96)⟩,⟨⟨Z859,Z5319,Z859,Z859⟩,⟨Z1787,Z6780,Z1787,Z1787⟩,⟨Z3443,(R Z7518 u88 88),Z3443,Z3443⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4849 u12 12) u76 76),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5520 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6939,Z2248,Z2248⟩,Z3718⟩,⟨⟨(R u71 Z362 71),Z5052,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5648 u96 96),Z1387,Z1387⟩,⟨Z2629,(R Z7106 u119 119),Z2629,Z2629⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u94 Z681 94),(R Z5172 u84 84),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1604 u96 96),Z5837,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z3105 116),Z7355,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4408⟩,⟨⟨(R Z914 u84 84),(R Z5356 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,(R Z6807 u88 88),Z1879,Z1879⟩,⟨Z3506,(R Z7578 u88 88),Z3506,Z3506⟩,(R (R (R Z4767 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4882 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6976,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3778⟩,⟨⟨(R u65 Z430 65),(R Z5078 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1409,(R (R Z5678 u100 100) u107 107),Z1409,Z1409⟩,⟨Z2719,(R Z7162 u119 119),Z2719,Z2719⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z5220,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3321,(R Z7437 u88 88),Z3321,Z3321⟩,(R Z4456 u96 96)⟩,⟨⟨Z969,Z5417,Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),Z6840,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3546,(R Z7629 u119 119),Z3546,Z3546⟩,(R (R Z4789 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24613 ok24613)
