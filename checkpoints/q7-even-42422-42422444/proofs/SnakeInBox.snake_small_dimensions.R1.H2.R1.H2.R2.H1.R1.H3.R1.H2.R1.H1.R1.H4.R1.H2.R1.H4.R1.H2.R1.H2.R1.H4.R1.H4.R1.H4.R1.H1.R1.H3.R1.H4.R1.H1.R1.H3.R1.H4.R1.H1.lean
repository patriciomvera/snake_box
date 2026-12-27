import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s31250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 1116991671688036404) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 8560226073697495678984) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 7674728328156437577760) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 221195) (lf 85769423388683) (lf 221195) (lf 221195)) (node (lf 1333122667527847972) (lf 1053947873035288640) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8634058124478159274122) (lf 8781415867995595816972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 8560199068592405823526) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715081) (lf 105562176880704) (lf 10805715081) (lf 10805715081)) (node (lf 7583703057) (lf 125351842578528) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 7453232284685629177876) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7969930297422576746566) (lf 3187075) (lf 3187075))) (node (node (lf 1220745) (lf 6641602571436743295004) (lf 1220745) (lf 1220745)) (node (lf 1414164371814629418) (lf 7674566185375712411656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885013) (lf 7674737329858134196246) (lf 16711885013) (lf 16711885013)) (lf 3440941))) (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 1026919678603984948) (lf 6644129827) (lf 6644129827)) (node (lf 56630687899719) (lf 7969660049559096819724) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 7969741127546529169444) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95118293049477) (lf 819754097556504628) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1117009263874179144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 7674755338759085572108) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 7674755355251759988778) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 7516782603) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 6051162634893771505672) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 7674728321559367811092) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149)) (node (node (lf 120407194837147) (lf 1116978477548699676) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 7231871349203642138632) (lf 34638576148511) (lf 34638576148511)) (node (lf 999919527894007962) (lf 7453223280784909303834) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 6778429477) (lf 8486466144289054965814) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 6493947545257412608012) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 864791193073483830) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686309) (lf 1026932871938179148) (lf 11879686309) (lf 11879686309)) (node (lf 14027448519) (lf 8191029990041315360788) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7674755358550294872112) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 1035945571099918422) (lf 14295408773) (lf 14295408773)) (node (lf 99517749035156) (lf 7453151213295266594824) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151174) (lf 7674539171474529533974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 864785693971841068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 7231916385199915925512) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 8781442897289941483546) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260743))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 105559559307328) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 7969714092754625363980) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 8560081975002093977638) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 102263910301754) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 9150611997831264501844) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 7010483405318030360596) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264484952) (lf 8560181067388035842110) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282224791) (lf 136348502524000) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 5903651732698609958920) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 8781397859094644441110) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 6375596059) (lf 1026915280557473836) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8191237149027105013768) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 6272640670563140157472) (lf 7181459491) (lf 7181459491)) (lf 3211601)))) (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 10625756967207516209168) (lf 954862083492184116) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377182341) (lf 5534689831825006821388) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 7969885240535582031904) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269899) (lf 864785695783780396) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 1035933474928508992) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 7674638245168773726220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925349) (lf 8560226090190170095654) (lf 1925349) (lf 1925349))) (node (node (lf 14027071633) (lf 1116998270033264704) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 128650377511008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 7453250299084138692628) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 7969930299621600002122) (lf 3285391) (lf 3285391))) (node (node (lf 1777801) (lf 774704905331245084) (lf 1777801) (lf 1777801)) (node (lf 105015911276715) (lf 6272631650169745866760) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 7969930271034297679894) (lf 50033349713947) (lf 50033349713947)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1116991671688364084) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 6124994649384040972300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 7674611236765148987428) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 98960878764043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1117010363385823304) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8781559983183671934988) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7969930282029413957674) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 112159246516300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7231754255613330292744) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 8560181044298291658772) (lf 118761551708356) (lf 118761551708356)) (lf 3162383)) (node (node (lf 120409073868947) (lf 1116978477548830748) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 7969741112153366380552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001951) (lf 7231871359099246788634) (lf 53332690001951) (lf 53332690001951)) (lf 3211583))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 100063075106870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 7453178237092054122508) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274597) (lf 7674755351953225105444) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 954863185889493046) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1026932872743518284) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 6272586620770541846548) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8781560002974881234992) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 119854284357643) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 5903633718300100444168) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 7969714098252183502870) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 954857685445673004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 7969786148149640167432) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 7674737332057157451802) (lf 53332689952801) (lf 53332689952801)) (lf 3162443))) (node (node (node (lf 581639) (lf 9060483083) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 8412634137495366893632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 7969732107153134878732) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093924) (lf 7305793449980110340134) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 102262098051083) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 981902372954128470) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 7674566191972782178324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1949918) (lf 7969930293024530235454) (lf 1949918) (lf 1949918))) (node (node (lf 7896026205551422750854) (lf 125351842578443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711606453) (lf 7231817306008113594376) (lf 16711606453) (lf 16711606453)) (node (lf 53332287348809) (lf 7674611229068567592982) (lf 53332287348809) (lf 53332287348809)) (lf 3227943)) (node (node (lf 10805829787) (lf 7822239241346715402292) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7674593220167616217120) (lf 15772475619) (lf 15772475619)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 8412679166894570913844) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 6124985642184786214924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 8191264183819008819232) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 24740957888517) (lf 94564442800139) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884532267569981440010) (lf 981896874993221704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 7674701295563557027852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1876141) (lf 8781695105466144456742) (lf 1876141) (lf 1876141))) (node (node (lf 1543675923) (lf 117657073008712) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 9150621013826612281444) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 7453277320681902964756) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 819740901605031964) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155454634) (lf 7453223270889304653832) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066955) (lf 6272613645666841002010) (lf 122610245066955) (lf 122610245066955)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 100062001168438) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 7453160222693544607756) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 7453277329477995986980) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 1026919680415924276) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 125351842578504) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 6051207677487115059220) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 7453367408067613327408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 116557293027412) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 5534689829625983565832) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8191291198819703324692) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 810742498443296812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 6494019600652427411464) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 8781397861293667696666) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9150639002936354357302) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 6051252709085342334988) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 8191327236412815376420) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 100064887046198) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 963886876006727764) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 7305604288900155785236) (lf 16040845519) (lf 16040845519)) (node (lf 15168323762) (lf 8781623053369664536624) (lf 15168323762) (lf 15168323762))) (node (node (lf 47832447049751) (lf 126452897726560) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 6493929528659879837704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 7453223278585886048278) (lf 122609976631447) (lf 122609976631447)) (lf 3277083)) (node (node (lf 87971467526284) (lf 8412679162496524402732) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294659) (lf 7305766411889671651336) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 7969930273233320935450) (lf 6510288929) (lf 6510288929)) (lf 3293515))) (node (node (node (lf 1630343) (lf 810733704162213916) (lf 1630343) (lf 1630343)) (node (lf 7046750245) (lf 954868681635692608) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385855918090) (lf 7453232280287582666764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 8781532975879558823974) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 9150611998930776129622) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 7305649324896429572116) (lf 114912791199888) (lf 114912791199888)) (node (lf 15973728446) (lf 7674755369545411149892) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805764233) (lf 126453166243942) (lf 10805764233) (lf 10805764233)) (node (lf 1581237) (lf 7969687068957837836296) (lf 1581237) (lf 1581237)) (node (lf 66526963769429) (lf 7453277321781414592534) (lf 66526963769429) (lf 66526963769429)) (lf 3457321)) (node (node (lf 10671579287) (lf 8412580087702768582708) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 8781541966586139164680) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 7305703374689027883040) (lf 1876069) (lf 1876069)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1026919677798645812) (lf 1335331) (lf 1335331)) (node (lf 43435608825923) (lf 7231790286609372577804) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029808136231) (lf 6494001601647080685604) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 94565516541963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1117004865827602504) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 7453376395475658784780) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929895) (lf 7453367404769078444074) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 126452897726536) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 5460866824533992112136) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 7453340371076686266388) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 85768350007324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 8781388844198808289288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 7453205266386399789082) (lf 122060489244874) (lf 122060489244874)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 954863183003811894) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 5903651734897633214476) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071984270166999206) (lf 8560081973902582349860) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 385031) (lf 1116991671687872519) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 954875277631717452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7305586274501646270484) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 7453376415266868084784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 1117009264881107028) (lf 14295408787) (lf 14295408787)) (node (lf 1387137825643986964) (lf 6124985639985762959368) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 6125012669280108625942) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 18143888236557) (lf 9150422824656682041388) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 7674611221371986198536) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 7231916395095520575514) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 6912663591) (lf 9150503897146556252218) (lf 6912663591) (lf 6912663591)) (node (lf 48933166948361) (lf 7231844329804901122060) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 7305703377987562766374) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433759) (lf 864793392365174842) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1053958868151566420) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 8781343814799604269076) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 7969876249829001691198) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965446) (lf 128652189450336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292327) (lf 7674521149379438624776) (lf 12819292327) (lf 12819292327)) (node (lf 999917878962176150) (lf 7305658333195195957270) (lf 999917878962176150) (lf 999917878962176150)) (lf 3473693)) (node (node (lf 4228128799) (lf 1026915279752134700) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 7305793433487435923464) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7453223284083444187168) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 9740205138888510980100) (lf 85771235688476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288637449) (lf 981890279399964736) (lf 3288637449) (lf 3288637449)) (node (lf 8043708269824413548682) (lf 7231889365801174908940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 8560181054193896308774) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940489) (lf 105562445185088) (lf 9731940489) (lf 9731940489)) (node (lf 4362477613) (lf 1117012562409160794) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 8781388850795878055956) (lf 5839167571) (lf 5839167571)) (node (lf 925793) (lf 8781587035567761784900) (lf 925793) (lf 925793))) (node (node (lf 14563860617) (lf 136347495825415) (lf 14563860617) (lf 14563860617)) (node (lf 136352328237236) (lf 6493974564656153624584) (lf 136352328237236) (lf 136352328237236)) (node (lf 12691900407449987498056) (lf 7453340372176197894166) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3260715)) (node (node (lf 14966579351) (lf 918833285130944564) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 8560199052099731406856) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 7305766425083811184672) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178841))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 918833286473154612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 8781587002582412951560) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 7969876233336327274528) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 1333122666856742920) (lf 105560633245760) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1679437) (lf 7231916387398939181068) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 8781559997477323096102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456905) (lf 105560632983563) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 1117018059967332448) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 7674593213570546450452) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 8560226107782356140102) (lf 3195139) (lf 3195139))) (node (node (lf 1777813) (lf 7084324429206577840156) (lf 1777813) (lf 1777813)) (node (lf 1414164371814629402) (lf 7969714090555602108424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221012) (lf 7969885235038023893014) (lf 136354006221012) (lf 136354006221012)) (lf 3457325))) (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 87650737709102135901454371) (lf 9150611980239078457396) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 47834057990211) (lf 8191020978444014092300) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777123) (lf 8560036937906308562980) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552966797) (lf 837768496066019380) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 117654187327560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432077) (lf 7969903243938975268876) (lf 14027432077) (lf 14027432077)) (node (lf 16040943847) (lf 7969903260431649685546) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161207443) (lf 9329049672) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 6124949611188743929864) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 7969876226739257507860) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 102814874558611) (lf 1026906484464451612) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 7305658325498614562824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 7969732114849716273178) (lf 1826911) (lf 1826911)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 9150548930943806783542) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 7010456379322219577356) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 7674737337554715590692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187979) (lf 864791193341919286) (lf 1187979) (lf 1187979)) (node (lf 11879686285) (lf 1035940071327137868) (lf 11879686285) (lf 11879686285)) (node (lf 14966989007) (lf 5903651739295679725588) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7969903263730184568880) (lf 811091) (lf 811091))) (node (node (lf 14295670933) (lf 1117010364392734806) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 7674512142180183867400) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 7305631311597431685142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 9150449846254446313516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592289) (lf 7305703361494888349704) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 7453340374375221149722) (lf 53332690018385) (lf 53332690018385)) (lf 3293511))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 105560633049152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 6493992581253686394892) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835916005) (lf 8781442903887011250214) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 1026922978950807610) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1053958868554301524) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 7231844334202947633172) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712016089) (lf 7674755366246876266558) (lf 16712016089) (lf 16712016089))) (node (node (lf 14429708439) (lf 136348770959456) (lf 14429708439) (lf 14429708439)) (node (lf 105015642742935) (lf 6125012661583527231496) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 6494019608349008805910) (lf 53332287348821) (lf 53332287348821)) (lf 3277089)) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8560172030501967134728) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 6494001599448057430048) (lf 15504023779) (lf 15504023779)) (lf 3244369)))) (node (node (node (node (lf 286727) (lf 3244383) (lf 286727) (lf 286727)) (node (lf 10805829789) (lf 8486457135990288580660) (lf 10805829789) (lf 10805829789)) (node (lf 1026937276964839618) (lf 5682263784414951669772) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 8560181050895361425440) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 94562832187403) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1053947873438023744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 7969786150348663422988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925325) (lf 8781587019075087368230) (lf 1925325) (lf 1925325))) (node (node (lf 14027202705) (lf 112155286896647) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 1117021358502264928) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698602707) (lf 7674611227969055965204) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 8191291228506517274698) (lf 3293443) (lf 3293443))) (node (node (lf 972865490509791368) (lf 8412526031313100505116) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 6493992579054663139336) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 8560226081394077073430) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 9150422830154240180278) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 6272568601973985820684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 8560054952304818077732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980976582794) (lf 918833285130780683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 128649974775880) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7969930265536739541004) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 7453340386469849055280) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 112156629106699) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 7453115184498247565320) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 7674755343157132083220) (lf 118761551708308) (lf 118761551708308)) (lf 3211535)) (node (node (lf 6862900449933387776138) (lf 7084360466799689891884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 8191102041038283653128) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 7453232287984164061210) (lf 52232909938767) (lf 52232909938767)) (lf 3244351))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1116992771199860790) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 7674539165976971395084) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161895) (lf 7969930278730879074340) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695889) (lf 963870384875814966) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 9150611993433217990732) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 6493947549655459119124) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795))) (node (node (lf 30238650327059) (lf 1117012563684425818) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 6051207670890045292552) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 6125057705276382412822) (lf 122610110881991) (lf 122610110881991)) (lf 3162395)) (node (node (lf 87971467575444) (lf 8634031084182186917932) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953460897) (lf 8560081958509419560968) (lf 12953460897) (lf 12953460897)) (node (lf 6510338081) (lf 7674755346455666966554) (lf 6510338081) (lf 6510338081)) (lf 3195211))) (node (node (node (lf 1122439) (lf 9060614155) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 918839884616663104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 6272640659568023879692) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644907238) (lf 7453367402570055188518) (lf 16644907238) (lf 16644907238))) (node (node (lf 2214731785) (lf 102263910432826) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1053959967663194198) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 7969714097152671875092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1949886) (lf 7674737355146901635140) (lf 1949886) (lf 1949886))) (node (node (lf 10805764245) (lf 1117018061242564708) (lf 10805764245) (lf 10805764245)) (node (lf 1581239) (lf 7305604282303086018568) (lf 1581239) (lf 1581239)) (node (lf 66526963769431) (lf 7969759134248457289750) (lf 66526963769431) (lf 66526963769431)) (lf 3260711)) (node (node (lf 10805829783) (lf 9150404814656219037748) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 7969885227341442498568) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007363) (lf 7969741125347505913888) (lf 15504007363) (lf 15504007363)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 9150548929844295155764) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 6272559594774731063308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 8781559994178788212768) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 112156629106760) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920055308) (lf 7453367388276404027404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1679533) (lf 7453277332776530870314) (lf 1679533) (lf 1679533))) (node (node (lf 1812111379) (lf 9060483144) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1117018059967430756) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 7674638249566820237332) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 8781623070961850581072) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 864776896805077020) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454618) (lf 7674584199774221926408) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066907) (lf 7010483408616565243930) (lf 122610245066907) (lf 122610245066907)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1116992771199664182) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 7674521151578461880332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 7674638258362913259556) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 1053941275965161483) (lf 385041) (lf 385041)) (node (lf 1351106279510458380) (lf 1117018059967332424) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 6124994653782087483412) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 7674728336952530599984) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182836931262867980292) (lf 116557561462868) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347856932) (lf 5682263782215928414216) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106587159) (lf 8560226080294565445652) (lf 48934106587159) (lf 48934106587159)) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 9150395803058917769260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 7231889363602151653384) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 6494019610548032061466) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 3691307043) (lf 1116992771199991862) (lf 3691307043) (lf 3691307043)) (node (lf 57729796874309) (lf 6125039685380314759180) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 8781623046772594769956) (lf 7584161893) (lf 7584161893))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9150548947436481200212) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7453178241490100633620) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7305793463174249873470) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 126450683084811) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292339) (lf 7231799291609604079624) (lf 12819292339) (lf 12819292339)) (node (lf 118211661586583) (lf 7674584207470803320854) (lf 118211661586583) (lf 118211661586583)) (lf 3293467)) (node (node (lf 1302559) (lf 963864885774172204) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 7453340364479616499720) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 6125057710773940551712) (lf 6510223393) (lf 6510223393)) (lf 3342667))) (node (node (node (lf 1122313) (lf 819740903416971292) (lf 1122313) (lf 1122313)) (node (lf 3288653833) (lf 963875879816708160) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385788735498) (lf 7674593209172499939340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 7453376409769309945894) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 954868683447631936) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9150621006130030886998) (lf 1450033) (lf 1450033)) (node (lf 14027440272) (lf 7453223277486374420500) (lf 14027440272) (lf 14027440272)) (node (lf 991345) (lf 7969903274725300846660) (lf 991345) (lf 991345))) (node (node (lf 1319063) (lf 128650377510923) (lf 1319063) (lf 1319063)) (node (lf 16711688373) (lf 8781343808202534502408) (lf 16711688373) (lf 16711688373)) (node (lf 66526426865737) (lf 7674638250666331865110) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 12819095707) (lf 8633941016587685855284) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 7674755336560062316552) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264581) (lf 7453277327278972731424) (lf 57731139264581) (lf 57731139264581)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1053941275965521972) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 7305577262904345001996) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 7305658340891777351716) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098442) (lf 94567329038380) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 963886874261880904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 7674737324360576057356) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 7674728333653995716650) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 126453166161992) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 5534653800828964536328) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 7674701299961603538964) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260681)) (node (node (lf 85232590957989897477251082) (lf 918820092333621276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 6272640657369000624136) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 7674566195271317061658) (lf 122060489244826) (lf 122060489244826)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 3557138469) (lf 954863184077553718) (lf 3557138469) (lf 3557138469)) (node (lf 8486466157489704943750) (lf 6051225687487578062860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1044962122311188646) (lf 7305766427282834440228) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 385055) (lf 1116991671687872523) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 954875278705459276) (lf 11879686315) (lf 11879686315)) (node (lf 7449731143) (lf 7453160227091591118868) (lf 7449731143) (lf 7449731143)) (node (lf 7583965233) (lf 7674737344151785357360) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312389) (lf 1117009265149542484) (lf 10537312389) (lf 10537312389)) (node (lf 169328347742228) (lf 6493920521460625080328) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 6272586621870053474326) (lf 47834326425623) (lf 47834326425623)) (lf 3227925)) (node (node (lf 15944730714125) (lf 7896071249239915102252) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 7969759126551875895304) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 7453277323980437848090) (lf 14967070879) (lf 14967070879)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199971) (lf 102262098362426) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 7305631306099873546252) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 7453277330577507614758) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695903) (lf 918836583665713163) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 116555749523540) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 6051252713483388846100) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 7453376422963449479230) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 9060614240) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292311) (lf 7969669054559328321544) (lf 12819292311) (lf 12819292311)) (node (lf 972895731106496662) (lf 7453232285785140805654) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490077)) (node (node (lf 6375612447) (lf 1053936877919010860) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 7453367386077380771848) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7674584212968361459744) (lf 7181475939) (lf 7181475939)) (lf 3490125))) (node (node (node (lf 79174032212100) (lf 85770967449628) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046832165) (lf 9150566950839874437184) (lf 7046832165) (lf 7046832165)) (node (lf 8634004080183119200394) (lf 7305676342096147333132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 7674755353052736733222) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 3288702993) (lf 9150639022727563657306) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 6272640663966070390804) (lf 6107603027) (lf 6107603027)) (node (lf 925761) (lf 8191327254005001420868) (lf 925761) (lf 925761))) (node (node (lf 1777815) (lf 136348502524016) (lf 1777815) (lf 1777815)) (node (lf 1531963) (lf 7231844327605877866504) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 7305793441184017317910) (lf 136903762043093) (lf 136903762043093)) (lf 3309867)) (node (node (lf 14966841503) (lf 954862082686779444) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 8781559980984648679432) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134550210374361710628) (lf 7453340377673756033056) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 918833287546896436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 8560262102494514708488) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560172043696106668064) (lf 15638241477) (lf 15638241477))) (node (node (lf 614411) (lf 810742494416699403) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 1116998268757999680) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 7305703363693911605260) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 7969930279830390702118) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 105562445316160) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 126451354222688) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 7969741118750436147220) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 8781587036667273412678) (lf 3227907) (lf 3227907))) (node (node (lf 1319049) (lf 774704904257503260) (lf 1319049) (lf 1319049)) (node (lf 1414164371814563866) (lf 8560009900915381501960) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 8560181045397803286550) (lf 1794139) (lf 1794139)) (lf 3506477))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1035926877858742324) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 8559955859918876213260) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643271) (lf 8781397866791225835556) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 6346382602072256233604) (lf 864790088797028363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1026938369496236104) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 8191264172823892541452) (lf 13758931085) (lf 13758931085)) (node (lf 16040943823) (lf 8191264189316566958122) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 136348502523976) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 6272523563778688778248) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 7674737328758622568468) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 120407060603027) (lf 1035913683719208988) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 7453232278088559411208) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 6272640667264605274138) (lf 53332690034775) (lf 53332690034775)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 1026920777310273590) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852103) (lf 7231817308207136849932) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 7969885242734605287460) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 11611185293) (lf 112157703012428) (lf 11611185293) (lf 11611185293)) (node (lf 16040730831) (lf 6051225691885624573972) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 8191264192615101841456) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 1117010364661170262) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 8559955857719852957704) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110882003) (lf 7453205264187376533526) (lf 122610110882003) (lf 122610110882003)) (lf 3277079)) (node (node (lf 88521223397517) (lf 918828888426643500) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575601) (lf 7453277314084833198088) (lf 12953575601) (lf 12953575601)) (node (lf 53332690018337) (lf 7453367395972985421850) (lf 53332690018337) (lf 53332690018337)) (lf 3342663))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 1116998268757803072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 7453223273088327909388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355080093924) (lf 7453340380972290916390) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 1035930178205564986) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 9150639019429028773972) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 7305631310497920057364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712007896) (lf 8560199081786545356862) (lf 16712007896) (lf 16712007896))) (node (node (lf 14429905047) (lf 1035953267949748324) (lf 14429905047) (lf 14429905047)) (node (lf 855784546461073558) (lf 6272586614173472079880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603593) (lf 7231889371298733047830) (lf 48934106603593) (lf 48934106603593)) (lf 3359011)) (node (node (lf 6375596055) (lf 9150638997438796218412) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8781532959386884407304) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7305658338692754096160) (lf 15369789635) (lf 15369789635)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 9150539922645040398388) (lf 12953329823) (lf 12953329823)) (node (lf 954875284410613892) (lf 5903624713299868942348) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1044961022799544484) (lf 7674755349754201849888) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1663115) (lf 94567328710700) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 9150639008433912496192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104516) (lf 8781442889593360089100) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1925293) (lf 8560262118987189125158) (lf 1925293) (lf 1925293))) (node (node (lf 7674638256168252833928) (lf 116557292929096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 136347495825504) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 8781415872393642328084) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 8191327257303536304202) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 810733702350274588) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 7231862342004387381256) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 6051252716781923729434) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 864791190456238134) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 6493929530858903093260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 7231916400593078714404) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980775231620) (lf 98965375418420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 7516979272) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8191291194421656813580) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 7969849220534656024624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465171) (lf 1053954470104891403) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 7674476113383164837896) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 8781559987581718446100) (lf 117112082825364) (lf 117112082825364)) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 7896017206044386557996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 8560036922513145774088) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 7674593216869081333786) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1026920778115612726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 7969687071156861091852) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032807) (lf 8191291207615796346916) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302667) (lf 981884783653765174) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1117004865827897420) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7010456383720266088468) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763))) (node (node (lf 47830836371475) (lf 125353386082400) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512784544503578662) (lf 6124994647185017716744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 6272631657866327261206) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 87971467575436) (lf 954857686519414828) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624206496) (lf 8781442887394336833544) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510288977) (lf 7969903251635556663322) (lf 6510288977) (lf 6510288977)) (lf 3244363))) (node (node (node (lf 1237127) (lf 136348502523915) (lf 1237127) (lf 1237127)) (node (lf 3288653861) (lf 9150503900445091135552) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 6494001588452941152268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644907236) (lf 7674728331454972461094) (lf 16644907236) (lf 16644907236))) (node (node (lf 3288473609) (lf 1116994971498381370) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 117655261151318) (lf 12819226791) (lf 12819226791)) (node (lf 14027440332) (lf 6125057704176870785044) (lf 14027440332) (lf 14027440332)) (node (lf 1818814) (lf 7969885260326791331908) (lf 1818814) (lf 1818814))) (node (node (lf 10134659209) (lf 126452897808486) (lf 10134659209) (lf 10134659209)) (node (lf 16711688375) (lf 7453178234893030866952) (lf 16711688375) (lf 16711688375)) (node (lf 66526426882121) (lf 7231916392896497319958) (lf 66526426882121) (lf 66526426882121)) (lf 3309863)) (node (node (lf 12819112095) (lf 9150422829054728552500) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 8191246156226359771144) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 7305676353091263610912) (lf 15504007331) (lf 15504007331)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 981883681256456244) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276964839556) (lf 6493920523659648335884) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273252903) (lf 7969930276531855818784) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 1026932871938015304) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 7674728317161321299980) (lf 114912724082885) (lf 114912724082885)) (node (lf 128658162942124) (lf 7969786166841337839658) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 1812127763) (lf 6443040779) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1117019159479058534) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 7969786154746709934100) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 8781695128555888640080) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 8412580074508629049372) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155389082) (lf 7969732104954111623176) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245001371) (lf 7231844337501482516506) (lf 122610245001371) (lf 122610245001371)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 918834385984782390) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 7969669056758351577100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7969786163542802956324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 98963563118603) (lf 647185) (lf 647185)) (node (lf 1351104630041640972) (lf 1117021358502264904) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 6272568606372032331796) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 7969876242132420296752) (lf 7584210993) (lf 7584210993))) (node (node (lf 10182981046450943836164) (lf 1035944471588290644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856916) (lf 5903624711100845686792) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 8781587009179482718228) (lf 52232775721031) (lf 52232775721031)) (lf 3440913)) (node (node (lf 1286173) (lf 819749697698054188) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 7305676339897124077576) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099727) (lf 7453250302382673575962) (lf 122610245099727) (lf 122610245099727)) (lf 3424579))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 3691372583) (lf 864793389479493690) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 6272613637970259607564) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 7453250308979743342630) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 100064618741814) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 981901273442500692) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 7674539170375017906196) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 7453367415764194721854) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 128651921014880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388647) (lf 7305586267904576503816) (lf 12282388647) (lf 12282388647)) (node (lf 122609976533143) (lf 6494001593950499291158) (lf 122609976533143) (lf 122609976533143)) (lf 3326235)) (node (node (lf 2214846491) (lf 9150548925446248644652) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 7674701293364533772296) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 6493992592248802672672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375437))) (node (node (node (lf 4899020805) (lf 837755301926486044) (lf 4899020805) (lf 4899020805)) (node (lf 7046832167) (lf 963875880890449984) (lf 7046832167) (lf 7046832167)) (node (lf 120410416455883) (lf 7969741114352389636108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098538) (lf 7674737338654227218470) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 1117010363386036310) (lf 3288719405) (lf 3288719405)) (node (lf 14027423888) (lf 7674584206371291693076) (lf 14027423888) (lf 14027423888)) (node (lf 991329) (lf 7969930296323065118788) (lf 991329) (lf 991329))) (node (node (lf 14563942551) (lf 128652189499498) (lf 14563942551) (lf 14563942551)) (node (lf 2039989) (lf 6051252706886319079432) (lf 2039989) (lf 2039989)) (node (lf 66526963769417) (lf 7969786155846221561878) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 14966579355) (lf 864790092018352180) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 7969903241739952013320) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 7674638256163890004000) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 98963563479092) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 7453151215494289850380) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 7453232293481722200100) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293082253) (lf 1116987273641295883) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 116554675683400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 7969885229540465754124) (lf 13758980237) (lf 13758980237)) (node (lf 13503521126143666798638) (lf 7969876238833885413418) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161191059) (lf 128652189450312) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 5682227753418909384712) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 7305793440084505690132) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 918820093407363100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 6494001586253917896712) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 7969714100451206758426) (lf 122060489179290) (lf 122060489179290)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 6778363941) (lf 9150539923744552026166) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 6125012663782550487052) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166769830) (lf 7453340379872779288612) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 647199) (lf 1116991672963498036) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 9150539935839179931724) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 7674521155976508391444) (lf 7449862223) (lf 7449862223)) (node (lf 13577312605488242360368) (lf 7969885249331675054128) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147990677) (lf 117656804655190) (lf 12147990677) (lf 12147990677)) (node (lf 12148170917) (lf 7231790284410349322248) (lf 12148170917) (lf 12148170917)) (node (lf 52232641372183) (lf 6493947550754970746902) (lf 52232641372183) (lf 52232641372183)) (lf 3277077)) (node (node (lf 18143888187405) (lf 864785692898099244) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 8191120055436793167880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967038159) (lf 7674638252865355120666) (lf 14967038159) (lf 14967038159)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1116994970223116346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 7453205258689818394636) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121098345) (lf 7674638259462424887334) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695919) (lf 954865384912748602) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1117009263874277460) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 6125039689778361270292) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 7674737351848366751806) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 7516979211) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 8559964864919107715080) (lf 12282290327) (lf 12282290327)) (node (lf 999917878962077846) (lf 7674593214670058078230) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178785)) (node (node (lf 2080595991) (lf 94565516967980) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 7674728314962298044424) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7969732118148251156512) (lf 7181492323) (lf 7181492323)) (lf 3539277))) (node (node (node (lf 1138699) (lf 85771235885084) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 1026926274868412480) (lf 7046733833) (lf 7046733833)) (node (lf 8634058124478226456714) (lf 7453250294686092181516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772246187) (lf 7969903258232626429990) (lf 15772246187) (lf 15772246187))) (node (node (lf 11879456909) (lf 1035933476740448320) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 1117012562409291866) (lf 7583703085) (lf 7583703085)) (node (lf 5704933443) (lf 6494001592850987663380) (lf 5704933443) (lf 5704933443)) (node (lf 794689) (lf 8560262135479863541828) (lf 794689) (lf 794689))) (node (node (lf 10805747849) (lf 136347495825419) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 7305631303900850290696) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 7674728322658879438870) (lf 14564384981) (lf 14564384981)) (lf 3326251)) (node (node (lf 1318945) (lf 98962489540660) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 7969930263337716285448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 7674701306558673305632) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 9150503893848021368884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289221) (lf 8781623031379431981064) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7674737335355692335136) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155211) (lf 864785690750451719) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 1026926275673751616) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 7453277316283856453644) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 8191291208715307974694) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 1116998269764829248) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1117019159478976608) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 6494019607249497178132) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 8560262136579375169606) (lf 3260675) (lf 3260675))) (node (node (lf 1777825) (lf 8412490002516081475612) (lf 1777825) (lf 1777825)) (node (lf 1414162721943142426) (lf 6125057697579801018376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 7674755344256643710998) (lf 52232909840411) (lf 52232909840411)) (lf 3522861))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 9150639001836842729524) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8781316788803793485836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 7453250307880231714852) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7526974222789667537028) (lf 98965106786356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1035945568885194824) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 8560199054298754662412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943791) (lf 8560199070791429079082) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 136348770959432) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 6493884492663606050824) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 7969885233938512265236) (lf 119311307415701) (lf 119311307415701)) (lf 3293453)) (node (node (lf 120409073885339) (lf 1053928082228723740) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 7674593206973476683784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034767) (lf 6494001596149522546714) (lf 53332690034767) (lf 53332690034767)) (lf 3162431))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049378) (lf 1053942375477149750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 7305604284502109274124) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 8560181053094384680996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 954863185621057590) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1117004865827766348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 6125012668180596998164) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 8560199074089963962416) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 119856096346202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 5682272789415183171592) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 7674566193072293806102) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 88521223348365) (lf 9150503889449974857772) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575585) (lf 7674638242969750470664) (lf 12953575585) (lf 12953575585)) (node (lf 6510338129) (lf 7453376403172240179226) (lf 6510338129) (lf 6510338129)) (lf 3457353))) (node (node (node (lf 319495) (lf 100064618266635) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 918839883542921280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7674584201973245181964) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 7969849215037097885734) (lf 15638249700) (lf 15638249700))) (node (node (lf 3288473613) (lf 1053944576715079738) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1117009263874408532) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 7453205263087864905748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040845503) (lf 8781560010671462629438) (lf 16040845503) (lf 16040845503))) (node (node (lf 100615985488019) (lf 1053967666459263076) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499317) (lf 6493947543058389352456) (lf 1499317) (lf 1499317)) (node (lf 66526426882133) (lf 7453250300183650320406) (lf 66526426882133) (lf 66526426882133)) (lf 3211559)) (node (node (lf 6375858207) (lf 1116987273641852972) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 7453376393276635529224) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7453232291282698944544) (lf 15369789603) (lf 15369789603)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 963869282746941492) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878448541828) (lf 6051198665889813790732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 7969903254934091546656) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 918828887084204043) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1116998268758130752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920104460) (lf 7453340366678639755276) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1876173) (lf 8781623047872106397734) (lf 1876173) (lf 1876173))) (node (node (lf 1204243) (lf 117656804573256) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 1035953266137808996) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430134419) (lf 7305703368091958116372) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 8191327260602071187536) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 7084369465202851627036) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 7305649318299359805448) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 6125039693076896153626) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 864791191529979958) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 7305586270103599759372) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 7305703376888051138596) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 1026919677798285323) (lf 139275) (lf 139275)) (node (lf 1351106279510458404) (lf 136347495694408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 8560226075896518934540) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 7305793455477668479024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 112157702848523) (lf 29139004465157) (lf 29139004465157)) (node (lf 6863008549520194945170) (lf 8781280757807751200776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761551593620) (lf 7969930269934786052116) (lf 118761551593620) (lf 118761551593620)) (lf 3260687)) (node (node (lf 8043618172539944263818) (lf 810742497369554988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575607) (lf 8781397851398063046664) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 7969741122048971030554) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 9150620988537844842550) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 8781343810401557757964) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 8560226089090658467876) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433739) (lf 100064618610742) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 963886874932985940) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 7231817312605183361044) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 8560226095687728234544) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 125351037239307) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 6272568599774962565128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 6493992586751244533782) (lf 122609976631495) (lf 122609976631495)) (lf 3244315)) (node (node (lf 86321998758028) (lf 963864884700430380) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 7231979435594699227144) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 8560199061995336056858) (lf 53332287299617) (lf 53332287299617)) (lf 3260747))) (node (node (node (lf 1368199) (lf 774704907143184412) (lf 1368199) (lf 1368199)) (node (lf 2617548809) (lf 954868680561950784) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 7305658327697637818380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7969876236634862157862) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 105562176553024) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1117010363385905238) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 6493992585651732906004) (lf 114912791199888) (lf 114912791199888)) (node (lf 15973728446) (lf 8560181070686570725444) (lf 15973728446) (lf 15973728446))) (node (node (lf 1237141) (lf 126451354222603) (lf 1237141) (lf 1237141)) (node (lf 2039991) (lf 7674539163777948139528) (lf 2039991) (lf 2039991)) (node (lf 53332287332425) (lf 7305703369191469744150) (lf 53332287332425) (lf 53332287332425)) (lf 3408169)) (node (node (lf 14966595743) (lf 864790090944610356) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 8560181037701221892104) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 7453250305681208459296) (lf 15772442787) (lf 15772442787)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 9150566944242804670516) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 7010429357724455305228) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 8560226086891635212320) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000833945388945089052676) (lf 1053936877918584843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 112157702848584) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027432139) (lf 7969876222341210996748) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 7453340383171314171946) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 125353386082376) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1117021358502314090) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 8781442893991406600212) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 85231410240267290920763402) (lf 864776897878818844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 8560027915313891016712) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 7305631313796454940698) (lf 120410684874907) (lf 120410684874907)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 918834387058524214) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 8781325796003048243212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071984270166999238) (lf 8191147092427720228900) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 385035) (lf 98965375549492) (lf 385035) (lf 385035)) (node (lf 1351106279510409228) (lf 136347495825480) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 6493929535256949604372) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 8560172052492199690288) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645083369476) (lf 116555749425163) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 6051198663690790535176) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 6051225692985136201750) (lf 52232775720983) (lf 52232775720983)) (lf 3178773)) (node (node (lf 18143888236565) (lf 7084387488397454164012) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 7453250292487068925960) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 7969759136447480545306) (lf 14967070935) (lf 14967070935)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 864793390553235514) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745221) (lf 7010483400919983849484) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 7231916401692590342182) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150566961834990714964) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 7969687075554907602964) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 7674728344649111994430) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238822162438) (lf 128649974775819) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388631) (lf 7453160220494521352200) (lf 12282388631) (lf 12282388631)) (node (lf 999917878962176198) (lf 7231871356900223533078) (lf 999917878962176198) (lf 999917878962176198)) (lf 3440925)) (node (node (lf 2214846487) (lf 9150566939844758159404) (lf 2214846487) (lf 2214846487)) (node (lf 97322144410151951708749891) (lf 7969849198544423469064) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 7305649331493499338784) (lf 1859683) (lf 1859683)) (lf 3440973))) (node (node (node (lf 4899086345) (lf 864776899690758172) (lf 4899086345) (lf 4899086345)) (node (lf 7046750217) (lf 981890278326222912) (lf 7046750217) (lf 7046750217)) (node (lf 120410282221763) (lf 6494019602851450667020) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 7969885243834116915238) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 82209907429036952849055752) (lf 105562176749632) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737416622125) (lf 119854284406874) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 7969732111551181389844) (lf 1728595) (lf 1728595)) (node (lf 991297) (lf 8560226106682844512324) (lf 991297) (lf 991297))) (node (node (lf 1237129) (lf 1117021359777448042) (lf 1237129) (lf 1237129)) (node (lf 2040001) (lf 6125039683181291503624) (lf 2040001) (lf 2040001)) (node (lf 12691792317210438565960) (lf 8781442895090918227990) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244331)) (node (node (lf 12819095703) (lf 9150449850652492824628) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 8191264170624869285896) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 7969786161343779700768) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1116991671688233012) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 7674512144379207122956) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 7674593222366639472676) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 116555749425224) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432133) (lf 8560181039900245147660) (lf 14027432133) (lf 14027432133)) (node (lf 13503521126143398363182) (lf 7674737340853250474026) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 9060614216) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 5903588682303826657288) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 7453367392674450538516) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765)) (node (node (lf 102815008792731) (lf 85769423945756) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 7010510420318724866056) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410617757850) (lf 6125057707475405668378) (lf 120410617757850) (lf 120410617757850)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 3557072901) (lf 963870382258569270) (lf 3557072901) (lf 3557072901)) (node (lf 48933166964805) (lf 6272586616372495335436) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 7674728330355460833316) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647215) (lf 837769595577647158) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 963882476886474828) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7969669061156398088212) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 8560181059691454447664) (lf 974947) (lf 974947))) (node (node (lf 14295474325) (lf 1026938372113596502) (lf 14295474325) (lf 14295474325)) (node (lf 12148056213) (lf 7305577260705321746440) (lf 12148056213) (lf 12148056213)) (node (lf 65426780905495) (lf 7453178242589612261398) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 8412580083304722071596) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 8781415865796572561416) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 7969786158045244817434) (lf 14967038111) (lf 14967038111)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427555) (lf 1116994970223247418) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852041) (lf 7674566187574735667212) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161865) (lf 7969786164642314584102) (lf 7584161865) (lf 7584161865))) (node (node (lf 7600842271574581133446) (lf 102263641866298) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1026937270790029396) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 6272613642368306118676) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 7969885257028256448574) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 9329049696) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841255) (lf 8781325793804024987656) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917328870719638) (lf 7969741119849947774998) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211553)) (node (node (lf 4228112411) (lf 1116987273641721900) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 7969876220142187741192) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 8191093047033168429088) (lf 7181459523) (lf 7181459523)) (lf 3178833))) (node (node (node (lf 106507) (lf 1035913685531148316) (lf 106507) (lf 106507)) (node (lf 7046832137) (lf 1035933474257371200) (lf 7046832137) (lf 7046832137)) (node (lf 8634058123378647646346) (lf 7674611223571009454092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 8191264187117543702566) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 1053947875249963072) (lf 14026940557) (lf 14026940557)) (node (lf 7583834161) (lf 1035953265466703968) (lf 7583834161) (lf 7583834161)) (node (lf 5704933395) (lf 7305658332095684329492) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 8781623064364780814404) (lf 3162371) (lf 3162371))) (node (node (lf 1319061) (lf 136348770959472) (lf 1319061) (lf 1319061)) (node (lf 32439015923739) (lf 7453205256490795139080) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 7969876227838769135638) (lf 16711885015) (lf 16711885015)) (lf 3375405)) (node (node (lf 53328528777233) (lf 98963563282484) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681115943860034904068) (lf 8191291192222633558024) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727093284) (lf 7305793446681575456800) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p31250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3402212d07320ce02040ef84251cb639545d28d5b18e20b3c1be806305520a3c8108776884b077c040806705b241f45e28e931ae2321c1be821f022a038c01d82910eee1dd442988610e0a1d0c3b4872b002e056c12e80c1079e1094298860f09523ae421dc071087541f616c81df010241e483dc37d043e0a443ba88610f520ea283cc273176d41de7d787aaa0eb16ac06050739b5641c65b682731b7541be0ce906d85223fce7f98750a0d70d1c6b8827316ad41a608484f08f5f203c3d750679cca3aac7e7c27317a51f4e3d887d28e971c7c394c85f0e951c0607880851f9e173c380872882a704440a95065811207d482b50638df6081a830c1eb01bd3f6e7ed82909e4f022c793505f809a01ea397c72f01813f3e2558fcea02b019c80a505d8206416e013801f00f5416608584c101bd415e08590558986037a7d3cfc501311cf641e873c8e5b018c06080630e5a214c3a18fa6a0a71adc27350518782080a827c0831fa141363dd87149f83018c0428fc12055412e7d187bca09301bc3168438a08f212441350459fea081a821c3d520494106085903ca07f1ef43e5c8610f9540f604582df01bd11f6046847ca077171c2d7503980c640e27d6c0c11f5a05523dfc0c10e521cb442f88530e2a1efc81cc0790012109a240c08d090140de03782e101bd3f567ea8206a06b077c0408115068e3f42819c2910026065a818c0cb061d40be01d8098a05712ac03183d5205540b6031902b889210a2814c7df09cd1c2e031803f043a1c2c14847338e660302813c06302a940963388472a0471c643f148638e520302424c86310921b22810c8530e863ffa80fc5630409407637e8204a037018c020845b00f140662e484ea8f5b20f43d65017854a0c2280ac11503ba020c1be8347032e3ffc809cfaf0e9d3e7e00b80c11f3e1c0a808c80f0ef5403e06e84f28f73214c3dc47c58f621f12806c3c5061d3f167e280c0a0171cac060500986fa3e860608fa1032d3cde0608f3709c9401e06084eb1e6f3cdc3945005807a018c07581b700f21ce40994fab844a3eaa801c06301c6025403c90018e321c8a7ffc11502a50a2e1be828a9ffb14042d2858c9f1f01bc7c74ffb81060a2a7fcc2f905fa2a2a3cfc8630f3d3fde03180eb03ae080c0a98ff59f5e1d827f9c83d0ef13fc63bd880f0e4d3fbe07e82bf06113fb604380fd057e3f2a387c70f0fcd1c2e3bd8017101e1c2a7f5c2e104c53fa63c88771908a1dc27cac0c11f2a01e27c7c2e11f1d3f3618b823b1f991ffe43187fe9fcf3ebc3bb47318e6203023f5c8630fd53f9618b833487070c5c1c14fe3862e0cca7c9c0fb1f251ce639c88610e2d3f8626280de9f8703e47e14fdf867e09127eec3171f993f6e0608f9f0ee91dce42f87729fb3087c30c825c9faf214c3b44fd58ec21c6642987189fa706dc1014fd180ca03047d6815a9f9f03d40604fcd86663dfc1c1479d90ca1e72390c8610e413d3e3648f4f10313f2e02b80a49f931d9c7e3c8610ee93f16394885f0e3d3f0e043804d01493f063e2870f81821c3c3994fbf8e5a03027dec8530f7d3eee1ea853d08593ee603287089f6f014479e4fb580ca054a7d9c08d097e037a7d8cfad01811c2638480c09f5f214c3a14fad8e86214c39647098e121cba7c9c087038e3e4a39fc85f0e7d3e567ca87149f570bb47d4c06f06b2098a3a2c83d0ea11c26384874502a53e9e131834302a53e960ee81529f4721843a647bb90be1eea7d0c74d1f3f218439547018e023e763ae82049f3703047ca875c835f02240d7476b8e8a20f43b54f998e7e217c38a4f9790c21ce27a7c865108d093e045824e8edb02347a7470d8e1a1db2127c2e9053d091e123801f049d3e5642f87289f2701540524f9180de0bb47c7c22504c53e36010803504891e6e0298f2c836702240d947118e221e6a7bfcf7f0f393e2e11782310da11e36431878c9f1308ac01b4f8785fe27823cbc8650f2d3e1609f81ca9f07140c2be8f81827e14aa7bfc8650f153df618a82590699212e42586c88fdb21643f647fd824a1b42389c7130ffa162a3d1c58d0706201440b87a29ef71fa47bcc8650ff93dde2c686c9100221644254f7587260e54195829c8f1f21643c74f73846a0bac14e4f718426027c0e64f6f85d20a6a27ac2e7053913b627680cb09e93db62b284f90a353dae1148227072d3da61c983970116089c174829c9ecf0eb41c94f658aaa153c0944f3587c23cd27b1c08d098e0f842404f619ec22ff42238bea9ec33d74600844b17d13d7e26681f90aaa17023d3c85f0f4d3d7622e844517dd00060048005000212b42228539084e05547adc7c11eb320f43a24f57886a3d5631286d09ea7034406b8036845708a411586d09ea301c426384329e9f13242404f4d89a2037a7a5c6cb0ab13d262618f4783de17027a2c4c309e53d0e1878f4181b2085a79fc06b020601ea79ec06b00f53cee0838f3987960c3a79bc85f0fbd3cd604684c708f13cae04683db1e553cce2608f3180e20f6421a4f2f898213ca796c06b020a01ea795c495097e11e2794c4c108653c9e175829e9e4b08b414d4f2388d219da40dc86310353c86234858e9e3f049c0d64f1d8d9618ec31b82ef04c52b465688adb0ace2bb2568c56b0ae22b4278dc5070a1200da78cc25905013c5e26f84e3158d) (ReplayFast.packedGroup 6 0x39f408a81b7203e3edc70e501f81e20b2c153821d00920a343bb87790e763ebc3b18135203e05524e5c9cb18e20aa40738185174a00ec0b9817f030e356c6808e7d03ba04540dd809510a21c8c39d8faf206b04d42b28154a0670d0c1ad8fa51ab50f7e1ef83dd0da13fe602b82c5094a02a24e5c0fb0182419c5d282791c3a0f1c0bf81871cfa340402b82c5015212943458e6b0a5e3fe428c89caa05f07b410b502d8d6e12c42735027836a085a812c7970f151446288859ea03306ec7ec500582ee359a801c17f21093f7e0da80a48f533f1c3d44fd982263d82396c06f0e593f060ea90809f2707947c94fa780fe3e9a7abc0711ead1c2e041870a9f7712cc7e04f6185aa40ca145c08305153d7625790189e8702148124865810a410a431c4bd0b65218616c903490bf01a47ec4859896a3eea429c1132009214603f9002909f19047b0484d820e3d0a0a9c1d702a5212e035905e80f701c403d484780e24162422c1d7204d2106256902c907f01fc817483d80b63f7a41ac45f1eb901e60318078832f02040cb409980fe0262146c083051906660408198833b02040ce442980d210a204ac07f012911be042846e884f01a4213442d80d210b2215c0690855066e040819a84bb019c12e415b80ca056a0aac06502a9055e032815682b301940ac446d810a11b2238c08508e1025e03f8096813701fc04d429181060a42239c08508e50a3e041828e905f216442543d790b20f5a3fac8590fe9207642c881c8e0b214c382473b90a61cea40bc85f10c51bfe42f86fe8f93217c41a47b390be1f223d2c7b30f491e563d987948f0f1ecc3c34815902e2052402c81710091fde40b87f68fe3205c3f847db902e1f6a3adc8170eb520ae422882e9053211441447d9908a1f623e3c8450f8d207e422881e8e0f2194383422390ca088a412c8651055204643288248f631ec4420480f8f6220423fdc7b10ff51f9e3d887e6901b203c41f47b7907a20323b1c83d0ec51c0e43087028f6b21843db46c990a21b223b2c84f0d911cd642686c88e0f211c36443d78f6a0f5a111c765044503de39a80f6802f1c1c00b47058e0a005a381c703002d1bfe37f8016a11b0df40ef82d507453e9608a80651f4941ee0ea907aa09313048244feb80de3faa7b9c08b1ee513d604584f49edf022c7b7508b80be3cf2794c0711e5142260828f2e9f9f04247a24479811a11e2056c087015902a604380a884c701bc131447b811a11ea23fc08d08fd09ae037826a84cf01bc133426580de0992134c06f04d10a8e04582a28537022c14d429d81160a7214fc08b053d3c960458f248543022c150443580e210d20b4c06d02d1029e04380a6814b021c05240ab810e02aa78fc0891e3d06b604481ac835702240d541b1811206c221bc071086d10e60388438886701c42194f5187c23d4279fc0511e7d3aae0828fb68eeb0bc47f040c181821dd47328eab02ee3f3a843c2a520d542165a081bb16551dee0418c711a020aa408981bb051e3fcc0cb477581821dd46dd8e5b1d2602040ef837d05b2087c148877b101e1d4c0b98df320f605bc688507b8102044c0db81968eeb41ec3ba9083a0f2395283ec2b520e31e443c1c8450f051dd683d80c120fa421483f821f01060b3c1be908305221dd443087a902de0df40ef82cf20e2339a842c2cf174a36ac6f380ed03be0df41e0908102de3402841c2cf043e044c81981b704e62dfa840c1b71ffd41fe1398b6ca0fb05cc060507b82ee0302836d06d037206dc60e506d98ba06ec67350338106077c1be906d032d3ffe101874d81061d8c3af883d10c21de43a69032818303047ff8e651d56370c74b82cd0102087c0c28dfb01e2419c64782a903720a343bd880f0e4e025402181811a3141ce7db8e3ca0df05f468c4fff9ffe36ec72d8e931ae202041be82d9043e41ca7ffd06720de3ffc6da8d6718fa039c0c28def078206e483ac1df0ed23fd41014fff859e020c10f8fff1a7e30c40ef837d01ce0aa4148877b101e1c9c3a981851a8a06e404a8005032d3ffe10f8083059e078c1a3907518920aa41468fff0eed41d610f8083059e0df4839c2910e871ddc42987430ed141be1678e551b56356c638808303be0df408a82a9051e1dec4078753032e06e40dd8de702fa3402833c04d01f23cf27ffc85300ce1d0c0a98fcb8302334a3b4c1df00ce0d1c7ff40c18182419a3a8c609081d1cae0bf8d18884b020483740c1884a1da472d8e55174a36ac6ad82cf01060df40ef81150ea206740cb80c11bce0f040db8d010e561dd443087a907491cae02a8083059e0a441478219043a0a947ef8e1c818306d42c280ed00c6020c16780fb1f961ddc3ba885310c21d0c3959073018239fc25481550a623d1a839c0ed00c60b3c7c94fcb8106021c148828f043a0a947e58e1c9f271ddc3ba885310c21d0c395907502a91d4608a81df01da0df404182cf0e9e1d343a8885310c220f439d875f0ef20a441478219000e08741528e1d00ae3e4c6f383c1040606dc7ef8d009f27015c04380fb1f26029468081b5026641ae19882448ed341ac3b4507187820e92810c081036a071c0cb811319751da683882d90102077c83d90791d251096833842520d6396c72a8ba51b5631c4167808306fa03b401d82a9051e1dec4078727012a06e40dd8de702fe)) (q (ReplayFast.packedGroup 6 0x3ae2855c75d203b407410150a788b211347588eb90d93015c364509d81d607548538d7102de344401e81b704de09dc7188ec700ae427403c871b02f61d8c76190a98b9e0812853c08105a6087c033811504de09dc7188ec700ae42748518041007a3ac46888609067e091c12582a5006a0a343bb8fc71f5e402c0aa84a9095a14c4852c4331d71428e03c87150e7e205c37f8155095212b425883cf0a623ae476486290875427622a844908be3ac475c8ec30c121b8c33490810c4a148c11586d113970cf412548539b76020474982d3043e07b407d83c702e605fc6b88d1103ba045401e8853042e06d4709837b13963f3c06e84c1098a3b141de8eb91d9214f41a18619213305543b5825ca107055400bcf59002d272e07d84f290a703ec1698067010e3b04077826f1c62214c03c8715102e426425680711d71214e76080fb08aa3fe47584287a0ce420c83380c101060b2c84e8067043e0a1c07f826d04e62e445b6830101e2272c42990a30519214e02b80ff10a5428e5b6816f16ae045402b82c5014a06d484a49cb85962db45a081b7022603c45c8805701fe020c84a828d10a70a945714287a13a087c033906701820a1c07080fb04da09cc5c88b6d17e62dfc0ea90a516820cfc02b82cb0106272c14682a5048e428c0da8852a14b07540db90a38596020c4e5828d05f2080c3ae837f102d3f7e19f82469fa700d42074287a13a087c03382cb0106419c04380c104da09cc5c88b6d17e6015c18081d501ea0a1c7ef88170e622fd43ae901103060a345a082f91fa542861158248a13f171429b82051fea055284ec00b1b554266257909903f63b1284dc53d02b5426625484b101be0bc47645029902e40a284bc51902693f7e0438083050e173c398881720221d741468205054a3f7a143c4a9095e12b42588bf717ce2fec0fd8071050d42560ea87770ef23f1c7d787450ec6402c0cc8205095216142d38bf703f61b9c2e08bfb0a6212ec0aa8be70aaa2d5a4e5cfc706fe402a39ec5310b8114ce09a85118e7a005a180c00b043e0b2c06082730602144462e8b7f0552039c14690110e4e06043fb451184e609b410f817f059614cc14690110e4e272c07a80e70a222cac7558c64939706144e54533855206145954511830a2fca180c2730602419c5bf430184ea09cc136821f060205fc2994301859602c405a830105f603d414687770efa3ebc3d8818502e62e445fc8bf316ae14447d2860f06861a6c84a8bfa8a670f1c07d81ed010e09cc136821f00ce0b2c041818502e6061c5c88b4116ae015c08981dd042e06d42998e1306f60ef41a183671f4a1d047ac8fc70e5e0a3425482a501be009c122453381f607b402b8217036a2d0408982cb010603741788bfb212e0a3415282fd0a6602a284bc1dd0eee1de47e38faf0e8a402c0aa8199097a14c42c28f4717ed42561788057078e07b41de83971ed60b1430383210499424e1bd83bc9fe70cfc34782469c27065c7f982909c1b383425884af1c261b9c708502d81da117c81650338e0e1e2a80fc3bd05e21ba27a4c3d1085114460bf8b41022605cc0c38b5717ea055429885370a722fdc5f384c31e92144421d4fc181ba0ef2571c4a301511fde62e906d0fee339a4e5cb2b210a2d043fbc043012914ce5fa8b411ff21a2c5ed852f0a322b8a1bfc4af09622fdc3738bfa850f0bc406f400b8182272c6f3901f174a03c4165839b050e31c400582a9037200ec0b780951ab61c7c29987f6850f407c5d2827f1d0209e470e80f10596015c1bf82a505f20a1c680833f0c0e091a429c68f01590a1e03181d5010606dc089803d1f82080c14387610eba1bfc38c873b079e01e409a83ed0a2a39ac388c60908210dfe70e839b21260dfc680816f1ab61c443fbc1831cf91c460ea85330e2a1d7410285cf0b8a39ec73f80ff09861fdc03c80410e211fde07f84590e2313bc2508e6a86ff3874849806303aa020c08987111cfa05ec3718d5b10a640cc39f87290ee6205c7d2884520f6066414686dd083a16ac280837f044215043fb8764a06700f408981d50e6e1d7409a81330406081428a8331077e0de42c18343206614c43a08fd11f4641ec0cc8fe309f6169c389878a90a700f40ea807910a61c5438d83310e7e1d8c8198203077e0de2388c11300ae075484a8773051a086484b8459089a117c3888e6aa12f00f4089807910a61c5c1988f97049604d430485191cd5425601e87150e6e1d7403c81350ade0812849c05700c60754041839b036a06dc680816f067e356c08a81831cfa14cc38a9093000e01041468e6b0eee3f1c3048faf2016092c42284a9006200d41148539028e39cc2928f56a127424c03c845f1cf514ce39f85331f49424e02b80ff058a029280fd01f0302002a3bdc11503aa1c8c38f87251f5e1ca43b18fb5032e080c1a1837b077e0ef2005c2cb01e231c415481b920b207540418d010ef6044c02180950e461c7c392873b0e521dcc3b1813502660664146820509f63f8c005878b102e3de42d3858aa03f03e480f50918c12091a388ce7b1ce61b2630484a107b2103a299c1150e7e1dcc422828f051a1b74299837f04420d3438886c8a11f117c23084491cfa3a0473985270c1242061ec8410a0bf13641025059808a0874821c0951fe20a3280fc1d502ee06040c48d5b1a02) (ReplayFast.packedGroup 6 0x1e2735c46108aa11247408e6b1ce60f6473fc629086938760008dab1caa3b1c5d2870b18e239947ff8de703aa3b24071803b00c6020464c8e1d20d6042c73d8e7f00f21c5438b871b102e1c843b1809709ae081273fc0e30076018c230845508923a047358e7300be18241ec8e7f081e1c7c2418096a0d7000483f8e64a087042c2784fff800239941e4810705c60c3a73fc081102e12c42578e830dce39fa764c1b50372379c0838ec89d630b5c7df4e659d8e2e943858c7101c600ec72a8dab0002399416a837d1d62326481a8e1d0e3e1c5404a809700f20a9424190431a0241ac73d8fff0216379c76083bf061203742774fff9d8e2e9472a8e6505aa1c2c63880e31d62326470e803b1b5640d438a80790e3e025c04a82a5208634048358e7b09060004083907901ba3ffa83cc10709dd41ae02d8455211e39aa821d0350e6e044c80c8133026a086419883f3048a017c7354eb19b5639940ef8e5506fa0b547638ba50e1631c4071803b00c6020400081b91bce041c82180791d6241ac18482a5051e3f1c808900b0e4e12a441f848309aa13bc73d506b9b5631c400081b90796379a821c1b91bce041c732837d05aa1c543b9828f054a3ac47ffc3cb06113ac617286ea8e17000407e907f0e1639546d58e65208636ac72a906b1bce399416a870b1d8e2e94075837d03aa1d3410290350e2a000407e80811d6201e468090871c3a0cfc7ff90791ec1421e031821d05223f1c80584a909b213cc73d506b8e16000407e8ec7174a39546d5906b038e340401e8eb11cca0b8c1e482c306113ac60898eb08e17000407e870b20ff0b8c806470b800203f40da8dab20d6379c0db8d0100aa02941528ec7174a03ac0ea8fed1c3a00fc72a821d00c6020473282d506fa0a2c3bb8fc70e323ebc80580790e1641e608a90788e1712a472a870b079e106473984330a62211483cc16f1ab541ae4268000a0b307ec1de5043800a001c7b0503586fa0b5439487731e9a004c148502387920b8c7f74eb19ec23d3410c821d0e9e387439d80571d613ffe10c821d1c3a015c15f82449e9b0df40ef81969d930f24817484d87962132763c0011d8e36ac0c28de718e203940dc81d5020639547648e65078a0b8c18482a5030206240bb8d011cfa356c0898043213e025473f81fb0ef53b2676481811a013b260dd804302260b541be81df2032065c10c821d0e9e1d4c70e873b202201440999087051d3b1e75c80009d8b0b8c0fd9056995307ec6544ec38b9e1392760c1d51ffd3ae6081884a9d6304cc15f906a822f045c0b44e938f621a823bac1f700da1dd272dc205012e37ce390875e9ae304cc843809499530bc47a645ab899a16aa653c73b0e45328e7cb813490a7408c27245ab8aaa10e2211cca50dce32a2143c3d90a96030626684328003030414380011cb636ec7498c8705a6087c4298df303aa06e40728c991c62108c5e2803b00160a942d58d11067e09dc1238ec70c12060c7588ec308b2328c03c45ab85a6087c0dc800b054a00ec0728c991c6207540408067022609dc76390ab0e7e1bfc40b83cf095216ac6b8817b1d86328c03c841908b23ae4758843300be18242a990a099470394632cc650e3516ae25483cf214a2112211c181190e36ec6f981b901ca34440218e5b05a6075410f81130102019c855873f0e521bfc40b8199084605540bb8d7088470f3c29884230b563ae47628f291d821b9c2588ec899330aac82c48539d2636ec6438185178a214c0bf8d1090a70b4c10f81bb022600ec071808100ce09dc7638173030e35c476181dd0602214c3918fbf1d82025c2548109090613ba429c45f21450c0638c873b1f5e40d403c400b8076038c8214001850e03040058301000241fc1668db51892087c7e580f1037a010c429400184e60002649c317070100060008bb7200a000463e8bb71926010c0c08d08992704540008c7d03722edc0ea80f100ce0e6c1368e271d563a840c081891a123a8c2e782050ec21d7c39d8faf1f4604cc0a98197062a3f8c7bf83808003087c0ea808101e20b34033826d20f200e400090ad214e0aa40dc8043051a1de47e390110ec6402c39382050136135c0c08f2d1a55000603382cd043e09b413a907903aa03c484e8001055206e4146877918cb1d8c80e4001994e31940c08eab1942001401c81d503fa41b460e804b1926422c30480cb0312328c000909f193232941ec84332102153c295507981e241e45958c65214e3aac65081d5010207f408a8fb70196062465185cf215e06048368204a15f1d843ae8faf0e0a205c0aa83cf084614c42198c98a15b2cac5ab804302de2d02853c1771861427608a808101e22cac15481b9212a0a3283cc0f10372214e15490428603002c1808d99030a41fa180c00b060237bc0c29078801736ac0058e54850f03040439067050e396c6dd8e93178a019c10f82d30102214c6f981d501d6427476080ff04de09dc7188ec7215a429c6b8806d03ee05bc6888113036e42ac40b86ff09520f3c06f82f11d9212f425d8ec51d72155421950ad80ae010401e8eb11a221284304833f081e00d412550a7822a03ac0ea8081214e01e438a873f102e1bfc0aa84a9079e429629884232149429e04081d5022a38c407590a71d86060c68881b721561cfc40b86ff02aa0f3c2988f290832))) (q (q (ReplayFast.packedGroup 6 0x1e438a87170e361dcc3da8763051a0a9404d81b5037a024c669805b067e20f412380310be218240a38dc50a2a0ffa2d3c2771b9e09bc6d085a7067e0b4c10f816f1a7e0d1c632828d054a091c3048dc5030611646e64c6585a6087c04180670eee3f1c7d78fd72016056412e84a90a62107430784391b8d169e6cc8c4900760b4c10f808300ce334c0de800b054a026c3af875d0e42205c04b84a9090613542788dca82e3370c624803b05a6087c08383cb02fe05c403c87150ee631c41464171989200ec669872b05a6087c0418067068e04447da87410e8e3d64381870d0e5e0f3c20c825d095205c21bfc0fd06fe09bc6d08fed057e015c2d380a886ff03f4137837f1b411cae0b98d3e809f01243858001009e032c07e81070216379c3958c8f1bf63b8c0dc8ca51daa087c169800b054a326471e806704ee3b9463286091fbe3462652c03b08aa122c03c9001012d31960dc803b0106044c85588170dfe12c425683cf1dce39fc76d472b9bce0b4c10f808300ce0df414887770ef23f1c38c8faf0e8a1d8c805876907de3d34002811300f21cac0b78d4520be361a395cce720be34aa1f7d06d02de30c40dc8d44809f013c6f381731af1013e024870b04ee09bc169821f0106019c000804f18ca38f47728c8f00761cac6fd81b900160a941f78d19067e091c3048ed5203a1d843af875d0e321c8440b8079012e12a422a848309e23b8a1f7c1b900160a9401d8e3d0106044c65283bf040642ac3b0875f0dfe1cec3908133026a025c19883ef048e182476a472b87961cac652c1bb001631c6152831098cb0004385804904de013c169821f0106019c1be82910eee1de47e390110e323ebc3a2876320161c9c3b484a918ca31c40b784a91862351401d81b9040a01e404b84d9090613bc6c34c71a0da3d34002811300f230746738097040a120c26e84ef1a55319638582d3043e0df414887771f5e1da4000804904de013c0bf8bfb82e630c480c8cba809f013c71e8bf79fda0afc02b80a906fe169e7f981ca86ff0afc1e58310809f0b4c10f837d05221ddc3bc8faf0e8a1d8c3b4837f02e6169c7a6811302de339c6798203057e013a2d3c1b51fda37640db816f19e50dfe1be8d511fda0afc0da90211a8a026e101804f877e0c42024c70b00020124027809b16d9066e35286e882db06146cc409b820641fa027c2d3043e013c063810301fa041c0858b2b16fe2fcc0dc81d501362d5c0b7874d16820dec0898e128137075417182d3043e020c03381151c260dec1e283bd06863e947ac837f0e5d013e169821f0136013c5ab816f0e9a2d041bd82910ef21d1483d817316fd013e08a82e305a6087c0418067078a066c595816d16fe06e4027416da00605b20cdc3c5022a0b8c169821f0106019c0cd8b7f0b4e013e84a804e8b4f0f14638819b82da06d4817404f809e0c2204dc5a702ee0614169821f00ce066c04d47f78e7e3e7226bc01b1e79026e04782e301060f140c0830920da0a9414687791f8e40443b1900b0e4e1fdc04a809b040a010c02384d71a3e1e6c69545a7830a05dc2d3474d83ee0b8c1e2835b0779169e169821f00ce066c4258c31022a0b8c04183c506120a9414687771f5e3e941a1818120da384c2d3837b20b232922d3c7790e8a04547c98198833707540ee8d4482db07b41e482e305a6087c0ee81151c260dec1de83431f4a1d041848fc7009f0a9414640498e160b4c10f808300ce0004024810301fa041c0858b6d17a62dfc5958de717e60df40dc874d1c260a4481a8205000a3f1c38f900b09ae025a024c70b000205b46e18b6d0b4e012462481851b3207640338347009e334c0de81530e7e1d741e18202809f013c79e40498b4e06146cc80491e7e3682024c347033606d47e582d3043e019c0a9804902221d047cb8fc7026608ec146419b85a6087c7e182a5051a1ddc7d7819b0b4f05dc69f419b80ce0d1c0a98fca82e3183c21a8dc682db1c2c1698001033605c40b685a717a62dfc1be83c31d81169e1698c990b4e3cfc71e45a7843e406480a8e6482db023c169821f037241b45bf8dfb06fa0a443bb8faf0ed205b46a24171843e169c0b88bd32032405472a417185a632640b890728e870b941864171843e406480a81708b4f023c169821f0376169c5e9908506fa0a443bb8faf0ed205ac5ab45a7a0de0b4c10f837d05221ddc7d7876902e305c40be8cba83371c2c169821f0106019c00087431c3a379c6328bd316562dfc1be9015010e1d341488b57040a1de47e3806d0e8a402c0cd84a90b0a169c5fb81f91ebe037c5f382e509762fea732c177030232ea70ec7430e16087c70e8bd31ec240540898e5596ae05ac5a04e1d8e863196385821f1096323c7b09015022630c40b68c1c8e8700043858c650e862cac638c2c318e13196632870b05a6087c0418067030a2f4c595837d03be021c14887771f8e3ebc805876909522d5c03690609af3077c0ee8d7898cb06d438582d3043e31943a18bd316fe0df40db829116821ddc7d7876902de2d5a3a1c2d3043e212c3a18c8e9bcf077c0ea8dfa8e8741b41be816d05221d0c6184c71836a3f0c0528b7f00aa06dc5a04c6580020f2c7a0470b800236ac72a8ec7174a1c2c638803b01c639941718ec91ffe379c0ea83c51c3a0b5c741830f0196042c73d8e6b18ca) (ReplayFast.packedGroup 6 0x2a2185c31101920c2a6fdc3ab064a0e42051c0a303a137be2ec85f89bcf13e42b1851c9b9f142c2cd4dcd8a0a14a26e5c3e10869371e11d82b49aa317dc40e882c882b3544248440b8816008420a4dc581fe02a26e1c795066536d6282852a9b430c841cb47eb8fd6206c2fb86c30a35361e282852c9af3140c2954d679efe3f926a8c8250fa935160d3859a828b05142964d198bce179401b496f8a0a16624a9c96f12a534263c382b499e7060c0e54ce78fb2200a65dc317070d25be37c896e9943021403f8ca0993302140418c98994313842474c998bb619e2647c4fb0b1d319604284b7102d317604380fb01bd2fee00e824497ef0f642194bd3a08e186a5dbc059014d2dfe1be83a8867f0cfc02d824a965703bc07180ed19112b8e0f7810920a9212e032853d10b23d6c0ad483d8e7e1c7a3dac2cf07820e8a3b4c2cf07821cc43d783a28ebf039c24480471f4d1c96020844308521c2e82680788c5f0b8c1e283fe8b6b0b9426286ac8b4f16d426cc50b0b31108e0f8811f03550fbe2c98f1e86ff1abc308869a838f040c0bec0531e7905b60f183471f6905ae31786d0809f0f941f186d08093020c16a90088017020c16a837d1fb50006000870b00160384024804f176e03bc0718ea118fa09bc0b58e26809f012400580e1030a37bc072884b18f90126005870b00020124071804f06fe3122027c00b0092038c07780eb01661c2c000804f18ba32840bf816d191e0b8c1e483fe82db087c1be82910eee3ebc3b48bfa809f002c02480eb0e1600040b6826f009e071c426416d8016012407780eb0e1600040b6826f02fa013e0278dd882fb0b8c1e483ff107905b6005804901d61c2c10f80b1016600040b68dfb19ce0df40898e13036a3fb41378dd882db0124385800b01660004137816d022605f40278e3c82fb087c1be82910eee3ebc3b48f61036a3fb40b98d5082db013c679416b80ae05aa04dc4c108690126005804916da136462480e502d901260058001013601220b5c2c315c5026e17180e1201901260058049013605ac0c08b2b01ca2dfa0b5c0490e16002c059816b02de108a0b5c05501c23cf204dc0490e16002c059817d02d6108a024c70b043e002c059804901360fbc26c85a702263d8464780e51bf5169e67380e518391366070884a87df1c2c10f800b016601240c2809b97a63f645a04049843e1364024837d05221ddc7d78769013605dc1f744d982e60614211c21f17a62d5c1be87691fce0a421f7cb41036e2dfa04dcd45036e32ea024cd19036e37ea005c00b00021c2c024809b05c636d41e2826f04ee389c7538fef07fe31f4750803b07de342419f805b09b2329474c8609048e092c152803510a2117c20885271d450fbe1e282e304de389c7f78c7d007609dc75383ff1d4236d40dd8ca51d32017c30483ef1ace0d6c2d387b50e9e3e8c3a28def0e321d7c39281d500f2081426e809687df09bc71382771d4e0f141718fef18fa0ffc7508db50376329474c860900be044c1f7808100ce07747d2834304aa1ed46f78423054a0c2412480c71ed60ef23dac2e303da0ef41cb8f6b0642092a2d3c1730e9a37bc1bd907a8137002c6da8e9703be1c2c16c80490102019c000826f04ee389c753804f18fa026c26c85a70ed205bc6b345a780761d047ac87210e361cbc04b80790952120c26a90431d4113660dc817f1bdd026e713804f18fa36d40ef82d900ce342408981bb07de1da46b3809b020e042c6f78ea10b4e1ed410244238076214404a84d91f89026e6da8e27009e31f468481bb010205cc6f78423054a169c04d47b58b9e05ec75145a78376044c01d80810ec21d7c3ae87190e761c847d1881700f204cc09a8097032e13647f183f3091a1f6c3c944238076214404a871f102e12a426c84f31d410fbe01d87411eb21c847cb871b012a025c099813500f20a9419883f3048e182474c404f81fa2fda024c00b1b6a00045db804905c6040c1e2817703023ae41848d671a1231f40c282a503ba045402181bb1bde0254391871f0e4a1dec7d787290ec607ec0aa8199040a169475240498002002c5db870b1d2e36d40ef82f303023ae46848c7d0226010c0dd80490e423e5c7d1804f012a04cc0cb8fe320e20aba024c7410091013e02187211f2e025411d813280931da4802400b8e16000410f82d30092013c171800b07de312401d826f04ee36846e783c507fe169c03c87150ee61ed21ffc10b061d0fbe00582e304de36841e28fee80170ffc0ea81dd04de108c17182d3043e0f140058c5d07de3192005c3c507fe07540ee826f08460b8c0838309054a05cc10f82d3186205fc00581bb197531c6266843a907b408c7244423878a0b8c7f78d5102e637621ffc2d3043e019c1ff8423078a0b8c041873120221ed641e828c884741fc08583c505c6108c3da81b918cb002c41ec2a50615136626c84d51cb51ed608581071c19108e65084b1095e108a395c6f912fd0ffe17183c502e303f4187404f809e370c0b881d903c61cac6cc41718092013c000870b06fe312401d8dc305a6087c13782771b42373c0b88d9907fe032408585a700f21c5438d87730f4e1d8c14682a506160efc10183a7037a0d1c669816f1a7d169e6e5845f08aa37346e286e30c1219b21ffcd9904ee373c1378da1189200ec169821f0b4e)) (q (ReplayFast.packedGroup 6 0x936298811503ba02040f686e7205e06d47c18cb706f60ef416482ed05c60b147e7824c8a673d8c3458f3489473cac60e42c582aa1d047cb806518da30546458c77164e323401e821f026a1c0c28c83cf19060b147e78b2a858b358c13784b1096e318c6448c8700be1254206424d82aa3d6438d824d165e2cb407a874a849b2cac640803d04e601e463a845f18e5052e08981ed078e1b3c0c381730ab202f42ad8071099a05fc0c2814b05da3174126414b829607b41c58071099a0b1425182e304990b160f68071099a0ee462e414b80ca0d0c0f6838b0dce0ef416482ed05c60ba42db8217036a3e0c2518413058a1c5c0a58db31b4e332c6df8db91b76020c10f8111007a14ca38bc06516662db45b28b7116c62da40888085043e012c299c51907a614ca162c49d1e69052e0768065058a333c66b8cd91992334c663804108b20f4c041821f00f21c54632814b0dfd0b16076811104e600f46d78da908b2146416280788947310458e827318790e2e092838b060316dc0d9424d868607b437386cd0a620ef406f837b07120e2c04682170d0e06d4126828f82220454605424d811a32dc61f8c4f051e3122089c34303da0f1c367818702e6156437380bd0ab601c426686cd0226093461b8c2d05c60ef406f838906010936367818702e6156c0388559099a06140f68c5d05da0b8c6aa824d16a10b1639c813480af015c16284a31b890936367826f1a9e08ac02b833d058a0912089c3430d9e061c0b98559017a156c03884cd02fe06143b982ed022632cc1398b3082270d0c0b986cf030e15642ad84cd00e202f43b982e905da0b240f683c70dce06144ac85b7042e3e0c08981250365044e1268b470225093658d82731851044e0da86cf0ab61564266824d1ad62d3c69d803d11fe044c38b8f97026a14646b2841387b2016425280a90d22104a126c6cf0ab61564266824d007a09cc69c8d611abe044c47f8717106e19bc3388f631ab523fe01e84ef11fd20de7e38f971cd604d46a585191ff2355a126c6cf0ab615642668b5f169a087c2778b590d6e12c4126866f0ce23d8c5ab424d8d9e1a7441b8fc7051a39ac1528b4b0456015c19e80a90d1e09325a3c6cf0ab6156426680f501da2d6458d84ef894613ba4acc1730d9e061c2ac86e712b11dce0f683c70dce1b341de83890ee525661c486cf030e05cc2ad80710ab2133436683b90ee523fe13980791aba117c6af48518e061c5a3b9c3c703da317406f8c37060330ac046868718620a3e33888ff0dfa256205ec6cf030e05cc2ac85a30ab605fc0c28531078e07b41a180c30192038408480fb020e0ef42db86e706f60e24190838b065a0cac05e8301051e30246158b1b186630dc1658b730d6e12c438a87c90d3a19bc3388f6318610a3e20b8071196a010c1478d6916b236246a082cb055206ec428809508b21c7c6be877307b2341c01b805f1aa50a3e0218071051e35ac5a78d3b08be06ec65288511aca0ab41ec8d171a990a3e02182cb05523304147877720221c643938b67012a06ec5a34cc1855219bc7b18cc116be19c45ab4cc180862d9c38b8721107e025424381bb1a7d32d66608cb5197a2cc422f82cb055200ec03c87150ee63fec10f826319650c0629883430602320403f8d2d1a16335469a82cb0552077408a81551ac61d0425b8fc71a7a34aa696c07f1a5a332468681dd022a0b443a54d2d80fe0b2c1548d2d166609cc1318cc69a5b077408a81551ac61d0425884ab1f8e34b469ec28f0cde3d8a640cc13184e302c60f80830596077408a874b8962358a180c53106860444180874b190231fc61f82d1096202040ee8d628e97044404182cb0e9607740aa8d631eb21c6c5b98b2d09622cba5b9c03d04e62d9c1318c728e970b2c58e8c4b189e00f45b386b709621c543e4869d0cde19c47b18c48860314c41a183010e9634f45b28b7305960aa435b84b11aee1df43d8869f0c1e09641328b629aef3fec10f826316c5358e0328fac9a7b04440dd8cb783ba065c80981548e97010c0888bb90e962dba180c043022214c465b83011ba23aa43a5c1bb03ba0aa40cb874b01290c0618082731a790c0602183009a7b098c6d64cb7808604445b387150e3a1dcc39f87e702aa02ec0ee8cb704e6098c6d8902d0906121c79a8daa996f36dc6838da304e63eac6d74b6784e601e422f845508c209e41318e211cde3a3402f8609049502f665b8b6700c602f47688d751d2a322c7658dbf09620b5c0888083037607747d04b6796ce2c9c5e38b51179a2ec404081bb0226077403284b105ae3e8205ec03d1a7a117c03c87150e5202f463b8db31ac606ec08981dd032d34f601e8c891ae636f4180c11103760774180874f032d02f60388773017a35dc16b8c2d1a0e35cc69e8d4f07b2345e02f8036817b1f2439f87730222055405d80bd03ba370468b82910d42087c307826b1b4d345e33786711ec636ea683c21d05563fea65bcb3b1a2a32dc6898c151a2e341c665806308be01fc01d84b105ae07747ca4d6d8bd61b4269ecc2d196e35b469e81bb194939ce3478691015939ae165821d054e0a32732c4bb0c2210a272ac0dd0196392682d82649c7b07c408f81689c4f152c70ec4cd0871372e2638dca998332fc660854b1971384e0eb8fb102b138360f9838d05d20ef2188c2c301fa) (ReplayFast.packedGroup 6 0x1a5c37548d78bf2234640f8790919b0c5419a48c38d3e203439848bf99b606e4607412f86ee238409748bd819e030c18648838bb617e243ac08b11ca21d40dc81bb19bd21d647280870116304c0db8c5490e711a4339434f8ca617e218dc5db051219d20a4c4690b1504be476812f02920d3c44181931296235c18d808d011223cc2cf89450a0a24ec1b888bd02620cd43c987f11bce258a438c51d10df0cd4428c7950fe50d3e0438089042207320a4c34f02920dc47e688bc869f052446b80cf005a02244288263069e08ec1b888bc90a30a9400d802d073b0dc4122414991ae033c00d802d113e05241b88263117a0e74348824a873b0224348896b04820d3e6cf83471a6d05261b888bd1fba0904348896a825f0334043802b011605a443a88bf10a204bc0a4834f11e60dc43a68377117a220c4a581931fba08e411d82c7113d0d3e1bb88d1110505260978851117e21d401580cd02d2052406780c3010e022c01683bd073a0c6c0bd88d111060dd4197887110e60d3c3cc878d066608e411d886f11430c3c16348738db621fc37586ed0dca1544311c6230da10e764688872825f214445f8875005603340b480cf018600b4044839b11ea23344998193128e085c46c89090afe1bac37686e50aa215540bb816f06ea30dc131832f0da2188c6148067073a230c450820119862d846cb844d025d0e761ce825911f930a604380891b1e331c0de8c3c9213235c1ce8908928f21441bb872b8e56258a499c87311060e741bb887691eb00ac06688f302d123364a588cd073a0ddc47a48e5810e022c0448c3f1b2206f466448d182de05cc464c08701122344464485182f62142470c6f50de6257a428c0cd005605a44798851128d23464728ce10376315a428c0cd005605a40b78d79117e21d442888e11852064c0b98c36919330ac6c9485182e62142456c2c106192146066802b02d205bc6bc88bf10ea214443988c9032630da428c3bf019a00ac0b48d790292021c044817706e230c40c98c370dea24cc45685730262302c59988d1198600ec071807907423f52097c08d010e01f40458089025e04b46208c39189230f458e8c3f188e07fc4284c41811a01f40458089037a36446cc8b611b1e365c071885180f2087c1ea8850986f021c0448cd71b3a06f462649478dea251a618c6f510f930a637b887691e702340448c2891a31b5c18d8335204a0d3a464c8c90ae22342470c6f711e615c447c48d991f20e7446848bf810e02240b9816f039121d60b788bf10ea021c04481c90422236437e88e0985b06f40db8c4a917f03340678c2d11da0ddc1de88bf11b130b637a88e0985733340de8c4291cb06dc0dc8c16917f00ac066816f02e605ec45f8169019e021c016808906ea098c19786eb0dda1b94470855104021b4431188e504b2314c6c781bb19b930a628585b70b412f3606680c3042d2efe173822d04c92dce80d8b719f323ed25b6c2e116ad2d9e02c80a8846708cc11a86d096bf020c165873096af08941324b4789660f54216903f08e52d0625b83d50c3210b2598c61908552cbe08a8d629657373c24045b18b8616c24acc9591e1a172470749598b86173c70848ff83e60e340d54837820e07b406f4773820e07bc06f474b899e10e2364c2df0d911ce674e82df1d691c5e75482df1d951b2615c82270535185e0f682e307920ef2277c50d07ca1b42235c50b1a89104e2ed85fc87af121c2428c1886971c2c213424d8d0e1a2c23c4197899e1ba20a5c10901f6307a089c449085502f615480bc81ef087c05ec0951fe23fea02bc1dd022a065a000c1870d9e05cc2ac80bd000207b41e3838b205e023c0bf81ce800307b4367818702e6156c2ac84cd00e202f41628343078e0e2c373817f030a14c4089814b0102077408a81550e823f1c7d1824d18ba0b24295861701ee00041eb834b082603b46b184b708d6343469a8e6b00ae33e2209c07103da133462e82e309de344a1a5c07103da133462e82c907ae0b8c0aa87411f2e0d2c139874b08263b2c38b8eb287af03bc2558d62869701c40f684cd18ba0b8c17682c902aa1d047cb8faf00ca1b9c1eb871706961b2473184b71f7e03bc2778e5c8d9303b46b184b7095609fc13c8e8b1d221b24712434b9cae0d2c7384717807a1464813813487af397c747834b81da12dc6b1400181ee1b3c0c381730ab60d0c0f683c70ab2133403880bd058a052c08981dd022a14c40aa87411f46185c2c2853302fe06141c5824d18ba0b8c1768f970102019420b85a306260e6c0008217036a32dc38b803d026a04cc27d858b1002201c3c787a506660e0410e87030bbe20bc1eb834b0a3239f238bcd1104e6340207bc34303da0f1c367818702e615642ad84cd00e202f4162814b0226077408a853102aa1d047d186170b0a14cc0bf8185071609342958747101a3e5c7e38faf01ee2d045fa81ed042e06d4209871717b5185e0f69027033103de03881ed099a317417182ed059207740408065058a1b9c0c2831303fa162439c8b9d17622f341a58671096e3efc34e86a10c2e20bc35980f68e7301c40f684cd18ba0bb416482c50dce061439c8fbf01ea1d2c5d38bb91806087c33882fb05191d2e26684ee8e7307b42668071058a1b9c25b846b0956300c5df8e6b00ae2e6238bc04b212d0b1604582e901bd)))) (q (q (q (ReplayFast.packedGroup 6 0x11346a84c0580e201ac4278c049aa311242278f109a9b090c19d8d4b91a217fa6a0c0d7018a127c278495585e609cc49a494d80de01ac16682cb1735216e35186ea90930354062830e8f8f00a400c8b1c8c0337fc2248e0088cb0fa4320807100de215c42d881b0f8e1804232863f0da21a8c189895b12aa212426f85db125210144a6433f867e34fe2e68b35966a258258ecb1d082134f637b89609a770d1c76e490d80e201bc73b890d1ce92cd6379895a8c030fa42eb86010bee253219fc0d7018a01ac477833f166a13cc5a14d398f823ef47ac8fbf001a055267cc7910ee20a0a678c44117b93336365855a998733c45d64b35867e330447785cd00d6060c59a8bfc96bb0354062866d0d220c3219fcb5d03060cfa5b0c7cb0ecd0cfe5b0844d0886330c5ae88ef01ae0314037802709e63a1477a833f199709bc725433f8c120cfa5b0c5cd166a23bc5b04cc396ba23bc2e68cc30306332c59a8b609997035c062844d09e63c42661c463089e060c5b0c0d7018a01c42798f0096bb23bc06b80c516ba2d8422784f31a65329e3c6833a96c32d74038806f19fe09dc6944b5d91de035c062807116ba13cc6924b5d91de00a400c8027088633046908b5d081e2d846668cf496c301bc1378d0296bb01bc681860916ab09bc67a4b358aea15bc2b489391a02250a388c02900321c42599c4a5014d229e0de88a6965f2cbc6cb81bb18b52cbe0de81b7188d2c7e39f8fb4963b1a3c206497b84aa205a4b6c34705b2384a477c4e30b9a23ba48fc5050b8124662918582922f077459749078dea1bf4483491392262cd458c81b91665244e4898b1f03762d82489c1bd036e2c7247dc2430bfd23be37a897a914f025c65381348b9b173437188a691ab01c4036806b16ba111c5aa48c180e201ac5c2844716f9229e1bb88c1114e235447b84e31201235645385cd0afe0dbc2c0837701aa031401480190dfa24c449e88d5199210444a6830f12b619641fb82ff1d6d23564a88cf911f523163c78332914f0ddc66148358d4618fa2e6c5cd11820ddc1ba836f0dca01c40378019004e20d445384491cee2354137824b1c89229e06a80c500de01ac00c80271752235412588c4906b0354062806f00d6006401388a7049620d45d488c5972a09b41878bc8914f0354062806f11aa247c477830f05fe397a41ac06f0032009c12588351c42229c1208916906b0354062826f04e60c3c71a45cd86ea0ddc1b7891311820354062807100d60064013883504961734222845f171e09b41878bc2906b01c403588d5106a231412c8cc9123123563318ccb19f2138c46a825912d9244e48988c09a2314e46a54913921a17362e689128e4b0f44392493580e201bc0358ba3121f386c13c8e58921b01c4037806b088a117c5d148c180e201bc03588c106ee1b941b783751a22231c49a8cc1174e39d4226890f1a022432487c07100de01b40358ba71aba243c73a4d3780de01ac5d38e1f04f2397249ac935123e15bc4ad49358dca231c06a80c5061e24d417f88f70ade23ba49ac0d7018a01bc2798e5c919740cc19948c79a72231c69b8cf90ad215bc4658d01126934de3318d36918f183c12c8cf90ad215bc4658d01118d34e66658d378032009c12580d5018a0c3c69b826f04e633047194ccb8cc6332a69bc0c501aa0c3c0358019004e092c69b8cc1172534de035826d19822f1a688c8c106ee3442696c26d04de2f2247ec8fd1bdd344606b80d5018a01bc035830f09e634365fe8e851a1709cc7654d07862a09042ec8def0db63d3a680c07100da140c2ad4cf9919e09644a8494186ea092a487c44d0a72243a465c94104b2232a678c26d179533860d381ca99bf0eb41e64cd980de01b41db832506c9335e037806b19ae336470f827717253366037806b04e209f45d34cd780de01ac6008cd39d1209bc7274ccd8d260922665c8c504b22462460c0d701aa0314037806b0dc60ddc1b78375118213cc1878ba71d1209fc72e48fb80e201bc32784211cf1230666588fb04b2233c37e88c09997035c06a80c500d600640138cc9049613cc1878ccb1c9e38cc13f8b92999709c41378c00999301c403785e30c75330e48986fd11dd23ee4a886fd11f5330606b80c509e532de1e286ea98871c6c3e0844920711ed60ec87b48f9b310c15147b98f721f3265acf53086932ce2678434996318b45ab4ca587b611e2646c59303650c061d68300990f3e2c1314c838b0e067205ec2cb017932060ee811502b531de2ca8f3498db0b4c12e4c5d80ba103a62bc1230aa605a262ac1e302b5313654486a3151531067918c2b9056200a360c8250f151afe36986d50dae1b0435f86f50de61bdc6208831100a257c4ad8b0514922bb45418c2b075e168c2db85bf0b7a1bac57b86ab0d4616342c580df161206342348ac51ee2267c0c98a5b18870c941c94c41960a29245768a8318560ebc2db86eb15ee1a5c3518b090ce619d42348285158a1a4c4ee82891bf6296a2f9c78b0f2a1c1c42e85f30dc130fe6788cf70a7232c261cc06f04ca00b406f4c378a061b42618c5db0bed30ae1d786ec92c7142c2cc8dcb0abd251e3ed8820928b176c6a8867292771a642ee86729267016405649098bb617e62fc88fd9b86208a47ac5e90d461a1a479c39b0dd52396016826291c31d943f8851a91b3) (ReplayFast.packedGroup 6 0xb340788d770dc6075c088806b00c22f745ea83d1009621ac8058d99177204dc0358025036a06dc47f8b6e90d70bfc43541378222358c40b85310e6e04da433c057007a180403587291ad20b34384818716f603c40eb833f0222018403f8043037a20fc102820311de0f045ee8bd507a2219c40b83a30e6e0fcc09a486780d612ec25c8c03109f1b9c5ff483f8ec21d747d788170e7710740aa4729807a1c246608c6f1aed1c467ad842c8c0301bc0358d6b174100f6660803c826f20fc09a403d80ae113c2248443067e1c240c380c500de180401e81371d1239b43718b5d1ff234da09bc44904e604dc39486e304de1c42394c44919ad04de2218449089e031409b8ff91ded04de22184490dc624e45ae82731d6500f6224844f00de1ca401e8c73195e1b8c5ae8273191100f6227844908860444037803d1d1204dc736403d837a01fc075803d0222018400c80270e761d043908f971ae11cee0eb80eb007a04440a9884504aa094c20d841d1f3d1ca6227844900de334c37184490e521cea41fc5150b051cee5ae8d368e531b8c224826f04e61c465ae8e328c03110c224844f022201c403786011bd2385c3948c5f0e2204de071803d005200640138609026e103c124873b09060a94391883e8e5303143948ff91bb51ca6037826f1bd11c461378dda8e13015c3888d8f0e12113419f8449025601b403585cd03163304483806f1d0a0f2c685471181ae0314279870900ae1124221844d109e3bd43948d0100de1c44742472980ae1c24224844d08863bd40378e85109e0cfc09580d701a61ca429e8f0f0b8236d4388c71119951ca637a893c8e13015c19f812b00de01ac38484450a7233044278ba70e5224f42ba8057088a250c1bb836f06ea231a394cd790b9a24c42b7857312c11c2619f812b00da01ac0c58057198201ac5fe833f022212b438488ef0e4f173447b470980de01ac5d4806107960f1c5e48bd7059a03d41a381e30e120dac43343a3808601fc08881d7012e0394391871f1f5e1c1440b825b1f6903de29e815480af015c59a807101ee0e8c3938ebd08be330475d472787462cd46608273121904de00c80270e2218241258515066204da1d1c18700ad0afe156809481ef035479d40a7814e115422d8f02814f3bac2308eee80af2cd419f807100de015c6f280a71be203dc1ce82bf0e4d0e7606a80c5061903de038806f1bca00f462d80e301ee0e8c3918095054a0e74393c26f1bad0e7606a80c50032009c1ce43a381ee01c40368d43022201bc6f2803d0e763ebc137813502da09dc6eb85151bf2382c388862f1bfe115470340f780e2316c0368d43022201bc6f2803d01aa034c0628025036a2cbc0d5837b0e4e37e40f182d9068e05b43a3826f0f5e375c1d183bf06120a9415c80f71bd91c9e01280d303560dec06a80c500e20f1447f8ded202e03de03780711bca087c16980e300fe018401480191ff61ddc80887050e4e09bc41f82771bae120c1f58e0b0ea237fa053cb3500ae01bc03882731bc9015e59a807100de01b466080a700ae03dc0eb8d5081ef2cd4038806f12aa2cd419f80eb007a01c4037806d08aa118447782050ec21cec49a872904e6356473480f71cf11ca6038806d1d5e3afc6b780f78e22044428a813480af03dc4778b3508c2117c22a8057014e0cfc075803d02560354062807100c200a400c8c9f0222075c39483c5040a1d84184873b1f5e028c09a813302a614541988343081a0de477686e31ddd1ca619f8b35014e03dc22a8461198234ec22f8c9f0222357c3944d3b80e201bc4868c6f1cf1327e038806d1b063614637c6e316b91ca6075803d00e2075c7fb8203068e1d841378ed31dc21cec71d81350a2a1c4207bc0a719822cd419f807100de01b473a8d81022221241df83c51a763fda02bc0a719822cd419f80eb00e201bc03680f710f639d46c08dc90e52015c1bd8c6f077e0f1483a8edc98df00f403680711b0201bc73a80eb01aa034c062826f1c860c2415f86c9054a326c74f8095202a1dec76e472983ae03ac39490aa81ef2cd419f887b004a034c0d5837b00e201bc73a80f705b20b4c76e88ff1d3d03de038806f1cea03ac01e80d5018a0064013826f1c8603dc1cec39d061103de15282bf0572326c07b8e9e814f330459a833f00e201bc0da81bd014e39d464d8c6f1fda34f2637c07100de25566a98e74814f06d419f8b3508aa06f403880c500de00640538c6f166639a2053c33f036a2cd4230845f037a01c40538c9f193a1b8c5ae8954814f031400c80a690f723bc43d4d3d84de390a47bcd3d11ed25561398c84926b255403889351b3f09bc7174d9d84da2f0a04bc1bd012d3666041821f0e05365e021809781ca025a053c0a70d26029249cc0c51ff124c649885751271364e0de8e5a9b23010c453c0e5114d2cd6660806b00e22fa42e688ef1669363e2e6896096f701c40358b7b170210f45be4d7780e201ac6bb8bd917d2114c5f74d7799e22f8c21e8c009ad710f45d34b29965a10f45944d69978210f45e34d6580da01ac5a9843d16b133c62238cf09ac30ab404c486d90d61bcc436470f80de01ac5d380f316ed13a638784e89abf0efc4244d5b8fe61e5419d4d578d7e1b826a9c2731d7535466b782731ab130161e583fe909f01c40358d51109e30142228c009aa3)) (q (ReplayFast.packedGroup 6 0x175c44b86eb0dd21a4443d86630dca18e431b82ed06b213342a58bf70c1a1aee11282628d671054042807f10621f6c24784df05661acc41887db194220b440e894f0d6b176c1a746b38d22222a159c08500fe020c3598677106620c43c387db0d760aca359c07f01061acc35a82b28d67021403f87850fb61acc24744158102021403f80830f021a24348868f125a24bc447889d0cee19e434b86c50dd61ad4159877f0f3a0e1c37d841511e1227603f808310661e1c17e82b28f031e044b488978df2253a3c0c07f01061e0444b892f0d1625cc44c8c990486342441948978d2624ba3c0c781112e1a34349889d1259225e447868b112e227664c85db105a221640e834e90f71bcc44e434f84820d3a3c0c07f0106090c15a877f104a326437c892b0d16255a20ac3ad11b50ac615888b50f0222a4042807f0d221a3434988af116622ac1fa841519311e0617e88848d771aec24742b1916a21ec459868d0d121a2c1588885115e22ac3c0823d0ca6207445385fe90f72294416881d10f622143488693115e22ac2ed86530bee229e1fa88a8914b3264457869110f62212158c07f01061a343448885115e08f4158487b90f61bcc45d487b854a01fc041887b06da22944198787056522963378081010a020c33b893b193219e434b8953115e175c33186e9196e1bac31c81fb075a0ec415f82631f1636cc0188c8c90f71bec452486d85c209a2434c031003a092a3dfc7bf000600441a5484f86aa099a41fc22504cd1f1e366863a8f3f3e6403c473b89960bac34186ac8e6f087c63645578a1616dc2ab47298b6e373a387c449014d1c26081830e8c030e5c15c8f688a7f197c32e8ab289eb049c64644878ed60562232c2b90c12089c12443a38a0a166a1cec6d107be0e162f68036867f0f4c242846c860318a465942bf845a13d212dc1f3071a0ba41ad811f02d20ef40bd81b30a160c042ab4255921e09cc6cf41358c5609a206bc0d7130209044c340d7847608f44c540578d963e2c01ec2e104c900a616780f50d72401a00cc06d00ae00f400c8029089a110c2248d7f1a823622014c06d00d62d6c2228028803301b4035803d00ae006406b81871691035e06b80c509e6112403681871a8d0066036803d00ae01bc00c8449089e33046ae8d8b0dc62d741398d7280330cfc01e806d00d6006458d81bd03fa04ac0e8887b005333045ac401980d600f40368057198204d45ac88d50dc62d745a884a511aa01ac036806f169a00a400c840f0c1209b45a54137837a0afa09ac06d1aca110c2248d7c80c313ec28d404b8086364a01ec33f00ae1c240c3803d0c02012c09a813700c201fc2698c6f0f8e0954427833f00ae1c2401e804b0c0204d42be825a80c3111c037806b00c223045d68bf9090e0e8a09bc057067e1c2401e804b0c0204d422384ad09a6061c037806b026e1c3c5d28b23175a23bc04286e3070a2d745ce438580d601bc0c38b7703ae0444012838502aa358c7d782cf129a1d845cf8205036a06dc47f8b62870b01ac037818716ee14f45d58385059e0b445cf86e7175d0e160eb8111018a018400c883f040a06d459941378e12012c09b857d0f8d04de02b833f0e1200f40258601026a04dc12dc8ef0e12012c0c3803d067e015c300813511821b8c2c18523088e158449e8961084214fc29d86e108ca254212ac4dd04a904de19f80570e1200f40258601026a23bc49e84210a7e14ec2e68583026e095626f895a826f015c19f8709007a012c3008135088e158447785cd12c21b8442b879f0a462544434806104aa04dc2e689610dc211943944255867e015c384803d0096180409a88ef125217344b08869030e04ac030813704aa21ec051839c84ab0b4c16c81b7070a237c66c8255119d04de07981d7095a1bcc2744135830e01ac0148019026a103c09b8d41094a2cb209bc0190052103c24184110a2a0444037806b008604dc4538b76826f0064014840f090601ac03083a31a822e0209ac187022201bc03580610052006439d807f008635045f98ba7170212cc1ea81d7037a03941d18483081a14542c08135026e1cdc39f86ff04b6054a1d1c04300fe04440eb80e50746025a39dcd410e7521ae2c285c08e77061c088806f00d62fcc5d38b81165a12cc1ea81d70e762f1c43581550e921f14216861518de300239dc06b17e612cc042806f174e0444166873b10d714c406280190b9a160c2028691015118063008019009600a420780d70d1211ea300c49900950e8e39187211f5e18040aa80bf08360e8a433c5950359213e0eb803d067e044402b806f00d6018402181bd01ca365c6c9872111de18045d382cd178d1cee0eb80f11ac5012e660804a8e5301bc0358bcb059a2eb2300c7410e76402a025c057007a01ac3948d690e120cfc4338b2900961804166818716f603c46bb86e3030e2dec0eb811100c219b4427820310da20fa427c019036a39ca025c06b007a1ca402b8d690e12061c5bd83c1009612ec25684b91806213c5ea404b80d600f439480571ad21c240c38b7b07820efc4338b290c020b3407881d7067e034c0628061004a0064025843d11de2f3c4358205036a06dc0528b69054a06ac47f837b1766087c7fd901116bd21ae0eb811100d601843b0883f1f5e020c040815317662da41a18e0c8097061c5bd83c10c02) (ReplayFast.packedGroup 6 0x27f42b98a08910328e42b98a308ad72a74440856b16652d6e5e98390953b2a745f98b5a953b2b3c56e856d15392fce2b3857315452f56044802d130d2d6e557856515dd2cce5698569154127e627084e313f12a6e1d688cf0dd613442e080cd153511f623e886f899221ba359c6f31439149e61e858a881307b40e5432d96b60cb428286b3034e16e4599859e865b2d6c2048403080a2fe430286030dca148c36885270af62cc41968bb917aa3d4c5f98f4718061ba2621c393072a022c5e94c3d8b46233a618c08901160e52601c0d519921ab25fccb5b080a04fc48683ad042207441e680fd16cd2fce5e980370346261a5ebc0cb0b812f565dc81d103962d9c0d180c5006d2f4e195832d006d2ee60448087039d2eb610781d101f2062a5b4c39501162da25bfc39b0dd92dee00f80a896b72d6c282898096b72d6c4c04a9b83ea2a6a5adcb7f16b60eb45bd4b7f919e2dee536890c96df292437d8a2c96b7140c5ad4b69875a3dd41ca8b5d85d61baa4c5c6d50dae28fa1b2c325076e262c1b24b5b8d9e0e4c0fa8b498b8213443754b35872207043684b33880a0f6c23d4b318656179c3684b2d84260f324b0c13f12c1148e29186e4965308ec1994b1b8a0615ec2944aa9899e10ca54dc0d903f63dd2546c22b048929b62c08a6c927b24f406f4a85850a0c941db839088ff0f6c23f4a7b8fea2002536c13f0a5d27de57c86fd14f527ce2f686d093170afc1c84987872e0e4c174829c930304fc296497d88ba115c2258eea87330c941cc49738dfa27ca4b4c3151195258610881d092bb017c20847eb87f21faa4adc0cb01ba0c224abc0310539255660d88338a7a308a2c7c8330b1e21be26586e88a4321bc2904951803e3faa4a7c23b1271253618a86db0e0d2526468833a928715fc372493d813e083c0e6493b862a090c1994939862a0cca49bc1d71ac524d618a833892631a5c37448219042208c3ca87f106721b1c28f4907941a1bd4504489d920e1bd444e492f94da1bf4563492d848237ba495c4bf08f524a61db86ec924b0c946b648df87c2131c23d482d8192032c46f4145880e051240ec82d103a30c200cc0191249248648786f90de62b72487cadb0dea2b9a486c90d0df61bdc37e8b0c921b243437a86f31505243654786f91509241e54686fd1615240e48186f50dee27ba481ca1f0dfa27da47bc021049523c610580de91df0fa43208c3091d31fc441048df854600d424048db8ae215cc55648d5821213ca467c3ad0dd915ae2b585751535231e28786d0918313ec6478f7b0a3522d61dd86ec916707a41e648af99763dfc7f148ab91561bec37e8a1c915727bc37c89f4915310cc31f48a7914e1bf437d8b08914f2a0437c8a8a914b26a40988ae6913b1bdc540489980ca384a44bc6f3161122466ad8520911f08b417382a29117032406382a3006206aa440c56f0ae2158c554487b89f22f4a433c1e9042d21962b885631425218e2b785711401190e32188fc8ea3017c3a8404983be0122005c1df001504de078813680970394025485f81de310a05ec0e7017916c625785b090b307ec1c5484b83ca212a427c2d516fd0dfe25d837e906f03bc7dd48318d9a0e4a387c4d30e1d01160228d60904b113c67847d583c2320a3d0c4bb16611e16171883685170b54145477f81e63d723acc4b71e851b1625988648cf3079c43145d385ae217a2e5c06910b113d6117884e88cb017c232433f89560cfa09ac2e1026910560fa8866812f010c04b415380ca054a1f7c10300f50ace1908390856307d427a40578c4e015a11cc1f507dd07063408f7281570b9c792407f81560acc34489690562105403f808501061a3444c8243056a1b143c240ab85660ac4040808500fe020c11c89730156070463e8c490efe226433c87a1104a23a41c686ec838302ac15882b304721054241807f010620c444c86790eb21e8441288e9038222043ea88331ec611f423f8c7b097e0f6c63f8c79087a24820e0c08100fe06fc0e08131025624dc3ee84bf12ba172c2e98cac8fbb11f423d850507b614b23eac08100fe0afc2c780dd0996131c14e829f006a08d423f81a70fa9163e23e847b006a0f9c6a282a081570ac4159823912e61f743bf80ab01f603f444c895d0cf21e8441286fd11d2337c48140ab92e61dfc20a8483010202145b380ab0152015444c86790f42200c41288e910f625242c78c8f09ee14b449b487b834e16723eec2b1056608e44b9841509060204041888b019611f423d80210efe1f7443d80ac911710542418081010620c405580a9003e008423f847b01ba0a7443dc833113223a433c83170f420e1a419c1a70b361b3c1cb483192e61dfe3bf8414904b02040418cba8fbb0324065829d006a11ea11cc2b312e60ac415982388fb7134417580de8fab313c6238c3d0f03186431f8952847310543bf8483113208e434a467980fe020c3c18dc68473021403f80830f0225f43ed87d50fba20943c386770cf20ad434b85d70bba08e44a986630dca183414386368fb7021403f848f12ba137449047818dea25723bfc08500fe1a444b48c9910621b163ed849107ea2482159c2b105661be420a808500fe020c4ab868d0d1222444a78243056a1e143ed849107ea2452359c1a707450ace20a82b3010a020c3598c990cee24ec33c869712a6))) (q (q (ReplayFast.packedGroup 6 0x292c2ed86dd06e2053c50f43f18eca23140d3813306d6051456c8add13922b3c56a8a390bb6262c28088191412053e121896882671d941b588c5034e06340a281b50dea1be40a7881902662bd446281a7031a0fc44f28afb14a2090c23e8ffc87e313e42b185db15fa16947fe887110020fdc50a8a32829f1bd45698ae515ae28f42ed85011ffa200450a8371120d04ce5098a17117622e451389eb10ca13e42d28ffd0bb61b74438847510020fc41fd814f0fda20bc0998de690330dc43b2c90d028b0ddc0a24735946a1e2a393c6dd062a1d9235ecb2d01bd17e61fc83f7152d150e46281a7153505160a28543027a29f42bfc6fb1601150e09e81450df21bf4543448d8b021b92209c8d1082505160a2898688eb150c2c6414588ea229c1b78b6f06ea22ac2bf86fb13ba090c49c8791103e104c0a28f8315b60fdc44e414586ea22ac23a857f0df62774121895f06de2dbc45385db0e4e27ec54e848d028a2b6a2bfc47506de2dbc1ba88ab062a229c2ed89bd048617e42bf8375115611d44de824311f20dbc5b78727114e29cc2468a6f028a29ea2fcc6e50c8217e2246c3150bb613e45424475827a11d434a447799ce123223ac4750dfa1be448088a7120a0dbc2ed8a2f06ea3e0c4558a75062a1b740a28a790a021cd440f86bc828b069c282887b0b3e051423b47138e26206223ac475130f04f434a44758dfa1be44e08a71114e0dbc51783751156090c18a847514ea15fc37283330c82261a23ac6f90dfa0dbc51788ab062a11d453c84fb114e176c2b186dd11c20fdc5314a9d94922bdc50e8aed04860c542808a858dba40cc49c4a7b8bb628b453b8a73150627bc53085010dba090c18a86510e0e20644414a6596921bb2523c4cd0dd1073e0e7817f0399285618a86dd105d27f62bd8d78925f04fc2c0852a893b176c33a447788ee2f4a23ac1a708ea21ec367892f0b3e35141ca808d093a16ec1dc81cd0b9a083c06f49f79272261e4688882927b090c484492f86560e2454246998bba1b6c34c861b84b2186a477c6eb11d3134437648c182de05cc0e5487b88ea2f544c383970726009c17483bb127911d62dc84750b39150e53d854290e328545f946bd8b0229b447786e48a4f11a4246432d809e10ea18ec3f900c223a42ff413d827a149c1b8890d027b0ddc196813d063a29bc2c7c6fb15b50c761bb831c8a370bf435e447d862a23021a0c31509f621c218ec375063a04f434788a70b1e21ec455889d07e611a41a0818d153a2004401878f0f061f644974341827a0dd418e858f0d1e21ec44e88a708d20fcc27d84ed115611f41a089f70a3e146c0958b33039e18140268ef108be2f6a4fdca730df62bb24fbc7ef0fe61e0c3ec8795125f123426f89fa90f72b1437d8a668b1f29dc37d8af6863b0dbc09e868f065a069c394858f114e2dbc2dc837511560c541a086410cc6227418e887b02fe24ba43dc87b15890c760d38b3318060084367831c925f0fcc0e581cd0256023c19a87910f261f643f884931eda137c576489d94c21bec556434193fa1b9209ec13d0a4e0ddc1a045e785de321a1a0c3410dfa1be41968a7086e7017c122434186e604f4293868f06ee1bf437c8a8b14d60d0453c4373827a149c1b786fd0df21a3c19681a7118a1ca45458a6b145e29d445583150ac613e436e8a6307e6312447084670bba167c54486cf0cc6179a09ec6fd0df21bd4196813d15ce0dcc538413d865a1a3c09e8ab9031a1be437a8375113a0eb4159828515fa291c58b489d827a1bf437a868f113a27dc4978c4f14c92ae637e86f9118a2a2c5358a7914e20d066278a62827b0c840d38f69027a0d022c7c1a70b1e167255ac3ad05662a165ae829c8ae71a5c2b94a47959a11a45238ae718562a72523c8d90ced23ce34b88f28a1b14343684a359ef2163250ac8010fda0182501c4e109ba298a500c5a316fd18365998059039d179e2f389871ed2007c01a840d0c1927f60c38cf293f72a0c4ee823b05f224e41578a85149121ee55c8a3515862afc18a82590db6177434c887a92070bf417f89bc8a4f149c0d3890d118b0eb45b44511899211ea18ec47b0b3d04ce18e851102652306462880086cb05941b246f78bc618322b9c5a30dd1149e347832d0dee15cc48389030a4e1bd450388c11401149e50189fd142a286c1f984fb08d2149a460ca17144e13ec62346f797f21a3c62d86f70dea1be457e86f90dea23044fd8a470ade2ada523c4fb0df21bd45238469187a2ada523c315156a27941f9851b0fe61e5459449fb89f6294451989fb188d230637c86f515991bde62d868f17f20cb437b89df10c6243457c8ac7161611a45258315119e168c2c588010476231237bc6f30dee2bda440c6e110ae1e3459446f78de61bdc1968ac511020c5446d86f3112e11a446083f31559230603088c10fde1fcc0c687d90f2a124419a808f0256073a440c4fb1102291c5188a2d08d20fcc293c51b0fd23de42934c5b865a2482627c4fb08d231262b78c3d87e6137461e4c4787e613742348c3d8a3612343ec87ee9807261c00f8b3297f30dac4864bf389f61632599c1cb039e03ec0544a9d89f63c82506c01f006a1032235c5b708d527ee525856f1465179e36685e7130d218e57c84fb15b915ce2b98a01143e15bc50645738ae6218c2ba89fa8ae7) (ReplayFast.packedGroup 6 0x18dc33885e912ed25061b780cf005a098c5d1801b04e22502469ccf312961924067801b005a09945d1827104b22e3c46983690495252e324896a8b3b16745f6894a928325045c74cf392ca246e32c891a99e333e419b4ce7806a00cc197438f871e1b4218cc5b70dd104b618c812d0669339637a86f31491338e2e481db040d337637c8a1e99b308944ff4cd781da01e250cc5951e8d26be50c823d135d2766120823b13b1251e24989470bfd334e075807895cf3ebc098876115cd334602f824b199f00d420846bd939e1af25dbd04d147912862508bb690f7078c43d4add934204c456e4ccb8df22aba664c2e30dd50e1e18b8289070d18e633686388c371b6c30d47ed9fd21fb2663c1ef119d2cd61c7823916692046408878a93ef09044fb4cc38a963d42660c2ed190d32de1f38591090132be3518636995b2e4c2268e42994b007c7e94ca185da0d646434c9f806a098a3b9c4d10ee5326635186e8991f16fc37648bb83ea22ea5cbc50b10c51ee63dc8cc3172d1ee63dc827304de38e23dcce2304f239821fec50302ca156a054c3d308de1ee41fe404d809a02a2389c2bb061517de27d85db07f217dc2348712991b017429441498a020522641c2ed04c523a647486ac98ff0bac1514c79898210e262cc9070dd9311662281bb036e3162622cc45037a3652588cc79183523765888c109147237409888a298f7333c0dc8ce298f333940dc8cd09623331c0dc8cdc8c9b19345884b0f803a3cf2511c23b047a288a326c64d0cae19745874c6f80a22a32588cc6f1626192c5884c6f8c92194c58a4c6d8cb22c4a48ec6711239082607281bd012e37cc10448e591ca037a62dc03f00f1313e7c58264989300bc2074c47822a05525f6cbed0b0e2f9a440c56d0daa19844404c3d89923292615c22d0c560992601c5ad021e2fee2c281ac97e7189c3684bd5868e05625bfc763040d00ee01d807896d3048c0b44b5d83562cce00e8b32969300cc00e868b0d12103a4d2c1bd13492cce019840e965300d4019832f07bd2bee0eb90451f692bae028824b15d31a441224ae781e642a2572c22d05ce098a56cc10305c20c3a56bc4c707c210ea56ac4451d852b4e1ed8510959f12f4350401786a20d34032801695870bbc1344abf8262233255cc4ab09cd0d361a6835103c6055255ac5b708f3132423c4a9d8d9e156254dc05f112d13662db84d8952f1a4c1854a8581ea414a3e8d0110fa129ee3168f3094a313d41964a3f820a01ac0fd9054947b12cc1ea8426882b047c20a4a3983ca426a0a9c097107a054a428c8511fc928d6466885190a2379a519c2410bfd289e1208296942f064c7fe4a1588863bda507c6f51a7d282629e834a940b0bac11987cc93ff18d42f9436786ce092a09bc043026d217e256885e909f077c427404581ce01124fdc32b072125b6033896c8ed307643b449ed80ca34e24f5c1d710f5211622a804100f10d2e42f84491eb2211400a800506952796040891693af01447c449cf860e0c1406f49c9875a0f3418388c493171ba417886ec930f1aac375496980ba10324afc1091fc10ace37582eb05660e5409281ac8ee70b943b9490787660ec406f49058ab621542ac40a981f202a2480c5050a1206ca47cc13f1771068e01b81a318850abe14482ae8d830a243df86c10ce923c63ca885d0dc108fe11f8fe291c3100c283852c919702240458396912f023444b48bb83f60e4a1c0c289070122e60f981b2915f0a24457489d80622fea44bc3db006d22160aa800d102d21ee088815490e303ac10147658eca26ca432c6710519218e1f3847890ab133421a481d8a7a245a40cc6730da11fb611d82808f7f08ec7f1476593da0a245134673864e0ca401b45f385de099208ec0690f7d046e08d811d0da1083e10788f08acf087c005456385ca0c3a2a1ca0509ba27fa27bc6df121911f66a5833288d70f6421b44138bb619ca1f8c8570dc10e1618a893c86430fe4190436593ce090c514432187ee2a62159c3b916ba0e4214bc4130665092637a8a26826704cc7c185430ec908d610883cc838317ac1c24145880214b209ec035049104ce09e8133028a07043798b0083831bd40a2c133028a04f40a7cb030df22c4a099c13308d607040a783f10eca2314467818d0b4608d41b288970bb61bcc57b86bf143a292427d83151eed08d61d686eb119e16f40a2813d06422ad41598b35046a0a5c27b414f826611ac0e081451616277c57c88630eca2314467814f031a168c50f83650b1a090c23e8a4a893b0eb448641c18dea04cc1f881c1028a158c4d9849d13ca176c23589d7118a233c0c685a317e6200444289e68ac71d941f881330ac613ec0a281c1118a233c1b2818d0b461634400878f0df228a41218333062a294a2b1c14508d61be457e41c1828a04f41908765075a233c37582b30b7a2cd417581c109ef0afc2a786ad0cda18ea24ec6fd138511d640e849c87e30514490414f864223141d688cf031a1bac15985a30d2e2cd414284f7093a30ac2c641338eca23140d3836b02660fc40a7898b103211d457589cf141e28fc57485db04860c5427d88ca88eb04cc0a786f316121d9409983f1029e1bcc40c8a1d09f2159c1b5898b0bb6292418a870711c217cc42a83330bea1b820a7c765118a069c099836b028a2c2c4ef8aef10c6)) (q (ReplayFast.packedGroup 6 0x6146108c0d10f211143f18fbd085210ac1ea82bf0a6a307420a8c228d3b125460c441583fa075c0ea8c091816074420a4511895a1a7441c87c91f7a1f7c2148a85079e0f44241851118311a7616886b7095a1a7a288c029184a30f42ca8c0b0ea2077c0ee8c0f182e302428885c784da3042288c0f506c6096a15fc01105a21adc07a84ad00d21ccc81487e70f6213ac15f869c86ff2efc609430384f2303a15fc48307aa30741e7866f0a22171c611402985a21adc07a84ad00d2111c13f827504f62c646088c0f030a3eac6068c1703b20afc73283cf00220f543998029205230743d885c909060dfc611866f0a210afe3c488c904f6303c13f8b19030a303413a8c111f56305c0ec86b701ea0b4418182a5095a01a43e18fbd101a3efc1bf80830cde0afc60948c984fe09d413d8b191822303c0c28fab181a0f0460b47898c220b4435b84ad0f121f2434f470b82ee05ec58c844d1841096e45b81d503b607646058c23182e38f42a8825b1982304212dce3d0aaa096c6098c1b02ee2c640bd8c21089a14c438588bf8dce309a385c8bf0f42002438548bf8976186404182db00da019c214826f0f863ef43e28c0f0e1a1c742e98343117a3efc0b9872500f2303460c803903aa076c0ec8c0b1846305c044811f1c7a1544115885907be00da45ec0eb116f05cc60648b180423cb2451c61907a212ec216489f9ace0e0a44dc89b17be112477a489b887a110c5fe48958b9e170c6ef45478a8e1b42449c54f1f1522361eb8d20911322246958489183d22262458485183921fe26789ff0c6a00d421d487d83ae14e40ac4879895a173c22284ea90ef008421a487382223ee2236c08308d920c6242880b0ce21f843e5846e9017121455c48099ac627b400a84268f8f0e5c0f983908f7304940d543698f7220241b487c70f7220241b48b8a90131ee413d827d04e22e723e3c275170d1e8e0c987a28f53112421e8be28e57114c780465d803e333a323c5dd10e5008e01186470cba248a323c661004517d604380890399034600d802d0495008e39580d1005e008c2198641128511b616a8fb8814f1b3431b407d8c82113c053402380fa008c39542ab917e33120e4cc511b1a06ec66d4191810e006c045802d0d22092c163402386de11b432082770dca0aac1ba80cf019a0ef401180d10186239404380890b02060c0c381c9032221dc37e887c8323021c0448191119230a446e837d11450aae32086e504ee008c06680d10186033c4728087011602240c1818703920e5c3e382ab0be911b61b6880a86d309dc13f827d1c310abe3df9071055d0646043808b0112369463581b9037637840bf8cfa831f063c0c88f9e855730a446e81b70376314a03ec64700fa033c06182ab061e0db439542ab89ae1a24045846d0d220aac4bb897f11da227c17e828917610aae00d802d06da0da412282ab0f522222323c647101222f2405c12f075a30c2404c69100f9191e26b86468ca32cbc588464780fa191c32885b50d2224a400d802d048a0aac44a864f1119194603e80cf005a190432847a98df6226a155c08701160a9e4a082ab16420a9c59342ab85520aac5c5464780fa033c01686410c8e19462f18b6a8c8f1bac34480d1019e1ab22fac87f0c9e21e22dac0cf019a04bc1de459d981e17d460c407d80fa135e06184d688db022c04483b7073101f603e88310b3a33cc4a586110c2a0d0c06780870036022c016808906d209941258b8717362d8c5918baf043a0aac2368b9f109e1ea4145446d86b61b9c5a6846d175501f6418859d019e00b4135808d011601f42da8b9b174a224c5d784b307aa184416b86a112ca20e47de89710ca210a203ec07d0b6b18544b28615123501f6679802b019a033c016826b00fa2d340b485310c8d01f6067802d04d602345d283d50966021c591808916c6022c5cd806901a2033403e811503ba11b45d586e7173e0b541be86470a6217042c2819d0eaa1d143e9872f08e6039c074866f173a16d45d34647805e006c32088090c8e112c220896b127e2ea45d0857b082120264938943122111b60448b6303ba02345d283d5096600bc00d853d0b0e16cc40588091f7a1f2c213846d0882120c2078ba091272e6c3388bae840b06e41024875986204ba418c59d11c622c4592808b011220c41b68395025d20c637686410dca0cc446980cf0186006c045802d0112092c18788310732224c5c4827b176120c606180cf061e006c016824b01a203340118087005e022432088e50c76060c0c3858108223d1441881c9104a224c43a887891632c941ba88b10ca622da494c08b01123682471c59d164a238c1b683ad025d23ae2e5904b0fa9238e320808b176a238c0448b6511d6033c01682630c8218ec3668bd091d7183c1a1835906b618f45a786e7022a212c5de48e38c82234c06780c3003600b45e2863d0c761b9c366830f17a20da4494824b1127021c04582c711d6194c4b388930512238a475c89b12ea0a244754bd1819e033446583bc978b033c0168fa8976b033c0168fa9011a033c0618ba504ea40345e24b2592d6194c4bf4941964a2e241568bb091a717a4657459d8c82234c4a0859d17ce1b9c5da4b6b84c618ea2cec08916d602342ce4bb581122dac0458bb5004600bc00d8bd118860df44764be781162ed40468be717e2) (q (ReplayFast.packedGroup 6 0x303a288c34304c50ed67c783b50d9105361168c13010608946078c090ffa0bb429e8c2303f60864307851116462ef460e814d17a3307c0858bc584f230525dec0cb045a08bc2f6803513e616441268cb69647303c604853d184608640168027003e037c26184c9183e30740a687039e7a2c620a6c3d500d200fc81588370f7a05343814511844a303c0168027164618d4593851118352c8e2988035176a2c8c60d47fd845a304c1128c0f0a6200d4016802705ae309c3fe8ca9184614f460d8635176b133c21d47fd85ae309c1658c15164e1ff25d8c1f702d12ebe16782dd182a309c08584c5206d2eae29c8fb51842075c0c38c0c974b040c170836b061d2e7e0778ce2947f12ac1e9846e8e230bb40828185181a075c26b879b1e7a28fc60c801f18460f44132853d0c1e1c440ac4b9d801a3ed25afc04f0869230e080817c8d630bc418084cf005e037a34ec60f1186307c1738c1305c230541778c2700ca0b2406e80c916be25444068fbd0d3e1a843588671184a30743168c1b085a0f4434e84f091870b9c609808305c230541778c2700ca0b2407a84b10d6e230a5cdc37d03392e1e0f18065068e003c7df8fd11fae004c12e400f801a003c84c4b6b85920b841718c11182e087c1a38b6584ba1dac6404b63984e037406484b1169f13cc60f4b478782205c3ae87310f5e0d0c1ae87b5211a30241bd8c0b1f7221c40878966965f075c0ec8c0906c6305a593c62b184a032c06380c901862c9c58c89770f912c9e3158b2584fa3092591c53d117f1b9c611488b8216307c25584ad095e12c460e8c1b1846309c1f0855515511ff60818b190216307c064826f18221ff41af82648ffb040c58c826f182203244458c1b0ffa0992445c107181a040c58c81d70106018c0858c1f01c211241a5853d18b6308c38a8719102e254416b88bf182d1ff601a80cb08690d7e25584ad095e307460d8c2311262b5a162c38d056201c40fd84cd058a1ff460a81030d922c64607835f04de30421afcae5177e0d7c416c6330da11ff61c682b1099a07ec162888b183a165441681b30d0a1ff2445cb23071a0ac426681fb058a03841748065010a12ac39987d311163084143854b18320f5c21983d308de00d447fc66f0545222e0708065095602143978763071a022c2e78701040e06d41df88ff1116383400e80330bd22062591c0651b9621547138c1d0066308447f81b50e012c867db8c0e962314c460481d715ab1e6c60c81051e7a3edc2438c0f183609b44518c150f8218bc7ac8bd5182d121e0288c0f04da30540bb8c090206061460681d7031209c4612821b00ce014c60c80210602309c16d8ad5183e18bc04d8f29182e183c2988347090e097256acc0903ae30840798ad508a2173c2588c1d1ea2131c29889e518162214272848318ee2e5c2ac48858fc61f7c7d7888495ab12ac04280f302fa3cf460c83d700420c046138ab91822019c16d818902ee308460485cf08a2075c79b4ab98c5a395421a497780d6040c06f4975981a058403180e106ba0dac1ad8c11182e0b640ec881704de020c6078c1312e30ae4185496b86f6259e0da81aa8f67042c60f8107181a038406580c718320f5c42284550e2a1c743d987e7067e13942c285c90b82308a4b2c1d9059e205a4a8c08305aa3efa4a5c2cd05a630548208c12928312e425d88bf184505864a08161183d25060b284ad0956306c7a88c1c82c305840858105182a2c6449fc35d125709cc608416182ca0584036817716320d741ab8c111256306c0278f28925712a425984bb183a309c04680df05ca24a61398c14922309bc405c35d18211f961ef8d168d7303d421e8069095602143f18fbf1016249c35c8c2482f3248c0798069095602140bc8c15124e24a43f18fbf03b2076c0eb8c17184630243f288790eed1f9635b88be82f303cc1ea84ab00d6040c0e383d71222308c3f281d903ae075460b8c09181605e40448c2119522b5461387e31f7a28f421485310c3238f41b18c108fcb071c1eb8103123603cc03484ab010a173c56a87df0fca205c3b182c9040e0efc1874911838e0f5c07984ab0b9213943f18fbd122124a67de8a3d0312308429c81771811249e16482cb059a0b446098c111856309a491c445123706246104911947a14f429a8c090eef05e4610413584be08bc1168225058e0e4409a85a7820e0f241874135845a08943468693045e0e5c1638c1304be09843078035006200b403781d1035a161409a8c1f0216415c49588e5184630742d384c502d2309c60486710a7a2d1a09ac22d006230343488693054a304c130860f06f6086425680f3026a309c16b8777087a329460c4135845a08941638c0f04c204d4612891104fa2c62488c22d044a4174163477780d2020c7fd87771f8e3ef4805842b03ae14c441cc169181120ce60787c984f630522d4c0cb0206305401a84350c5a09ec6124511995220ca20ac34302ad0afe20a8c11044a03d43e487df10723ef440684bb00d2112427582bf0c1e2efc5ab8c1305da2d7c60b81e318120d7413342bf889212ec420902b08560afc60e85a90a22308a476c9511e79238e13b827d18221aec60748dd888e3d4460d48d387a605f460c48c98686304c7068c0a8f1309b41398c0f16321d4620a8eab183d105630c84bb01ea1adc1398b190312) (ReplayFast.packedGroup 6 0x303c79f8c1482c7061460684cd0866155460481d70a622154307806b019a04140798c2706021b9c6128c1700460d1c06f815905d61d1c60980f78e1a1cda079c18516223032066c0cd163203cc3888c1f018e0624610817d08a23062066c0f30e22307c07780f71836033460880db08be11542308c21183230947988bf7050e183c31485310a9a308c6138c090ffa0b6c5c389e5182e07cc605415586023092079c711183e03cc2558c1d095e308c07b8c1b02aa330c6104155819a30443888c1f01e612bc61181fb182e07e4604834703de30340fa828f01de173c1af8afa81e71c4460f81d301e630340b18c1703ee07cc0fd8c09051e308c2e4816d184214dc0aa87490fce1fec3bf86f30af105b60b681e983122c620b1c711183e03bc0b181e901e630340668c1100ce074c16c872f0ec607c460481f918461724103835f818e03641df83c1061e30520f8c0cd1822019c3888c1f01de07a40e982d91f7e3f5c1a3825d00263ee20f4c711183e03bc07b8c1b019a304406d8085010202dc60e8c0b07c207c40f98c09182e2e1c298843282db1c4460f80ef019a30440f480810006003460581f103e6302460b879f02d907a60668c1103d207ae13b8c2483d303cc6068711183e03bc07b8c1b019a304406d81e9184e18a47988c1903d60b641698c17182607ec39d8c23108a22242e4885283d7036c07b8c1b03d2309c3148f3118321c4460f80ef019a304403381d31f7e1c6442241e98e22307c07780f718360334608806703a6036c16d8fbf0e3209bc4228079181e306401c800507b2182421990810a6235e46b1854d181103ce3888c1f01de033460881d303d607a40f686c9181103be07780f306bd095e0c28c0c82c7183c12b8b19030a303407b8c1b0e22307c0668c1101b610d421c8dcb07b20f8c2988c1d094e02141eb8163181225b460b81f303f6302c2d08c230b0e2a4212bc60f01ee306c06d8257086a0f6443e8c1884af033412b8c1090fb1c4460f80cd1822019c0e988450e2a096439f8817010200346058fb503e23022430c079001210a207bc0f71812217e0fb85cb83f21bb207bc711183e12b40668c1103a6172c60680f301ee14f461181fb03ea1b2660b8c0b051e0b641a386c881ef1c4460f85cb181a12b4079834b163203dc48d45cb8e22307c25680cd182206140f481ef03da2c646058c23182e03bc29e886081ef1c4460f84ad019a304429c80f7181a06140f481ed1632302c60b80ef10c103de3888c1f03a603cc2e780f70e923ebc3f3876120c621e207bc0cd182221f407b85ca8ffb12e460d84bd096a309c60e83e106011c4606d80c709e51bbe13b8c108cfb08cc15145cb868e305a1b3c0f101da0d7e6068185163103de0e981f703e607ec604828f01ee308a08ac62d04c9033608a8c0902ee033208ac35f022a03321afc0d904c6007c0638f3d0199045608a860f018e0d7c315862d184e306c25d80c702fa30641a18185181a03641b38c1f0e22305c37780f1182a0dac1ff436789760f44079843d0dde10a460b87c103e607ec7ac828f1472308a1afcc25174a30540b3c27b1641045606380d91c91034e25d8c26819b074c06c8b19019a2d5c1328bbf04d2303c3fe8c13068609e44888c2701060b5c60a8c0910be0d641ff8367183e30341af80ef03d20a3c7dc40cd822a309458c806303a6031c06c860f0c5618b46138c1b0976172c60481f703e207ac60b8c0b181a0b7404080eb0e4a402c3988c191f8e203434f80cd04c62b9410c8c1305160a9417e830d1829033606980cd04c224441b081670fca303a2e5c115184a18ac613862d183612ec58c8b4f0b96308c0fd81ef0cf92d3e58c80c701b2098c1128c0f04f23054187885f963209e460a83cb078a19f61b38c0c8b97306c29e8c270c1e074c06d834302b21d247ac87c510be172c528842d183e307403b8443079e004400a8fb918320b5c24a8c130cfa11ea08acb19018e036413e827f181e305435d835d06b2302408a8f3918191ff6607827d04f230943fe8c1496471edc3e04a518a7a10aa1b3c115184a2c640758c1703a6036c06380d900c60d9c1a186bb15ca09a46078c130c5a18ac60d8c270976254438c8c5b08922d3a1b3c115184a2c640758c1701b603641b38c0f04f230543fe8c2705ba1bbc60d862d04ca2efc5288c130a62224c0418c23097a22623fec0db018e036431587430d1a1ab2377c1d305ba12ec319853d184607d4605828f0d9302047dc463393da226404184a38022304c216860f177d0d9e08a8c25163203ac06c82250d7632c45ab8c1b0c1e18ac61384bb0e4a306402f860906cd045658c80eb182e074c06c80d3019a0454613867304fa303c11286bb16da33641aa83430c1e18c460d86d1089e18cc61181f518160a3c7d28b730e923d6460c87c50e361f9403c8513001221042148c1f0966128a339cc1504fe2c6208acb1901d6045460581f50d2e1bba319c0eb03a6031c06c844f0a7a12e408e82cf05aa305460983b585720c3208ac3b51632045460d84bb0c661ff208acb19022a18ce11286c8822b04541da8b190ffa12c425b8c1f183a1b241f081d301b60364069802316321aec1a18b731832017c79988970ce618cc46384328ffb045404081d301b21cb21dacb1905ae0b741688c13182e30541da86c984fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc1bd88fe816f307c08581050ce502ce14d8c27016e1a8c05982c9059700c4132429b816e02cc164803105ba0b5c1688c1718263054131868d0e260eac14d42578062098a05bc0b3059200c413180b3016e309c16b8c13111e0b741db8c16816f02cc164810f006202dc26284cf09a2132c60f8c1b1846307412b826b06860a741658c090a7a28e47ad8a3c859700c405982c904ae09ac08f812306c6305c502837e853b11244918b1884af1aa405b421b9096302205bc0b3059200940158031019a037c05b82a318260b2c16a8c15182e09945938c0f06b23e3a05bc02b059200940598033003a00c45e980b704ca02e631886d0816f00cc0158025003a2f4c1bd80b30592043c01881230a26049c60484811816307405b860f0c6a306c1c988eb117d02de13583b70f9a0e62059c2c900660074012802b019a304416c82cd05a6305c60a8c13016e25dc58c80b317a60e3405c8601017709bc60740b998220b6460b82db184e22fc60882d318260b6c6138683183a19bc16c8c1701660e34605837b059a305401580b7004a1e146068865183e02fc05d810f006617242c387d50eaa1f4c40784730b5a0f542988aa9183502ce60882cd182a033401582c9016e25dc58c82d9182e00943c28c0d01be219460f82d318260b6c61380bf016600cc01882a31ede1a0418383bd0652231c37387030d46308c0918bb51812282460d40b798220b6c61384cb183a133c60d83d509a2308c0128865183e0b4c60982cd182a0b6460b80bf017602e405b82c9021e00c4352829d05460ae41bd838d181e302c10d85870faa1d3c3aa8705101e00fc2d78b190b92095a432c2db184e0334262894a8e071a0436845c3899619fc59541e783ce096c2a3c35b182d14ce2998893184608bc1188547184208b401a801f086a309c60980cb098e307434386710e06170c22f8aaa8a6700d421b44e7806a007c273832713e609842a98c1107de2c641378c0f0866037406588ac89cf00c406684e702d2307c218810b09e5139e00f80cd09ce302462b822b1f16303c60883ef10fd139e25880ef0c1e00d4032886510fa3044170822d0c5a321c6098c2501060b5c3578731102e20343ef869b0cde19c460e84c70a6611ec285848311ba139a43ec865005a033443e8083010a304c60e82df044e131c607897710ff09bc58c487d85b6019425880ef043203347df87311fae404412e8347182e0b8c1e283bd06f60c2c15282951ff6304a432c02d004e07940eb81e31846303460b84cd0f09214e16d853d0c322d92424c4b1097612dc60f8c1b183a023442347fb982a0bbc13f8c250c561f865ab830286ff0b54609401583c6019407787fb10661c5438c87bb0e7e05647da8531001a00543f08c2710fe306c256884112a2183c1bf483381de211460c83df00f21124230845f1836309461080570c5a151c21b47fb83c6019407780030012001401f8fb5181e1d247d78b6d0f8a183c4208c1b0c6a309c3f0c4b105ba3efa3d5c0671826020c38a88170f3f305c0f18c0903b222da3bfc4cf019a0b944bb801b07dd1ac604284af01de133c0c28c0d00d6033429b896d182e0bc43808c15020625dc358802318491c0629b8067010a076c25785cf01de033416687010e66245c6b181b5101e300c60546c98a6216142d645c78216033403584d70b42309c2e38c110d92422460d46c9830a30340f88c2303b605dc604853d15a9171e08585ab95b20dac47645a185ca3f82272c3d1097610fc30784290f8a1c740208cd3181a1394608845d0af31e2460a44e580820f4425d843f0c1e10a43e2871d09ca335c60a44eb92a2304a272c43f0082334c60682e118091176085900f1e750e9e083830e87170efc07783c9181a076c7cd8b9e86db19c4350435f85ae2192005c60f0016304419fc2e110da0c3c186869106da1992005c60f095a03bc03480cd0c32309c26882e50d5a1b9c3378c17050e40f406f8c130112087c0058c0a850f0b640368c0903c60d1c42483bf074e1eac3d68faf173a1cba0f8c91b03e20a1c60a8c25020a059a143c4c3020a0334612802304e340dc0b68c1083e30414261816318360614606806b019a07c460a84d701be40dc76282e51822305c61381d902ee302429c8ad483e31e6c75581050986058c60d806b019a30641e8843f03e2307404680df124e061460680f1181e05dc60481d70a72081c25d8c2705de171a103c9ed084d07c60b18c1b183210fc4938185181a03c404284b302ee30240eb85391011058e0b1802103e2309479681fb80420fbc60a8927030a303407883e1183a02141ec8c1907c600cc0668c1f094e222425581891842173c22884e512161f843ef87cb102e259419f81d703aa305c2c28c09181616ac2aa8169124a22e20f8c16307c20f6460c81f1094e22240c48c1f08a606146068c210b9e2a4a0f8c8b102c713340c28c0d10aa10cc298854b0aaa30846048163182218d43168c27184a008c0fb81f103f6307a0f8c4b103e107de06682c905a207da0fdcc25004603340828fb7206e20ca0f8c1d700ca03bc2e786af08ba22142754163899a10cc2aa8c090a9e14c442a860f019a058c60f81f101de05b461286291eae309c16d89e5170e302c1c58c1683ef25dc60a41f182c6307c2588c27060205b461241d38dce305a0b6c27104ea) (ReplayFast.packedGroup 6 0x49441641e186ce211413f8c1914f630920aec031019a0664170815c82af0124604810f0a62055a0ccc0491812043c019819905c20b8c16f8c11182e304c21984350a62183c62a81df8ed61cda0ccc049181202cc0878033004a00ac06680df108e25dc0708107183e2c6460681d71f6a3ee47ac808100061c6c6058079024a049c2308f57184905764248c270c6a0992091c2e1024300c4288411f8686099a03dc7530f5e404410f834705160be48464049809201ec61382e5182a0bbc6088273033101ee0ae8049023e302c0408123024202cc03d8c1505c230440ef81e102ee2c6413b8c2505223d5460d42919822019c25d900b01de03ac60f845d181907860ef804900f630541708c1100ce047c605815d010202cc1b1900b02ee22f458c41df823e302c024807b182a0b8c60b82df18260df41708c11043e057406e80b3021e00cc7e38fa30522067433786710b0a120460e407b80f630440ef8b1900620484091827f184a0d745f9826683bf01240648b0e80f70124064801d04e61e2458c807b1835057e1368751181d057602480dd023e302c012802b03aa077c6068c17030a1e141768b1912563052024c02b02be05746088123024200cc0e18c2500923d5c60d404980560094066815f01be03840248c1702ba3044033811f18160204059810f0066078461386190f1212ec60a89770f0a042c58c8c0d183e07543978731106e1d343a2880d183a0dec0ce85850d4219bc24041e18066047c090812302be00ac01280cd01be057460881c3184a188c16e80e10092305c0338c0b010202cc36886e71846078439987d30536307433f856685370f542c384730cde1ab20afc049182e05746088067023e302c0408121016600ac06584a90536057c1a48c1b06b6309c3ba84d109960d1460f435b8f1230541cb874c86930574608829b02be304c10f84a90196012460b8067023e302c04080b3021e133426384cf1846307461381e10b0e19c439984250fa60dec3ac88d3163209cc3a68c14868b308c60e81e10b0e1cbc3db903a8537012460b815d182203bc0ba8c1f184e130460d87890c5e30520ccc1771631057e0248c1702be05ae1ad825a82bf12a40658049182e05746088067023e302c04080b30e5e3efc39987451f7a1f4c0af8c2702d6131c26484bf1836308c60f861903320f4460c8789182a071c187838b163106662548429108211143bb8b1882d7047c6058081016612a40ae8c1100ce1cbc3a287330fa6057c6138fbf1f7a043c0188c1d02d60a8c1bd87d51846133460d861907aa1c2c214416b983a309c25480810166019c39987d31f7e3ef4398880d0cde1a240b58587184613342618c1b183e18641ea869b0852137c237416b895200cc00e847308e20f4c241840f1831057e254810f0062133c26884cb1836308c60e85870faa0f5414d404982ba3044033811f1816020409080b3021e00c41cd81df02be05d40b58745009212a426784d109961ccc60d8c23183a1f4c2c387d507aa0df40cc84728093057c0ae8c110246048401580490c4630940e1c0cd04ea09dc60a8977163101260b5874502be05d408f8c0b03be0e6c0ae8c1102460484087803300620b742cd8049183a12d412b876d182616145cd40498066057c0ba811f181602cc0ef815d1822019c090812305ba05ac3d687450736043c018839904ae304c1be8049109e1b440ce83a506920d142eb8589105e1d5c1e181c28733019c33786d10d020e622cdc15f02ea047c605815d182200cc090812305ba05ac3a2839b021e00c4611859b183a1f541be8c130e06095a2cdcc0b096a159e2cd8480896b019c33786830733159c60942dd85ba308c25c84b5183630745da85c30da10b7616e8c1b073212cc60e42dd8aaa2ed20b5c15f02ea047c60581df02ba304403380810246048405980330e5e0b7461185ad095a12ac60d8c1d0aaa05ac56b45ad80660484091815f023e302c0ef808101660574608806702ea1cbc0158025019a12a406f82dd1846307c82b81050a2730541d5c27316310e66356837f8cfe1b4216ec4b9183605ac6594175804a00ac06680e101de037c2628c1e82bf047c60581df0736057460881210166043c012802b00620334613815f01c203bc06f8c1f0982130c25f8c1b1846307430c858705ba14d4610817510761f3c56786c5033319bc12b8c1282eb03bc60f84c3184612fc60e8587016a1d143db81990b5e07fc0ba8c0c85bb2d04591867882bf309c1bf815f023e302c04080b303be0574608806706c61cc440680330732308c16e8619086e306a16ec0b3159e19bc16e439986c600cc6388c1b02ba304430c8067023e302c04080b303be3efc38c8fbd02ee1c2c4308b1886c7048408f84bd097612dc6118c1b183a3d9456b42dd823e302c0ef839b02ba30440338081024202cc08780330062095c609821f06fa0b741458291054a19c40bb8c1d16320d8c397874504e609bc0ce8c15181e161444e848106e2256a1bfcc27023e302c0ef839b02ba3044033808102460484059810f006600c436885e904ae304c10f837d05ba0a443388c1d06c61cbc3a2819d0b0a1db437843638242047c01984bd096212ec6118c1f18363d9479442dd810202cc08787791f8e1d14805819d097612dc2c28c1b1ec6307212bc393054505760ae82568537)) (q (ReplayFast.packedGroup 6 0x3c60881e50a7a019405980af1fa2254425140af807a302c0938367182a0b84627860f016d01ee0078c11024630541b38343009230240f28007183614f401882670d3a098a007c157182a001c60d815f184e18640ba80491812079429e803d181602cc066807b010602bc0078c13170e0d0c60b83c5071a0ef203dc157182a001c60d815f184e186403d8175800e306c0248c09021e0b7c1718c13182e0d1c0ef8a3880f70124604807b01de02dc60f83470c5e305a0afc157182a012460481e5000e306c29e80b3021e0b940ba8d63024300f460580330062020c0428c13024230720abc049181207940038c1b0a7a02cc087836704e62c640c28c0d02be309c6b18031010602146098c1d02ae1a0c63f415f800e1e2460d4157807a302c0038c1b00923024087837b071a305c1a38a3920ee1ed2090c4cb0d060a8c0d4848080f7012460480b303ca001c60d853d021e358a01ec07b0242309c01e8c11009230240ee8081000e306c059810f004a00ac06682e502ea055c06f810b183e12b440e8fb90522308a0abc121184e012460481dd0102001c60d8065016612a426584d1098a1ccc60e8c23183e1f140af407b8242309c0248c0903ba02040038c1b00ca02cc60a836702ae1ccc3e2807b099613442628c1d1846307c0afc3d50a7a0a74213407b982a0d9c0248c0903ba02cc040806502ae1ccc407803d182201ec1a38c170242309c3738c23000e306c0248c090a7a048461381dd006616cc2c28587183a19ec24041578092302401e8c1100f60d1c60b8121184e001c60d84b9117d01ee60a807b06ce00f46088157000e306c012802b019a12a425680df183e04141d5407b86ce0484613803d1822012460481dd000e306c087803301ba0bc41758c1718260d1c1be807b02ae06742598585183a1a9c2404121807a30440248c09000e306c09082dd182a0d9c0af824d16320d1c1a48c1685bb048406e8007183600f46088619009230240ee810f019a0b7c1718c13182e087c5b5837d068e214c29885d318461d9c7d1886b033904860038c1b007a304430c80491812043c012802b019a048416e80e101de0d9c05b80df183e30541a384c3097e305c6118c1d078a424c47542dd800e306c01e8c110af20124604803d182209341a38c17000e306c25d81dd0166020403287330f8a1cc4406900b1f46048430c810f006603341e283bd06f61a840ce866f0b0a1c2458c830f07fe032c60f848120563072126c007049a306a090c007183612ec01e8c110c32012460481dd010202cc08783431f7202de0038c1b0092302408780250056033407080ef01be307c26184bf1846212c60e403d806202dc0908367007a3052090c0b7024200c408f81568243001c60d80250056033425484bb097212b46138c23183e0bbc82b80df020a1fec58c40b7800e306c01880b705da048413183431282055a14dc3431f710486307800718360124604810f004a00ac01880cd01c203bc1b380df183e305426184bf1fd6308c60e8343109502de05b80ef06ce307c60a82e10b8e0ffc58c83cb01d6303205bc60f182e02dc61286270c5604840038c1b184e093625d81578092302404081dd0253043c0598fb88243001c60d8c270976012460481dd01020194059810f006600c41a18123182a0d9c1318ae520161cc406e8c131f4620341be819d0b0a0934240836d183902de60b818d000e306c024802500560334320812905de048425484ad016e037a090c049000e0634320812905de05d43078c0903ba020460d80650166043c012802b019a1cc4399872f0f5e1f147ac81211472308c26880df016e111c21483d5183a213c1d48c1306f61a0c4474129814e18dc3658128800f0b7458c800700923024012802b068a30441a38c1702ae07940eb8c23181a13343c2892882af01246048007068a30441a38c1705ba2c6414d81570c1e0d0c03280b300660074012802b019a0d241ad8c15108e0f1460f83bd01de2f4c13b826f184a303c31286290da2309c0938c0b01021cc440686a10cde18021adc2dd07550d261718928868b0b7458c8157000e0d0c018862d1fd6309413f8c1485bb0124019801d02c63cf406584330a1e06242ac429b85ba0a6c60b42dd82ae001c1a18049181200c41a38c110c6a2d8c131429b85362c6425480250056033416e80df05e22d8a16ec10502c6307c2578c22853712a40ab800706860124604802b0062033414d80c905ba309413f8277182a40dc60842dd8c5a18a46088c27068e09cc2588c17182a18bc60f429b819a098c608827704e6309460a86291092309a148c34703a506660248c09004a00ac066819882af00cc0ab843483333b140858c17206e0d1c608415780923024059810f0952133426384c11846307460f81e5010a03bc6b180330a6210da003c007099a308c0248c09095207942608c1f01de043c05984c7183a02147dc4007803a001c60f81571e5a2c620abc157182a00cc21a8273182218b40aec27f1849055e0038c1f004a00ac06681990216211c2d08b62800f00cc21a860f086602cc07782911846152c610816316320a6c0ab845f182a1d1c7ac815d0e1a1c6c6088079000e097214dc0330866055c7ac871b03c224aa148c0ef006610d430784330a1e14c40248c090166043c0f284af1fa202040078c0b1822) (ReplayFast.packedGroup 6 0x3ca455c80b0823f249c1b38025184e05dc6048185181a07c461184bd03ae306c796853d003e014c4f68c1911460f44608842d0c1e047c319415b8b8e30520accab9090e30420abc4cb05ca25da05bcc0d019a076c0ea8c23016e302a0a8c1ab181504a60eb8539040d049e256843d1e91048e5b68c0f0246133c59281158a660452091c10f019a30e2090c0cd099a0484170810f187104862668c15024210ec2988555112630240f087150e7e099c132834305da05640f18c168243389c610845f01de00d41e783d907c2306460e84ab177e17cc6098c270d6e20c203dc121182a0b8416a8083165e03ac1a1806f019a0d7400a8c09183e01ec44c846d051e0224832884712a901ee08582e1019a12a4424903700f6309a090c2d501062cbc075834300de018c00380cd04fe09e46128c0f168e08942548121025201e40918c1900be049a094c4a900de001c01c80411832049e44b8a7b183a12cc60d412187821c5409087a7024b0dec3da4123888611643fe8c1b1842308c3168e268243001c06687150e361e9c3b1908d10e2259c605410f90da042c60f801586860d741ac83551812005460b40f7807e334c6068279020e305206ac4bb05a20d9c06a8c13010604a4079cc21089a3eac41f8c1706ba302429c81e3101103565df8128816303cc60840258162041458c80b3004902d6177862b187102ce08580b1898a13ca057c02306ce30540778c1f019a01cc0598847183603ac6068c09015e14e40c38c20815f008c1b38c1501de307c0668073016602bc6119057098601bc0e18c10815f30240118367182a03bc60f80cd00e602cc4238c1b089e02d405880d5015e29440378615182103563e08f5902b20d0c47140b396320d9c60a82e10ddd02be06680e101de307c0118367182a1684613884701be306c25f80af07aa3072057c44f1cc9012608585a0807b2c6401e8049182a01bc60880d5018a09bc4568c0e807b01ec066803d05ca415a03dc007005a006c017808d0046307461284b3183618a465a404980de24aa01ecb19004b305413987fb1821003e35d8302800f00cc0038c1b007a302c0928127001e12a425d84b90966309c6118c1d0b2a0dfc240400f82a2309c0578c11001e308c012802b009230340c287730a25012607b8151184e04840078c2300f6048c0248c090166043c49b4151801e308c07b807b024600f460580071836012460480b3021e009401580cd02a230548328c1f02ae30340eb834b163225dc2648c1d010a358a0abc0f7001e308c0a88c150246012460480af182201ec0598007183618645c385a7182d05460038c1b015e04a63c48c1081ef048c0578c11000e306c0248c09016603dc0948c270c322e1c60b82e30af103de06e8123015e30440078c23000e306c0248c09021e02c40778367183e30540cc82e505be056c6138c130e8e186407b4129824602bc6088049181202cc08782f105d6305c60981e3068e413a091c0af1822003c611800718360334298812901de0d9c03d8c1f182a03740cc82e505be17046138c130c321cdc5b081228253001c60d8049181214c40578c11001e308c01e8c0b021e0094015812903ae078c0a88c0d182e06143738b1902ae309c60e861907aa057c5718c1f10821f047ac8baa82bf032406e8f47076206944334129815e30440038c1b02ea305c09482e305e230543c48c26825304a4090815f184d04a60248c09015e3044094834302ea305c0038c1b0a72308401e8c0b00ca02cc066900b1f8e094c0ce8c15078a38341de8c1306f63fec152830a833b09cc0f4412980923024059810f025105d60248c09015e3044059810f068e04a60948175184e04847dc417580923024059810f1f72057e0038c1b015e304430c8697001e308c01e8c0b0066020c042895318263074264859509021a1431f4129815e30440078c23007a302c0038c1b006603740948083010a304c60e82eb0b2a120461386850f0104a60248129181102be057800f18460b9c60982ef184e020c05982e1182a0d9c0248c0900ca0bb460b81e30e661f4c09180dd021e033439e8d62824700f46058007183616142ca86c5183902be0078c23007a302c093812500923024059810f006201ec09180af184e02e4090826b06863f440f181d2815f048c057800718360124604810f0062057c58c84490596183c21587c11eb210541314123815e003c611807b007a302c093812500923024059810f0062048c58c8185181a075c0af8c270172048414d826a82bf00f46058127000e306c019801d004a00ac018826304ca20643138c25174a00a460a412380923024298800f184601ec059810f0062048c39681e3182e00c47d4415789922862091c00f184600f460580cd010a307405bc4c90b2a1702057c00f184601ec01e8c0b00923024059810f004a00ac01880cd183e2b8c2618c0d01be075c0828b19015e14c42e08595183a021439640af801e308c01e8c0b000e306c0248c090166043c6b1811d010a110c60e8c190b2a3caa03dc0250056033407080ef01be130c60f400f8062003c608807b05da14440078c1100f60bb40248c0903ca001c60d853d007a302c09381250166043c0578fd1010602146098c1d071a223c34286d0815f00c405b860f04c901ee60b80071836043c0248c0900f628e43a487c51f5e))) (q (q (ReplayFast.packedGroup 6 0x9c03180dd0952133426384cf1846307461380a903ce079460440a981061cc4808835f054a0c32044c011163209bc60780b7182901b660a8f2f004d015e24a84f0804f009c05784f2804f02bc60d800b019a307c0138c1d00ae304c045903d206e304405d806d1812004458c8089106e0b641e28c168113075c0f180a880af306c00580111632307c0138c1d20561f0c38680ef024a015c60882d30e6e047c41b834304b6302202bc125050a306c00580111632307c0138c1d20561ef43e580af00923094066806f00ae0b8447280b5206e1a1c6fd8c2701120b5c33886c5181620dc0ca88e6824b0a140138c1d1836004458c8c1f089202bc0248c25019a04946088057016a40dc343891d184d04960058011163240ac3de8fc7043e0b4c41b8563184e1e7c1af82e3202d009e60d8c1f095a004458c844901de02bc0058063000e033404690371822009c05d8c13061e158c1718c27182e1e7c4a88fbd1fae10ac2e9853106860d1c41c40bb85be0c3a013c0af019a023481b8c11183612b4077800b00222c6403180bb184e0b9406f802700da302408f8c130d060a8c1d68287182d047e2568011163203bc03183c5182e1e7c1a380eb92a23f5c39b40bb895a004458c844901de002c03182db04de303c1e583c5181a305c0ec80b718261eac4a88fbd10c102de16f83b4815f306c06e830d095203740088b1900c6001c06682a5061e0aec1608c13181e020c10e826f18223cec1e28c0d03a2305c07581d900f60b54398886d1fd6404409a828b02a102a605b8c16801702bc608800b0ac6309c30c8c1b01523cbc60f40a9801602bc6088011163202a416f8309057202ea054c049184a002c2b18c27015e304430c8c1b0c1e372c60e80111632304c0208c191e62037418740418ce2134c25b804108aa222405485f10ccd002e005874319920c32005c049015e30441828125183e30940088b1900c6047c60d84ad0016308c1378c0f0572304c04182d307161bb208fc60f019a047c2668931099e309a08fc071023e037a092c60f019a0094613861918361304423811f805e10d2057c60f00920cfc61240498092183c08f404980222c64024806f0ddd012601180111632001c066804904ee09f46088c0f206e3e3c112835d1f5612a41aa80af0fca306409287251835049626686f08093008c06682e50092037a08fc011163209dc13e8c1116da303a024c0cd0046012460f80111632132c60e84cf183640ac3e2871d09a2308c23080ef023e304403c80111632001c0028041007e30646078f8f044a1f941a183610435047e0088277163102de1e48c0c802304a43078011016e055c60a40b7824a0046094860f023e306c05b8c27002230940118185181a01ac00380c90206041460a8c1f095a111c0ad8c1104f6303c02886bb044a0d54597803701721f941e783e7183210a460e8fbd0d71056e0088c250196032401181c2825300446128023025230440ad80c90196070a0adc11f183600446128129182218540ab82751829055e08f8c1b016e309c0088c2500460614606806b019a01241728157061e307c06f8c1d077e03bc256844709a20f54611842903b617245bf87c0825302dc61382ef0be62d5c00f8c0f1e7a004461281030f9102de0088c25016e183c30986111822306c0ad8c0f16ae0324094415b8022309405b86111836184c608860f02b603242d4826482b7004461280b70c1e184460d8613182204a679e8e5510ed02de05b8c1f0022309408f8c1b0f3630642208189184204147db859d03e2308c29a81770aba2a9c37b8aa4816f246c0948953023e306c0088c25088e1abc07784bb00d2008c0c28c0d10f21f8c3f38fbd085210ac1ea85310a6a307461180b7099207dc3994129823e306c00886970c7a00446128029182a040c2d5411f8022309408f80cb0982131c60f8c1d025230540ad8f3f02fa306425383d70dee16742298a9482b7047c0088c2502da39546084129823e032c092c01102ce309208fc011184a008c0358007023e305413a827b1822303c0288225006e0f8c1f28aeb067a1b4208fc011184a008c066810304e102c609281aa802302c460f81771812056c6138011183618a41808dcb006a07ec60e89ff18463044358891a8023047c60a892702ee30240588c1f030a3034077891b095a075c222853902520044404415b823e305449380b1183e03bc0c28c0d02ee30240eb806509621adc0ad8c1b0312308443c8539110904a6222812882b702c460f84b10d2e047c60a892701de061460681771812075c0ac8c1102b6020c0428081182630746058f511b9614c43078b87182e0b14374415b82be02c460f80ef096205dc6048065023e30544938185181a075c399880f02b2304435b85c909d2120c0ad8c1d1ea21b2479a415b823e30540588c1f02ee30240c28c0d0e02246a0acc62d1572395427a83e50a1a10e208fc4d702b2047c61341598162307c0c28c0d019a1dfc0ab8c1b02f2307208fc1c71832040c26b8f3d0312056c010811f02b2306a08fc0b1183e30842288531096203bc0c28c0d02ee30240eb841702f20f44103811f0ab9056e0e38c1902ee30240c48c2102b614e429b8c1b02bf058c611415b8162307c6108451030a30342e78aa2823f307426481f68163056c08f8025184e05dc0828f3d0042) (ReplayFast.packedGroup 6 0x147dc8d6304b214c44208bf71835004e0078c090016041c60681d7010602044648022800f002c07080cb00222c6442280791832117c224860900be308460d90810afa2fda001c00f1812002c07080cb00222c640318c1703c6001c60a810b183e000c608834704ee09bc6128013181d000e0038c150006305c013c01116323e3c607803f0016003c604810b183e078c07080631fd62b941178c1312a21c6441940078006004458c827904e6001c6078225182100360648262800f002c0648011163209cc1318c108007305c00580c500222c640038027182200bc041808518263074116800318322a6c6078bd1000e020c609822d010a307400580c51536303c0088b1900522f12001c02f001a000c1a1800f1812078c00580e100222c6401c8c150216307c22a8b7100f100e601780811816021460e8083182600341a1800f1812078c00580111632001c0668039029630341e08fb51fee1d1c0da87af016100e61a1800f18122c7c0088b1908aa002c06587df04fe30945df862b0c4e0d5461386d1150a165c2418862805f0d0c0078c0903c6002c07080c900222c6403188171f7e1d747de8faf007200a40178c15183209fc13c8c25181e32c45ab8c1b0c1e049a01cc00f1812078c00580e100222c640318007019a307c0a5810b181a30547d283c10ed2302c4b58870805f004458c800b018a030c0038029182a0d5418182250fc900a600880151631009e1a1800f1812305c0f1800b01c2032c0088b1900c609bc13b8273181e309460a810b183e004e01188171f7e3ee438a8fd7000a004c422807904ba3064224860f1e62306a011c00b0216307c0078c0901c2004458c8083001a304c7da84651eb2306438d8844801f008c0b2800f00523042007c00b001e041c6068023005e306c2aa8c2303b6042c60f84af0a9a30842e780111632117c01380e100c628c448a897a805f009c3dd800b001e042c60f80230a6203840088b19089212b43d08a3d0856309c60e860f0e76304c169825b023900a601387bb0016003c0858c1f004614c406480111632043c3078c870aa6306c4458112804f003c0118027182200a461085491f163fac013880a8053002c0088b19001e009c60887150216307c07080c50186001c22f80f7108a303c60c8f8f044a0d843f240278ff21c54005800f020e30340858c1f004614c40708011163209dc1378c25181e05ec610845f0b9e334c42285770072306428a84650c12304c84082d3183612b408e816b0f3d003e0088b19182a24ac0118165182a002c0648011001e2c62011c007019a05a44058023004e3052011c007019a05a42a3800b020e30340858c1f0046306c00380cd02d205841a180e100222c6403181d9005230441378c0f005e183c30c8615184e30940208c190f66211460e87190e7613aa020c6090ccd00be00580e100222c641378c0f020e30340ec80630e4a09dc60c8c2508ca03ac6094029800e03341ae8168804705ec00380cd02d2002c0088b190046307c085893f1829008e00380cd02d2002c0658011163200a46138023182a00541ab8c11065a18a40f540298052008c60a402980222c64610845f000e03340b4800b01c2032c06280c3020e0d5c4ba832d009e1c542738037007201e2011c01109a6002c17981730219002e00580231822009e00883aa8047002c0088b1900460b241778c27004e307c25886b7005e306c13c8c0f057e00a4307869e8053004458c800b06ce008c16482ef184e0b9c6098027183e00bc60d8279181e00a461284b1010603cc371866a805f009c60f802305ce304c1778c2701ba004458c802f14f618b460c8dcb00823072017c00b0022057458c40278016004458c815d004e306c316904901360f9427a850c804f004458c8027001600bc41f8302805f004458c802700460bbc61382e718260bb460b800b00f6303413c8c0f030e0352013c02305de309c1738c1301060bb460b82c901ba033c037800b04be00bc60e805718320f44013402f984e304c04183d5004f183c25d836700222c64031800704f2303c0128c19088613942148c211f7a05ec7df81e31811009602f860913961f92011c06f00160d9c0088b1900c603340138c1f1f6630740428023183612cc1ea827f04f230940128c0f184e2d5c7d586bb06ba0d54168860f0c4e305c60486d103c63efc7de8429085a113422185311842306437189188047009c60f806f019a130406f802f00463094316809a804f002c0088b1902ba002c0088b19004e306c25680490c1e18ac61382d10d6e09e460782bf0d3d012600580110fc22c62013c62d022a18b406684cf1871002e0088b19182a0124612802700da307c0058c1105c218b4091400b80da307c60a802700e20334054800b096212ac6138c1d05ca023406f400b815e02a40448c1305a6020c0088b1900da307c0778c15004e01c40058063019a3efc7eb8737068602d461382e50ac6037c09783c5186102d660a800b0112304c169806d183e03bc0088b1900c602bc0418fbf1fae1cdc1a18733101e02a40138071000e033405a8c1d011a037c1718c17068e30240b4817b0a62155461085b1184502d660a800b0112304c169806d183e03bc0088b1900c602bc04187330f620db2057cc1520fe1e7a054c0891826087c1698011163201b460f80ef182a)) (q (ReplayFast.packedGroup 6 0xd6616c8b86853730c414d42ef81b60bba1abc6d107be14944b441dd8dbe07721aac3ad05950d3e379834a85bb1bcc16e434b8dea28721a2c6d306890d2636185fc868b1b5436b8a40868704c4290407d80fa20945ec845317d10cb6144809318f907ee37981fb0dea196c196433f9652103219ec20f03a10cb63308aac86430364063830c861304cc10b41dd8aea077209cc5e502710c0e06580db042d0bbe6c38b5d07450bae37a81c884ef01640e8411784ee14ac2948401022d09de2838277022e101c29742e98bda1b2c2f581170a550b9e646852a85bb1bd44cf42d385a63f9216bc6ab0d52037a0cec6f30339065e599819685ab16dc37642d383261cd2165c8e90dd50b1613b852a857f03247a041c599be0eb461881c5039a067c14842bd8b7a037a0e2c3ad05860af466f81c50729059e1e4816685730ebc2da828e85672ca420742b18d463c9a155cce700ad046e0f984088033006408d41978032065a0b6c01902d9044e00c811280b7006402d41678032059a08bc019022d070600c81c0804b006401242a980321af2151c0191a310a7600c8c58853700645ad42918032273a147c019120d0a3600c895e834700640d1420f8032083a145c01917a50a1e00c8c4284fb00641ce427b80321e1206fc01901bd00de00c803684ef006478d427580323c72138c3bb11761bb20bdc17b0abd09ae3f583f083a70e6c1c140ad83a60ddc05641d383a6298c37e8aac83a71be40e9426588d20fe427d82650c821b942b080610fde1fa44158f79082615cc2c5426588d20fe42fb85731289074e37d8a60815b074c0fd8ab680ab02b449980550a590986121864284bf2a841908ab284bb0ee435386ea84b71b3c2ad4253974e2e4c1368bc6849b33f459d826f19dd092604982b6803317345078018845b1924683422584de355210ec5e91069086e13c8ba8840f0a641cb42058a0a3c7a0fdc6f5155907de28087a2822b04546008a151e05029e36686cf0c76179c05341f185d2048a08ac70f022a2fba0f5c6f914bd07a63718e348237046c292805a83cf40941a841c993b226ba0ddc1c9055506de0db81bb037233a20dbc003036e317a0e4c1c9037a06dc61d41e183c2195c29f8661156107860f08c6d156d0786329853e83bf131c5cb8f5083bb2c3446d8ada83b712c425e84b71e15075602983d91e7a032c0c08189086635e458e41d38de6332a0e1c4410e5506c677e8f07087a3c420d5c1d703c637f20d4c5910992218a0cec6f516010656088819481c719c4071419985f20bfc4f341979e3614b20cac1e308d905e64cb86f9132505d610f82d3051905b604587da82d738a463382a91c6504e609c8f4a801b003479e41678dd61dcc37641638482194c03d41618a0615f4294415f94de1be4538415d8df6296a0adc6fb1439055e0c58f3d0206041476541558df6267a0a8c3d9029b048421a41138a06002c2be8113022e0f64294414b803631220a1c087058d04e642a8ccc826b0f6408941298ec23ebc0794127862e0052092c50b0b6e0c64394896f0846157c4b186a311bd048e367867c824316f40cb411f8dea1bcc576411d8df22b3208bc139028200da07bc1d501ed02ae2f480aa822b111c3d440e3890a28fa01dc0e30075044e2be83fc821f03fc250410b87720aca035c06b13ad041e2dd88b480b7016c7c440f781ca0812079c1dd188d03be02c83db0936103a009c01311361134222843f17b9004e00980ef08b211445f440ef9dd6117c5ec401380263bb2075c2ed04d103560a1800a811315ec04440cd943603344b940d38d9e233c2c98f66819b0ddc1248a1a818b1e0c15b40bf84c208da05dcb69022e14aa05bc5d90c35004e0098f00816b08ec11e8a2081571a8c343868d0155013e673804e8163192c34c40af853208da054c3ad10b502961208949069d023630286668113140c6bc852900ba103c1ec816f0ab502162fc8a9f07ea2aea03dc31708f901e63158ac280e31aa4374406f8c8a23f2036c1ab036207d42cc4057809e10ca024c2ed20b1010601a8a0d0d1e104201fc131112100f680f86ec807300e401e8b7904de378a01ec27904da2dda01ccdd516ea09cc6e9402f871a0ac2014c6e31de9009e1fc8a26804723442fd401584822422009c89b08aa2faa008c46908ee0522007c10b1e89002e2be8d7880131a2c3498132800f03fc052400586f21b8c0c540038006004458c800518220b3416c82d304de305460b8c13181e0f144b84005800602fc00580c300222c640668005182e0b3c5d78c15183e00540134005800602fc0034003801230540088b1904e630440048c150006004458c80050605002600180091836002c06580c9018603340858849183e309c255800f183a30441f081c302a9003e0048c1b00222c6425784b11846309c31a81208013004425684bb0972307c613803d18450016112800b0192004458c8265000a305413f8c25196218ac0698c1a800b002c06480cd0216212460f8c27095a18d460d400380060014608800786b2003c604800b01c203240088b1904c609a47c88c0f04f209f460a8c250216041c3168c1f181a306c0a6834a800b000c0078c090016038406580c90186004458c806304e6070c1378c15184a303c0858107078a307c60681d70026205c7df87151f7a21140038c190012) (q (ReplayFast.packedGroup 6 0x291c02b430d861a0d8453a40498dd60124374436381ba40c219ec01d07850c6620b8e2e861b0bfc1b1430781d62b0c37542f185f23e1a16ec3d50dd106de0db8d9b036e30b466a429d93320ff44cf4299843a1a2c64c88f5085e2ad2147c8210bfd09ae0f0866d1c71097e32c80ac83a706340e9421399ba28a20fdc6fb13b907c611e846c83bb1bf40e441cd89da102c2c1825f0ad63bd40d8c3bf161a0e2455b41a3912a39320bdc29513f505b606e82f11151050e045814282cf014c20840718b7201c202dc05b025f00d447b411983460a6414d40fd81fa195405640fd8dbe102407e869302320d3c37986f519ca0e144ee411981fa1a2c1d440fd8be21b7c20480fc806700cc0d641078dea10a207ec1fb009a0d3c16e824681570cac05540d387f2147a026c04d09ed02fe2c28f34816f192405b40af87520e0a055c5ef015d02762f680be80df2ee419e404d86d602ac1e280ab01fa1b9c1d6804d023e07ec03786df0812064408386a30d520a3c069809d02f609aa083c0ab01fa1b9c08f81fb00de013436f840903220eb4083809d053a13141d984cf0cca046413583d302ee06242ae41078cca1b9c1d8868d0d5a132c26284cf12de0f4c0c481b081fb07ec037804d01560eb418c81070c2e0b0c07e4107823e07ec037804d01560eb418c83b3020e04661e38961027e3e1405088b9120200cc207852c820f02ac36f811f03f601bc0268319081206441d6809d051e1ba42de826a813b084c04e80fd839a074408c88b881a702744b040ab809a047c0fd806f046a0c1c18280ab0dda03f40fd826b025e0af2055c11f03f601bc0268235060e0c1405586eb01a630c408386ed0d52059c15e85c1033e3e14135410783f601bc0268235060a02ac16540d381a623a437686a90b7604bc15440d381a6069c6a2810702da0e5207ec2c312c102ae346804d823e1a54055811f03f601bc36f86a50d46199456180fd03e20f141b48213009903f605586a315861a9c0fd806f046a0c3407e89610dbe047c3328409069e077412086f30dea3394711834b84b22c120eec6f3160229344f0834b15bd02ae08f86950dbe047c0fd806f06321bac1b683ad076207742f480ab0c72327c23c41dd8422199407581dc86db1bac64c80eb0dbe047c33281fb00de08440eec3c503b90c6608f81fb00de1b7c37583ad06321024108837d04d71b7c37986bf15a209aa0bdc4d90a160db446f817a86fb1414220898080df0dac03742dd8de61bd467289f70d1a2c22037c06f08de1b7c204868d19ca0d3c4fb83a880df0dac237837d0dbe0904037839b075a1bcc37a82dd19ca2b1452d89dd08ba01ec7ee856107d20fe40c989211b9a2bda037c2410de61bd467289f7062a0ea4037885b160911be08f819c88db09044d8446591a223ea1fac3f501591106594813b081d10963cd8277830214ba0eec369009b01340c081d0827704ec13b411f823e13da092c255082e2e3a05fc327017d047e1b58ce5024a07742128f83023d10961be81fb0d22117422041dd8d221bcc1be81fb084a077422e44418de610921a5c57108b9049609286df12421bcc092844103f60d2c46d8464824b1a4409240c5818a1e4222ec6d711e2253a1bec6f508821aca092c37d088207ec37a86f305ba1afc6728aad158a28744ee8093129e0c543c8879511021f6442e8aed0dc2049457b846d08ba1242236c4690d120ea2232cce51aae215c16e878d0dbe2afc490445d88a2123a092c12508a716dc467411f8dea1bcc08f856d15590df61be84418dbe102221dc68b0bd206a4368442d8116021c06180cf114106c62058669036202b20d4cc99035223d21d2c3a5015910ae0638bd682eb3f240ba44298de62b1220bc2551b3a2e8a0ccc199151e066420b44278d4e1a9406f44258dea2772211c3b1130d02ae2f486a3015618e220bc2fd138509ae37a8921160209ac5624415960e1be458a41eb83d62972206c40d14861b64527440d8db61b74579440986e22432203c9a90df2268208ec11d158d10060b48bb10b950f564c586ac84bf0f5412f43ff8df61bf44cf43f187e21bec37e8b0087fb138c26f899a87e329f437c8a8687b7311463d8002849f3c9c12786ea87af1bac82c86e88607127c34a42ef860623520e1c47f15a60bbc3ee41b1836225f41eb8ef7088a3bba0d8c1b103863bd42238eec87af114421f8f0287ab0f5457083f307ee2b2a1eac3f507ee2af21dfcf17077d02ce37c8af8801f003c05986e887a7102c03e42e185c2321a1e8c26f1d090f3e444888d1a3d0f2659b826d16710f0e0198410877f2adc54c84e1155d0eee37c8a528437086c6968b9504e638d210dce5f043638821dacb951c96112472243ab80ba104209ec60902790ea637986f5161104f609e841080fb01f405643a58866004a1d1c9e70df2277a08acb91173219c45c4407d80fa04521cecbb317ca19c45ed4399899a2fda1c6c40509d90e2e70e874b0dd10e2626e8acc87072c5c37c8b0a86ff2e143718b8283bb236c0ee8a9e86fb1b7c1bc436d89b2237c2ab4367848224e21b1c2f913a50d8617e89ba86bb090411e89aa857b16fc15e435b813a037a15cc43707c614a209cc5e3027107c61d682b882a30544235418f871207c20a2c50702890206040818e82170e3459a40d981b2042a020c01f0081) (ReplayFast.packedGroup 6 0x1d8404a82f70405079e0eb85c9082d06be04081b914a62bd44f38b1704b2253c0f385dd0f221e2c414894d0a761882038caff04b22912019c42300e2037a00ec1af035a0074019429182660e0c15080c916f5070e324892c837f08ec83e407f855e01fa0dbc2e5012106461ec8c5c826b013c21a404d826a01320b2c9a7132227dc4c641358d261a44044405f960a0964524404d9f06017c0268113919e0eb42db85bf0b7a30c406c8291037e0af2026c04d06f1017e2be8693055e0134281869105ce0acc2944033853600cc1ca404d82c21a4c0268ca50296044a026c04d186e05942be8138809b058402683270652017c09a803680bf1a44349814a809b064419483250d1a140c348869300ba017c02c831f0af60ccc0e881c3009a01b40d881b7080d0c7e28182e683230c9c08983b3063e0f2c0c841f183e227821e2cfe302b90f0e1378e3e82f705ec09943a58a5e014c16241ef83de0f0a1c9cbff1d0e09cc76641a38b8a068a1c7c0c9201d0e1e232893a869f142c78f43458c0e199a0efc50b03be11e42ae42fb89da102c77a423d85f608f450842fb84820bea199c49f09d900ae0158b3285f708ec4e842f5855e091a172cfe502b90b4e4d182ff1329093612683c904f209cc67642bb8c52030437442b5851e26f2154c2e519910a661318c83130d0a3e17f82f913b90a1637e8a8884e31bf4524412182422d7a122c37716dd00ae018802b022e0cf200dc02d00360912135c5d906ce090432488d684c304c40fcc241051d04a637c841082470c54130411d83b204a2045c08b0245041e083811c83eb0d1420641b9869e28a20d4c1f907f9067e0c48424827b017c09e415b826213ec0c982d31402227a0a4c6630ded02463598a1f02b60ddc4f7408187461be45258213051a105408581eb041e02bc64c83a30b46042c0f58213121a052437c897914a608ec4a787910f161e4c3c1882b0f3a20540cf86970d461b9c057838702da0a24360818d05e60bd417d82b50cee17842ef823508ce26a404881930372020457e859f095616dc282856b0ba9067e37c8a530746084c4a7878b0f3a042c0f583170dd60e6c1c08c93162e0a1434581a919420a620a4c3a3021607ac1098409121a2c3417e823b02da02bc34486a3048e1bac1e2826a821724342118213075a233c37586a90d4602bc0858b0d029226840cf83a306d6292c4a780c50f22024c40f8ac70d6a1a3c581419f921a233c1d686eb0d5230c40cf81f505ae0a440dfc21519bd067e48683ad0dd61a8c6188395033e0b5c10a89c8833f24341d68cc705760f320a4c0af121a0eb437586970b4630c409982a9033e16fc2dd8693072a2bbc57c811d050a31040a4410b921a0eb437586a30d5230c446784230df206fc58985e3074a0ccc1898391072609c408582a9071d0e9610983a504760e8a1d2c6f9037e1a4458943338df206fc589890d075a1bac35188cf04260ccc3c88783074a1a44085438f84720e3a085c133021623121d2c6f9037e2c4c48683ad0dd61a8c61888cf072a07d416b8691074604cc4d4868f023a085412482f3079906fe37c890d075a1bac35180af0d521a5c61888cf0846084c2f885db0876279c1d2824106660a5c3c8879310561d6c2098675050a0e540c681f505520a4434989a919be04740fe8489037d0e9648683a5042510ee48683ad0dd61a8c05785db0be21be434b88cf04260a9412188c5031a10ec22083a5862a0dac1d244418b460ccc3c8878b10563de438386750b1a0a1457e8dfb0b6e294c36e8af4887717c436381e112790c6e18d88f307010cde32982410bfe234419b442f8dc634ba215c6e3179505760ae8a5d0de6296a0aec37702ba29521bcc40906f1084e204821288532ca462e44178a7a0efa1aec0d7039208041ae43bb8dea0eea208c41112410a6610e82991ea223d2208c58f06ee29ba1fec55116d108f611e89ac86c338bc29c8d4e85d70bac1b043f79d123c5430c8f0287ab3a2c30a8f0487a71614240412981e2414207bc12901ed0f0e26880de807711345db803a80b7034402d43bf837a1fdc4f543b98dc63af21dac8a51451048e1458122818b0bf44a7823b01890e9e1fb80ac844b089410d408381063ac21d2ca5301fa29321b0c361144609044d94321864222ca1b0ca2313c5079e18a825903ce253a184c25905d90bc634682ca85db253c17c87ec855f0dd4204428d8c960bf412c87ed129d083e17e816d84760aba012c0250a0e140c28286cb03da29941b783bd05da05b2012c36f0049033617883c2804b0ecc1df83750b02141c28185050d9e1b2c0f686e514ca19040c283b9015a0d841d383090d2e1aa414686a3041e0e9410283e907a61a4c1cb8025050a0ed41f88475048203321e9c0ad048e0ed40eec1dd06b90ed61da8cad08be11145c7430983da299431f86e915ca3e4421582c708760c221e1ca8705fa26fa1dfc58107510ece47c8bcc86bb0d744f8823b137d0ea633186e4871301e40244385950e268c1008b00870704cc14f43198a9e3d5a155c2ab086502c605888111199095632485d90c3908ae2a7822a804b052c5998ca5004908961128255063209b420b853916990c665c785391695095612a827904e634420f6c1ed03de1bb2112c3190a72353c1128b5086fb0b04185436d93120bfc4c143618c52))))) (q (q (q (ReplayFast.packedGroup 6 0x20143ff843b0f1e1fd43d288130dba1c9c1d0839f197617542a08221025a07fc11f80ad083a0e0a02ac21300aa1a440a7810707ea1a440a7868d015e00cc18b82970482053a02ac055020e101c04983a280ab0c7c02a8141000602a427681b10912060c65541418746041c1098033025610ac1f481b109261f5c3c787be80db01b405940d98a4e02ba054c45101b21a4401982af012202a4057814f022b194c09340d9815202bc01982af0122083c22940a98d1a00e2019c0a903d6041c48682af007206e422c823b01b20dac21d894f0f221e0c124803308b9036617980d9033102a634681eb121a0364182810b06a900ce054803302650356477886a81a70b94703408186fe2e041d68b7c803b00740548132809b090c1fc833910421e4c3f880d2803b24345fc80390876002c487821308ee114400e81c5068100e65fc8080803b11fc467400b807200740f080d5001604ac00e816107d200e4236804d029e04541098465074504e662e8528817f2d0c69784631a65022e5a18d33040e349200ec00b0d1e00e4486816f0afa04e461b816f007215f454e825b0a060584201890502820dc47c1804d08fe108c4998689017e02bc045801d089a101c23483a3065a07aa08ac14f0746084c121811506721be418a844e822b053c1b281b9126a10ea01cc03913f9022610a8b8a80730504281892f06ea0ffc2bd8377009a1b940d6816f02fe060418586670ab618b43148f550dd600e41ae857b04360ffc58d80890d160c0c2528499031e05ac08a8b931c3e09cc7194115842a173c08a89da82d70a9c10a816a87ff15ec1d485030af62c6c005840302de24120bcc3ff02f1126e31486ea88db0dbc5fc4467921a1a241ad40a98d1202a216bc69705ae109c20a8647015d1136236845f08ce083c22643bb8a9e151400940a9921a084c019836b0266053c24d83bb04d602a224dc03306d6020422840a9815210521adc1b103c20d6a1f6c0330d1604ca1adc3710cda13b417582471c9d07162438920806712740194087810e0d6a019c90d0d2600cc47781c481d31be423840e781d2039c689432587da0c9438f441b863e14aa056c41b0159107620e80ac883f107c0564419883202b21f5c3eb015910f621e80ac888f111c056449589aa02b2221c4430159115622a80ac80eb01d4056407780ee02b2230c4610159112e22580ac8923193c056445b88b602b21f6c3ed0159123e27180ac887f10fc056445788ae02b2231c463015912262b480ac890f15bc05641b38b0a06ca059c59f016506860d080b287cf16e405943dd8b2a02ca0d3c1a701650c6628580b283fb13bc18c41df87ce077a0d1c1fd03450efe07283be87571b6c7be432187ba0eaa03fc06500fd07ce0f9832080b721a402d44858dc63822240c6fd05410c6e1218fe30f221e2c415879d062e0c6a23fc5b7016511064fb8fe30881108621080ac88fb137405641a5834a02ca0e6c1cd15b9053e0e6814e824707340914407839a101a19fc1cd067d02060e68080821707340854213839a084a1dac1cd076910560e6841488f307343b243a3839a0e8a1b2c1cd06c911de0e688a4836307340d84199839a066223ac1cd12fd11ce0e6897888e3073457a446f839a2bba236c1cd138d119e0e68a0688bf0734566445d839a26a222cc1cd13cd114e0e689de88a30734586444f839a292a226c1cd14b111260e689b8888b073452f4441839a28aa21dc1cd14a50c7e28280b281e303c418f442d85f228ba215cd8701650346068842c884b16640594417882e2e2c123837503c219b45e54417815a419c0c0818902ee061417a8c6319de38d46a78dd5079604442b28d908827197c05643f387e602b2206c9591e110ff62b280ac832f00c40cb42bd8396063415e43f799c202ca1efc72901650eae29283aa832b12dc1a3819487ab26c409889cc8027004c056434987be3172150ca750df229ca091c12314250a6e6ef8d8d0b0e376207ec4df015902ce07e80b305422bf2059c6fb01660a6a07ec4f7016703f41bb80b30de603f2069c3f90692034a07ec37701fa2bf21e6c13114690f2e4f5883d012d0f1e22880ac875b1114056432b8ba21042172c44d01590b5622c80ac842b117c056420d889202b2103c44f0159031604980c483eb0b9404841ef8656081a0e6c0fd09ed06be37d815e81b3337c019c377041a03f415783ad198e30c410a836b01b20b54019841503ea1bac0c3817f0d2e36d40e68691035d036610a8211075a30c446786eb01b207ba091ca4315ea27540918af0841b0f1c37583c706d6083410a8875084d0ee637c81c8867f10540d884ed0cd60ee41fb411f855e0cfa07ec0fd0d1e047c07e43b383920eca0cec4c520d103f61b580fd03390f2620883c58dfa057a1dcc3d50c26184473a41e583ca0ca21d9c3c5012105d60ba8736863f0764167811d0ec60c7a0d6c2af1519007646788c5075a114c09980d90b7e06b44ab801c80ff01fc841439580fe21ca00bc07f002d0e0e03f8f9e86f301fc4b6433380fe3ee2194c07f1ac50c9603f86fe863f01fc39742f780fe205a173c0c302f90b964fc854283d7057437a81ea857b08ec457412182420e2a067c0c3019e0c3a159c3b91d7d0a861bb8a790dfa2bda14dc6f914ed080e2158bc8812b01fc0eb811113d6358c3a08faf0e42) (ReplayFast.packedGroup 6 0xf5a0b8c11302e1083e089837c840f044c1b14049822601220ffc113057d07e6132801c83d307a400e41f78226407a014c029003900f6089803c83e7044c54b41eb8a4600720f0c1131405077e536801c83b7044c45341d5822631320e9c1131c190736089898e8397044c4c941c7822629fa0e2c113110d06fe08982a082bf044c0af41b98226299a0dbc11314d506c60898a68835f044c4c141ad8226265a0d2c113042d068e0898a868343044c53e419982260c3a0cbc1130779064e08989f4831f044c540418d82262a2a0b6c113151105ae331801c82c3044c517415982260c2a0aac6e30039054608989bc81ef044c4e040e7822628b2072c113150502fe0898a568117044c4db406b82260c2c1238e3280cf00740458d330dc610bc033806b1a4a0b945a188c320ce05f40bb8ce90006031c0658cbd0a7202fc005841b0a560744284886b17f634c466a85c501ed02fe00e808b1a6610bc0358d2505ca2d0c033836f038e344c157800d1a060394037c60919a1003600e817d0192014c00682690cc61972035c06702a2022c699806707b201ac00582ba80d700740458d330c5a340c331806700d62d0c1ec895d16a901ae00e83d902fa032c7988bf70cc6002c0b34067803a022c699842f1a4210fc69282d51686056468180bf1a260b34833800301ce019c1578155030a3cf40bb8ce90192032c65e81d700d60f8c1f08d2b079e01bc69a86290d5a1a24333406f98ca12dc38f875f008a0a946378cf480d700740458d33085e348416a8b4302ee32f479e80cb018e0324061843f1a4a056468180bf1a260b34833800301ce0abc3718301086610d469a85310cc609b467a824710d2092c035822b00de1a4c0ef834f03b6279466a4155803a02fc689808b1a6610bc69082d5168610fc69281591a060144072c26d19e902fe00e81131a42022c699842f05aa2d0c8338003008e10fc69281591a06019c081818507de05dc2b18ce9004232f469a81d701ca0b6c05f830b061e0b8c68d815506c610ca0aac60f0a6210c4346869308f60d6425b8d2a817f044c0018dcb086a21541e781db12b60a947d3408b82da044c320808b02d6344c0aa81c7017e051454b840a81171904692808b089605820b5c16b1a4209fc0ea8b4282f7250c00e416d9a4205ae22d8457168605860c48d2e82b7044c1f8415582261a4418541278226049a08cc11902f5053e00e8c010dc62ff209cc31f0272106a013c113003a1a34349800b0a5614bc36785070a12329420783a500b200940e8818b004e38f45d8829304ad05162c0801c8283002c23582b8825b044c4554127835e28ea091c3ad0249046e08983c8822b0f14089c3770039042e1d381f8820f0f6c3288443122503a61d3816281b3036412f86f7144103662488413144903560488a49070e2c02062cae5004e321a058ce4f1726116c71f40af801213b2054c2fd085900ee00e824706ee0c2c092821b044a0c3411e8e3118c600ec5c540a5807a03547e0886a8143007458089dd14920ea41a582ec812726f40488a831326299c0628a2c810f00741bb84891c9611f42478a6a80ab0a6c0d1840d1ca2161c6d1404d82aa264a01cc6e5003900ce1208994804f1b3c3e38205072d0076486801d004e1a3c0858033015e0dc4013869305d6053c0f088831036210c4118795049e091c3368e2b08f2049c22083b3088a11241d788d9091e146a019c68b004d007602683710c9a1994013869305d6091c1098415029e09ac00e836b0875007620a814f0bb2009c00e869306e2002c052812b028a10dc723842106d6048a00ec213006607ac00e890d00720dac37c810b00aa113c3468415016202ba01cc0390039015604381cc8067248402a837b010e0cc420381cd036e056c3c587930f3a1fc4019846f09f215ac28e4087803a009c347868b029e02bc08a802707da057402ac6f9003b243c486802708a201541f6840903720ed41b5843b146a11c4089801c80ab1114013804d029e102434981b908b21a2c18d80ae809b1a3c013403388fe00cc1ef402781521be4013403383a61bb2013c05500660abc22f81b9121e0c5c04380af004e243404980a900aa00cc15781b9121e013410888510256021c05782bd08b1024e0268055121e00cc15781b9015211dc42840878d1a119a026c04d0d1a013401982af010e06e418b845f00aa243c0578027804e1a440a740878df202a2026c087042602a437c80a1036a00cc18b805508be11dc22c890f012602bc344804d029d024e22f80a108b2024c0198289037e1efa050c033062e243405481070df2101c1d1847508ce02bc3df816d0f221e2c179882b0f3a0e041cd86eb191e1bb459682d708fd021e07480a880ab02a400580e90016243402a836b042204fc4b085f50396028418f842b0342069409d8311046a0ec4643808716ce032c5fb80d90c16238434486030c0a00dc1488237014e1ab419f40d9921a01544b080a1027e10ac10881cb034204ec188823507620d6c043c31f0d22021c07783e70849028602a813f121a08440e585f512c202a4019837b01b21a4405082c3046a046c0cb81b281b304fc10881cb031a3ff440187d903e624040d981b113022d241f480d9020d01561098055121a140405485a500660c5c0d884890df2101c2398a17032607dc1b58801100e)) (q (ReplayFast.packedGroup 6 0x12a037c06f197e30d46c180af1ae901be032806f1cbe341463a809f1ced01be0ec82d9068e01bc64e8d2702a612541ca406f868e0b640ec843d095a02cc1bc839500de30fc1368d14803b042400e8df719d635246f584ad059e04360f18111068e0cca084c3c7075a37fc6f88de500de09b46eb407f800e03e4082808d01c2086403381071c2a351c6f48c5f1c0e04040d5811105b2010c194841900fd041e00380f9020604140778c731956322461983470782057c24380e681df001c0828067003e02340de80ef02023c040ab841d00d203c2080c3fd09121042077c043037a07640038103020a08640778483141a03ec43d811100fe3ebc1f58761023a3aca07dcd891b0210fc6be40ef83b20f2c0258d891ae6121c1e0815e818b001c01c80350192084418080c7032e00ec08280730c0a059a059cef51a463bb475a8e03192e02be034809f895a06f4078407380e63b7c774843d1db101ce0398edd087e3b5a039c3c7075a3b4a01dc0070076060420d403b813a14ac297803b03d5015614e847d091e267201dc52f0c0a032c0038105011a031c005886b01f2040c15780730076329424186930932027429581d1040a091c02a81dd0375015612380d700aa105c4cf82fd130902760c08006807709dc003c0cb018e00d4018801f000e10d401d809d013e1a2434581ef0272103c5fd80af002501b6077810100da080a04fc039000e199c04e803b000e002c06580c705ba247c598409d8072001c3338039019600d40038435013a004c09a84ec813b00c400f803b055e28340048147007218240658007011a031c0648b3108da062c13481690aa202ac16e403b807211b401d406d888608fa01dc03b0192031c0cb80070d120b2a01dc667000f023401c816b018a07cc349809d0d9e0c8c114822f01e600ec003800b0ab619740b788c1002603fc08380d70219001e01d803901e6001c376809d06460c9c36780fb018a07cc0b5808d0196031c018886b02d202cc002849700d900ee01c80f3000e1bb404e8323064e03ec0628693045e05ac06380310f7206cc1ee809f08fe05a401d409d818a1a4c01c816b05ea03143458693019203ec14f8039013a042207dc0c5000e00b4018801f038200d414582870da2002411c86ec800f001c062c03902d600d400f840f01e613b40094007807205ac0168031003e070404680c7019200d4349868b024a0abc14586d102ca03cc0048007001602ec0028321018a1a4c0b5824703e607740864007807203cc0b5808d0196031c00f865d01f6001c0094165807205ac349868b076e049606380c9032e0a7c157824701390436092821b05ca10fc5c640fb855e05ac1238641006a00c400f8147000a05a40d48319069e32641e98107009a035c37c80fb053504260b582af048e00b4018801f0382085c10882b1046d040621f82d5178503be5e08eaf05ca3ad2036c08d0062004c086865d01de04fc03640fb82ca084a040c64101020854106801c811b03ec0848101007202340b580f300261974012817f0a5503ce06580c9006a00b400f843301e60c0410886e9051607f2091c1710246086a046c1090202032c01a84350026023401c41719a1a0494172825281e718a415d86e90dd610c41a981fc81a72e040698e1480eb004c0b8852880e3019c0c182af0072190403a809101e60fa402e80710c0a0c84015811501a209f418983350f22207c519857f034104560e4806b051e095c07240f380ce060c0c08013007201c4316820f022a002c0798528841f2f74736826504e6083c759411580ea10440338183007201c40b58099874e056a03ac075013204520b8c4cd0d9e0eec02b409981321224005824e8133019c0c08183007211b41578bfd01323bd4118852500b6392c13c826f1d960b84742405b8c12016a04cc0670302060c01c83e900260264090c00b0a520504079c5070575026608a807580ce06040c1803902de11b41578515090e2ff41188ef507e606045fe8231002601d4686862d060d01d60c08bfd04623bd4009807500ee3624154815902e20a9465580990e463ebc12d830702420e2c178826b153a21640798dd084b70564320862d0582096a118c06f1c9609e41378ecb1d0a3fac436816b0cb903ae157812c80e3019c0c082af08da00e409a80eb068a190414283e900e2096c009809117fa2e9c0a08487141609644f440eb8302099c27a80eb04620d5c0094285830200e41a2808d04c901c60338181007204d415783450c8205fc23683e900260504075825b00e22ff41958b80826b1a3c33340eb977e09a407584f50722037409a407187e60e9c12d8bfd174e2e4c243823b00e21a444e2427f96b20b546c4426b8a6210e470e82071a1a0e4c16a853716b1096e16a83d104b506c60d8815e84cb2f741e18e6c83630e9c1f981b084b7393c0aa8e4a8227044c14240a9822602a212bc1131205029608980a48127044c049404d82260132127c113090100ce0898032803b121400e4081810200720bcc11302f1077608981dc8493044c1ae424582260ad2068c11301a1090e089836c8407080c00e40cf8226033a11fc2b3003908f608982d2846b044c177422b848a00720a4c14900390896246801c800b044c002422187520072012c01d0226009210bc1130711033608980cc8427044c1c242118226) (ReplayFast.packedGroup 6 0x2f82032c04f00a205540c2805902d6007c20580130c5a2f7c737806504e63ad2032c051030a007c0b5840b008e013c0aa8eff00b2004c3168e6f05b63bd4258860f05e6056479d8739054a1a3410f88df1de60d7c338805f9d261df2027c05102aa061402c816b003e102c009862d008e017c027806508aa2f245d48c0702b23cec16f82a50d1a2eec46f821f17ea038c3e8835e80cb013c028816b003e017c0aa818500b2102c009862d008e19040388ecb029e3a1478981591e76033c103827b00ee1a3438b8ee911be05cc784819504fd013e028816b003e017c02c8185078e0b545e382a91e75007e157801f00ca11b40bf869300a201640c2816b0c8201a408d806b009e0f5403389e0809f05ac1dc816b009e1be412b406b81ae090c027406980a205ac12381ff109a01640c281550c8207b40d2800304c601a4094816b048e055417e821b009e121c0e440698236093410d8519090e0352027c24702b2013c0354067821626c200fc009003e01443498065027a11b403383d902d60cf432e82af04160cbc7aa82bb0a9e00f2033c05900a20614004815502b2085c091404f811207a200fc46d00a20164004806502d61a4c157801f02aa0614009804f0862082c316849b03ee07f400080670456121c093406782b2055410d404f80a205540c2805900260abc2368009009e0aea032c6930009017e0d882ff010a2b241f98ade80b313b411a846d1f9e082c004803c80a3061c01c404b80ce012c2238461167d012e5a2820d1a51009602c8024808f18a40ce8042808b053421b402d8d52291a002c159028a00b402282250c82011c002852f0302095c0364005808a0abc016804b0d1e11b400286fb0125012e02282af039208941579091008a00b412b8047028a0abc0ac8e351c5e0eb4172806b033e2e2a023c225028a002c0a08629008e0e643744047844a051409040458df200b2017c1450186000c08b4005828a3e0418f86cf0d9604fc0ef800b08da089400280a50176002409988cb04ba18345d680df084e23bc437819b005e1a1a016c2af025a00ec0a2846d044a190401680e5149202841768315002a0e1c128805f16120fa4090821c805b01140c0846d001604ac112803b028a1bf40b08315005a011c0df402d84760cec3c8881f0c82068c00a81c31a9a06340ea83e90dd200b403a404788da05840a28221091205040b6830704b2108473b40458076002c157812d049e08ec157846d044a051429790910a56141c1f4841b0c82002c0ac85a5008a02a417c8387019a10141c68086808b38dc0f481a901820d82002c46d055e031c105885f02fa0012021c01302aa01f201dc9dd0dfa03da018c48f08fa06da016c68b09d9007e3498246803b026c63c800907ca339c286401b816a07c2006cfb700363e3444e8051000600da003c6fb038d000e23680390076001c0818105011a00d40018069003a38547038df5087e38040b38609001a376c1368de8803b01a400381050076007404e800300ce00b4021801f0192031c046817706f6038410c80ef037a00c477481571b1202f4754822703a6392c6e8877b026d00c60168007020a00ec04e800300ce06f4034804302ee040401880fb03ae04444f583bf0e82121c6514031806a0192016c0350072032c01680f3086900b60038105000603e40468c5f003a0dec01d809d00ce00c401a801f005a0a2c655810102ee30cc4f587411f4641ec6258039193610fc64a81670c1200341518237020e074c6484003800e03e401d809d02ee0abc0348047008a000c02583ad0b9e040461780910822075c57389ea80d3007401a801f005a0a2c01c80cb08660c040fe86e8808f011400380350076012c2e78101075a0f1c023806582ce1a3c50640479af634740eb83be808b01140258007020a03e408180e1043201a4039818100de10f46c18c9d1a4e0194023848b0222025c1928d9080df35fc64b8eed1d6a01940eb84ad1a46044402181bd03ce025477d80ad0dce0e0c1688efe80d301140258031018e001c00e8035003e00b41458039007603e408182af01c2032c0648167141a1824151816b0906003405582370d5a0a54099814700f201bc64e80691c8901e668a8ead191635d40de809703a61dec6df406f80de31a41368c7480df01a47298e2119ee186435b89a480d30ab4122826d0486123c1ea8d04809700e401d80070206023401a804b1c1237dc21e8e0302ce18240068ddd04da37aa025c035078e0eb46ff8df102ce18246eb800d04da3792022c08d000e00e401d8103055e012c02283c7075a37fc0068108808b00e401d800701f2040c04680e1006a38246fb8d4918c201a421e84ad059e078c70182f702ce2834304871f090601146ee404b800e040c07c8031011a041400e801f073601fc01d82af028e00e40258079087a0384059800d00dd01e66c18c9d1a4e3af403281bd078203c40d684db0395012e1e383ad0b9e07641cd82af0062007c0808091082201fc0a3804b00f2027c0068d1c80ff00d4016801f023101e620881d9015d007601c803b000e03e40818105055e023407080c7019200d40cb818104220c0403c8177018a01fc00e81d900de0f1c1d685cf0202024420880af8096027c6878cff07820d1c073409f83b20efc098887b190a3fd408e404b9af630bc65c8a0d0906))) (q (q (ReplayFast.packedGroup 5 0x158423682af08220244524868f158a0fcc03087f30f2a253c34889dc801f1a3c27686f908261a440ac82570df6008c767400b800a002c3478099001e00e42b082af0032009c0188159048e00ac01780d90036097c716803f047900c6349800a805f104c015c2af048e00e40c38e0504923902013c68f00150066005868f0006002c3498159055e00e40c4846d19a2006418383688033000c1578cd10cba002c3498159007206241b4846d0531003e0078039030e060c1fb800b0d260062007c2af08da00e40c3818307ee05ec00782ab0312010c27980ff03a1006600182af08da05ec00782ab02b2010401c8189055e00641b98368803311b41838049014e09d405c400b800600e40c38189030611b4276800b008600641fb813b023d006601c818909da060c157800502f2012c098812c801700e40c3818302f611b4157838b005a0aac5fb843300ae0fdc01a80210626002c00acae90291002e15780390ac2092c002800b02b60e9c1a1812c801713b401c8189009a015405882af025a1bf401940058236000e1128155000a060400182e70a5d00160aa802b08da199c157800501a2002c013813f02561a34000869309da01c40fa8055004600bc00c804304020d241898014805f05540c88120802b13b40aa86410032010c1f4801501fa0cdc560401584260054584400b801600ae3488004804b1be40734023806206e407e80e480330204069400f88da037406d819711dd000e0a28181074a14bc001817c801711b415780251652002c029840f005e05f2005c2af08da009459480230002002c0a280050056089410b80d108020aec174818b0c7e0064214813f06421aac017800f0332048a012c46d0016051411285290a5e048418f818100861c4405240238cce0892007c10f00ba016c00782c7028608cc01b401f88da0582009c023127100060bf805102d6007c0098ca502960554000852b004a0b12009c05102aa00040bf852e8003007c02c8051030a05ac0aa860f0816011c009862d009e0194033800100d2056479d80cf040e09ec16f82a505921a3446f805f179e2ecc1ce8175068e05cc5a9405f842a3be474d8ef1043e0d7c33884b700bd01a65e082151d65019e736821517410006027805102aa061402c816b003e102c0098047059a09cc5ee8be501ea1adc1368b8d02fe2cf40338bcf005a0002033c051030a05ac00f840b00b2013c5ee804717ca12c40b9810d16a50006028816b003e102c0c2804f00b22f74000846d146e11f4524400180a206140b5801f081601640278bdd008e2f94258815500260abc0978173086605fc5a9853100022cf408881e503fa) (ReplayFast.packedGroup 4 0x1bb41a0847e802f005c07b86f902a1005e37e81fa802711b400180050c1e04b4005864102aa0c1c009823b001a1b6c12c894f051a0bb43c8878b01ca057c0d1877110521e5c14183ab090e0e6c71086eb0c121a5c73784430c3d0036001812d0476002c0aa864102b2001430780a9003228ec5268a49090e07a4304800d1f1a01140364013802600644da40138076000c12c81590df6057c0a881c50c1e0c1c0058155036a121c2478e5f1d0a0e3c276801d0e22002473b803d032e107c7e78e6701e237aa002c005002611b411580190dfa007a009c12d0bb219241208013045a13e427e84ff04b2090432486db062a17641fd8517126a33c4653878b00c61dbc3cc882705020eac1a68351002e02dc12a80ed1f5e078c11184bb01050056333800a801f0fe44a381f9011e069c0e7400b80721584005800f002a03ac37d80030826057c37c81a1048203a41d38261063a05740e580090371006623686fb00490056236801504e2058200ac2af025a000c08d800f0132002c01c8561001e01843f9879506ce056a007c68f001d0046001811b037e064c00f83cd0359003e00c800f001605ec00d81bf036e008c2d2801500221a240c6401b8dfa006200ac4ed007206240bd82af07d2010c1c5802d086600d401080148033000c007800b0072)) (q (ReplayFast.packedGroup 3 0x190409682410bfe208c3ca878702c6003c241815f02b2091c19d81310022022c00481ae8023000c005815f05fa0adc0f48dd5090e0822007c00302b6057c0058155001e06dc07283f903c2121c17d400f8006002c320815f02b604b41d3840b004613b40148487037209040748261022a01340ae868d001e063a006c46d039900160068691000a056a006c013025a005c2368011001a073414681ac801b005c0058641025a0c2400b846d00190046001812d002e08ec08d813106761e443b8846d0016190400882f91e320032008c003025a004c00b823b023604c419d878b0f2e11b4006828d075603941cd8011090e) (q (ReplayFast.packedGroup 2 0x8aa004c00b00021bec23686410d1a1bf406a89dc8007000437e800308210006096815b001e000400580030482057c32083a704c206b4004807b017d0006001815b02be0e9c096815b001e002c32082410bfe208c3ca801500020044001824102be0d9c19d812b0262028c006401180060054000815b0016) (ReplayFast.packedGroup 1 0xabc000800b02d6001400180071609000e000800b02d6001437c81128003000c236815b074e0024096800b0c82000437e81db13ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31250 : (runProg 6 (evenMask 217) (s31250,get4 s31250 0) p31250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h92 h100 h112 h118 h120 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R Z5361 u100 100),Z774,Z774⟩,⟨Z1743,Z6876,Z1743,Z1743⟩,⟨Z2589,Z7463,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4111 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5634 u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1923,Z6981,Z1923,Z1923⟩,⟨Z2758,Z7621,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z365 71),(R Z4458 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1201 20),(R (R Z5840 u112 112) u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2095 57),Z7101,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7823,Z3318,Z3318⟩⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z4921,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6788,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2284 76),Z7273,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R Z5405 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1773,Z6897,Z1773,Z1773⟩,⟨Z2639,Z7497,Z2639,Z2639⟩⟩,⟨⟨Z290,Z4256,Z290,Z290⟩,⟨Z1074,(R Z5670 u100 100),Z1074,Z1074⟩,⟨Z1963,Z7022,Z1963,Z1963⟩,⟨(R Z2851 u63 63),Z7673,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4503 u100 100) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z6717,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7147,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z629,(R Z5040 u112 112),Z629,Z629⟩,⟨Z1565,Z6810,Z1565,Z1565⟩,⟨(R Z2347 u125 125),Z7314,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z879 20),Z5476,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1821,Z6921,Z1821,Z1821⟩,⟨Z2666,Z7544,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z4318,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u118 Z1115 118),(R Z5732 u112 112),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u71 Z2010 71),Z7050,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7718,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4602,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6742,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2210,Z7183,Z2210,Z2210⟩,Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5244 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z6831,Z1614,Z1614⟩,⟨(R Z2449 u112 112),Z7352,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z958,(R (R Z5591 u100 100) u112 112),Z958,Z958⟩,⟨Z1837,Z6942,Z1837,Z1837⟩,⟨(R u20 Z2686 20),Z7586,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z334,(R Z4396 u112 112),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z7073,Z2044,Z2044⟩,⟨(R (R Z3095 u28 28) u58 58),Z7780,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4666 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,Z6764,Z1381,Z1381⟩,⟨Z2242,Z7226,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u7 Z720 7),(R Z5300 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),Z7411,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R Z5375 u112 112),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1758,Z6884,Z1758,Z1758⟩,⟨Z2602,Z7470,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4204,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5644 u120 120),Z1032,Z1032⟩,⟨Z1931,Z6987,Z1931,Z1931⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7625,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4464,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R (R Z5847 u112 112) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z7112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z7833,Z3324,Z3324⟩⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R Z4934 u120 120),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨Z1484,Z6794,Z1484,Z1484⟩,⟨Z2313,Z7283,Z2313,Z2313⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5415 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6904,Z1788,Z1788⟩,⟨Z2645,Z7507,Z2645,Z2645⟩⟩,⟨⟨Z296,(R Z4267 u100 100),Z296,Z296⟩,⟨Z1079,(R Z5678 u100 100),Z1079,Z1079⟩,⟨Z1977,Z7026,Z1977,Z1977⟩,⟨(R u127 Z2868 127),Z7678,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z436,(R Z4526 u112 112),Z436,Z436⟩,⟨(R u121 Z1277 121),Z6723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7156,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z644,(R Z5054 u120 120),Z644,Z644⟩,⟨(R Z1579 u63 63),Z6814,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2408,Z7324,Z2408,Z2408⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R (R Z5491 u112 112) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z6926,Z1825,Z1825⟩,⟨(R u20 Z2670 20),Z7552,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4332,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5740 u120 120),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z7056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7722,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,(R Z4639 u120 120),Z493,Z493⟩,⟨Z1359,Z6749,Z1359,Z1359⟩,⟨Z2219,Z7198,Z2219,Z2219⟩,Z3430⟩,⟨⟨(R Z700 u110 110),(R Z5270 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,Z6835,Z1640,Z1640⟩,⟨Z2463,Z7378,Z2463,Z2463⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3947 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),Z5602,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z6955,Z1879,Z1879⟩,⟨(R (R Z2716 u84 84) u100 100),Z7605,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4411 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5789 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,Z7077,Z2054,Z2054⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7787,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z545,(R Z4683 u120 120),Z545,Z545⟩,⟨(R u92 Z1424 92),Z6771,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2247,Z7233,Z2247,Z2247⟩,Z3501⟩,⟨⟨(R u71 Z733 71),Z5317,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z7418,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z5384,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1762 u100 100),Z6888,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2619,Z7476,Z2619,Z2619⟩⟩,⟨⟨Z264,(R Z4227 u112 112),Z264,Z264⟩,⟨Z1049,(R Z5655 u100 100),Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z7004,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7632,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5855,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z7122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7844,Z3339,Z3339⟩⟩,⟨⟨Z605,(R Z4963 u120 120),Z605,Z605⟩,⟨(R (R Z1495 u94 94) u125 125),Z6800,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2332,Z7295,Z2332,Z2332⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5447 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,Z6911,Z1808,Z1808⟩,⟨Z2652,Z7516,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z4292,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1099 u54 54),(R (R Z5695 u100 100) u120 120),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),Z7039,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z7706,Z2885,Z2885⟩⟩,⟨⟨Z459,(R Z4562 u112 112),Z459,Z459⟩,⟨Z1288,Z6731,Z1288,Z1288⟩,⟨Z2189,Z7164,Z2189,Z2189⟩,Z3388⟩,⟨⟨Z650,(R Z5205 u120 120),Z650,Z650⟩,⟨(R u127 Z1588 127),Z6818,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z7331,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5504,Z917,Z917⟩,⟨Z1829,Z6932,Z1829,Z1829⟩,⟨Z2678,Z7561,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),(R Z4344 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5758 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z7061,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7729,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z512,(R Z4654 u112 112),Z512,Z512⟩,⟨(R Z1365 u28 28),Z6753,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,Z7209,Z2228,Z2228⟩,Z3446⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5279,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6849,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),Z7388,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z974 20),(R Z5614 u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1895,Z6965,Z1895,Z1895⟩,⟨Z2735,Z7611,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z4427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5805,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7088,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7803,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4700 u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u92 (R u76 Z1432 76) 92),Z6775,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2254,Z7242,Z2254,Z2254⟩,Z3512⟩,⟨⟨(R u71 Z742 71),Z5346,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z6868,Z1720,Z1720⟩,⟨Z2560,Z7437,Z2560,Z2560⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z5397 u112 112),Z811,Z811⟩,⟨Z1766,Z6893,Z1766,Z1766⟩,⟨Z2632,Z7490,Z2632,Z2632⟩⟩,⟨⟨Z270,(R Z4243 u120 120),Z270,Z270⟩,⟨Z1067,(R Z5661 u100 100),Z1067,Z1067⟩,⟨(R u118 Z1956 118),Z7016,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2826,Z7661,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4494 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z6713,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z7139,Z2151,Z2151⟩,Z3353⟩,⟨⟨Z621,(R (R Z4995 u100 100) u112 112),Z621,Z621⟩,⟨(R Z1499 u125 125),Z6805,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7301,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z864,(R Z5466 u112 112),Z864,Z864⟩,⟨(R Z1816 u100 100),Z6917,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2661 u123 123),Z7520,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z312 7),Z4305,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,(R Z5710 u112 112),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z7046,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z7712,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z470 76),Z4582,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6735,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z7175,Z2198,Z2198⟩,Z3413⟩,⟨⟨Z654,Z5233,Z654,Z654⟩,⟨(R u127 Z1594 127),Z6824,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2441 127),Z7345,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z5540,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1833,Z6938,Z1833,Z1833⟩,⟨(R u20 Z2682 20),Z7581,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5770 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z7067,Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z7772,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4660 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 Z1372 92),Z6759,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2238 u123 123),Z7220,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3455⟩,⟨⟨(R u7 Z713 7),(R Z5292 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7405,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4076 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z982 20),(R Z5629 u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1919,Z6974,Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z7616,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4444 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1193 20),(R Z5821 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2086 57),Z7094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7811,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4721 u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z6782,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R Z2267 u12 12),Z7259,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3522⟩,⟨⟨(R u71 Z749 71),(R Z5352 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6872,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z7454,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z5366 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,Z6877,Z1746,Z1746⟩,⟨(R u118 Z2592 118),Z7464,(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5635 u112 112) u120 120),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1924,Z6984,Z1924,Z1924⟩,⟨Z2761,Z7622,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z366 71),(R Z4459 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,(R Z5841 u112 112),Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z7102,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z7825,Z3319,Z3319⟩⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z4924,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6789,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7274,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z833,Z5406,Z833,Z833⟩,⟨Z1776,Z6898,Z1776,Z1776⟩,⟨Z2640,Z7499,Z2640,Z2640⟩⟩,⟨⟨Z293,Z4260,Z293,Z293⟩,⟨Z1075,(R (R Z5673 u100 100) u112 112),Z1075,Z1075⟩,⟨(R u118 Z1966 118),Z7023,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u127 Z2862 127),Z7674,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4504 u100 100) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z6718,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z7148,Z2164,Z2164⟩,Z3375⟩,⟨⟨Z631,(R Z5044 u120 120),Z631,Z631⟩,⟨Z1574,Z6811,Z1574,Z1574⟩,⟨Z2401,Z7316,Z2401,Z2401⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5479,Z882,Z882⟩,⟨Z1822,Z6923,Z1822,Z1822⟩,⟨Z2667,Z7547,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z318 71),Z4320,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u118 Z1118 118),(R Z5733 u112 112),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u71 Z2012 71),Z7053,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7719,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4614,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1341,Z6743,Z1341,Z1341⟩,⟨Z2212,Z7195,Z2212,Z2212⟩,Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5245,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),Z6832,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,Z7364,Z2459,Z2459⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5595 u100 100) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,Z6948,Z1838,Z1838⟩,⟨Z2694,Z7587,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),Z4400,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5783 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z7074,Z2047,Z2047⟩,⟨(R u92 Z3117 92),Z7782,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4668 u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1384,Z6766,Z1384,Z1384⟩,⟨Z2243,Z7227,Z2243,Z2243⟩,Z3472⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6861,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7412,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3753,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z785 76),Z5377,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1759 u100 100),Z6885,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u118 Z2605 118),Z7472,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z5647 u120 120),Z1044,Z1044⟩,⟨Z1937,Z6988,Z1937,Z1937⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7626,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4469 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5848 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),Z7113,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z594 76),Z4946,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,Z6795,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z7285,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z5429,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6905,Z1790,Z1790⟩,⟨Z2646,Z7510,Z2646,Z2646⟩⟩,⟨⟨Z297,Z4271,Z297,Z297⟩,⟨Z1082,(R (R Z5689 u100 100) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7027,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2869 127),Z7699,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z440,(R Z4527 u112 112),Z440,Z440⟩,⟨(R u121 Z1279 121),Z6725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7158,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z646,Z5195,Z646,Z646⟩,⟨Z1580,Z6815,Z1580,Z1580⟩,⟨Z2412,Z7326,Z2412,Z2412⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5492 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1826,Z6927,Z1826,Z1826⟩,⟨(R u20 Z2673 20),Z7557,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4334,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5741,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z7057,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z505,Z4644,Z505,Z505⟩,⟨Z1361,Z6750,Z1361,Z1361⟩,⟨Z2220,Z7202,Z2220,Z2220⟩,Z3441⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5273,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u92 Z1649 92),Z6837,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u64 Z2464 64),Z7383,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3963 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5605 u120 120),Z969,Z969⟩,⟨Z1885,Z6959,Z1885,Z1885⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7606,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4412 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5798 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z7078,Z2055,Z2055⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7798,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4688,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z6772,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2248,Z7234,Z2248,Z2248⟩,Z3503⟩,⟨⟨(R u71 Z736 71),Z5325,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,Z6865,Z1713,Z1713⟩,⟨(R u121 Z2547 121),Z7419,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,Z5388,Z798,Z798⟩,⟨Z1763,Z6889,Z1763,Z1763⟩,⟨Z2620,Z7478,Z2620,Z2620⟩⟩,⟨⟨Z267,Z4232,Z267,Z267⟩,⟨Z1051,(R (R Z5656 u100 100) u112 112),Z1051,Z1051⟩,⟨(R (R Z1950 u46 46) u54 54),Z7010,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7637,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4486 u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5860 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z7123,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7845,Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4984 u112 112),Z609,Z609⟩,⟨(R (R Z1496 u94 94) u125 125),Z6801,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2334,Z7298,Z2334,Z2334⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5452 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z6912,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,Z7517,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z4299,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5696 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2886 64),Z7707,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4564 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6732,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2193,Z7165,Z2193,Z2193⟩,Z3390⟩,⟨⟨Z651,Z5206,Z651,Z651⟩,⟨(R u127 Z1589 127),Z6821,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),Z7332,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z919 20),(R Z5506 u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1830,Z6933,Z1830,Z1830⟩,⟨(R u20 Z2679 20),Z7563,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z7062,Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7769,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4655 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 Z1368 92),Z6756,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2230,Z7210,Z2230,Z2230⟩,Z3447⟩,⟨⟨Z705,(R Z5282 u120 120),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6850,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2474 64),Z7398,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨(R u20 Z976 20),(R Z5618 u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1897,Z6966,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z7612,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5809,Z1182,Z1182⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7089,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7804,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z4711 u120 120),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u92 Z1433 92),Z6778,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2256,Z7243,Z2256,Z2256⟩,Z3517⟩,⟨⟨(R u71 Z745 71),Z5348,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z6869,Z1723,Z1723⟩,⟨Z2563,Z7438,Z2563,Z2563⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z5399 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6894,Z1767,Z1767⟩,⟨Z2635,Z7494,Z2635,Z2635⟩⟩,⟨⟨Z271,(R Z4244 u120 120),Z271,Z271⟩,⟨Z1070,(R Z5663 u100 100),Z1070,Z1070⟩,⟨Z1957,Z7017,Z1957,Z1957⟩,⟨Z2848,Z7662,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),(R Z4496 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z6714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7140,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z623,(R Z5005 u112 112),Z623,Z623⟩,⟨Z1553,Z6806,Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z7302,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z875 20),(R Z5470 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1817,Z6918,Z1817,Z1817⟩,⟨(R Z2663 u123 123),Z7532,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4307,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u118 Z1106 118),(R Z5714 u120 120),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u7 Z1996 7),Z7047,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2898 64),Z7713,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4584,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6737,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z7176,Z2204,Z2204⟩,Z3415⟩,⟨⟨Z657,Z5238,Z657,Z657⟩,⟨(R u127 Z1595 127),Z6825,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2443 127),Z7347,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,(R (R Z5569 u112 112) u120 120),Z928,Z928⟩,⟨Z1834,Z6939,Z1834,Z1834⟩,⟨Z2683,Z7582,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z331 71),Z4379,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5771 u112 112) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z7068,Z2038,Z2038⟩,⟨(R u57 Z3033 57),Z7776,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R (R Z4662 u112 112) u120 120),Z519,Z519⟩,⟨(R u92 Z1373 92),Z6760,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2239 u123 123),Z7221,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),(R Z5294 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6857,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z7406,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4094 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z983 20),Z5630,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1920,Z6975,Z1920,Z1920⟩,⟨(R u118 Z2748 118),Z7618,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1194 20),Z5833,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2089 57),Z7095,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7812,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z4722 u120 120),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1447,Z6785,Z1447,Z1447⟩,⟨Z2271,Z7265,Z2271,Z2271⟩,Z3524⟩,⟨⟨(R u71 Z751 71),(R Z5353 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,Z6873,Z1732,Z1732⟩,⟨(R Z2584 u58 58),Z7455,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R Z5370 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1755,Z6879,Z1755,Z1755⟩,⟨(R u118 Z2598 118),Z7466,(R u118 Z2598 118),(R u118 Z2598 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4191,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5636 u112 112),Z1023,Z1023⟩,⟨Z1925,Z6985,Z1925,Z1925⟩,⟨Z2764,Z7623,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),(R Z4460 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R (R Z5844 u112 112) u120 120),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z7103,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7826,Z3321,Z3321⟩⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z4930 u112 112),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6791,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z7276,Z2295,Z2295⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5409 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6899,Z1777,Z1777⟩,⟨Z2642,Z7500,Z2642,Z2642⟩⟩,⟨⟨Z294,Z4263,Z294,Z294⟩,⟨Z1076,(R Z5674 u100 100),Z1076,Z1076⟩,⟨(R u118 Z1969 118),Z7024,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2865 127),Z7675,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z6719,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z7153,Z2171,Z2171⟩,Z3376⟩,⟨⟨Z632,(R Z5048 u120 120),Z632,Z632⟩,⟨(R Z1577 u63 63),Z6812,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z7320,Z2402,Z2402⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z911 u84 84),(R Z5488 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1823,Z6924,Z1823,Z1823⟩,⟨Z2668,Z7548,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u118 Z1121 118),(R (R Z5735 u112 112) u120 120),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u71 Z2013 71),Z7054,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7720,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4616,Z484,Z484⟩,⟨Z1352,Z6746,Z1352,Z1352⟩,⟨Z2216,Z7196,Z2216,Z2216⟩,Z3427⟩,⟨⟨Z680,(R Z5261 u112 112),Z680,Z680⟩,⟨(R u92 Z1637 92),Z6833,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2461,Z7371,Z2461,Z2461⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z5596 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,Z6953,Z1844,Z1844⟩,⟨(R (R Z2714 u84 84) u120 120),Z7599,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4404,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z7075,Z2052,Z2052⟩,⟨(R (R (R Z3118 u122 122) u123 123) u128 128),Z7785,(R (R (R Z3118 u122 122) u123 123) u128 128),(R (R (R Z3118 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4676,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1393 u123 123),Z6767,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2244,Z7230,Z2244,Z2244⟩,Z3477⟩,⟨⟨(R u7 Z723 7),Z5308,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6862,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z5380,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1760 u100 100),Z6886,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2610 u122 122),Z7474,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5648,Z1046,Z1046⟩,⟨(R (R Z1945 u46 46) u54 54),Z6991,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7628,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z386,(R Z4474 u100 100),Z386,Z386⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5850 u112 112) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),Z7117,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7837,Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4949 u120 120),Z599,Z599⟩,⟨Z1487,Z6798,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z7293,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5436 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6906,Z1791,Z1791⟩,⟨Z2649,Z7514,Z2649,Z2649⟩⟩,⟨⟨Z298,(R Z4288 u112 112),Z298,Z298⟩,⟨Z1088,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z7028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u120 120),Z7701,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z446,Z4539,Z446,Z446⟩,⟨(R u121 Z1280 121),Z6726,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7162,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3385⟩,⟨⟨Z647,Z5199,Z647,Z647⟩,⟨(R u127 Z1583 127),Z6816,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2423,Z7327,Z2423,Z2423⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5496 u120 120),Z915,Z915⟩,⟨Z1827,Z6928,Z1827,Z1827⟩,⟨(R u20 Z2675 20),Z7558,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5750 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z7059,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z506,(R Z4650 u112 112),Z506,Z506⟩,⟨(R Z1363 u28 28),Z6751,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,Z7203,Z2224,Z2224⟩,Z3443⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5274 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6838,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u64 Z2471 64),Z7384,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z971 20),Z5606,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,Z6960,Z1893,Z1893⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7607,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4416,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5799 u112 112) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7082,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7799,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4698 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u92 Z1427 92),Z6773,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2250,Z7240,Z2250,Z2250⟩,Z3505⟩,⟨⟨(R u71 Z739 71),Z5338,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,Z6866,Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z7427,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),(R Z5390 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1764 u100 100),Z6890,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2623,Z7479,Z2623,Z2623⟩⟩,⟨⟨Z268,Z4236,Z268,Z268⟩,⟨Z1054,(R Z5657 u100 100),Z1054,Z1054⟩,⟨Z1951,Z7011,Z1951,Z1951⟩,⟨(R (R u118 Z2821 118) u120 120),Z7639,(R (R u118 Z2821 118) u120 120),(R (R u118 Z2821 118) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4487 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5866 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z7124,Z2136,Z2136⟩,⟨Z3351,Z7848,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4985,Z615,Z615⟩,⟨(R (R Z1497 u94 94) u125 125),Z6802,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2336,Z7299,Z2336,Z2336⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5457 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z6913,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z7518,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z4303 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5703 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z7041,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),Z7708,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4570,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6733,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z7166,Z2194,Z2194⟩,Z3394⟩,⟨⟨Z652,(R Z5219 u120 120),Z652,Z652⟩,⟨Z1591,Z6822,Z1591,Z1591⟩,⟨Z2438,Z7337,Z2438,Z2438⟩,Z3625⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z922 20),(R Z5514 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1831,Z6934,Z1831,Z1831⟩,⟨Z2680,Z7572,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),(R Z4358 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5761 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,Z7063,Z2031,Z2031⟩,⟨(R u57 Z3021 57),Z7770,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4658 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 Z1369 92),Z6757,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2233,Z7216,Z2233,Z2233⟩,Z3449⟩,⟨⟨(R u7 Z707 7),Z5283,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6851,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2476 u46 46),Z7400,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3671⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4068,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z977 20),(R Z5622 u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1899,Z6967,Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u61 61),Z7613,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1183 20),(R Z5814 u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7090,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7808,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4712 u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z6779,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2259,Z7244,Z2259,Z2259⟩,Z3519⟩,⟨⟨(R u71 Z746 71),(R Z5349 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z6870,Z1724,Z1724⟩,⟨Z2576,Z7439,Z2576,Z2576⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z5400 u112 112) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z6895,Z1770,Z1770⟩,⟨Z2637,Z7495,Z2637,Z2637⟩⟩,⟨⟨Z287,Z4247,Z287,Z287⟩,⟨Z1072,(R (R Z5665 u100 100) u112 112),Z1072,Z1072⟩,⟨(R u118 Z1960 118),Z7018,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2849 u63 63),Z7663,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4500 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z6715,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7145,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3359⟩,⟨⟨Z625,(R Z5009 u120 120),Z625,Z625⟩,⟨Z1554,Z6807,Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z7303,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z877 20),Z5471,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z6919,Z1819,Z1819⟩,⟨(R Z2664 u123 123),Z7533,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u118 Z1112 118),Z5715,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u7 Z1997 7),Z7048,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2901 u54 54),Z7714,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4594 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u92 Z1316 92),Z6740,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2207,Z7177,Z2207,Z2207⟩,Z3417⟩,⟨⟨Z663,(R Z5240 u112 112),Z663,Z663⟩,⟨Z1600,Z6826,Z1600,Z1600⟩,⟨(R u127 Z2444 127),Z7348,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5570 u112 112),Z943,Z943⟩,⟨Z1835,Z6940,Z1835,Z1835⟩,⟨(R u20 Z2684 20),Z7583,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5772 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z7069,Z2041,Z2041⟩,⟨(R u57 Z3034 57),Z7777,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4663 u112 112) u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u92 Z1375 92),Z6762,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2240 u123 123),Z7222,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3469⟩,⟨⟨(R u7 Z716 7),(R (R Z5295 u112 112) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z7407,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3679⟩⟩,⟨⟨⟨Z194,(R Z4096 u112 112),Z194,Z194⟩,⟨(R u20 Z986 20),(R Z5632 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1921,Z6976,Z1921,Z1921⟩,⟨(R u118 Z2755 118),Z7619,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4452,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1195 20),(R Z5835 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2091 57),Z7096,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7813,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4723 u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z6786,Z1461,Z1461⟩,⟨(R u76 Z2272 76),Z7267,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3525⟩,⟨⟨Z758,(R (R Z5356 u100 100) u112 112),Z758,Z758⟩,⟨Z1735,Z6874,Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z7456,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z5371,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1756,Z6880,Z1756,Z1756⟩,⟨(R u118 Z2599 118),Z7469,(R u118 Z2599 118),(R u118 Z2599 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4201,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R Z5640 u120 120),Z1028,Z1028⟩,⟨Z1928,Z6986,Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z7624,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4462,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5845 u112 112),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z7107,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z7828,Z3323,Z3323⟩⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z4931,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6793,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z7278,Z2310,Z2310⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5413,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6900,Z1787,Z1787⟩,⟨Z2643,Z7506,Z2643,Z2643⟩⟩,⟨⟨Z295,(R Z4266 u100 100),Z295,Z295⟩,⟨Z1077,(R Z5675 u100 100),Z1077,Z1077⟩,⟨(R Z1972 u110 110),Z7025,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 Z2866 127),Z7676,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4508 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z6720,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z7154,Z2177,Z2177⟩,Z3378⟩,⟨⟨Z635,(R Z5051 u120 120),Z635,Z635⟩,⟨(R Z1578 u63 63),Z6813,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2403,Z7321,Z2403,Z2403⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z912 u84 84),(R Z5490 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1824,Z6925,Z1824,Z1824⟩,⟨Z2669,Z7550,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),Z4330,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5736 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z7055,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4624 u112 112),Z491,Z491⟩,⟨Z1358,Z6748,Z1358,Z1358⟩,⟨Z2217,Z7197,Z2217,Z2217⟩,Z3428⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨(R u92 Z1638 92),Z6834,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u64 Z2462 64),Z7377,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z5601 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z6954,Z1871,Z1871⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7601,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5786 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z7076,Z2053,Z2053⟩,⟨(R u127 Z3257 127),Z7786,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z531,Z4680,Z531,Z531⟩,⟨(R u92 (R u76 Z1423 76) 92),Z6768,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2245,Z7232,Z2245,Z2245⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z5310 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6863,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7417,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R Z5383 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1761 u100 100),Z6887,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z7475,Z2613,Z2613⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1047,(R Z5650 u120 120),Z1047,Z1047⟩,⟨(R (R Z1948 u46 46) u54 54),Z7003,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7629,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z387,(R Z4478 u100 100),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5854 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2125 121),Z7121,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z7843,Z3328,Z3328⟩⟩,⟨⟨Z602,Z4953,Z602,Z602⟩,⟨Z1490,Z6799,Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z7294,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5440 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6910,Z1805,Z1805⟩,⟨Z2651,Z7515,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),Z4291,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5691 u100 100) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z7705,Z2884,Z2884⟩⟩,⟨⟨Z457,(R Z4543 u120 120),Z457,Z457⟩,⟨Z1282,Z6730,Z1282,Z1282⟩,⟨(R (R Z2188 u110 110) u122 122),Z7163,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z649,(R Z5201 u112 112),Z649,Z649⟩,⟨(R u127 Z1586 127),Z6817,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z7328,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z916 u84 84),Z5501,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1828,Z6931,Z1828,Z1828⟩,⟨(R u20 Z2676 20),Z7559,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4342 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5754 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z7060,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,(R Z4651 u112 112),Z509,Z509⟩,⟨(R Z1364 u28 28),Z6752,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,Z7204,Z2226,Z2226⟩,Z3445⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5278 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,Z6848,Z1659,Z1659⟩,⟨Z2472,Z7386,Z2472,Z2472⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),(R Z5610 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1894,Z6964,Z1894,Z1894⟩,⟨Z2719,Z7608,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4422 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5800 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7084,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7801,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z4699 u120 120),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z6774,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2253,Z7241,Z2253,Z2253⟩,Z3509⟩,⟨⟨(R u71 Z740 71),(R Z5345 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,Z6867,Z1717,Z1717⟩,⟨(R u121 Z2551 121),Z7428,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u112 112),Z5395,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,⟨Z2626,Z7481,Z2626,Z2626⟩⟩,⟨⟨Z269,Z4239,Z269,Z269⟩,⟨Z1060,(R (R Z5660 u100 100) u120 120),Z1060,Z1060⟩,⟨(R u118 Z1953 118),Z7012,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2825,Z7654,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5869 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z7127,Z2145,Z2145⟩,Z3352⟩,⟨⟨Z620,(R Z4988 u120 120),Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),Z6804,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2339,Z7300,Z2339,Z2339⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5461 u120 120),Z859,Z859⟩,⟨(R Z1815 u100 100),Z6916,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2660 u123 123),Z7519,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4304 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5705 u100 100) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z7042,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z7710,Z2888,Z2888⟩⟩,⟨⟨(R Z464 u12 12),(R Z4579 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6734,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z7174,Z2196,Z2196⟩,Z3412⟩,⟨⟨Z653,Z5222,Z653,Z653⟩,⟨(R u127 Z1592 127),Z6823,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2439 127),Z7339,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z924 20),(R Z5518 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1832,Z6937,Z1832,Z1832⟩,⟨(R u20 Z2681 20),Z7580,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z329 71),Z4364,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5766,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z7064,Z2032,Z2032⟩,⟨(R u57 Z3022 57),Z7771,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4659 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u92 Z1370 92),Z6758,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2236 u123 123),Z7219,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3454⟩,⟨⟨(R u7 Z710 7),Z5290,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1680,Z6852,Z1680,Z1680⟩,⟨Z2507,Z7404,Z2507,Z2507⟩,Z3674⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4072,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z980 20),(R Z5625 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1902,Z6971,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z7614,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z360,(R Z4442 u112 112),Z360,Z360⟩,⟨Z1184,(R (R Z5820 u112 112) u120 120),Z1184,Z1184⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7810,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z4716,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z6780,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R Z2264 u12 12),Z7247,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3521⟩,⟨⟨(R u71 Z748 71),Z5350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z6871,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z7440,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5401 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6896,Z1771,Z1771⟩,⟨Z2638,Z7496,Z2638,Z2638⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨Z1073,(R (R Z5669 u100 100) u120 120),Z1073,Z1073⟩,⟨(R u118 Z1962 118),Z7020,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2850 u63 63),Z7668,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4502 u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z6716,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7146,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z628,(R (R Z5039 u112 112) u120 120),Z628,Z628⟩,⟨Z1564,Z6809,Z1564,Z1564⟩,⟨(R (R Z2346 u110 110) u125 125),Z7307,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z878 20),(R Z5474 u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1820,Z6920,Z1820,Z1820⟩,⟨(R Z2665 u123 123),Z7541,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4316,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5718 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z7049,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7716,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4600,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u92 Z1328 92),Z6741,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2209,Z7182,Z2209,Z2209⟩,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5241,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,Z6828,Z1606,Z1606⟩,⟨(R u127 Z2446 127),Z7349,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z956,(R Z5584 u120 120),Z956,Z956⟩,⟨Z1836,Z6941,Z1836,Z1836⟩,⟨(R u20 Z2685 20),Z7584,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4394 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5776 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z7070,Z2042,Z2042⟩,⟨Z3071,Z7778,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4664 u112 112) u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1378,Z6763,Z1378,Z1378⟩,⟨(R Z2241 u123 123),Z7223,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3470⟩,⟨⟨(R u7 Z719 7),(R Z5296 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),Z7408,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4104,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),(R Z5633 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1922,Z6977,Z1922,Z1922⟩,⟨Z2757,Z7620,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),Z4456,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1200 20),(R Z5838 u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2093 57),Z7100,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z7814,Z3317,Z3317⟩⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z4724 u120 120),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨Z1464,Z6787,Z1464,Z1464⟩,⟨(R u76 Z2278 76),Z7268,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3527⟩,⟨⟨Z773,(R (R Z5360 u100 100) u120 120),Z773,Z773⟩,⟨Z1738,Z6875,Z1738,Z1738⟩,⟨(R (R Z2586 u54 54) u58 58),Z7461,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31250 ok31250)
