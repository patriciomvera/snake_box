import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22213 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372063010803357253738) (lf 155653) (lf 155653)) (node (lf 101717107859607) (lf 8781695118660283990078) (lf 101717107859607) (lf 101717107859607)) (lf 15772459235) (lf 3318163)) (node (node (lf 14027071633) (lf 7674521151578461880332) (lf 14027071633) (lf 14027071633)) (lf 1026932878448541828) (lf 1117024664621465828) (lf 136349643374616)) (node (node (lf 119857371898002) (lf 7453367393773962166294) (lf 119857371898002) (lf 119857371898002)) (lf 16040730831) (lf 132507192074449) (lf 139653010145376)) (node (node (lf 129204361715875) (lf 107763280150566) (lf 129204361715875) (lf 129204361715875)) (lf 1108003719927611542) (lf 140204243271902) (lf 8486466144289054965814))) (node (node (node (lf 11074084997) (lf 6493929528659879837704) (lf 11074084997) (lf 11074084997)) (node (lf 16711622839) (lf 8560289158177139441734) (lf 16711622839) (lf 16711622839)) (lf 128108474425509) (lf 3309935)) (node (node (lf 1220629) (lf 8781541968785162420236) (lf 1220629) (lf 1220629)) (lf 5436399625) (lf 130857655943338) (lf 1671244)) (node (node (lf 12819112095) (lf 127553684439066) (lf 12819112095) (lf 12819112095)) (lf 123709085556881) (lf 1859795) (lf 128655075131446)) (node (node (lf 3154468903) (lf 127554758180906) (lf 3154468903) (lf 3154468903)) (lf 6510321749) (lf 3260687) (lf 8486457149184428113996))) (node (node (node (lf 10201727113) (lf 882806691161735176) (lf 10201727113) (lf 10201727113)) (lf 139650796011694) (lf 131407277777095) (lf 3391869)) (node (node (lf 100615582834835) (lf 7305676346494193844244) (lf 100615582834835) (lf 100615582834835)) (lf 129206509461699) (lf 69826572574823) (lf 126456051843126)) (node (node (lf 123156108132496) (lf 108862389141536) (lf 123156108132496) (lf 123156108132496)) (lf 14698602707) (lf 7986667575) (lf 136353669906516)) (node (node (lf 1450033) (lf 882809992917844030) (lf 1450033) (lf 1450033)) (lf 140202833862863) (lf 3211559) (lf 9150548947436481200212))) (node (node (node (lf 1187857) (lf 108860778528776) (lf 1187857) (lf 1187857)) (lf 15235375299) (lf 9076870067985174806694) (lf 117657945423896)) (node (node (lf 84122774184073) (lf 8191048005539336503318) (lf 84122774184073) (lf 84122774184073)) (lf 114912724033677) (lf 140203773452495) (lf 128657088397396)) (node (node (lf 1315106069256880132) (lf 1044936279626416164) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 117112082825364) (lf 136905775456441) (lf 128658296356966)) (node (node (lf 1466533) (lf 1044949475108126800) (lf 1466533) (lf 1466533)) (lf 53332689952801) (lf 3522881) (lf 9150593986731289870426)))) (node (node (node (node (lf 1204357) (lf 101166881873968) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 8781541999571487998020) (lf 105015642841239) (lf 105015642841239)) (lf 15504007363) (lf 3375461)) (node (node (lf 1812111379) (lf 8560027917512914272268) (lf 1812111379) (lf 1812111379)) (lf 6912925767) (lf 136355549880550) (lf 9150539907251877609496)) (node (node (lf 2214846491) (lf 8560181045397803286550) (lf 2214846491) (lf 2214846491)) (lf 14966972615) (lf 132507124957392) (lf 139653278580836)) (node (node (lf 15704875170) (lf 8560289140584953397286) (lf 15704875170) (lf 15704875170)) (lf 52232909905947) (lf 1148553160883421374) (lf 8486511180285328752694))) (node (node (node (lf 13221601413) (lf 828750301493461000) (lf 13221601413) (lf 13221601413)) (node (lf 4228210715) (lf 130855843250256) (lf 4228210715) (lf 4228210715)) (lf 127558718603428) (lf 3539315)) (node (node (lf 117108257235091) (lf 6493929535256949604372) (lf 117108257235091) (lf 117108257235091)) (lf 7046995977) (lf 7315742821) (lf 1835104)) (node (node (lf 14966579355) (lf 828759099197227040) (lf 14966579355) (lf 14966579355)) (lf 1008921229322190992) (lf 991349) (lf 116561923440716)) (node (node (lf 7449600047) (lf 936849889374634032) (lf 7449600047) (lf 7449600047)) (lf 53332690034775) (lf 3162391) (lf 9150548943038434689100))) (node (node (node (lf 9664831620) (lf 1044936277747367944) (lf 9664831620) (lf 9664831620)) (lf 4228259873) (lf 131407143526599) (lf 3506557)) (node (node (lf 118209782210711) (lf 12349243412) (lf 118209782210711) (lf 118209782210711)) (lf 1053955576194228418) (lf 140203907735787) (lf 117661435084876)) (node (node (lf 2886000675) (lf 114359947362336) (lf 2886000675) (lf 2886000675)) (lf 14698569875) (lf 16712130743) (lf 136353804124246)) (node (node (lf 131953275027600) (lf 12752191550) (lf 131953275027600) (lf 131953275027600)) (lf 140202699612367) (lf 3359031) (lf 9371927890719907987540))) (node (node (node (lf 2214731785) (lf 122054918258696) (lf 2214731785) (lf 2214731785)) (lf 6778626117) (lf 7047274597) (lf 128653061865496)) (node (node (lf 88520954912905) (lf 87970996813846) (lf 88520954912905) (lf 88520954912905)) (lf 112713499443340) (lf 8855513644349823500462) (lf 123159664394326)) (node (node (lf 1324087980348203042) (lf 127554355527716) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 12618104422856248672326) (lf 136905708339384) (lf 131957099724906)) (node (node (lf 1515669) (lf 1071984267011932264) (lf 1515669) (lf 1515669)) (lf 1585320401323032608) (lf 3457357) (lf 8855473106447699329120)))) (node (node (node (node (lf 1597587) (lf 5903588682303826657288) (lf 1597587) (lf 1597587)) (node (lf 135801968320663) (lf 122058944790596) (lf 135801968320663) (lf 135801968320663)) (lf 8634112179769926238370) (lf 3506533)) (node (node (lf 12013707411) (lf 96766418878476) (lf 12013707411) (lf 12013707411)) (lf 126457663250626) (lf 13355938164705535475754) (lf 9371909843336049639448)) (node (node (lf 2080595991) (lf 7010483408616565243930) (lf 2080595991) (lf 2080595991)) (lf 6510223437) (lf 132506722107568) (lf 131957099724906)) (node (node (lf 2885984269) (lf 96768432144426) (lf 2885984269) (lf 2885984269)) (lf 122610245066907) (lf 3514795) (lf 9150611981338590085174))) (node (node (node (lf 7231862348606289805445) (lf 6272631650169745866760) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1564735) (lf 61029942616135) (lf 3424633)) (node (node (lf 14295441557) (lf 7305631310497920057364) (lf 14295441557) (lf 14295441557)) (lf 58829979623499) (lf 7584194637) (lf 1966192)) (node (node (lf 8191210140627843104918) (lf 891813892027105312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1728595) (lf 8121147495) (lf 136353133035596)) (node (node (lf 16040468655) (lf 1071957878195994672) (lf 16040468655) (lf 16040468655)) (lf 105784551419033653416149022) (lf 3326231) (lf 9150593979034708475980))) (node (node (node (lf 1216014783430770704) (lf 8191210127429340741640) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 13356277955) (lf 135805726941351) (lf 3408255)) (node (node (lf 963870386419859607) (lf 7453367392674450538516) (lf 963870386419859607) (lf 963870386419859607)) (lf 44535388921925) (lf 132507192058063) (lf 128656551526476)) (node (node (lf 15235063971) (lf 127554087092256) (lf 15235063971) (lf 15235063971)) (lf 12544308438262509879316) (lf 16577781975) (lf 136354072559706)) (node (node (lf 1499315) (lf 936856486981271620) (lf 1499315) (lf 1499315)) (lf 9371954918371161194702) (lf 3391803) (lf 9150639019429028773972))) (node (node (node (lf 9731940489) (lf 7453151215494289850380) (lf 9731940489) (lf 9731940489)) (lf 125907840311491) (lf 66528037642341) (lf 112160387203096)) (node (node (lf 720660063086346376) (lf 6494019608349008805910) (lf 720660063086346376) (lf 720660063086346376)) (lf 6376005711) (lf 1974385) (lf 131956025983066)) (node (node (lf 127005875364007) (lf 891813892429758502) (lf 127005875364007) (lf 127005875364007)) (lf 118211661586583) (lf 2089087) (lf 139654083887216)) (node (node (lf 1499191) (lf 8191246185913173721150) (lf 1499191) (lf 1499191)) (lf 123709957996704) (lf 3424597) (lf 9372063005305799114848)))) (node (node (node (node (lf 1409392645) (lf 76974940848136) (lf 1409392645) (lf 1409392645)) (node (lf 9076626847213796245654) (lf 114362497499206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 107598678076773038304280612) (lf 3391851)) (node (node (lf 14161207443) (lf 1044936278015803404) (lf 14161207443) (lf 14161207443)) (lf 5436399685) (lf 131407411765419) (lf 9150620972045170425880)) (node (node (lf 6375596055) (lf 855785094605422618) (lf 6375596055) (lf 6375596055)) (lf 123709085573325) (lf 13651122103079349665842) (lf 139654620758136)) (node (node (lf 1351139265060618276) (lf 1071957877793341482) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 120410617757850) (lf 3178765) (lf 9150666024534118629430))) (node (node (node (lf 83572548509828) (lf 6494019600652427411464) (lf 83572548509828) (lf 83572548509828)) (lf 8523341879) (lf 108203214782563847118798918) (lf 3539321)) (node (node (lf 47832447000599) (lf 6272631656766815633428) (lf 47832447000599) (lf 47832447000599)) (lf 129206509478091) (lf 893005) (lf 116560447045686)) (node (node (lf 123705863954585) (lf 7674701306558673305632) (lf 123705863954585) (lf 123705863954585)) (lf 14430150867) (lf 8523800663) (lf 123159530176596)) (node (node (lf 12819226791) (lf 8560181059691454447664) (lf 12819226791) (lf 12819226791)) (lf 123710025195679) (lf 3211553) (lf 8855491109851092566092))) (node (node (node (lf 1433759) (lf 7674728314962298044424) (lf 1433759) (lf 1433759)) (lf 13624729795) (lf 9076870068535266394278) (lf 1245208)) (node (node (lf 13745439023113) (lf 7674755343157132083220) (lf 13745439023113) (lf 13745439023113)) (lf 100344827939109294114947140) (lf 140203773485287) (lf 119860995244116)) (node (node (lf 12013887651) (lf 8560054952304818077732) (lf 12013887651) (lf 12013887651)) (lf 117112149942421) (lf 1693419988264583272) (lf 128658162139236)) (node (node (lf 12282388627) (lf 13289062470) (lf 12282388627) (lf 12282388627)) (lf 9371954918370892693662) (lf 3408193) (lf 9371981935014948159574))) (node (node (node (lf 10805715081) (lf 6272568601973985820684) (lf 10805715081) (lf 10805715081)) (lf 125907840311429) (lf 132506789404901) (lf 123155503644696)) (node (node (lf 828750302635262088) (lf 909828289865531414) (lf 828750302635262088) (lf 828750302635262088)) (lf 7449862223) (lf 62129454063665) (lf 126458870415456)) (node (node (lf 126456052433063) (lf 1071957877524906022) (lf 126456052433063) (lf 126456052433063)) (lf 135804116066455) (lf 1720444884563509310) (lf 8486457137089800208438)) (node (node (lf 101717107957927) (lf 8191291221909447508030) (lf 101717107957927) (lf 101717107957927)) (lf 6913040483) (lf 3490135) (lf 9150639029324633423974))))) (node (node (node (node (node (lf 286725) (lf 9372063014101892137072) (lf 286725) (lf 286725)) (node (lf 135802102669479) (lf 7674737355146901635140) (lf 135802102669479) (lf 135802102669479)) (lf 15369789635) (lf 3342687)) (node (node (lf 14027202705) (lf 87970325725196) (lf 14027202705) (lf 14027202705)) (lf 1026937276495052932) (lf 1117024664621465828) (lf 9150404799263056248856)) (node (node (lf 14631026843) (lf 7674728322658879438870) (lf 14631026843) (lf 14631026843)) (lf 13893198023) (lf 132507192074417) (lf 128658162139236)) (node (node (lf 11678343330) (lf 8191246172719034187814) (lf 11678343330) (lf 11678343330)) (lf 1108007568553853078) (lf 140204243271870) (lf 9150548930943806783542))) (node (node (node (lf 13221568645) (lf 82472499068936) (lf 13221568645) (lf 13221568645)) (node (lf 136901614297241) (lf 8781650087062056714310) (lf 136901614297241) (lf 136901614297241)) (lf 125909316706469) (lf 3457393)) (node (node (lf 10182981044251920580612) (lf 114358605185036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 7047012361) (lf 129207784521898) (lf 1736788)) (node (node (lf 14966595743) (lf 90170691190816) (lf 14966595743) (lf 14966595743)) (lf 132505178579089) (lf 1859763) (lf 131953610063926)) (node (node (lf 7449468971) (lf 130853293113386) (lf 7449468971) (lf 7449468971)) (lf 6510321741) (lf 3293455) (lf 8634031101774372962380))) (node (node (node (lf 1155085) (lf 891813890416492552) (lf 1155085) (lf 1155085)) (lf 139650796011678) (lf 131407277777063) (lf 3416479)) (node (node (lf 100615985504407) (lf 7305703368091958116372) (lf 100615985504407) (lf 100615985504407)) (lf 129207314800843) (lf 69826438324327) (lf 131953610063926)) (node (node (lf 1008894837821472912) (lf 8191246169420499304480) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14430134467) (lf 17114800375) (lf 139652204838996)) (node (node (lf 925745) (lf 891817192172601406) (lf 925745) (lf 925745)) (lf 140202833862815) (lf 3309863) (lf 8265123246295321624660))) (node (node (node (lf 2214731789) (lf 8560181037701221892104) (lf 2214731789) (lf 2214731789)) (lf 8338874188302428700867) (lf 1908841) (lf 119856968712216)) (node (node (lf 101715094462613) (lf 6493974572352735019030) (lf 101715094462613) (lf 101715094462613)) (lf 114362968260804) (lf 140203773452463) (lf 131955623329876)) (node (node (lf 15369281699) (lf 104464611000356) (lf 15369281699) (lf 15369281699)) (lf 14295793812) (lf 16712122600) (lf 131956831289446)) (node (node (lf 1466517) (lf 14899675230) (lf 1466517) (lf 1466517)) (lf 53332555735073) (lf 3547567) (lf 9150666044325327929434)))) (node (node (node (node (lf 1335429) (lf 936845487368699952) (lf 1335429) (lf 1335429)) (node (lf 100617327796375) (lf 111063828348996) (lf 100617327796375) (lf 100617327796375)) (lf 15504007331) (lf 3391845)) (node (node (lf 1812127763) (lf 828755799320117260) (lf 1812127763) (lf 1812127763)) (lf 127008023044291) (lf 136355549880548) (lf 8043744270026546003992)) (node (node (lf 2214846487) (lf 7674755344256643710998) (lf 2214846487) (lf 2214846487)) (lf 16040714439) (lf 132507124957360) (lf 131956831289446)) (node (node (lf 3288686629) (lf 8781650069469870669862) (lf 3288686629) (lf 3288686629)) (lf 52232909840411) (lf 3318163) (lf 9371954895824997842998))) (node (node (node (lf 11074183301) (lf 7674566185375712411656) (lf 11074183301) (lf 11074183301)) (node (lf 172627486720042) (lf 127558247841886) (lf 172627486720042) (lf 172627486720042)) (lf 125909249589412) (lf 3252619)) (node (node (lf 14295408787) (lf 82473304375316) (lf 14295408787) (lf 14295408787)) (lf 7047094281) (lf 7315742797) (lf 1867876)) (node (node (lf 12819095703) (lf 96767761055776) (lf 12819095703) (lf 12819095703)) (lf 1080978823360118928) (lf 958565) (lf 117661435084876)) (node (node (lf 11879702699) (lf 12349472816) (lf 11879702699) (lf 11879702699)) (lf 69825498701915) (lf 3227927) (lf 8265123241897275113548))) (node (node (node (lf 112159850864772) (lf 7305766411889671651336) (lf 112159850864772) (lf 112159850864772)) (lf 21475344432) (lf 131407143526567) (lf 3539325)) (node (node (lf 819742003801809042) (lf 1044936278552674324) (lf 819742003801809042) (lf 819742003801809042)) (lf 1053962173398221003) (lf 132507192090831) (lf 119860458373196)) (node (node (lf 11208532131) (lf 8191291205416773091360) (lf 11208532131) (lf 11208532131)) (lf 8043744303020015894674) (lf 17114783975) (lf 126458467762266)) (node (node (lf 131953275027600) (lf 999903583229689918) (lf 131953275027600) (lf 131953275027600)) (lf 140202699612319) (lf 3408183) (lf 9150593983432754987092))) (node (node (node (lf 3288473609) (lf 127552476479496) (lf 3288473609) (lf 3288473609)) (lf 6778691653) (lf 66528037642343) (lf 136349643374616)) (node (node (lf 101715094446217) (lf 8560009908611962896406) (lf 101715094446217) (lf 101715094446217)) (lf 114362968211596) (lf 9372026984762365821102) (lf 136353804124246)) (node (node (lf 1324114368627269666) (lf 130852890460196) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12618104422856248672278) (lf 16712007864) (lf 136355146301546)) (node (node (lf 12416491669) (lf 107764890763326) (lf 12416491669) (lf 12416491669)) (lf 123710025113761) (lf 3490125) (lf 9371981940512506298464)))) (node (node (node (node (lf 1597603) (lf 6051162634893771505672) (lf 1597603) (lf 1597603)) (node (lf 7010591510958326464662) (lf 127556503011396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 3408231)) (node (node (lf 14161191059) (lf 8560081960708442816524) (lf 14161191059) (lf 14161191059)) (lf 126458200121538) (lf 13355929156955920744490) (lf 8265123213309972791320)) (node (node (lf 4228112411) (lf 7305631313796454940698) (lf 4228112411) (lf 4228112411)) (lf 7583965261) (lf 974947) (lf 136355146301546)) (node (node (lf 3288637453) (lf 8560081977201117233194) (lf 3288637453) (lf 3288637453)) (lf 122060489244874) (lf 3383707) (lf 8855473083357955145782))) (node (node (node (lf 1122313) (lf 6493992579054663139336) (lf 1122313) (lf 1122313)) (lf 516151) (lf 61029942616103) (lf 3449251)) (node (node (lf 14295408773) (lf 7674566191972782178324) (lf 14295408773) (lf 14295408773)) (lf 12175256455500821782594) (lf 925805) (lf 2031736)) (node (node (lf 1318945) (lf 12349341728) (lf 1318945) (lf 1318945)) (lf 5839167571) (lf 8121147479) (lf 139651667968076)) (node (node (lf 11745452199) (lf 104465416306736) (lf 11745452199) (lf 11745452199)) (lf 123710025195735) (lf 3277083) (lf 8634103159368411021388))) (node (node (node (lf 1302673) (lf 8560145008904202862600) (lf 1302673) (lf 1302673)) (lf 13624713411) (lf 131407143297191) (lf 3441023)) (node (node (lf 963870386419851410) (lf 7674728321559367811092) (lf 963870386419851410) (lf 963870386419851410)) (lf 44535388921869) (lf 132507192058031) (lf 131955086458956)) (node (node (lf 11476983971) (lf 130852622024736) (lf 11476983971) (lf 11476983971)) (lf 12544308434414017740820) (lf 16577781943) (lf 131956428636256)) (node (node (lf 1466531) (lf 13154844740) (lf 1466531) (lf 1466531)) (lf 8265145767599913156766) (lf 3522875) (lf 9150666041026793046100))) (node (node (node (lf 10805715085) (lf 7674512144379207122956) (lf 10805715085) (lf 10805715085)) (lf 125908377182403) (lf 7584161893) (lf 116558433779736)) (node (node (lf 828750302635278484) (lf 7453250300183650320406) (lf 828750302635278484) (lf 828750302635278484)) (lf 7449747535) (lf 62129856913489) (lf 136354072559706)) (node (node (lf 100067236438178) (lf 909828290939273254) (lf 100067236438178) (lf 100067236438178)) (lf 135804653068487) (lf 69826438225983) (lf 139654620758136)) (node (node (lf 34638307581975) (lf 8560181067388035842110) (lf 34638307581975) (lf 34638307581975)) (lf 123709957996704) (lf 3473749) (lf 8855491123045232099428)))) (node (node (node (node (lf 2483200005) (lf 6493920521460625080328) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651826838) (lf 8560226107782356140102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 107598678076771388835266596) (lf 3441003)) (node (node (lf 12013756563) (lf 1071957875780075532) (lf 12013756563) (lf 12013756563)) (lf 7047012421) (lf 129207851638955) (lf 8855491081263790243864)) (node (node (lf 6375858207) (lf 12349292570) (lf 6375858207) (lf 6375858207)) (lf 132505178595533) (lf 2023651) (lf 116560447045686)) (node (node (lf 3288719403) (lf 7453340383171314171946) (lf 3288719403) (lf 3288719403)) (lf 6510321755) (lf 3260685) (lf 9372062982216054931510))) (node (node (node (lf 83572548509828) (lf 828759097586614280) (lf 83572548509828) (lf 83572548509828)) (lf 140200551833775) (lf 131407277777123) (lf 3187075)) (node (node (lf 10256632915856673923090) (lf 6493992585651732906004) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 120410282221763) (lf 1957999) (lf 119858981978166)) (node (node (lf 123705863905425) (lf 104464342564896) (lf 123705863905425) (lf 123705863905425)) (lf 14698586323) (lf 8523800631) (lf 125358553464916)) (node (node (lf 16040452263) (lf 114361021104176) (lf 16040452263) (lf 16040452263)) (lf 123710025162959) (lf 3244321) (lf 9150639015030982262860))) (node (node (node (lf 1695903) (lf 107761266884616) (lf 1695903) (lf 1695903)) (lf 14161600707) (lf 8781695141208057757862) (lf 100065759117336)) (node (node (lf 18143619768329) (lf 127553281785876) (lf 18143619768329) (lf 18143619768329)) (lf 114912724082885) (lf 131407411994799) (lf 123159530176596)) (node (node (lf 15235113123) (lf 96768029491236) (lf 15235113123) (lf 15235113123)) (lf 14295908548) (lf 1693419988264583272) (lf 131956697071716)) (node (node (lf 1515699) (lf 1044943977549987910) (lf 1515699) (lf 1515699)) (lf 9371950412022486253726) (lf 3440961) (lf 9150639020528540401750))) (node (node (node (lf 11879456905) (lf 6493929530858903093260) (lf 11879456905) (lf 11879456905)) (lf 125908377182341) (lf 136904835916005) (lf 126454038577176)) (node (node (lf 1269787) (lf 12349259798) (lf 1269787) (lf 1269787)) (lf 14027448523) (lf 13577312605488510992432) (lf 128657893703776)) (node (node (lf 1035927981531652258) (lf 7305766428382346068006) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1108007568553951430) (lf 140204310388959) (lf 9150539923744552026166)) (node (node (lf 105015777091751) (lf 8560226103384309628990) (lf 105015777091751) (lf 105015777091751)) (lf 7181475939) (lf 3359067) (lf 9150666050922397696102))))) (node (node (node (node (node (lf 548869) (lf 10067288086) (lf 548869) (lf 548869)) (node (lf 135802102669463) (lf 108864805060676) (lf 135802102669463) (lf 135802102669463)) (lf 15369789603) (lf 3490145)) (node (node (lf 7674638256168252833928) (lf 828752500785184780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8412670172895966150788) (lf 131957033582820) (lf 9371765728147973521432)) (node (node (lf 14631002258) (lf 107762206408726) (lf 14631002258) (lf 14631002258)) (lf 14966972619) (lf 132507191877809) (lf 131956697071716)) (node (node (lf 128654538793122) (lf 114360350015526) (lf 128654538793122) (lf 128654538793122)) (lf 9076798001593970114710) (lf 140204243140798) (lf 9371909859828724056118))) (node (node (node (lf 10000375941) (lf 8559964864919107715080) (lf 10000375941) (lf 10000375941)) (node (lf 16711622809) (lf 122059750096976) (lf 16711622809) (lf 16711622809)) (lf 128108474179749) (lf 3482023)) (node (node (lf 1243039678253408260) (lf 127552744914956) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 7047094341) (lf 1071985919098699946) (lf 1753174)) (node (node (lf 10671579287) (lf 91270202834976) (lf 10671579287) (lf 10671579287)) (lf 132506252353681) (lf 1728691) (lf 136351656640566)) (node (node (lf 4228243495) (lf 882806693846089776) (lf 4228243495) (lf 4228243495)) (lf 6241820749) (lf 3195157) (lf 9150539935839179931724))) (node (node (node (lf 1207006482650996740) (lf 936849886690279432) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 139650795946142) (lf 135805324288199) (lf 3441021)) (node (node (lf 118209782161559) (lf 96766955749396) (lf 118209782161559) (lf 118209782161559)) (lf 129207314768067) (lf 110620845065368920025317422) (lf 136351656640566)) (node (node (lf 123156108083344) (lf 8781541979780278698016) (lf 123156108083344) (lf 123156108083344)) (lf 14430134419) (lf 16712130791) (lf 128657222615126)) (node (node (lf 11879694480) (lf 909831590682116158) (lf 11879694480) (lf 11879694480)) (lf 122610245099727) (lf 3375405) (lf 8486484175180238897236))) (node (node (node (lf 3288473613) (lf 114358336749576) (lf 3288473613) (lf 3288473613)) (lf 1613893) (lf 62129454243941) (lf 125354526933016)) (node (node (lf 101715631349911) (lf 828750302432985110) (lf 101715631349911) (lf 101715631349911)) (lf 936861435992506508) (lf 9372026984762366017742) (lf 136353669906516)) (node (node (lf 15369281669) (lf 108862657576996) (lf 15369281669) (lf 15369281669)) (lf 1761367) (lf 136905708339384) (lf 136354877866086)) (node (node (lf 12013838485) (lf 15570763880) (lf 12013838485) (lf 12013838485)) (lf 1585320401457348688) (lf 3408201) (lf 9372063002007264231514)))) (node (node (node (node (lf 1597573) (lf 891817187676307518) (lf 1597573) (lf 1597573)) (node (lf 105015642742935) (lf 114362363281476) (lf 105015642742935) (lf 105015642742935)) (lf 15772442819) (lf 3424613)) (node (node (lf 10134659219) (lf 93467883945996) (lf 10134659219) (lf 10134659219)) (lf 127008023109831) (lf 1925227) (lf 8265105198911463276568)) (node (node (lf 4228128799) (lf 114359276273686) (lf 4228128799) (lf 4228128799)) (lf 16040845519) (lf 1085498367650955440) (lf 136354877866086)) (node (node (lf 3288686605) (lf 828759099868315690) (lf 3288686605) (lf 3288686605)) (lf 12765570287955625001034) (lf 3449251) (lf 8486529194683838267446))) (node (node (node (lf 13221666949) (lf 87970057289736) (lf 13221666949) (lf 13221666949)) (node (lf 172627486720026) (lf 130857453863016) (lf 172627486720026) (lf 172627486720026)) (lf 127558718357668) (lf 3375481)) (node (node (lf 10268876933) (lf 8559964871516177481748) (lf 10268876933) (lf 10268876933)) (lf 1477237857751449668) (lf 893035) (lf 1884262)) (node (node (lf 14966579351) (lf 855785095008075808) (lf 14966579351) (lf 14966579351)) (lf 1080987069898670224) (lf 958549) (lf 125358016593996)) (node (node (lf 11879702695) (lf 999900284157935664) (lf 11879702695) (lf 11879702695)) (lf 69825498701911) (lf 3277079) (lf 9150566957436944203852))) (node (node (node (lf 13691388045) (lf 7674701293364533772296) (lf 13691388045) (lf 13691388045)) (lf 21475344416) (lf 127008828350631) (lf 3359103)) (node (node (lf 963857191877664914) (lf 104463537258516) (lf 963857191877664914) (lf 963857191877664914)) (lf 1053962173263995074) (lf 132507192090799) (lf 123158993305676)) (node (node (lf 11476967587) (lf 8781587015776552484896) (lf 11476967587) (lf 11476967587)) (lf 1744981) (lf 17114783959) (lf 128657491050586)) (node (node (lf 16107577488) (lf 1044939579503476798) (lf 16107577488) (lf 16107577488)) (lf 140202699579599) (lf 3424567) (lf 9150611997831264501844))) (node (node (node (lf 3288604689) (lf 130851011411976) (lf 3288604689) (lf 3288604689)) (lf 55531042086981) (lf 7584161895) (lf 139648178307096)) (node (node (lf 101715631349897) (lf 6272631657866327261206) (lf 101715631349897) (lf 101715631349897)) (lf 1695823) (lf 9372026984762097385646) (lf 123159932829786)) (node (node (lf 100617059360931) (lf 7453250308979743342630) (lf 100617059360931) (lf 100617059360931)) (lf 122609976631495) (lf 893021) (lf 139653681234026)) (node (node (lf 1351829) (lf 7674737351848366751806) (lf 1351829) (lf 1351829)) (lf 15101313232) (lf 3375445) (lf 9150666047623862812768)))) (node (node (node (node (lf 106663500726404) (lf 6272523563778688778248) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651925158) (lf 130855037943876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731139018789) (lf 3457383)) (node (node (lf 10403111059) (lf 855785093665898508) (lf 10403111059) (lf 10403111059)) (lf 126458200178887) (lf 131407411962059) (lf 9371927857734559154200)) (node (node (lf 6375596059) (lf 7674566195271317061658) (lf 6375596059) (lf 6375596059)) (lf 62128917192781) (lf 974931) (lf 136355548954736)) (node (node (lf 7315267621) (lf 12349423658) (lf 7315267621) (lf 7315267621)) (lf 122060489244826) (lf 3178761) (lf 9371981917422762115126))) (node (node (node (lf 1188963496839159812) (lf 90169080578056) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1040447) (lf 57731273252903) (lf 3473785)) (node (node (lf 954846693886673028) (lf 87970862596116) (lf 954846693886673028) (lf 954846693886673028)) (lf 113813212455107) (lf 7315693645) (lf 2080894)) (node (node (lf 6509830169) (lf 1044936279357980704) (lf 6509830169) (lf 6509830169)) (lf 6107603027) (lf 8121147447) (lf 117661971955796)) (node (node (lf 12819226795) (lf 107763951239216) (lf 12819226795) (lf 12819226795)) (lf 123710025195727) (lf 3326235) (lf 8855464088253328293964))) (node (node (node (lf 1433745) (lf 8781505937789120135176) (lf 1433745) (lf 1433745)) (lf 14161584323) (lf 135805189808295) (lf 3473791)) (node (node (lf 1253401) (lf 107762072190996) (lf 1253401) (lf 1253401)) (lf 42336231399437) (lf 140203907735759) (lf 136353133035596)) (node (node (lf 12013854883) (lf 828755800930730020) (lf 12013854883) (lf 12013854883)) (lf 102762974726246480931749908) (lf 16577650871) (lf 136354475212896)) (node (node (lf 1466515) (lf 1044942878038360132) (lf 1466515) (lf 1466515)) (lf 9371954918371161194654) (lf 3350935) (lf 9150566962934502342742))) (node (node (node (lf 11879456909) (lf 81373255860236) (lf 11879456909) (lf 11879456909)) (lf 125908377247941) (lf 8121032805) (lf 117657945423896)) (node (node (lf 828746454143238280) (lf 96767089967126) (lf 828746454143238280) (lf 828746454143238280)) (lf 6375989319) (lf 62129856913457) (lf 139652607492186)) (node (node (lf 126455515504802) (lf 12349390886) (lf 126455515504802) (lf 126455515504802)) (lf 122609976533143) (lf 1720444884563640414) (lf 8486421108292781178934)) (node (node (lf 11437512784544503578662) (lf 8781541996272953114686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101198496) (lf 3490133) (lf 9150639028225121796196)))) (node (node (node (node (lf 9463472261) (lf 81372987424776) (lf 9463472261) (lf 9463472261)) (node (lf 9076653868811560468630) (lf 122059079008326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 107598678076773038304034852) (lf 3457387)) (node (node (lf 14161240211) (lf 107761535320076) (lf 14161240211) (lf 14161240211)) (lf 4765294601) (lf 130857656139978) (lf 9150666008041444212760)) (node (node (lf 10805829787) (lf 1044936278955327514) (lf 10805829787) (lf 10805829787)) (lf 132506252353743) (lf 2023635) (lf 125356540198966)) (node (node (lf 3288719399) (lf 104465013653546) (lf 3288719399) (lf 3288719399)) (lf 6241869909) (lf 3162383) (lf 8043735291414593568844))) (node (node (node (lf 9664798852) (lf 96766150443016) (lf 9664798852) (lf 9664798852)) (lf 140200551833759) (lf 128108608643271) (lf 3219847)) (node (node (lf 10256777031044749778962) (lf 91269397528596) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 129206375243971) (lf 62129856929895) (lf 123157516910646)) (node (node (lf 88521290481808) (lf 8560145022098342395936) (lf 88521290481808) (lf 88521290481808)) (lf 14295916739) (lf 7986798679) (lf 128657088397396)) (node (node (lf 16040583343) (lf 127555160834096) (lf 16040583343) (lf 16040583343)) (lf 140202833862871) (lf 3195173) (lf 9371999943915899535436))) (node (node (node (lf 1695919) (lf 8560172030501967134728) (lf 1695919) (lf 1695919)) (lf 15235342531) (lf 9076843046387410583718) (lf 112160387203096)) (node (node (lf 18143619751945) (lf 5903651740395191353366) (lf 18143619751945) (lf 18143619751945)) (lf 114912724082829) (lf 140203773485263) (lf 125358553464916)) (node (node (lf 8338730055520019054755) (lf 8560081973902582349860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14295908500) (lf 206716307161204) (lf 136354743648356)) (node (node (lf 12416606373) (lf 1071965575314260038) (lf 12416606373) (lf 12416606373)) (lf 1843297) (lf 3473729) (lf 9150666042126304673878))) (node (node (node (lf 14026940553) (lf 7231799293808627335180) (lf 14026940553) (lf 14026940553)) (lf 1026937276964839618) (lf 136905372803303) (lf 128653061865496)) (node (node (lf 1270064574955216914) (lf 104463671476246) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 14027448519) (lf 13577312605488510795824) (lf 131956428636256)) (node (node (lf 1400875) (lf 104464745218086) (lf 1400875) (lf 1400875)) (lf 999917328870719638) (lf 140204310257855) (lf 9371900852629469298742)) (node (node (lf 105015777091735) (lf 122058542137406) (lf 105015777091735) (lf 105015777091735)) (lf 7181492323) (lf 3391835) (lf 9372063008604333998182))))) (node (node (node (node (node (lf 286739) (lf 855775196517744678) (lf 286739) (lf 286739)) (node (lf 105015642841255) (lf 8560181070686570725444) (lf 105015642841255) (lf 105015642841255)) (lf 15772475619) (lf 3514795)) (node (node (lf 1543675923) (lf 90169349013516) (lf 1543675923) (lf 1543675923)) (lf 1026937276964839556) (lf 136355080093924) (lf 8043699234030272217112)) (node (node (lf 119857371898002) (lf 8560172038198548529174) (lf 119857371898002) (lf 119857371898002)) (lf 16040714443) (lf 132506789224625) (lf 136354743648356)) (node (node (lf 15704899755) (lf 127554489745446) (lf 15704899755) (lf 15704899755)) (lf 1794139) (lf 140203706269886) (lf 9150566945342316298294))) (node (node (node (lf 11074117765) (lf 6493974564656153624584) (lf 11074117765) (lf 11074117765)) (node (lf 136351858475160) (lf 127557308317776) (lf 136351858475160) (lf 136351858475160)) (lf 127558718603460) (lf 3391859)) (node (node (lf 10268876947) (lf 130851279847436) (lf 10268876947) (lf 10268876947)) (lf 5436383241) (lf 7584194667) (lf 1785946)) (node (node (lf 12819095707) (lf 93469226123296) (lf 12819095707) (lf 12819095707)) (lf 1080987069898670284) (lf 135255098540210) (lf 139650191573046)) (node (node (lf 7449468967) (lf 891813893100847152) (lf 7449468967) (lf 7449468967)) (lf 1826911) (lf 3227925) (lf 9371900864724097204300))) (node (node (node (lf 112709673787525) (lf 12349145096) (lf 112709673787525) (lf 112709673787525)) (lf 1144019320927797406) (lf 128108608413863) (lf 3473789)) (node (node (lf 118209782145171) (lf 936849887495585812) (lf 118209782145171) (lf 118209782145171)) (lf 981897982156300482) (lf 132507192090855) (lf 116561923440716)) (node (node (lf 2617548835) (lf 111061412429856) (lf 2617548835) (lf 2617548835)) (lf 14698569923) (lf 16712130775) (lf 131955757547606)) (node (node (lf 16107577518) (lf 936853188446388286) (lf 16107577518) (lf 16107577518)) (lf 140202699612375) (lf 3391789) (lf 9150566961834990714964))) (node (node (node (lf 5435957261) (lf 8560226073697495678984) (lf 5435957261) (lf 5435957261)) (lf 5704884293) (lf 66527500755045) (lf 126454038577176)) (node (node (lf 101715094462601) (lf 7010483406417541988374) (lf 101715094462601) (lf 101715094462601)) (lf 114362968260748) (lf 9372026984762366017710) (lf 139652204838996)) (node (node (lf 125355399856260) (lf 114360215797796) (lf 125355399856260) (lf 125355399856260)) (lf 52232641372183) (lf 16712122552) (lf 139653412798566)) (node (node (lf 1515685) (lf 15973417070) (lf 1515685) (lf 1515685)) (lf 1585320401457348640) (lf 3342667) (lf 8634112177562782056544)))) (node (node (node (node (lf 1335443) (lf 1044939575007182910) (lf 1335443) (lf 1335443)) (node (lf 135802505322647) (lf 8560226106682844512324) (lf 135802505322647) (lf 135802505322647)) (lf 15772442787) (lf 3457381)) (node (node (lf 10403094675) (lf 8560054939110678544396) (lf 10403094675) (lf 10403094675)) (lf 117661570228418) (lf 13355938164705535475786) (lf 9150548914451132366872)) (node (node (lf 6375612447) (lf 127553416003606) (lf 6375612447) (lf 6375612447)) (lf 1712209) (lf 132507124760752) (lf 139653412798566)) (node (node (lf 7315267627) (lf 7010555475006696325162) (lf 7315267627) (lf 7315267627)) (lf 122610245066955) (lf 3482023) (lf 8855464076158700388406))) (node (node (node (lf 13221798021) (lf 8560009900915381501960) (lf 13221798021) (lf 13221798021)) (node (lf 172627486654490) (lf 8781695136252470034526) (lf 172627486654490) (lf 172627486654490)) (lf 1892455) (lf 3408249)) (node (node (lf 117108257235077) (lf 6493974571253223391252) (lf 117108257235077) (lf 117108257235077)) (lf 1663051) (lf 7584194661) (lf 1917034)) (node (node (lf 14966841503) (lf 882806692772347936) (lf 14966841503) (lf 14966841503)) (lf 1080987069898653840) (lf 8523817079) (lf 131955086458956)) (node (node (lf 12819243183) (lf 1044936280431722544) (lf 12819243183) (lf 12819243183)) (lf 69825364451415) (lf 3293463) (lf 9371927886321861476428))) (node (node (node (lf 13691363460) (lf 104462731952136) (lf 13691363460) (lf 13691363460)) (lf 21475229728) (lf 135805726941383) (lf 3383707)) (node (node (lf 963870386017198226) (lf 8560145015501272629268) (lf 963870386017198226) (lf 963870386017198226)) (lf 1053962173398212802) (lf 140203907735783) (lf 125358016593996)) (node (node (lf 12013838499) (lf 122056528871456) (lf 12013838499) (lf 12013838499)) (lf 12544308438262509879364) (lf 17114783927) (lf 131956025983066)) (node (node (lf 450611) (lf 891820490707484740) (lf 450611) (lf 450611)) (lf 140202699579551) (lf 3359035) (lf 9150621005030519259220))) (node (node (node (lf 5436219409) (lf 7231790286609372577804) (lf 5436219409) (lf 5436219409)) (lf 117111747289283) (lf 8121032807) (lf 100065759117336)) (node (node (lf 6789122479188201341064) (lf 6493992586751244533782) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 5436465223) (lf 9372022478413690945710) (lf 125358956118106)) (node (node (lf 127005875298467) (lf 855785095410728998) (lf 127005875298467) (lf 127005875298467)) (lf 122609976631447) (lf 208914994790492) (lf 136355548954736)) (node (node (lf 101167016476820) (lf 108864402407486) (lf 101167016476820) (lf 101167016476820)) (lf 15101313184) (lf 3391829) (lf 9372026976508780085344)))) (node (node (node (node (lf 2483101701) (lf 6493884492663606050824) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 8560289157077627813956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 107598678076773038304280644) (lf 3359083)) (node (node (lf 12013723795) (lf 12349177868) (lf 12013723795) (lf 12013723795)) (lf 1035945575865442498) (lf 131407411962027) (lf 9371954879332323426328)) (node (node (lf 4228112407) (lf 8560081968405024210970) (lf 4228112407) (lf 4228112407)) (lf 7584096337) (lf 811091) (lf 139654083887216)) (node (node (lf 7315169293) (lf 1044936280029069354) (lf 7315169293) (lf 7315169293)) (lf 122060489179290) (lf 3293449) (lf 8855491097756464660534))) (node (node (node (lf 84122371432581) (lf 91268592222216) (lf 84122371432581) (lf 84122371432581)) (lf 8523341879) (lf 61029808136231) (lf 3506553)) (node (node (lf 1237015) (lf 8560009907512451268628) (lf 1237015) (lf 1237015)) (lf 120410416455883) (lf 893029) (lf 112162400469046)) (node (node (lf 10625756950164884619280) (lf 7305766425083811184672) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 6107619411) (lf 8523800679) (lf 119860995244116)) (node (node (lf 16040452267) (lf 108863462883376) (lf 16040452267) (lf 16040452267)) (lf 140202833862875) (lf 3178785) (lf 9150611993433217990732))) (node (node (node (lf 1695889) (lf 7305793433487435923464) (lf 1695889) (lf 1695889)) (lf 15235326147) (lf 9076870068535266394310) (lf 3539327)) (node (node (lf 18143619768341) (lf 8560172037099036901396) (lf 18143619768341) (lf 18143619768341)) (lf 44535388872717) (lf 140203907735727) (lf 139651667968076)) (node (node (lf 15235080355) (lf 93469494558756) (lf 15235080355) (lf 15235080355)) (lf 12544308438262509764628) (lf 2039929) (lf 126459138850916)) (node (node (lf 12282388643) (lf 936857586492899398) (lf 12282388643) (lf 12282388643)) (lf 9371954918371161129118) (lf 3375425) (lf 9150593984532266614870))) (node (node (node (lf 14026940557) (lf 6051207673089068548108) (lf 14026940557) (lf 14026940557)) (lf 117111747289221) (lf 8121098345) (lf 119856968712216)) (node (node (lf 828750302635278472) (lf 855785094336987158) (lf 828750302635278472) (lf 828750302635278472)) (lf 7449731143) (lf 62129856716849) (lf 125359358771296)) (node (node (lf 126456052375714) (lf 1044936279760633894) (lf 126456052375714) (lf 126456052375714)) (lf 135804653068439) (lf 1720444884563640382) (lf 9150503894947532996662)) (node (node (lf 11437512784544503578646) (lf 114361960628286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1859683) (lf 3359063) (lf 9150666049822886068324)))) (node (node (node (node (lf 10000343173) (lf 8559955857719852957704) (lf 10000343173) (lf 10000343173)) (node (lf 12416639129) (lf 127556637229126) (lf 12416639129) (lf 12416639129)) (lf 128108474425541) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 108861046964236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7047094343) (lf 130857656139946) (lf 1490998)) (node (node (lf 10805829783) (lf 8191210137324945391642) (lf 10805829783) (lf 10805829783)) (lf 132506252353741) (lf 2023603) (lf 126456051843126)) (node (node (lf 7449485359) (lf 8781505956480817807402) (lf 7449485359) (lf 7449485359)) (lf 6241869901) (lf 3244303) (lf 8265096220299510841420))) (node (node (node (lf 10201669764) (lf 855785093397463048) (lf 10201669764) (lf 10201669764)) (lf 105015575691422) (lf 128108608643239) (lf 3375485)) (node (node (lf 10256777044239291973655) (lf 6494019607249497178132) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 129207314784459) (lf 69826572574827) (lf 125356540198966)) (node (node (lf 123156108132504) (lf 107762877497376) (lf 123156108132504) (lf 123156108132504)) (lf 14295916691) (lf 7986798647) (lf 131955623329876)) (node (node (lf 8781505959783715651750) (lf 130853695766576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025162911) (lf 3162407) (lf 9150666036628746534988))) (node (node (node (lf 113261375897744) (lf 7674737322161552801800) (lf 113261375897744) (lf 113261375897744)) (lf 14161633475) (lf 9076870068535266164902) (lf 116558433779736)) (node (node (lf 88520954929301) (lf 7010456384819777716246) (lf 88520954929301) (lf 88520954929301)) (lf 112713566560397) (lf 140203773485231) (lf 126458065109076)) (node (node (lf 1351717) (lf 12349374500) (lf 1351717) (lf 1351717)) (lf 117112082825364) (lf 206716307144808) (lf 139653278580836)) (node (node (lf 12416606357) (lf 13960151120) (lf 12416606357) (lf 12416606357)) (lf 53332690051105) (lf 3506497) (lf 9372062999808240975958))) (node (node (node (lf 11879587985) (lf 7453160222693544607756) (lf 11879587985) (lf 11879587985)) (lf 954875284410613892) (lf 136905372803301) (lf 131951596797976)) (node (node (lf 10604470418) (lf 8191210135125922136086) (lf 10604470418) (lf 10604470418)) (lf 14966989007) (lf 13577312604388730732592) (lf 136354475212896)) (node (node (lf 876587) (lf 8560145025396877279270) (lf 876587) (lf 876587)) (lf 1108007568553951382) (lf 140203773386943) (lf 8265105215404137693238)) (node (node (lf 135802505339063) (lf 127556100358206) (lf 135802505339063) (lf 135802505339063)) (lf 15504023779) (lf 3473755) (lf 9150666053121420951658))))))
set_option maxRecDepth 524288 in
private def p22213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c0e54b4b8a0a0cb257fc40f15fd113e224844f0a4d2d262088526968f01fc09e4b4580b204f25a1c07f027a01640e24b4184ba096c29348f991f2271259fc62b04fd2cf619c835a967713542c04b39866a0e322cac0591591001e0a380070b2a05a259bc07b0389072604181c8966b0c2414b4b3380ea2afa598c3eb02852cbe2a683bd0b092c3608f8b0c965b04b40654b2b89ba1602594c00900712c9e2008426964b13242504b2383620712590c05d06512c7e097823e963b06bc09785c294db04bc5364b1b835e071258cc08d01a52c5e017827e960704ac5814b158c560a0a107c20f0412149a536c1bd14d92c4e20084a296230c241474b0f803e00fa586c0e502792c2e00982808b6f053c0b3405180a216da327c5d30a31190e321823e8c970c2c1ea4649804200e2321c1bd0b0119061f581408c7b15342c045fb8bf60e3231dc07705c2012a319c56f0bc20932315c25704aa149a312c121027918862a683bd0b010f96323860507c9086e10d80cc8c3b01dc024421b8aaa0852109c2130a3e086a306c07302790df61be837e8177042c05d40018216000220dc52b08350d4e296835286af14b41ab43558a5a0d521a8c52d06a1157e294855e869f14b41a744178a56105a20cc52b0831181e319860c8bc7190c32045c78c86171a2d3c62b0b4d014631d80508bc3178c2f045d38bc6174a302c6070c0917e630385f88beb181c2fa45eb8c0e17aa30bc6250c39185631286148bd318942f4460f8c4a183a301c64f0c2d17562ea86028c03180431045bd8c7a16f22b7c64b0add191e324856e8c8319042b7463f8c7e15ba322c6470add18a6322856e8a3318a428c4b0980e2007401c4b078a8e159a54bc545152d29d612c8a7494c700845314b0580fa187a581c1bd15b52c0608f80df158d2bfe206801495fb151c2b14afb804e2be6039804895ef0d041cc49738992161a47cc97303e623e22f3c5d50bcd02ee04380d701752bd6008828495e7047c02f47618296059a313c08305fa017a2e1c08305fe017a2dcc1ab00bd16be10682468b3b1d8c3b484c30ee1165e3b08acf0ec5162e0d6805e82d70bfc1ed406983d6085a028c59d00a100d62c5816a802f190c3138518800f005c01a400181b601a40ce80008007087c10b4001800218042e18169000e000c2dc40018b2e16bc00041c98a0e0722578c1b109dd2bbe0d885088b7f052c2df4aed835e0912318c5290c612bae11a824a8ba3190c2e84ae980ea0712569c07515a5176e2f785da95cf06b40b9455b8ab62b962b7862f0c861902571c0530b5916462c885f495c306b455d46318a5e156a2fec6430bf917be31986308b47168c02845cf8c8617ba2c9c24b0b26173a56fc31f0a1d29262338a4895bb01cc55f464d8c9e19345534adb8602017a568c07115a12b6609581fd01952b5e010803e95ab193c2e7403b803e00ea527c56f149e1932569c02700912b4600e8048959f12fc3874acd860a0f6a565c17f0ed1000601a80010175187e010803c8b5b007c01c45ab85f6017a2cfc59f00a116862d080508b3f16ac315859e8b4316842d680ba8b5318ec2d445bf837207ec0b945b38c3e16ca2cac5950b7d16de2db81369593014c0e24ac7811a032a2dcc0bb006a16a42cac63b0b2916962dc863d0b492b1632886198c8618622c5c5c300a2162c2d14ac3836a061a560c095020d2afe0128048957b014c02a82469577052c0b94ab98442159255bc1b9156b052c0ba462389f6163e2c78622956714bc2bb8a410ab12ac60118a5c955f0c241ed4a458a5e2912121c30907d90906121805904812ab602d82449557133c2c1463782aa055c29345918b2218da554c0c504312a9e297857895332a642e7458d8c6216342ed824a954b02040a043698a7a0a241b44aa38a9208842b345df8c0a16442ef824c8baf053c00a45938b26175a550c53b0af12a7e2eb85c98c9e17222aec5290ab92a7605c81f68be318cc2f84a9b8a86160a2fdc64f0bf52a66327862c952f11f42b14a9580fe07122e6c58d0b9a07da549c5ed0bef193c2fb4a91801e00442084a8f82b606dc0c2436b8a8202e41b54a8d836a060a545c1b303092a2613a82e2865f0afc1714327864e015c1974a878a5a0ccc1a74a858012004413f4a83829a2a060da818494ff05340c14a6184b2298253ec865053e218201dc07901d200ea2d6c61f0b5929ee1488a79887a1114293441d8a56107453bc56f0c1a18cc322414f829e0544293437d8aa20df4181829094eb0c0c1474a73860a0b3a538c5430a8e0f42537c5090a2206c4536c30d00bd29ae049834a94d3146c290837e828b095412b81e50a4d04fe0a28053027d299e2a1856694cb01640a04a6380f600f2530c303058d0e0e1c1851d06f9295e1298a5694bf0bf41eac25105210f461ea805b07a1297603e803c94b70bfc1eb4a5985fa0a4252bc2db14ab0bec1634a5385fa0a3a2ecc56f0496190432185d894a305940b18014949f193c31f4a4d836e061a525c15303052926294855b0832291e317860b8c86182a522c55b148715dc520c62d147f193c32642238446159a080c09d020128f629485350ab928ee19e833f002928e625981c309fd28de0e78233045528d60a981b302f528ce1cd83a9066e0e32518c1c3096606622acc5290ab10c4e18983170f61) (ReplayFast.packedGroup 6 0x2fd62538bf480cb01ac0324bbd88ca2ef2645c23715412eee1d08bba8b53048c2d44c89836a29fa080c12902012a3e24b8a8e949706cc5254c8785960b2419d825306c132160db805e990706b40bc4c81811a00240088b95050531fe257841698fb149410c4c7b81a22c6407c4c7980ee013263bc3c717711b2e1ce86ca883709b420d4c7598ea31dc25884af0f6531de63a87f3096a1ee263ac4a7095612a43da46cb874a1b2a639c53d0a6614e43fe46878cbe0e741d2868698e311cc5574c6f8aaa154c1494c6d8542280a53ec55307fe115a0a4c14914f930c64358149829230c2635c55506ea0862557c4770eb901c61b68aae803b01c400e4c69803e023407080b498cf05340b34c6586760e52631c12917193186293862b1517102c00a45c184a2294a2dec4411829139e0a98a8a89cb01e40204169881a0af424e416189ca01742734147828e05a40b085bd0b81317e014804898bb010401f8057001a0a3a62dc4b5082d301e29883f9180e156262cc1e70855315e1ce8335069d31562ba8a410ab9314e2c6855e98a3173c1a74c4f8696149a127c1c3049d280e50182a70552286a501ca030556281a626c521093d312e0318044989300640514c478ac6311628e835c9887109c620c52106c1216614f88588bab0c7c61545b183e600021d8c3b10baa16c261fc17f146d30f615089de987728141548a1e98730a741518a1282930a841518a26806b052401a4c378c9a18c261ac5430ac530ce24c8184986328641558a1e90b30a6c42c4c2f87fe10a2616c5210a360e02615c48b09120ffc215445f87f2105a22dc45f0a36116a614c29d13a1309e2128166820f0e4c08345918b222a1a612c0db1155308e15f849c954f08d45534a939316210a517c33315260da2511c57f043928862a18564939f0ccc1b4498b85420a9c4e7498986720e024c1ca211312260c218898a944328bc5108433144528be21a8437145d308611b8aa10496307e2f0865695272a4c1a74c1d87fe117260dc00b02e5126e24c849b08ad2a7e54f824c9833008c01f4c17801a004c1afca3b06bd305618582909827111c55a45af837216ba608c253058d303e2a78582981b18dc0b94c0b8686302613085268b47037c06643c5856e0f12262c5a309892fce5b7855e96030c1c24a8261059111261c8837e84130ef43108b2f172a2fbc5f983ed1602082419c837b06b6297c22485268c2f1bc41ce86e28bff185c2ff4c078c5e182c20b4c05899e300e2a58580980314c42ac4bff86722ff62aa852697f70fec20b4bb588022c4c5da849c97f30afc17445eb88d20fe425a841705b217ac3084bb18852109c0178bb097ef15541bd4bf5897a0ff42474af580122bd25e6c029009d2aae4cb8899031a26ba481c54b1555222e11885829103064c445487d92062204168887c92070b4c16a8902862b0c541f243e7979a0f9a5f9c339077a15341bf4601898e142a2d1c6010b452916294823914892a761fd84189337118c214496d85620e322a0c541153923ce0bf82b1133623cc0f9896c97e311fc2b146238c4619125b2c6450c1e105a527cb650921194e527857689fb19142c784fc8b9b17343294bef877a0fba5becb7d0c512fb65d3834e8ab714a42ad4beb8366054c0ba47298e7609a43944be9861229ea328c4ad0986178c3288be497cf12b40bf863f15aa08aa408c15902b6149a032c06500da20425f2c5370aed2f8e090805e97c301fc5efc12300bd2f76185829497b706ac53f4bd980222f0c51d80b4977b12bc5de464d8c9a18b25ebc34306e60974293441b87f6106a5eac02f162921be16982d110dd2f4e0e185d897a30a9c4824bcf837208fa5e6c6050c8d2f2e0dc8172979306bc11f4bc7824208fa5e2c02f00292f0e2048bc18aa6149a5dfc05d00ae05d4005803c812b049404a80d297670c2414a459f86062eca05fc10b0b3e02fa0e6c127036a08fa0e3c1cd00aa071a2bcc239147a29042bc4bbd87f210625ddc33306a12ee61a08394976f0cec1ad4bb5836e29fa5d9c2590521186e0f48566850f181c30d427d84fa003414344ff8c8a163c27f404b80ee012a5d8c25304fd2ebe2b18bad8a3610a25d5c47f16c52ea60f38428974f17d43234ba5844a159a5d1c33b06b92e8619d8360973f140424e4b9d867609d41b04b9b8aaa0e125ccc555042d124e322861709252e5e2908429084e00bc12a827e972b0ce41ae4b9384ea0d8a5c8c1d103dd2e3e13a842a971b023c07f4b8b863e0fd25c4c555018a085a5c3c40109392e1615f839297071554062837e9703014c07f4b7f880a00525bec5f106a12dee297855c96f306d41224b77880a100c00a4b7586760e4a5b9c51d07252dc626b805e96df176c1264b6d837a13a25b5cae50ab92da61cb851d0b0a2d9e0938b4e96cb185c3224b63880210a22f4c5e90bfd2d862f7861a923f0bfc192805e91ff15342c448e180e6017a320c251051d046e16582cf04a60baa08ac11b0222045208dc11b11be046448f411b822e044c08d88e08b5302043204115822a044c47f45998b5216625afc4070939007600e804a878b0f141a083928723049404a80fe82030e440804b5d813603fa5adc07b16b3008c01e4b5786820ecc1c94b55811e2d4e08e80fe96a309441ba8b10969f03fc081809d07252d3603d80408397)) (q (ReplayFast.packedGroup 6 0x36960628aa91732368e0dc81749a3f347c1cc4da1837a13ba6cfc30905213676119879a9b3701741224c0b8a52302a6ccc2350499365e2008b87094605346b84d9583a22ff26c9c2c5170d086e10d82129b230a6c4304d8f94b230542864d8d89721cca6c5c5531ad2149a6c4cd6f0a4d35ee2968d7a8923180c2484d8784661c9a6c2c1891ae22e1a6c1c9b312c6062c4ce4d81843235fe04c85269afb015402982449af708d43284d79895a2fb26bbc9ab12be062c4ca4d7582fe2002421c29f0556210a6b9c555186135c625184cd030535be0e981d5002935a60eb8d688c7700a431d4d6d825a03da6b5c05500ae13ba6b4c1d90029359e0dd8174948714bc5214921934227fc114892098ab14bc62a43ad875a1f526b2c555068a07642934aa98aaa2aa23c3c52504291a5651b87868d272724346c9ab049224ca345c68b0d260ebc34646918d2a0ea43484007833a001a6b1c02d04fe07443154d6181922e6a048c0910126149a648c1210489202e11a8c908f5f0c443d744ff901613fa6afc3bf01920e126aec4b10ab51f6629887d88f5f099c50647a78f5e1e9a6adc34705910ad6173811b056a29ca6acc55108b1355e1c08b2d06f535561288292891f0fec24747a985621ea26a9c55308b1354611b824a895f14ac2574d4f877a301260fcc1f0aed353602b83da9a970cd419b87c09a930c8418c805e9a8f15446a2c527151710245454bbd9a02005254ec33906c2291e01782810fdf004c0b3464d8a5e19322f4c4a90bd11fae01785b68b1b11c40e1858c8c13133c602850b163a14222f4c559148e2a7220dc61108350b662f482d88bf717ec30446078c0e2ef23f4c7e90fd61fba6a1c02b0ec11fce25687f28d170eac1d6868a9a83070c51c85dd049534fe1838c09059d17fe2ff848e9a7b004c1a54d3b88c630d23d9c4ad0f6532ee5a08296941714ac65d489d84ce283450582d3113930360dd8c0c9a73015c1ec4a43948615722eec58f0bb934de02d83289a6b12ec1d38cda9a670d0c5284d318132033a697c343196d13f60e184fc9a5b0d0c29346238386188a1b5c33707520daa695c26518ad34a61338bec89f7070c27d4d2784ca2fb23f5c4bd0fd5349618282c88f87099c54347ab874e16023cec7ab0f391e8e25c84ad0f451e7e005801304fd1e763cf83a307361e723cfc79f073e1f0a691c51517d92f061ff8bc08ef314d429887789a430e841ce87e09a3f0c141ec4d1d87361f1a64fc489193d346e19182e69a3314bc29a85310f29345e1fe84bd09212dae2948b6a9a2b0ce465b4d1380ae0f4a1f0c93b13ee0f844fe4caf995e0ba2688c0770659343e0d581848147028c2d2c5a5026d0c561d183149a1b094c16447bd895a12e43de47b9895a1ee2681c4ad1a05342e25684b90f7515a623d85689a13117422c8d0786160a3a682c261084d340e25987fe8f7312cc25c87b8859b094c16647f3896612dc3f947b1890e1442381c4b70e051eb63d6839f07361ec23d6c7e107461eb2680c55319ff102c29347d7875e0eac3eb4cfd8dfe0e6c3794cf98a42147467c4cfb87361a9a67cc16f08c133de19d835b1746094c016828099eb0ffc23c842688730ff421c4cf38aa2149a656c6d507461bfa5f2c237147a32b431683df147e2a82562c6f707461b3a3e2c33b005e00ac1b047a18f8a0e7c3d047c9898633545628be48f4f1f241cf87a68db71b641cd86da8b1b16342ac4cf199aa2b146734cef896e178a676c33506661f52675c4b504da2fb2376c39d07421bb2165c2fb05951ebe1ce83a50f5d33a6017828299cf130c29b85748f570e741d283a10f550b2e18f82ca997b2bbc65e4ae780162b9a21cc28908de10e2672c3a10d7910e62ae86350c2a10e2524c3f90a62292264cc3fd098632625bfc42d085209e45bf4aef95de1442578caf10a21338e2a9821897e3151c5f84bed8a5a2fb2670c31f07e1337e18f83ec99bb0c7c2844cdb8a861602667cccf05913366013804e9813097c6044cd788fe1422667c05d00ae333a66ac3fd0986123a669c5090a1606b4668c08303891ece25b84b90f65333e0e28cc6999b09fc21546cd8d9a1b1c1d186da8d9b0e941d086cc99970bec1f64cc987fe11e42144cc785f60c1c2874cc585f60b22249c4ab09252e9e5d383569987096418182c8998327dc4f7829913d532fe2618be4997b0c1c2774cbb87f612a420cca77083132e60de850e996f15342934cb585f60cb2659c46f0ead32c62a8846087cf0ea41f34caf859e0bec1754c938466324a656c237192532ae615842c993b14cc5b544af895e3272654c53b046e15da653c261059d32962a583ff08c118462fa861098030c1c0db8c009947152c2304ca184c2094c2134c9f82b605342144c01830a004c1674ac188d63002092c125158132762388c0b8bc618bc2af49ad98160b3a249c3fd092524a64d4892907c226b23f4c4bf09861fa264dca6b0a4d30c61a28526829305246184c7b98f603da326c64d0ab932661448438992f09ac5434c95851e1182649cb6f147932462608be4991f047402f4c8d8bc618bc3184c6d836e142a624c5430b0915e629d8578980f119c60345eb84d217aa20dc4a9083530ee1878c6c8113022462448598546216261ccc391875312e00c8c4a8b47047c2d142098a9a08222d7c12b0b5d) (q (ReplayFast.packedGroup 6 0x2b2661a85110a122bbc26585630a8e2f841fa8ac907b12176150829910b9399e5d983730ac539961528a189cc72ec413e4e6183d20d72679c33919e5382e29485d897cf087c5c84bd3839e08cc5f34ba78a4214747054a998386164a501ca3d153228da45dc0b1172917fe2748580871b0ac425585ff071920e61368ba68b8b06440c688ba892705fc24944918a3e148c22b4199833205fc24885c4906712cc5e9481795aa28da40ac4630546280a409c8151066204c0c58816906706340c88832906308942b54815902a20c40c988389bab152c2038dd49cbf167c52c82e6988309d46208b8e99ff152c67f4e5d80220d1c454c39911520e4a72dc6e507421bfa72cc3a10db90ade15b83b50725395e1e3863c983f08d460f8d989cab04e41df83ee9ca714d45b74e51879a2cea348c3250d21029605285088d2f134c56d469182760fd2345c68b0d221a5a727c553043939362458d589c97101c24f406388fe335c031850a99073844641850a9c93101c723c4d9093d391609783d29c8708f40664e2d84be0e3c1674de7842a08640958d8117fe03326edc33b06ba318e1cc8c630725222e12584bb1115081e29384610c6e081a6eac4d908ad316e0058b0a840f06e41038172936b009402748df854e26d2415c27506b516966ea8014826f133c23c8de70a1102961868dda814715341e785848113152c26c845880df01ac036806f1055018e66d8b1d153500661a683dd0032029409980a10ae20f7404480630032028c5ca83f517460fbc71682ff07b604b409788de8147021c08580a2814b018c08680a5026d02260318089021216922fdc39d066a0fec1368c5b056217ea720cb951c7f00b41ad422b8472073c115496d866e25b24abc40712ad38f62638b5e92df270c21a896e8f0f14743c34e3b829608345e54e3982c213a418685849c6f0bf414a4593946e08cc2c94e3584d2316a2ddc3ed01020fba235c8a505aa284a232c46b0eba1dbc232876488d716ec3ad846b0ead16ee23384710ec5080e42380db11f505e60bc8175040618da2d3c811030502962dd85a7014938ce1828c109c632e54096835d067e0332717c811151938b61f7810106b938ae08688de9c53014c02d832a9c4f02640694d0d85f63432712c0ff1c470024711422d839e08b2454c12901fd208609680d0903722a4410881a9c4700441404e2195620fd270fc07d0081387637c81350ccd296e0968a5a9c370ffc23d842882a7054c0d9817295c7023457180ca95772aec01080550071312e6258179013201640654b2981a2033c0298b2884b30c0c12c82969c33094c6924e17857e0e6270ac3b70729384e04680ce9c2306ec0bc4e0f82560342665c3b519960e4a706c0c501ed382e26784569c1308842a485649c0f0ffc6d38cc89c0b1024145845c9b97087c0e88dcb1b49380e295855b0a261062700c52f16d515d629884c30ae909862908395073209846924dff8a9a16041e38dfd860a0b1a663c40708b1195666384cb0939185630a86549b4b087c6d245918b222dea2e6c4370866276a29dc53b0b9a2a82625c63702ed166603c83f482b7061c0c1815b093902ee6258599017522a606e80db115137ee200849e9bf313242854df78992127a2f2c5cf0bc937d64ba81f3139137ce10e82310c99283e14e8a0e94ef29dc62d482f81b2035c4174df1988210aa165c2cb02351bb62298d66891f12a424746db8dda1b6a600c49918012fee2548bfa8b4702342d142238a92088a5ecc01317b133be2958cee974f0e842968ba69bdf0ef41f84c498a8616040de8c489bdb01046124deb8a96138c2c14de98a0e12226f3cc05099e240c23c8b1d0a151f0e1d287c29bcb00b413f4de38a862e926f0c2d11291377e2bf83f095b7020456d4ddd8242190a5e3c5810b0a06f45e34b6f96de15625b8c4d516e135762358d5c9bb706c45f04dd9876e0fc2578caf10a112326464884701b223ea275c05500ae13aa6c8c49f1496118261ccc3910b636444354dd7818e30b2515c0c70702367c1bf4a1d818e0862434ca2b143a0a8c4344dd59ad235ca6e9c0c104312e0e0628b830a4a2e626e8c51d0a3e027a6e7c40304e6109a6e6c42d0852100c13f482181ba035c410445188a2149a6d6c12f04891f8664880ee8faf154c22e43ad8fae0eb43f04d2d880a36b2639c5551a591f6663987d89b97052c5544dc983a22f0a6e3c2050a4d30c62668dbf0a1d06660bf819892c3258444c8191132d305e01e80f09423062c125498d84e6305a4abc4c7093d25562a88c30912304846be8142871305f41c4488d942227aa440c98d11022552443c887132222440c8895a910f221c0c581931119221e443818d12ad37166b48bfc942b0e841f44a11942215cc50a4dc388b6356453a4dc188de1d9a5fec34117f936c602e8db09b7f06ac0d8849e9b7b100466484c717b6127a6ddcbb1170d36e60d581829b6f089c4e44d3780a634da4d5c95f112e064c4d54db5805e109a300c4790c0136ce6be8b1a964735ac5914db180ae07123eac14d03111ea63ea87a90fb536be12980149b5b002c0098ccc984b36b445a8c25103902f604380bc9b5b36b441180dd11d136b606b80d9105936ae12f82c69b53086410a812b0199369e6ca8d339ae634ca6a6c0531a990e2625d849e802f174400b83890459) (ReplayFast.packedGroup 6 0x8d46c348b7916e20bc475437d86820df275acb091832387c1754ea99cce0872742c31f0a210df61be839298ef0ecc66f444986820f1c63b854d089139ce73382189cbb388c4544bb99d6a1bea1bec34106fa2ee272bcb0107252d760938b5c9ca310042148bb1176939062648e568137026c08247858a6a14bc3c24e0587520c4416c47e5875a1f92057c0a9015e005227dc4b309f536060408ea8979f11b4742485d853e217215dc2bb1cb92cc60918b308c1318244814b4b81062d2a106c20d179d345e2a88d1695cf01ec5734089880e0222571c0e115c5357e2a88e048fb3155c3ec4d5d8a9a3942699c3391c8134060e88d32996714c46ae4c9d8a5a3272642c1d91b0113f625984fc8fb314bc3ec45d78aaa357a0ebc1d71a010ec623a8cb2817b0ec405e430b893a128c1858c84820f0ce4083402b8056175a16fc02904a60b7c1404c7d85f639ca549c8830326248a469c51d18f916ce46985b31409277e54989d69363211c58289de88cf0fe423389b09d6b04d43344eb384661502758c3c916753abe0b7815c8a83073c2a04b7d8a5a2df24d8c9b1192d2c667138b1906b932362948c8c9d5b2edc4778b749d5712cc3144ea9860201124d8c611082d16ce2d98a188f8b0cec3e285b6933316ec19583ec91370fd455880f08fff09f4141802905cd1fee4cc889b031a26c225fc4bf0ff6130c3ff44bf897e13043fc48038ffa200c25e880096970c045a5410d821e043461b4ea7969e0e5a74cc4d916bd390e2a782151c86086270bc4070816061243cc2bf18c60d2405a802d004a2fe2438c4a3093a06dc27640a5814a1442021c04310e221e21bec39106f9384623f8428977f085c10c81b9177d186e28e861a9b4f07446d34d99878e0d045c2464d85a6148470b43df846a38045bd864d0c720f7c2f08d98918b3344284451987f214f428c48bd88863842455c54b0782224e2708580903b0c1444945b1919a2314455881d116a16c445e490181fe0414094839291db21f448047299d321ca43964043808621c4476819311e13a96021818d11013a8e5a0828e9d43002c00780b49d3f06e458f4b4580aa2d1274ec00f00261e7c5bf82828e53099c3944e9b805a2c5274cc26b0e513a5e039804c9d2b00a458a4e938a961612321c6430b092f3e0958bce9d23118c21484649d1f0eec1f982fd07053a360e88bbd9b922ef2745cb4105253a261a4834714a13a1e264854d0b051fc61d687f088e711b423987569d0b11a43ad4e838026060c0c481b702d13a062a58543090d39fe15f8b24935320ec4d482a7134939f6007800902cd39561e8812f12052eae23f8bab005e2c9a530c4c90b05126e71e895714c2126a703c52102ca09ec2154d7384ee0d82694c1d1043e02b40f74b8983a2087c5c44d2197be05c468ec1d1043e2e2472a82449a2f1024145845697c700ac01080f497bf074410f8aa8932f07e40b78d73178924764e68997045224724b6c1d11c0d25760f48b9492b30bac173889384a60b3a258c4b11a51223e1828bde9113256444988890316223a430c553042d1a4628e8525042d179e6b3849e8b6b01640ba45b391a60a9c43042d9873e12ac15882d912d9166e360869100bd00d60d080348407080c499438b894e345a1a7c4bb1bf50bc6199826d074a0d3a169c2bf09450ace6908d1d0f95066617180fd8c3a0ba2033c4b3097a0ff40cc4045837a2f8a002c2f100ce0b4c1c580fd0b6a16cc2f3859b05660014022495992b2264c0c8895c92b3064c0c689589cf705842768307094539e602a81729cef052c5e24e7583ba2f12739c2db065506ae0d581c4977f18dc0ba4905807a2efc48241b1860e06c46864e718b3e296412e849c9cdf10042154c33836e30ca736c09b013a399a734c395059d399e22684550a4d114622584509b8f160428d849c99f3075c67c8d00840f076404c8dc6820304041034e2d888e05d2613c14b184d37b610585270c56026451d834a812f025c6bf4d9d888e2efc1484d0d80f6017a663cb4114a52f163158bc4982f04b40664be180ae00f2573cae700792b261828e2c92c7030c10b48ef85b6343246cc05f16e22cec17f850e91a7234c42d82a11419234e14c829d10c921ee124892690ef08d43a1479584661e52342c233046a1a12439c2351b3921c64388191031621ea438c877031a23ba437c0c90aaa0dfa16ac86f11a50b4616888d905aa21ca168c2d705a221c24adc4870a110a5e18586ed08a6004c14b4905801a0a42418c0870b411b061e08b3a8d0f00bc14245eb898e331a2d6c13907dd105620a86588097012c2b1446b87421a8a20ac1350d5106b60d681c487b305d410e43b980fa16b20f9c4b70bb1012e56482ff186a146c2a283d914e2399c192831f07d6247c2b5812d0772012c2518e33058e00340f48c17007230e2025cac9186a0f6428d8a71064a0714564851b14e230d41ec831f009615242a28a35123e0ee4097812d07d60c945f0830f1cd220c44ad815f16c609f46f686870cca197433385eb08d610542348981120a27ac0f986c092b72b2461a83d90a3629c448f83eb025e15ac0f3895a8097012c005818292b7256c491824912c51df6119877c9cd708cc3c24e6983d215aa5f0c5630a3a39842b54a719b7e1336266850a87b3151c28e82ff14e20f6469b81291c2d)))) (q (q (ReplayFast.packedGroup 6 0xad40398af91da224560068a729227101c6c8490580522be247dc5350ab51fa63f481b502b6230c71747e9964a1fa46fb48f59bf2235428448f1899214246fc8dc7093a2c7428d8a6091ab153c6078b1d0b0117ee231860881d734ec13682b10bf634d407548c7801e34f2461c51d1b56228459548c1877a244431048b389be060a458c04f179a00941b04885972e0e4a440c2bf16ce0e5a433c4890851218e2448bb0892b0edc290851b072612543fd485d876e24443fd4803827637623fdc3b70b01177612785dd09f51fa62068dfc869f05f41a747e789b2300a308c3b707dd177e1e3837e87d3177c1f445bf82de354a2d0c0830b1513e604680cc812f025c06644f383d63092252c26b07f2325c3088c7e89232e5c5cd448f843a14941c0445d8a4a0d8222ac233142228da1b3c4b507f229da177cdf511f50b5e20384d919450a6e1b388fc850f02c45d142498eba11a43b2417b82f6219c5078a1a848f1d543b587490ea2381439841a98a46147c292845d181a12420d1c49d094606dc2d3417b98762174431415584ea310a08bc07916b20d8a015c09106b200aa083c9ef086e25f2080c405029610a2051c23d014503ae5fd8287091d03a627984f9137d02a6549892a807300e423a8aaf0eb500e6638876e803b2414030802304a2007401e803f00ae03ac1488117051d00761288023003a03a401c816f007e030400a403980c224140118251003a03a4088803916520a3c070805b1c4e0d7201cc01d01d20944011890500c20a3405481170072014c56340e9804609446aa829106f20dc402e80570072031431b817a803b008c128890500c204045738c19034628d46aa8d9f052229642cf864b1b1e017402d817b001e05540ab8e9d020e129419c8cb706fe091c2a38b9501d23a3c00e827508ca247200ec01d035225843fd87e9097e11bc3f341a992523a94440818b1109068e60c8023120a01845f080a984a2044422a828f0672045c05486370029045e5ca8111985e0a0a080c023007a094401180571ad20a44147816f089a1692030c021029600f473c805500ae2ad40308905089a04441288d690b4a0a3a030c14b004239e401e8055156a0184221844b0202045a0cdc29b1cc9045e010803d03a2154c4768ad71b92149c51d807d00ae2b446be8dd50222256459f4111804202ea085ca13143e0a6451341018042052c01e80611cf2015455a844b03a216942a988ed088637b405dc42702cd021e10580c511da37b2030cad70352018407589d880c306a4568889f049206a40d1819b004200f402a8ab515ae052c73c8ed9087e154c06a81f100c2027405d88b1128a021c17985a10222045c08c8913126e04044a140bb849206a40d1802115a2052c73c8ad714c600f402a8ab51db2309c0cd80d503e2018405d88c3031a292c46040bb8216021c05d85a105e60b5a124c1a9004200f403e8a18835300840a58e7915ae087c010803d00aa2ad456b814b1cf23b6404e806100fa07c42a9843f0336309c0d181a90492035417788b3129a021c17b85a10222046449c89150202252a177cad701aa052c0108e7903e200f403e806105de0bdc51442ef8216168404388c6849300cc07589b08353052c0108e7915ae027401e80610336068c14c82ef01aa07c449f810b0b42021c46a80eb13a5068e53181a311ea068c04e8ad7006606a407588fa835303cc2df82488347298c04e8e3b10061a4a0cdc1a31496298c0d4819a834700840a5803d00aa2ad456b8e7914c602dc6e481a302962a320d1c19b0346067c4c8419b937e066c4d141a994c606a40d1819f11e238ec4c749398216045c49c48a1871e0c146d542d794120b5c45048e98a5614b43e647858a661e122d2cc730b490d9e4fe836713dd092612488e89b93154c0014c9d9b46242e6b38c0e8007074400148ed8a4e0d261a48347002921fe119879884bf097c6e4487d90fa23b443f82d712151b262c183da8493092447e46c78d8e1b5436486cb19393b6653e87609577070c3b7480381ce080455d41cb839601744014eb787ea048c1f64e2b8802367626d887099670d6453549118b0a0fbc6c083ec91cf0e9465948dd80b60b1a1d1c3a30d51044e192850e817b0d9c05e41098212044408581171221042646e81090226239a46ece2b11b935665258ac3042929a675b86d2920b36742238013120a01540ba478994d235623bfc78905121dfa5b0c05300b60cb2520ca3d148232a21c5cac116c20e2a760cec114d139e673c803c9daf0d041bf497788ca120624089e48b9b27a42e689769dab1b941d286d48b8b171443a44f5945213d44dd480381060cb225fc4bf10053b4e18f851105ce01d4768c2e718be0b8a767c4b709721eda2f2c4b7095a1fd2156ca870bca0ab2766c46907f238d2765cea308c13b264158521171d3aa62448b629ac3039409f41258252040a04ec0790c3d026e082809d0022155404d8103024a016c0948d61024e3aa41484ec79ad200542078bfe9bbb08d42ed4bef8a9a0ef42c28ddd17dd21be1df886e997309140d78cb884870bf412145db849a176c3184ec58a461484761c0c7013d3b066cf8c2c9d7f0fbc072811f1d75136e26d8b5e9d7b1a440dc88d291d320b407388e89d7716ec09e83ee8e1311d43844eb9887a0f5275bc3a30df9361e119822c91d7) (q (ReplayFast.packedGroup 6 0xbc105801104aa3a32105ccf5199200bc1ff855308c6342458b8d6902de33747428ed311da131c2688ad30595046e022808708c6354c19a804508c6021c1c0811b1aa6082c2848511162e1004591420b808a021c231831f04160cd600684031b4e3732105c463008a021c1c0811b063e37041a18265162e10046628b570416380462887a3066a1a9a1a1c045018e118c213842d08062942105c6cb08de1e8208dc55508c60ffc08d8d5f0686082c2934381808a021c23185d70702144428489970c9612445b18e651bcd12461c08af1197a0eec2484997964e2c8a1c0c555063e0e022ebc55508c633d466483ff1c7e046c6af828b0686265c1c281d11b5a2e6208dccc908c6175c2888ad318aa33d4017855507fe34d458b8dc502363b4a2ebc46307fe38fc2aa8d35063e0c945cb8b1700be0a2c2eb4e65880235922f3cbeb0bcd07e610f8463085234a40fc44cb8996304272cc5cf0bc60d5c3d141f988c607e40608b769c7f154c269817108b131465bd8e010c5e31443d14381972e253c1c0842704a22c5a515c55514552c5e2138b170851021e0438e3b88de1ab2552cd37154907e629181f89c73118c216842904f62dda714c423187138962318b77178a109a669cd6719a5383e1018e0583d230926facad7183210b26f9c46f0cf507e628d81f89bcf29442018da69bc3118c5bfc42d04e22dfa6e9c405089525b607a809d01e507e610c81f9042d05566e7827502aa109c20280ae929f100c760488d86460c6c02f41f98202368a043c04508c6154c67a8cc907fe00bc4b6894f12da011467a8cc9111a021c017855308c609fc5cb803f04a230745e081f9199727641518846810f00bc1ff855308c6021c4a7cdcf028b332c6844087805e0ffc2a984630f3e09fc5cb8251183a01845e08145010e07e407a488d92da011467a8cc9005e0ffc2a9846304ea09c46848d6902de018447683d1178237b46e9813f111a10544a74dd3808a33d4664802f04e2154c23183ff12da34240b780151ad2018404888ed1bda087c07a496d92da0112549c54f047a2a4a6e1c26709722fb265eccdd063e32f476948f588c6132447a4045808a0ec26c5c013001a059a6adcc65060a318a6a2cbeb081e127a250c15b094134f607980f7003e297269ccba11c4a3192631c33b18c534d6268828d08ad04c606481308db30e7c36c4d2180a634e2665c16f17b131fe0f4821898ab131c2844239881608e25fbc33b0a4d2f6651d8d8a81cf0854073821c8bd7255c52585ea92a739f41a5488d94d6309434545bf801a2f6211cc5210812112c1ae4045808a08e469a444b8166332a022c0451a6a154c231844b08c6334a24dc2e31d2a0b9a225c45b08b210245298508808b34d40228239899e1c2425d8c7e808b16fc69a8045074e08e469a846308961824384444b88c6011469a8cd303a2154c2318d4508b508e625d84cf18aa1c22022c0451a6a30140e8823909a6126c0b784530896169444680c5043e2e240568d2900421f82446c38304021e9e09f8789882a24ca24dcd3509760744602870908c6290c1188e4f1a7a2fda11cc4631a6a334c2318d35180a1c240228bdf0f1204fc20a8953129e15cc49981fd1275011669a823909a607446f08d351ab6011410084530705011669a84d109a6154c2dd805f0192087402283ee847334d42318239077e374c69a84630aa607440b8845b06ea370c10e42398aa634d46a785bb07da0c74446805f019208e469a8d5308c6154c24d83ed063a16ec02f83ef02421ecc3d38e010e11223669a8d4f1a42016475d47a784fa1e9c394888c8b7f118c68b8d33172a02ac54585bf002937861df891f08c602941fa4dd3923e14226e1c1af0a15364671f835c9ab7134c26885bb00be0324437838308a6234a6a9c4631aa5285654a83f48c0b181450a4d53863e337c0528b8a9a8b0e9c1ba8df29a7b14841b887d697ef113c5fb4d3b8ec230ea047c08f020934d62ab8038999702ac00a46ef873a1bba64bc1d91ba5324e0b787d698ff08d45214c7186923a32621c08d043130ee6428da8984f0224606ca4b1c912a8672c86f68af30d0c6a3423987663b5a116c239147e2b5455083a7045a03ec63241f582a6370a01ac239039e14bc5208a3d192618bc31686390af2043c2e885c90bc20be411581f515d601b401a4bfb91fa213c06d893a92fb25f45af4811902206225f0c3091d452f361e185ac8fd329843f48580973738e42c14b738672351a5b3ca3b06b92cfe48885809657152c6a24b2981622f9a573ce2907e100ee01d81ee94cb01545324ac7888610ec6f34aaf8a9613642c44a9f80ae016c09e43cd879a017a4a3c93f1bc2251a549c3c30b09224e2a683cd112529de11d8dea94e7150c4888cda8a8308cc09a8a9f0a8128d65268ac30b1128a626c8a4c943f025c10e4a1b8a4214947654a1980ea0132508c5431181283e2068d2e94130edc5c249b1876e38546ad83969347132415f8e7f1846056c28d898f836a29824beca7508c1073626489730b02147428d854f072a07346fb496196e61fea233c26d08cd125626483b70ff612544b9851d0a9e37dc0e68e14929b07f4707494b876e21744cc851d199525162a7885c928707447514939829a37da49bc51f0a46074c5308a8d1bed24567688915009124a618f8cdf07ea) (ReplayFast.packedGroup 6 0xa3c2d9484580ba1b223b4cb41002905ee3b4817a81731a043a48725108a02e448448458e920a243b2484193a2211415582a51081211642482a713a91c8e39189e089ef277c4c58c29108903a60748a2d137a13dc51349e19092278415089da9ba72ecc5ee8cda9b9b02e43a44dc98f8202e43bd4c4190421612158c73105621d424e9cc4113a536b61ce86f286230c443df4acf897a2b3a4c5c98b053221026b4c309051e0aec1e94c41908e0a744ec49d193c2211415489d08a2f14b4322860f04d6105c28b8bec855b099c1564a8996ee35a45ff42cf988209d44c68caf004e012402b8077059e2a22306cb8b063e36b475b860c9b8b153c4cd859a8ff72a4c2a783b70ff63a9c18382c91362004407f4dc18d4e0e7435146ef8a9e1fea36ec6ef0db9200e54988ab14ee3524401805e9b5b0c7c15a8cde887314cc21c4da58a9e16126b1c049001203fa35bc6b7073e1aea37dcadd00920c841fa445d88ba07ba370c0350ab50e8637083a10df534d61198a37031f063c1254c778ab217bc69a45df868215342ef438b82fe0e2a48acb8b063e31dc66f813b122a0ad25c9c0b11725357e2b686c68dc70ffc37145d782ca0d7a08bc3631abe045c2eb4d5f86ba03e407a833f0272034a105c20b14a22dfa22cc6af08b21a7a6adc3ff19e5354e1398d6e997f14742c24843846a32fa1e7c62110860c0454f8dee879b0f3c1e643b987720a744244d4791b621ac06e8950929f04d437e48958a4a2252460c3ff129d0ec62a688c084930ec412448158a3e205269cc31f05d532ce12a8cb296630204598420b8806082a474c52911d134d629586289a03148468045198a561462699c00b1d390e361cf838c99cb07446d24bb9977212a437bc665026a1bda65ec9d513b60a644f04c558a3a286a628c3db1d751c062a885230e0235ba5e3cc630592016c5c68d5a8f3b00d43ce8c0a902b149440a8e1496db00b41424b5d80b634e2591c5270c560d646f24b17846e273253ec339172a34cc0558d4693af036448749cb881234ba380c28b08c11bd637a839b0e01271635c839d0d75222e31c85e10c6a163c0e1888b09f522560e9844b1ae635ba1f1ca3907c6093a27ac3b7178e3762074c0e909e91b8e2a588ec8db30cf45284173837604040b946d18dbe0e8437c46cb8dc20e9436846c78d961b643634087810e1b8a42fc6e307421bf2421cb2f16da1882002c9c7138a272c48c8005112918f61e7863c8f2b08d43ca47758eea2daa3bcc8430db91dd628a85350a621de43ba8ceb0f191e06298878090b31a8425586ae8dcf2ac421646d78dce0e9436b485799ca1ae21d1c3a30d41210e1d286ce89a7134c22d4703895a1c0a384c6b9074a1ada268c4d10d4511ae384846b0e711e0629985350f0100d601a8e3a89ab146c26a46f18da60e7c3784815876e2d742c24769902a216442b82a510bd1c8e42188450546275a01ac035008a11dc39184590ed117ee1a28a50810f0e943694035808a00d40438cc919ea04dc23185fb09761e142ae862d147e15dc35a40879992058c67a802f07fe15440438527068a2f12384c3a10d5115de11a85768bf7142c57085090b82116a22cc17f140500d62ab80390bf600d20a2ca8b08b100d6384842f008a11d401a871c810f118c0d4828b1add011653e8145010e153c02284631b9e07440b18165089628ec293842306bd29f62318045028a10a42908e3901560d724b1c4ad0da1250e4cd854f1526166a43dca9f07e5135629083b71cae1fea105c271084d07e611e8962828b07e41a1820b010e118c43d84d5010e0114231820b028a07445e08e891156153c4a18a7d1a7e118c2a788ab1286307453e81d117823a240b2816314ee0ffc5498427172e37b46a482e703ce23846ef821689ab07e426a8342933b37ec58984dd058d1356105808708c6135443dce9914ea37523d0c0910169135602281d1010e2f0423183ff03f2082c2a7842710f630bc73b84e7013213540fd899c89ab071c6e487a1027e13524cec7a1132923560b7821490f70ffc60e82511a1113564ce887b132107e602280870a9e118c09b81f902c6334c0b281d11c4a004419a88d5041637cc6fa8b17047a15fc5b885bb09aa108c048809718a113560438045026e118c46a854f02c6334c0b281d11c4a004419a8df50416135465d8c38962f118c02280870a9e04dc0b18cd303a2079c10a41f9808a021c09b81f908c610b446a820b0a9e37cc60c8b17047a15fc5b885bb16462a146b180cd18a304fc6124b23808a021c09b81f908c610b460c854f0416235426a81d11976266c4468148962f0114043813703f2118c2168c19041610a42028cd30a9e235426a81d11976266c2c2821d025a033402f8a850646052246ac4630a1223542854af18a9e2e6c57885828417082c71d4af183760872565c3451455266e11d84d7181d046e139811a932f28ec1ad486f895a1a6a057ca3b015d1e8623b8aca810f11dc04386b08baf388407c44d1874a1a82248c4031ba50e060638de6868711dc2378762866b087c64b8a50841701141ff84631b4e30ba0a2c3ff1335046e1ff827b17b102be057835c810f021c231811b15de2854288411b810e011408d8e3b063a0c942318dcf0aa633d466483ff005e38fc02f8145067221ba08dc045010e046c71d8cf51992))) (q (ReplayFast.packedGroup 6 0x4740948ae68f332d54419469d8d3a1e643ee85410fd92d760c18a8d00b2017426f8b5c96ab2d545724b5d8d9216225aac1350d052b962b785e1049d280e006851b14062b946e3849f11ba161a572c00d0016137c26e8183058e128a56cc34506de2b1656c858494ab253462048e38206049c094858491bb2a340da823f00262372341c2330d051efe25c84b30f7d1c063808578915f0b0426e849c904f2c7c2c0481b903622bc41380d911c50cae4cc8d4d065626da524c7b9181528f642a8d149173171445c4a0d8c56313a504c5250a3e068c1298815058e38cc02d86429333266402d8eba940715ec6fe849c9403251449449ff809201d449e43518a52191c2ad85f50a2a14c41a842bd95fe0af400a48b3899222cc384850f0a3636e46fb49fd89920c7c18d89c51bee146c5308e450b01271653f8a8d00b2265e1e9897291671c2452a89fe911702ac05980150c56265a162c2c50895202e0e880a7101607ba440ca93077a3aea405c0c1192e018407a478d95fe1dd4293801314d51dd657f80151812127445984a284df35344db419984de30240cc470b8a26278a36fc62d147e1c2c3168a3f0dbd1c463ba855e8dbf202c35643518db60d4436f470b8e2e1c44421870a8ef3157c294877595ca222c30b46c78abe155c29487390d8e2b9236ec8150c2221740f784558a3a2d5470a40878a52021c2b6878d0aba18e42f785e1096e063c755878e831f280c119818e810f116404387930eea1b744e28233147a18bc31c85d10bc2092c0e1845514921c2a3bac78d16d5021e39c8775010e1de242fc7390d9a178a35fc4590d7e366442bc6db0f1a15745b5862f0c72174467785e11a6a280235fc7810c9b14a42ae862f0c7217442f0864d0db6178c6778d350d7d19362e884590a52215c2f18cef1402361c3268a3690af215c55089fd10bd1ade35b8ac48de313246fc85091b72004c52a46b78de2220435b4a0189661e3a3f4c4c90a9a39043f4470989921fa2043c0870e1227f629a8881846616323c9c3b71412220465f478d8a6214d43c685310a6a12bc3c949f9874e2dd23c5c2350f1519360be80fb0c9904d609a86fe927b35ac08948cf95fe2fda44fc82d12820a7449f4853880205746dd482583862baa409c55919de18ba3e8c7d1187e1dea325c59f0c961272186c30d07b5010e02180d9102519b65298c3880330064336481f8a42147450d846106122a7c17e83f081b7036c412881e9033214c49e80dd119d0a9e49f8949054e20b23d7c7af0f4a2832166c2cd1cb911a644f881888bf11a422f49f58b3e128400989f893772f140f7498193c226024dbceb7027a0fd24cbc0b3132d25ee1fb89e2925f090c14a4919937627aa3f1cb150fc609f247bcd6d18f5215613d8d5289b7101c26d8a7f094508b6116862c8fc70a0c28d82bc8b570bac1748b6100fa16aa3ddccb505d11ede12089b68d171a2c3db42cd859a38645ae8c86822b034c077408b905227f44974005822a23dc48c808b00091dde3e9839d0fc5115e3bb8c3f0f7510ce50089f505462152218c17f0fa11026219843112f5098e204826308ad281620682bd9d060af23c5c2330f1527ee02a805709d927e620689d693e308d4735419b80fa30e2085c10b0336283414f8a0490a3214c4fd82a113e51ede42889f1054227e23d2c7a50f6e1f32513cdad0dc90df61d9837c8efb08d43be49ff8a36275a0dbc4a3036e12723dbc26704d61eda3d2c26904d61e924fbc9eb109e0aa44ff49ef93ee213c15089ee93fb0a7449847f79ade3a0c3fb49e38a561062250c291182a167c02e84a093af35c424e49b78d0a26da4ddc84f053a27ba4dbc3d10d1627f2486c443093d237e6768b7c858b0b1463147f78a460af46b743a18742156a3f8c183133d1f9632f839d0cc517a61e885e8857b0af425147b59a3e0e522f4c3ad13c50e8655085e907411ce625984b709721ed239bc4b3096e1fda1d6c3ad0fe21f941d487de8e0b12cc25b870487571ce41d587369147109424341a9851606a244fc89f114520f646f883c86570bfc19548d191b6275c43548b78d5a11bc35948ad85621daa3f7c02f0fdd036e45b80dd01b622b22fdccb71a5e17ea185c401061515e620382d485c7058c1ff82d592aa15e400a42d185a20b54468417b85c6167c0bd485b80220a0a411c90d17a2208a417c83d13760a844db42a590b620bc15282a710d520be43282a9144d2096417882483eb131c71e81f512ad175e0b184250bad373626389128d031a046e687249bdb10142154ddf914a26f40c9896893bf284c61c89df10d5227e150889e9bab29d45ee8b8693bb054c45e8dfa92f300bc14042638a3a098a4b8c971086610d44ee497192e210c44bc4dbb9cde36bc58947af86261efc3e987af0fd930f64ab8dfb090d269e4b38c6715fe082c6dd49a598ce259a423c9d9187a211a434c8690cc2198c1d7866c933f39ec24f498594ea11045c341b7836e060a4b3caff093d216e5098a0d0556216a4b2c02d0f4120d641a8967054225924c0c02d0505237e46f89ba906f20dc4c082a7130920ee21287ee834f269c4d2829d107506960d081a7034a267a614c7810ab51a6e259869a8fdf1fbc1414a2d942621ac61c82a71c6e289a4f0c011001a02d24efc2a714a6289a4e8c03513c9262e10583269213) (q (ReplayFast.packedGroup 6 0x18bc2948ba310bd02f607884d6812b0e1c06a83dd076e2e8c2e9849508b2190c18e831f1362025426a8e3704fa1e941248487140e235c50b890705ea046405e44d5863e13541db81e7085210ac28088ef12c1190e1db83ec8ba7252c3c984d681e3079c754409f813e03c42e9861789ae183e2438603899237e42848db10b2a020c58d89968beb135c1e9c4c90e12146c6fb849d11ba25cc1828dfd07a6004c02c81828ba7027c078856f89ae13f6264818f090e33720c7c4870d8903c60c780b9013e03c426bc4590d65091e22c8265048d03c626488af080239bc6fd8b8714ae30c42878a95030616545ad800f01a603c20c7c09f031e24a418f84c9080213f20c7c0b9013e15bc0c784d7144e342c26ec76b0e821c940bf852d09b9135e1ae851d0a42381c51d81e7179a1a0c2cd815d09ae06e42c1456f88b21324200818f063e13f6618850f152a2e2a0c7c4c9170e37ec20088dd12e638cc62c409f813e1aca076c35d0a3a0cf41b18bcd0c862c6459a80ec813f027c0c783e388ca1e0422c824f140a120c0e384a10d621e042ac86390bc218d42c784b30ab608cc1f181c30efe26e2119c2330386092a127c7390d6e156a0c7c7810172116404f8465090613f42b7824f0c2e15642ad86390bc212dc0c7878e849f156431c85e10c6a163c1278a3902660c3c1fa456f940a0d7428e8363179a12843218b1901db226c07685a9029113f622c809f08ca1ce414084bd8f02357c2ad428186ba0a0429088c306c6128c62d8b5c88af116420087cf055e0d0c3c085590c5e17f422b87470e9e28cc3a944578f021b6c259855a80cf1dac3b28abb00cd027e0f380b9013e3aa422c8d0319fa115c764860f19da349c6554457813e3aa422c8cfd1a061c544bd860f0a5a18fc301870d0e260ac45fa409f9d5211644bd860f144e14b422b84890852148428d871511c612f404f8b7e897b03941fa830f0ed61d9425e84fc88af3aa422c897b0c1e14b45138d030ade191c2e985f50f06115a4bdc35d12cf1484433494f9cfa269249ccb53165902e611380b9023a1e9a497ca4717411e2615f8bb4817302e43c4466d899222bc73e8d8b0cda22dc4fe800b090e269a45bc50f15a62f6c175802f12cd22be2648163080237ec4a788af13891e2609f82270f1121fe58282ea900726746fe8c891802161a336c7091166146c49c45d7931a362a05cc22703de02e46c5866d15ae175a336c8b713c9175e212892f13a502e611381ef0bae19b416080b9044e07bc0b28ad7052624a413f89d2858311643078d030a5a0b02336c5d7044e07bc33680b99cfa033c22c8249090e0a4c05c466d844e07bc0b1816516cd175e11381ef0bae10042078167004200bc013866d1a7222ca336c4650906277a2ebc5d7044e07bc401894f10fe059c73e8483004200bc013834b0a4e280c33682ea90ff089c0f785d71006253c0b2887e929f22cc478c9fd1bee30c453f487f976a21fc46fc489164d16662cc89b690ff096452b8425100b00fc0a448038016003c0a68163069637dc251849f0a4e1194241857b100600fc4ef480394ae0fb22ebc22703de175c290851b0802103c1b087d19cfa26ea2ebc22703de1f442eb81670fbb00bc1b145d7844e07bc0b28a5106be28ec2eb82750a4e1b1457387dd1ba11f4611381ef001e05340b181051bee127c232848309be3114490823f025e2cfa3e5c0b316e51f1e0f7852702be25ea377c6ef100613643fd47c1880e13641078ca304b60d2a3c8c33b174633fc225477b8966188a286c88d0a190dae6a482e685670acc32388df0bf21dec34487c10f960dac3e346458a5a20146e486888c1f1dec3e98431153107e62a781f888bf23a472d87910bca183c135845e8c1f17944748e5b0ef610c426e445f8a561914307845f0e19129672d84a48d73283421545f191d21cdc252c6290be21b943758bbb0dfd0f3651384a486ab028451382650d2a0f34314856f0be2174c3e88ced06a90f3613287150d2a02841e646958a5a1b921e6ca270c5215bc31185f10ba612ec6fd817d0d2a352c1aa8a370d7104c602f83cd047a04c2419c8e90e6e289c303c7150e0e1c3430386288773276c4ea83b919791ebe2918d6f04f210aa341cb75131e205a2e4c73711d20b065138715106618fc34185c905811e6620787748c6719ac3198799129d17ce0058048823b21741db86110a3a3aec08e839489d3312427445ed84fa0c9c3d7426f84de0fb228cc7a51daa1c1c28c8ced06aa17cc2f6860f15aa115c766870c904f2ddc21548178992209c53047f59daa129623284a48f231fd45e987908f071f443e187db187e1e0a166c33b059a2e82252c70d0dd61b9438384a50e291f3e251849d09be29fa3e6cbc71812318a2c2c54f042e305c2c245418a8219aa26ec8170c7d068e0d1849f08ba1374608428197360a02319c63315ca21fa28cc77b0f8e1f043e787cd0fa2352c0e785d30a311bc671b8c3887cf04d437586ff07ce1bca362c8f10e121bc428d8df68a831b1437585410dfd0b063628eb30dd50a0628e851b14060d842518281058230425cdc51d0a36280c1b08e2318b636bc0c184df09392cb628e8e148ff314ac685856f0c8a174c30784571c6a3b341fd87f8958b2cb45624b75949a2b0c2c14b55847e2e6a573c82101a2047c57347dd8206) (ReplayFast.packedGroup 6 0x24dc2328483038e074c40a851f16ba149429180ed03ca05ee4da888881db0d840d185d712f102f605c8083126e1ce42328483038e074c40a851f16ba075408281df044e03b447484bd1abe1c540e185d9132608a448b40b9810602e40f080bc822b2e7416740bd8a4610ac13c82711add02e604181e10172020c05e84d50a46215421540bd926e3aa205cc0b903c2020a05cc08309ae148c5048e6e813f12242164083817a027c05c811509ba02e40bd8083014202f404f811503023b3c3aa87310eba20e43a0418188b2268c194411582f602e405e80830142045472d85f0822b05ec05c80bd0d7e04520bdc0b9013e02f40bd84d50233268c08c417b8d6611642008115057e0b4c64f81b6822b1e043668b6b01df12cc25c872e817302f405c80830162384c077813f082a1a0447240ef810602e405e809f18c603bc08a8459134633da08ac0b1027e384c05980ab16ee07b45fb8ec908562c3c1398203199e0e5c0e6857d05de196a077c0ef0906119435981c718c6116415f8739181626bc0e18a6881df071c05580b101de1164681869d022a0aec5288ec8822b32b431981c3101103be16281631d51027e05e80ef022a027c08a80ef017a02e4041817b09aa100426482cd115e39bc6fb82db1862143c0c18595152a2d6c63d8ea082f702f42fa80ee822b03bc05e8083016204540f68ec90c2d04561e984590a8103be05e8083014203bc08a846511d205ec35f8737094905ee47486db0e7230a4252411581de02f404180a102f602b40538181022a1164681818e822b28143c68a510229060607780bd010602840c087bf031f1a542524181810605ec05380ad01de1164200878d022a218c3e7417b81de02f404180a11c2605ec34e864509660aca0bdc08301de278453580bd08b210042938457022b12245d640ef817225dc04180bd015602c45878489131605246ea84d6817b020c05e861108aa217205ec115010603bc05880bd0142121c0bd831f19ba3b4c1f684c90af634fa0bdc6c508b2146208ec73908ca12f208ac4d7010602f407780b1022a120c05687e3023a2b4430e817a823b020c07780ad016202f408a8a0505261f8c24182eb064200f461c411588ca1ce415b40ef810607b405e808301de27844c08249090e0452043c0870b91045658789de81df02f404180ef090e04547428cdd1da636c459984c9059504560e38114822f070c4d74115810602cc07786fb017a121c1248dde81df02f4077818f09ad03be04180b3015602e405e84d715fe135c2328483161e03bc12c814914ae0ee2077c4650906128c24e84df17ba060c62d83b8817b02e404180ef015a02c405380bd03da1b7408a8117063e0fb45bb82b50d722ccc2bd850e822f045422c808301de029c05e81ed1bc202e436e80b11a060d546554115810602f407781ed014e02b45b182bd13ba1224429831f0992060450a850e81df020c05e81ed1d923a84077811d0c1a0b02077c4011cde2d8c0db82db09120fd475b89b709922d1c08940bd89ae020c20080bd092a0b346fb88dd12e638cc0f68e6e817b020c0f68ea8817307a4041409f8c1e093a041c0b9010607bc04f8117017a045407784d4849f116422f40ef9cfa132433681cd129e0f2c01080d301de29942d48a950a1d0456474815f022a1afc39b8e5b0c0d045623287f50d9a1ce461440bd9cfa02f412784870c2e0cec5d088a905b61444577859514c62a5408a424f925e17d205ece7d02be093c140833b11520afc05e428187c61aca127c92f02be1ce4127875d195a14ac303424f88ca091e3c0824e822f027c04181ef022e091c14084d485872b4457c80f88503132420088af18460462123c117010607bc0b28163013e02e45c982811746091c1af4281880237dc1af8183084a29c208bc09f010607bc05c811717261acc22c878908ad045e08b808303de02e424482811ca225b41c882c304c2218a140cba3022f020c0f7815f091202f45da8e51131a200a04fc08303de02e404f8e7d022e0a0418f838709ea24e46ec438789fa24a2140c0b9010607bc04f81171b1639f414083b7092a333c5b488a8850302e404181ef013e15bc08bc15f0502045c3c980bc822f045c04383cc8503252c66c84650906071c14087d515550a0639c846505020ade25e83cc813f020c0f780b9013e045c1c3831f0aba0edc7448dd9072a0adc09d8afb191e0bac2128aee8abb058c2ae84590ed61d943a487250e820ff429e81cf187e14b4676864e8abb10044784387870e125426b438789ae045c0b184c9080222cc6fd8011191203c44b9805500b230c430f80d307d603ba05ec45900cf019c3b7409f81061acc2448343038e26bc04ac1c30d61020e04f80bd0106268c26b4083870e02f405c809f012a020c19443c9943231e4287439782ee054c0ab8df686531b34194875d0e921cc43a0833319d50ca636687810aba18bc67786aa859b1324592849d0a361a0a041c2cd039a121c26483c91bf214240418328870f02f405c8387013d0b0e1c88399072e0f2c7134119899210046fd8b8701e20b0c08c4387812a0e1c5c984dd9346135622c876b1cb612b426e4387812a1acc22c84c9080237ec5c382c3174603c408cc055065230c2078ca7f1a5a060a05ec0b9013e025405e86b301e21e045d1864c81e31acc23287810ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x25341e98eb1111a143c686826c850b071c1f141c9806e07440a7854f0a4e101c0bc811d128a24a414281c70d6600d40e443fb806e074419482ee850b00dc4a281d10a9e149c0a7840702f224a40a3848a829f05e40a3803703a2153c29383fb029e362c0b384110042009c017840d079a0a12206cd3905150fee0a3811d006e09844cd83fb090e2cdc12481c887f700dc0e8854f0a4e051c0bc83c9023a09841e68a91027e0f8c2ca80cd04d90f8e09f84150317248c493818b12550f364d1860e879300dc08e894515263aec130899b12520b3c0c74261890611940e381c992d226840c589bc82f300dc0bc8261180a051c0e483c9027e074467f8e7d02ce305c010826d984a1962130c147006e07442a7852702f2101c0e4835d1786057c1fb8e7d04da098445480ff00b60b221c3c1d119fe059c0108e7d1c860e1c1068584879300dc0a38179039207445e1835d0d0e2a4c73e80cd19fe059c010838783a2153c29381e7043239cc21f8c38839300dc0e881791786153c2938407028e04741ae83cd070e266c6028903099e333c11e83c907a63ac4454860900122bd4147803f0b66072444343d38686071446c4387880e071c1c38261110e013c026800917010f3601b8179023a2a4c53b81a105a63aea0bcc14702f20d7401b854f03a2362c73e8687050a266c55a83a983ce36a2142c465049d05e601b81d10a9e149c0a3835d02f20a141e68411001a0ea21e6c179006e153c0e88527028e0d74142800b075300fc243824914590a163158285001610420bcc037028e05e45c8835d0772266c09f81d10a9e149c207840d0752298447a8eb1046208f44a6818f0382343461283cb98a619aa1dcc13f059905e60a3803703a2153c293894506ba05e40a78d8b02ce1a1c208802111660a2a0bcc35d006e2a4c4a2814703a2153c2938b911d760d9c4cd8709059e2a4406683b702f2288a1dbc4870a1509b663a83b7008a09b21dbcd5f11d2302c20c8706875322cc1b34387870e0e5e02286b2870f1b1c35943679abe119436380b886ab00bc3b0434380a6344a177c037172207ec60741af87460bbc0d7432988a2359a177c7b31c15051e01b81d10a9e149c5e08405193a00dc0e8854f0a4e2f041778147006e104c08e832183e2006e09f8415116a248c492801b124d0c1609f830502fd0c5609f86b3060b105401a8950828f00dc0e8854f0a4e10145e081471ace0bc66d18582828f00dc2a781d1028e0bbe210842315ae3a2c61c4147806e2a4c4a28401023a3aec0a3899b0c1a0684169c887059f2d1c2e183f483433a5c63c83f4828f00dc2008413023a07c424486b3006a261c4b489a111b6006e0d0801b028d021e04386b2856f357c60540879b8200d452440838e72021c2578082823b04740adc0370a9e2dd208eca4b006e153c0e882b30a4204740a68a7f151a016450f411d806e0acc2a7811d056e217409f815b058a0b362328483059710544a842c58fce0e3c74c415b9336268c0e684c91142056a15bc03705661484525854f056e0b1430184c919ba1c22162ca4b006e0acc290854f16ba004c007834b06c60adc044800b08ca071c01f8d55029226f44b4861d0326229208ec03705661484525854f08520b1442e833b0232122426c811d19490b162908429006e153c0e88b5d001e1ae45c7870911863a6424442c18e720af61d18c0a856f00dc2a7848709b225f2159c54f1c5e169c26f8c0e85171224140cc3914b20a92136c76b0e621d743a0874908360bc212cc40709b2022453c8ca2849f120c0e941e38f7e1cc43a0876f0eaa078c2968314848f029c056801483cb1dac6bc8740817b1dac05e875d0952278a0f1c7510e920ea43aa41d3852628b4582810a836f053c5a4417f838e1dac55d817e81db152c26c87e70b0603b472240878eb6021c39741af8f5a1d94398875d115a1dac2958492817323a43ae87650e6202e43a0418f890e37e201bc0370a9a063c34184d70a9a205c74384c9035e30f4285418f8d66063c01b854d08b2101c26c8c0d08c239346fd8b87036e074c0da863d047d074e14584070a9a2abc1b68cb71b1205943d741b7851613646ff418f89ae1acc3588037089206dc0c78dc0836f12cc29486290bde06dc1a188fa836f2b0438f418f831e00dc45d81a3044e04fc20a8249090e24d20d1c401147a237a0c7cbef006d0606379839f0da905fe0bf8990823b2614245411787fe21545fb40378d6600dc22c40ed860a3a6201bc0370a9603b4341895681db00dc26c854b184e122c5c38a75122502f61fd83fd0ead02e61368366810f1cfc3a384670ec5020e39d87570eb6239c396403789ae02f405c808303a6148c28f8937140a06dc23282bf112a2d7424f88e9097600dc36d88570e6e188c38a40378106074c28f80bd0a4606dc15f8b5d140a0ae424f84df112a1fdc05c893703aa076c0f18087179a034c02f803701e902f6041851f017a03b408b811d1d62135422c81d50a4a22a464380b10a81047608b80bd0be9045e05e80ed08b232b405c84650ff21c1a076c0bd0172020c49b80ed023a045c3fa411d8e7211943c081170d9a156a08bc1d3058a2e8a076c0bd010624dc05c8465048e1aca05ec4d7010602e449b81c70906119405e80ed022e1c52076c0ed0172020c49b8815023903b605e80b90106) (ReplayFast.packedGroup 6 0x7b401b8023009e3a8464e8037038e008c0278ea10106062408a83e28107020c01b8023009e3a844f0854f03a221e45ae8a6b0a4e100413041158a9e074454980ed89f231fa05cca81030a024e05c821c810f10044b28e6e810700dc011804f1d42327401189b5006e071c2a781d10106024c046821d1c5e221a041c04f010e1acc2688082810f00dc011804f016a00b40e38ea113c204740c483e3128a021a05cc05909f1013e01b81d1004602e42df804f0a9e0454290833b01da051c225816f1d5e07ac61d4147949a061c5618a3500b2211208ac0b9006e008c05980ab03a22caa05cc0b9009e0ee205cc023015602e441586d91d9102e601180b3015600dc2a781d10172233c3e640b9804602ac01b854f03a202e4293833d14a2008c01b81d10a9e02e42938cb3085502e62488022809f00dc01180b30156153c0e8894515263aec1e08b0f009e02e4751848b187232cc63040b9806e0744011804f0b7e251405980ab178232cc08e80b90df632ba05cc023136a00dc2a780ab03a2013c2df8945178232cc08e8b7503da02e2027c023161e00dc54980ab019a251408a8483009e32cc19e8280809f013c01b4115804600dc2a78a9303a202ac0668945016604542908cb3067a0474578809f03d62adc61d411d94a239ba08ac0370a9e07445bb8526809f153c0e881e9177d008e01181470a42047401b854f03a2013c4cd8df7140204546028903099e0a14564823d02de0bbc1e98d6917ee0aec5d3847902ce33a401382e8822b008c02780370a9e074408a81791d1630640208323021505e601b81470a42013c01181a1172205e408e8df71402082e09f826c8343266c290854f03a2103208ac487006e051c290804f1336153c0e8840d022905e62a78097025a07f46d24115828e148408e804f1bee008c01b8a01022a04fc4cd854f03a22e44214842b04ca09e460c817904020bbc0fd8c25097636941d381a10cce19a421c86608343396c34c8689145e1a3a0bcc52102ba0f8c0e2850306920d0c2c0404f828e148408e804f02f2391c182848b028e013c0e383971d12013c0a381c7072e2b5c09f81a1013209b20d0c11d028e148401181791c8e04540278037038e0e5c0b2816315ae153c0e8834b141a1da412f81a10c3a16ca0d0c04f028e14840118037038e0e5c56b813f0a9e0b945b0809704d905e6027813f059a051c29088671d12051c290802310ce05940278037023a153c0bc81a100220264105804900aa015c1a185fe8417219c01b81c7195e04fc60c8425184a0634022866a834312241054179828e14844338163006e153c0e885e7076d013e0a38023006e2a4c75d83c1023a14840278e4714ee2b240a7cd4906d623841fa404f806e25140a3804f070e0d9c1e48022809f00dc2a78a9300463aec1e081d11976051c2908097128a04741b1838704ee121c01f81490c76295c2518af104760daa011c11d028e008c7248521006e153c0e8804f029e240c267823d012e06840bc813f0d9a0a14177806102be309433586650cd200d45054285899e30145f08ca282f3051c01b894506ce05e20d0c0370046053c481823d180a266c0a3854f06760f4c011814f009e0d8c5238179899e051c177881e829f053c01b804f023a008c7248284829f0adc01b811d004639240278285028e013c29080370a9e07441b1814f03ce00bc69d414f8342053a027c023026e05e40a381c7072e3a2408e80231c9205e402782ce872f04741f1404f82f2008c0a380370a9e0cec027899b180a39541e9404f828e381c027833f067a047452880b882f3008c09b8179056f1acc08e80231c9200dc4a28035056d05e60a3833d067e29440d08023026e053e08e80b9838e221a011c14f004605e40a38521023a0ee46fb82490d9a1ecc15e86cd01710af601a8c0a839300d40e44179806e008c0a38521023a05e46fb87b30676053c15e804505a732b433587070a560f9a15ec1c90d6506364de89a1031a22920bcc023029e05e2011c147057a3a241698037029e051c29081d10a9e0af45fb8347027e04742148ccd0856118c01183e3038216542818097181e309411883ca85a7051c15e8e89072d0af60a38521006e153c0e882bd0752266c169840d956a0ede0f38c3a875304740a383a9057a053c167c7b905831e7435942bd829e051c08e833d067e381c02782bd14a21484209803703e210a400d82ef0a06221a15ec1471c0e00dc2a781d11d160c9c2448804829f051c29080370a9e07444a282c10d8232ec16782bd029e121c12483b71c3e28b21dbc27d090e042a169c6b9150a10aa167c2bd06c600dc5498ebb0a9e0744160899b028e148404b82cf076e15fc10e8c5b02e90af601b854f028e14845498097057a0b0401b8a931d7606844cd811d05a50d9e6c5895285830b042068037128a0d9a160c0370a9e051c2908a93012e04740e8833f1d7622842518af1058204740d0840d08ca120c0e38888881b0e1c0a343a991862c4a1cbc967028d0e1e01b854f0a422a4c04b8489057a10a215bc7b9056d0b0655b83a8857b058c0f3852103a230ec75e8174850b0e5c35987f3057907263d982bc82f3119416086b2829f2bd45064147806e051c0a781d119fe05e40b3802f03ce0e1a0bcc037029e153c0bc811d1722072409f82851336301448184cf047a)) (q (ReplayFast.packedGroup 6 0x133c48181fb02e207444e582ef00c2182421f847918262ffc67489d2809f008c224804f011e00dc0e3801b00d205c4011889304ee04fc043801f004a027c0428130813f013c0438025004600dc0e8801b139601a45258e49005a32bc13b8326810f00dc011801b00d2013c043854f0f4202d42268dd6810f00dc034804f003605bc01181d11396112a041c54f03a20ffc6ad87a112ca0594215404f809e01a40418761004e292c0e3848b00720632027c069006e013c041801b02de008c1fd82ef068213644408086810700dc034801b004607445e08d0105de110c617406980d2008c01b801b0106153c60284cf02060ffc29085b7005e2b5c6a781d103ce31ac0d040878db61fcc15e86b28107008c00d8069010600dc2248087013e1fcc2a78258810f008c00d8069006e07440b282e2810700dc2a781d11ab60ce42db80b3010501a60438069003604540768037004630140e88b0f130207a463589d2822b00dc00d8023172203b46028903099e18240fe8103087a30b2081cd9506da32c2076c0370a9e008c0e884490036224c04380691102027c0ad89ad01da040c0e380370a9e074401c849b1a220632081c7050db600e460585ec81db01a4245409f880e136472640878046082402781e90f4d01a6011803703a2006c6ad83ff0a9e051c00d8037004607445e08c2f056e118c1188069082a2fcc3594069806e0744011801b17820ffc21583411396188426c8a4d1d5e01a413c80ec80d3008c01b81d100362f041a0862109b230bc6ad846319921acc3dc854f0ef1006e01180370a9e006c043809f02be052c55a8ab71ace01644cd8b2f11fe0f1c081806908ca0662034c1d11bce369c06380691d89027e01b808700362fac011854f03a2027c08a80a3133605d40ab8ea117fa37dc1778b911a7e07ec59781c9111a126a08ac09f010e006c5f581c70906119408e8ea102ea015455f8888813f00dc043801b17d6008c2a781d1013e028c4cd8d5d02ea003c0ab8ea10c6e34b46f68de117fa37dc5c88331111a099460c820103f6256459788e10db630940f28c0b095a19a2043c01b004600dc2a781d117fe0ce40ab832905e1006e00d81ed010e006c08a8277006e27840118d5d0a9e07440f48219018e31a405a802d0522068609f8179882a227a043c179006e153c0438115004611246ae81d117fe329c104899b003607a410a8231034207040e28ae91a3606ba0d0c0371336008c05181a1090e223428841a1806e008c19c835b0166153c0e88b0b1115021e01b8023022a006c2a781d1141e298447a84c91c8208c431081a1010e063c0e088e918a607ca08ac01b03da045401183cf09120c520bcc0370036008c0e8849117fd04560118449006e008c00d81d1141e05e408a81a1815602cc7634179804600dc2a781a3010d03b600a80ed0b49006e02780370046153c0e881a1003611240bc8d8b04ee0a140db82b704621acc01a823c856f153c3c38ad904390a1601b80231cfa028c4cd87e90992223445b4277806e22040114179804600dc2248179003508f636d827717e507ce38386db03e5006e0118037009e112400d8881047a056c12482850e0e1b6c2f284871342145c21842858db6121c09f895104ef2ee4605423d809e068401b80230892006c44081c90146266c264888d12b5072601187e904fa09242438a130f4a1ecc3ce401b804600dc0d080a31722153c2098881027e072400d8a611cde07f460c8c250cd623d411e401b806e008c44081f102b6006a11ec99b0a9e2984264888d0462143c0e08c52839300dc01181a1009e266c078888108260c820d0c037009e008c08e815f0342119422488810331068608e8037004606841c085de834300dc01181790239066638288330db6302a0bcc1d11bce03b46d3411d806e013c0118449013e045623288810db61c1460586b2813f008c4338401079e027c200841f062903b62a78ec5018e040c11e821c8127231428540839ae62a72027cb950047008c0f68037009e266c011854f03a2020c4f08ea1012605d4481823d041a07ec0c189570c1210fc2238527161e29ac42e80b912ca22342d940b9999223a460283a713c22db43d985b3061e2a94366820307ca19e2049c1150046020c75080370a9e074404980370046153c0e883e30b2a03b2041c037009e266c011854f03a202ac05980831d9207a40cc8e430b0a292c11e820d01720474602879107a5047601b81d10a9e02cc0cc81e913362efc1e6833b06b20f4c657888d16762b4448440b9806e07442a78199002a055c5fb8df71251020e011803703a2020c2df811d02de112a041c023006e07442a7804f01061f344cd811d02ea004c31b83591bda02e44cd854f15261b045878ebb123e242208ec03703a2153c01180ab03d236a205cc7b303920b4a041c0b30156233c384404f804607b401b854f0046013c041811d02f202e40e881a109ce09dc23587f3057a05fa13bc037128a008c01b811d03a2153c0278083034205e4130c7f304b106864f0840710f2326a05cc03703a2153c011804f1d42020c08e81a10172071c1f18115806e0454011425991d21acc01a87108343278443c8a6b04b1047608e8023038e26d4525888682f30ffc0a3c9650855047601b8023009e3a842a781d1038e26d4443809383062a3404940838046) (q (ReplayFast.packedGroup 6 0x372c5f5805f177e055c5f383411bee26b4011804f0646126a027c0370036087c003802111762f7c6ae8ce51b96266c0e881f900be03142a78bbf17ce2fac0ab8df706820ec401180a10f661acc36d803506a1008e1a08d2d0646019c4ac4021800e008c267801b026e00dc4cd81d1043e07e42a780691b16013c75880b919d20a3c67c8167015a008402f80bb01f101a60038023099e006c01b854f03a22f9c69480a7009e3ac47518cf918e1013e01b801b043e153c0e88007004607e4602899b0b360f4a011c023049201a401b854f004601ac02789450f8a057c04287030106380c3688531074101ae01b801b000e013c01180691cfa153c0e8821f133601ac0c781ed00422a5407c40859cb602f2041caa1181501a601b854f03a2001c0278eb11976008c4cd801b043e07e402f8069090e021a035c4c90f32073424e838f0a4d013e0118007006e006c2a781d100d639f46c5804f01060d2c30781b68107006c003802300d6013c01b854f03a2087c4cd8a7f03f202c41ae85211bee0f4c1b18581167634fc02f8083156234343d8408386c609940af80f9152a2bec56d8d1b0a221ecc231808480d7008c01b80071336074400d821f03f2153c5f3806b0432038402783d3167632ec0348487187101a601b854f03a2006c0118be701623a6a027c943006d008e01b801b000e266c10f854f00d22ad464b8023006e07442a7816502c6020a011c023006e0744003806902c605942a7801b043e266c55a8c970eea1da40fc83d30b0234fc04f804f03da03b2080cc390a0216ca076c16501da2b441748ad1007a01f416087a3113a258a076c0f9028202ee04085b2813f058c0b280b116cd01a600380370036266c0e8821f03f2153c011806917d605d403581011d62027c5688d0d110d027e00d803717ce153c0038beb043e027c10680df0b06140c349409f803600dc5f380071336087c07b8add152a221a034c03717ce029c0588d29043e153c0e88069023235645bb815d11d901a601b854f03a201a2011c0370036087c0e881f91b8a001e00d8007004600dc5ef80c502de087c05d809f17c6059a04fc03703a2001c00d802317be05bc04f40bb806e0744003801b00462f046808bdf02de074404fc9cb0113091c5f34023804600dc00d821f0a9e03b4044806101761d84056802f01ea30e410682970b05022601180bb006e074400d821f0a9e001c0768089042a2a0c04f80b90dde057c3f9846b02fe00d41d0870b0d5503b624580bb806e001c011809f03a23a245e040b981621f1408b8ba0813f008c0f68023013e018400380370036074405c845102060d9c04f8007006e074400d802300c202e4228854f043e03b4081880b0175040e19f833d14a21f743b040ed8046027c0308037000e006c22181ed0173087c607820d01e9027e04f81ed0045027e01b81d1000e006c10f854f192e02e4011809f0176362c1a580890fe6370435980350f8e1aaa05dc3ff009e109a05cc0370036087c0e880230bae001c04f854f192e3424290840b178a0d8204fc48b000e00dc0e8801b043e338c2a78215192e027c3e0802314a20594027825f1682329405182c305d2078c3dc879c814715fc488409f806e006c01185d70a9e0cd42454085874610743554023800e00dc00d8be71a52029c011808502de31c2042c0370036087c5f380a71a52153c0e88215010a07445458e8d02ba0d22042cac3058a0aca011c03703a2006c10f80071a522f9c05880a703f2153c042816f02e2008c5458247141a097c5a0826309c2021c02f408f80fa042a011c01b006e2f9c058821f010a292c0e880071a52029c011854f087e391c13040878336042a042c03703a2006c10f80071a522f9c05880a7004602842a7821519c608ec06f87c1030e1fcc04286db02fe1b8428a853316fa1cd2042c54f07de15fc24581448047153c5e083ff0d720b146ac8eaf0dc5001e01b801b043e001c5ef8ce51b96055c74880230901019e5688add1c19008e2448100800f00dc0038023156e052c485402380ce001c01b81d10036153c5f380b100d6251404282bb00463a6c1458ad10b550216033801b006e2f9c0038beb038e1194241817a80d72f9c058854f00d608342c18d67118e18da035c21f03a2000c5df88c71b45019e003803703a2006c10f81f90a9e019c55b8163156a05940018d6700ba03042c48a5116ee1b241a3852680cf00dc00d8be71a52029c042402382da091a003c01b0046019c0f68465090600dc2a781d1043e086407080d503e2071c4b489bd130e21ac035800680cf00dc2a781d10036087c01180ad192e021c0af816309121dd44e88066810f006c01180ad006e087c2a78c97010b12245bb842880d32ddc35c4023806e006c5f3802300d2120c2328d8b010a00bc12740858506074a034c0370036087c0e88be70a9e325c0b1816500d2020e5bb88ec80d300dc0e8854f0036087c64b8be70046013c2448be702ca058c5bb80ba809f108c5064023806e006c5f387dd003600dc5f380230a9e1194241821f03a2071c10a823b14fe0b0c0c64023806e006c5f385d70a9e0cd200dc0370046006c03480850106350c00d8037004601a40278a4b12ae021448181fb041a353c05181710a9e0744304843f088e2ffc4b28b0f0b66223405c4085806e008c00d8069009e) (ReplayFast.packedGroup 6 0x1dcc3988751026e1daa0bfc1d902fd06de20081b71cdd061e6a6818683af18fc3bd85f709761eac4e741cd900235d40e687fc83a710044cf41cd87fa293a0e4c53919ce185464c4131949a125c6198d8481f72edc09880fa81db12cc296877b0c8e12ec2fc80ec838b34ac59341bd880e292c48641b78f3e1fc20b6c55302d906c605587ca835f154c2f541a183a206840d1c1ef1cfa01666d48ab7156a085c02c80cc833f067c055861b0c6e36a20d0cea1033f067c6d18c431b51067e10b82150b6a13e20cdc7bb064d066643a85c5032622fa0cbc1d9143906361e883ad064e0634512418f80ae0ae418c8ed081db336c19980ec831b0c4c18887ec830f2b34768417f868a3b0a0bdcad110fd05de02c805b09dd05b602e81bd192905a6122869082b7101c0fa410f89e6080a028c39101e900de0b4803708e21ac201bc557006e1ad422c8051080e05b42978169021e163436140518aae00dc02881691a32156431c85e10e4e08cc38b410f8aae00dc475405180a2155c01b81691a321564317815b02fe116404f8521170a0e9c4758c3680a305a420983dd0aae00dc68c85590c7217843168a3f0906056c22c8241140a12840bb82371aa2322c6548b171ca627cc17a819f044e043c03680d500a105de2ab803702d234642ac86390bc22094361416988ea063422c815b02d2101c0fa817708b2101c2ab803702f6061c37a881282f71164318862f02da05ea0bfc17f19dd05ee0bd8cee82ef101c263831f0176143a0b4c18d0aae00dc68c85590c5e063c0b48557006e1bd467741698d3e155c01b8d190ab218e42f0862d147e104c24384f108b212340ad8237191632a46a885db05f2043c25d819f038201b40b48d8f02ee13142ab8037048206564f9843712fd05de6a28176831f104c2ab848702b6116418f8cdd1d0a3b4c4fa8595036205220c6c557006e11640ad869f057e104c2ab8e3d090e3b4c25b818d0e1e1be45f28c8c831b0afc6038265065e2fe430e800b0012275c29088a8830f14d4393417b82f61af20bfccfb0d5105ee1cd86ba82db18c431785d1148a0e241154159808e0564355415d8992188209bc3af026d052e5c4814b03722f7a0acc6a102ba05642ab80070d6a056c02286310c5e182c1cf81d1096a1a9c1348c07082e0fdc5fb85530d5905660ac815a82bb056c2688159896a0114134815882b71a8423a855702b613441cf869f0d4e00dc29a86b5045a15620adc4b50aae323401b88fb0e4d05662948c770a262d920a5c14b1a39055e0088aca8297378c00341478aa62b1a0a2c05d1c5504ee2ab8006826f0cdc1c6406980d21d7a098c33b176e075c08d4115874a099c08a411d8b46305c1f7411983861cfa08bc4010946132c6fd41158a52178c3178d230ab1042e02e8aac820705bc10e40fb867209cc515827b04e62a22078cddb17462edc1298bc681df154c56184e70312061c526881102b2017467c8e4f06e2286a076c3a706d102f64f882890f2902ee2838dbf142902b607c80f5023e034a04fc2bf184621c44fd83011da101ae0b78eaf19c61e1c0618b78808f011c664809f0abe18e42f0806b104a1ac2044cdb10a1d021670f8598808f02b4042842b008e10142018088808f027c05d8557000e0214737806b01de03b405e8c8d08d60c7c69c89ff008e26da05ec4ad0d5d021605e808504ca02b405d809f00d603c45f380a10aae001c29486310c5e173c07d81030bc611ac48a831f07da0e9c61b887706a60ccc35241038ada0d5c256873c81f7134472c40f1813e02ec056808500d602f4076855701f601ac29780f10ab503ee003846b063e2e2c4db8eb7168e24f2078c06b0c6218bc2e7827904e209940e880f101f62ff41e28b770522375a07dc56d0c6218bc2e78529046a1a8c62b874d0ca21d2a078c56d095a1cf4543874481db134407640bd810a02f404f80ef8aae001c36f8630817b155c003876d0ece0e2c3b840858aae10045b184890c9601ac5b1840104ca02ec056809f010a09e407780bd17ce30c4078846b07da2e2c37d813b111e0b9a078c0a10aae001c318862f0c5a173c51f835710ee2a9c55983a709760fb461183aa817b14bc20080bb013e00fc05e855b08d6370415f82e71da201cc5c540ef85b614045c340bd906a06540cb882f08d236fc574408584ca02ec04f84d100d6323411a808509721a8c2c8872a817702ec059cdf1016602ac41340bb817602b42a9811719920ffc594806b1d9207442ab8007013e03bc5ff8c8d06560e8a05dc06b013e18c43168a3f017602f2076c859191902f635688430d5d02ee2ab8b6309123b245b1806b013e08d4318862f0ba22acc61b84bb074e37ec0be80bb18ca03ec11740bb970e02e42878db1182102e62808a57170d02b622c8401013e01ac318862f0c5a174451f852f08b215dc25d849f02fa08ac34f406b8aae01aa04fc46316c600d2042cb6308c62acc61b84bb074e37ec7378d2d01e2019c542805906820212043c8eb1391021607f8394810723ac48c406b800e1ad2034c4710ee1019e6fd8b8703060174608404f8e522702011cd2d0311008609c85ad025a226a00dc86f094e1a6a003c0370036001c010802317be05bc0e889cb026e031410f808917c61d82011c01b006e00840038d5d018a2f7c10f88bb133607440fc854f19ca)))) (q (q (ReplayFast.packedGroup 6 0x250441682a1129106a60d482d4845302c4114835c847715142b44233807a34a4020423183ce011a117c221045b089400d42298a3a2e92081c5250a3a040a0f9c4ab19a9077e03c8b58837b27244ca8229123501fe0de850916020c1c2138c11176214241838aef0a220fd403f80a5191e31920edc83f13860a8c4e641bd837a075e66288ef1a0906f617d8b27182210047318ba303da2d8a0c3c2350ee503f65828a630a1d03662aa848e8197032c00380d7044a196206bca67000d032e00381871c36053c0eb81bd0892032c07e8a668197224c23180d51612387c01f804118320bac004800d00a6036403c8a11058e032c54d86db0976076c168887d01ae251a0edc6cf0da614ac3bd41bd800e03540de41d781aa001c5ca81bd8036299a0c3c47d0c1103f60ed80d5000e386c2a1814f00362e545f78893089204fc6128ac5001e002412f89550af210f465380fd0b65053e61a8006826308845c840678262019a0a2c76b0eca0ac46784123982a29642844101829a060c5ed84cd0fa903b6589814514fd036602a8053047d03462208bdc8153151c2b240a38aaa153c1ed4091854a331c61c401b83ce006a047c1c30e8d006e113801b0a8a158c0ed801b044e07a454b8545011e054c45e843f0a4e02440548d310146010401f80551835028e0e3813f184a028a054ca9b1d3e336a051c24101450246113801b0a8a023c21f852703d206f422388bd02a62a5c0e3847b08c602a4042809106c6034454d8e9f180503465d1826f019f18ec44340a38d0a360a048c09110ba2a6c4638bca812309040c383ed1592126c13e85b2811f089c00d8a9703d2071c04780911612010401f805501d9024623d8a970a8a082c06780d1013200245b08a7906ba2c542d9408f83d2089c00d8463152e15140548085011e2e8c1ae8521012222ac7518c5505ae138c69f8a2901b2028c4558e9307862cc40a78c25020103660e383f51d6e23844434091974609041378cc708c212ec06c8685184a04cc11a85dd0ee1023e11381e900362a5c231847b015202142a2812310ba22ac59f8ea307860b5c047830f045e30940eb8deb046202420ebcd4903e5023e047862b103a1ffa091ca970a8a0904091818791d6036618788cd11fa213c06c809082470904047862b0ffe29d411e40a990423afa047c5b317c20fb200dc1e7003501ce155829f1095006e054801b161e30641b1401b803604fc05481e906ba0cfc067826c803702a4113808f003601cc18e831f18f2048c62d81e9188e0d745d185070a4236ac4eb8258824707a41b14073846626dc1fa807300fe08ea080c66f0ce219dc479867c815302a45848041007e015403d80ed801603ae0c18886815307a4113808f003603ac09f81db0346048c076825f019e309408082db0152158c61a851d11521eda054c63b027e141c20a80a88203089c0a48561162a00a40808683110e05e62ca850317922a6a080c2410d0a27ba076c13f044e075c07681df02020c3c2b08a5515363094118846b0459048e047801b01d6068c09f827d02f103ae0f48227011e006c11981db01d62e2c18f8cdf153e2d145a1812303ae052428788e1030e1584264885d056903ae119822704fa077c2d98c391d02295442e822f0e123094332865f0cba198c075866884672ecc14a8e3710f5061e5c5831f19be2a7c5a2890516860b9c75b850f030e0afc277408f83ce006c0c7808f1aaa306424281e9046634cc12f80cf049e098606d865884bf002442d424f968a060c0e381490c762222119c485188e089a0dbc52b0a5a1cea0c7cbcf08e61d8a047c01b090a089c2b18485044e147c076804118ba023a076c6f103ad006e113801b08fe079c5d7401b83ce093c20080ed1aaa006c1138b630ac208cc120818f027e1054475893a831f076c2008527036e063c04f887114ae3adc0c383ec836f06dc4cc88a1028908ce60c885504ea2c8c119424f83ce03b400d8c191aaa071c127863b02c2097c4b589bf0326229a12fc59d159e1aba12cc189110d093e120823d91d627ba119cba304820d74195833f027e0c9c1e880cf184a1a1434541e580aa2c82076c1e701d9077e120808283af0a942d985611d1503b600d824101da387c71b808281db089c216847f038e158473781db08563a2c29088110b662c24443401b83d2006a048cd410cfd006e04882270a8629540f38c3508fe150c737801b0416010402a805316a9006e61a84630a8621741b181e500aa2d140208c250fca006c33986750cf619fc29681d68123089c61a8543083e109407681df005a2c8c0488ec9016903b6113854314aa30d423f80ed0466109460c8dd307ea241411e41e58a8607945aa423d838e08ee4178835032611a2119c13f183209b2117cb31167d03b60768c1914e62cc413640ed986a109460c847f08c60c9c764813f184a11ac33a867b0cfe03b4339422d882a0fa433c41e580b60f0c0f241f38cea19dc33f86710ce60cdc0f9422b80be2bcc0908690841b0c042764209890e092444441f983861d6a09bc7650ed60ff409b41f58e821dcc3b28d7b0ed5068e71b829517ba02220d0c7310e821d241998dc281fb03f4193419f83a215240d0819f03a2068a0f9c3a5096107962748cda82d33af40b441978aaa065a057c0af147609cc1ad41e38b2a36c41ed41378e92) (q (ReplayFast.packedGroup 6 0x1c467a8019005600d429483a707661f642ac862f0c5a28fc05184ad0bc5028e36b85750d59020e03f805100ce349466283f080e301fc0238423084a00640108a85172e2ec4454401980ce00d403f80470aae008419d8007050e07b456b88b11742109400c402b80ce01fc01580f1004100ae010807f00ce00ac3fd8458809b0ecc1f7402b80fe019c36580351816019c03f82ab0f79006602881e703da212449a88991196037400c40239b6a10a2010c02100a20fba010c021152e008423f802300ce00ac0a28a208057078c02681770a150086003806700fe00ac011802100e211e409b4071804601fc0f1802b074e019c285804d0a2205dc1878cf504ca028a026cd4d02d629ba015c557000e019c023802b029a00d40118d4d03c61444285816b14da04a40f3891c8057008c03384790276078c026802b0a1d013603f80670aae04ec0118d4d008e187c041402b82ee0c32011c06300fe019c0388501015a0084038850113ce01fc023802b029601c428083250a0e01341df891f004606cc4434071864a01fc5f883bd00ce00ac1dd83a700e2100c14880a50c3e2d6421640a59c52011c685811280e30c945f883bd077e247c033802b077610a4213814d14be02bc28580a5163616840f38070815f10a40dd8da11b4e079c22c82788057154467a83ff199211e403f80af172a373c01540af805e0ffc13f8b970f3e36540d440218042018e02883f4804312ec01080a500c6141c58e8595063a0c942dc858b015e01c403f83bd0302019c0f381e91992076a038c3bd024a02cc038837306ea230421481e10a4d02ce22d876512e22472057c31d000e0f6a031c47f15fa335c031859502d5029602380670aae36c422c8595014a10840038da707b502960338459015e16540238509014a05ac0ab8de6815f11e41ff8e3f1189028e36a87130dd60b6437940218976143c187850b08f211fc231807f00ce014400380a3025e04b41df80af0eca02b41448d3d03d2008405980b8815f02b402340a38976143c285847f000e0c7403383db0146011c22c84211b4d02b623f80fd0105028e25d850b08fe1aca011c50b08fe01fc2878181123e001c18e83db08f2019c01180a3015a07f44c481f4815b06fc06c836f1021008e285807f08fe001c0338241044e06fc45d81e7004502961e1899b123d01fe5c5805181ca01fc212819900a201fc072809d03ae019c041c425084211e400381e703c207b41b189d31c6e29646398459052d0146028807f0a1e039404e842503ce078427b80d10b7a2f5c1f6405187da075c003805100fe039404e84791b62165421083db1686079c0f081ed1b9603d413d83770a4d014604180e5013a2d0c74481e703da01441cc408380fe03940338425013a330c2d9407f80fe0fac052407f87da01fc6c0807f0b762c6c285407f81ca0fb4056808303be2e0c09c806719be057403f81d702c605940f687d5169e02bc06fc045123902be66f818116ce0682056c08303be019c66f81d701ca037c2c3850b14c62b840b1816503c207b40578b97015a00445428cf5050102b622c887301ea29440568d17050a1d941bc826e81bf020c0eb806719be0fb40ae813903be01fc2dd84bb08b206040b987250ed60ac434b8b7111f204dc06f81db972a07d2041c0e507da16ec32481df03ae04f408f800702c605940f081ed11922d0c285808307fe33d416a85c110c21a140ed41df83ce03920aecead02b9075e23f8afd028a15aa072c0e51c2211fc57e851b0aca0516704822c822705143b940e5856633240038113027203941f68cb903ae0c2415641d79982077c4f740e5822604e46648067063e0fac0eb8ea701ca052e52c8a5f05410396033831f008e342c089818107d60acc6648765000e052c072821f0706090414d87db0fbe1ea43e4414b808e044c159831f000e2724120814b16520682159c047000e061a156cd9f07aa0a8612e842a851714dc29e87de83af33144778403085505760eb888482272d0c0ae850f07d6044c09e81210b0e0a2602382890516089a14bced503e90a26023828b10e627220aeccc9000e020e033893d02ee04f2033c067063e020c0ae8e850a1e0a24482842505ce126444342898106019c200842b03332bec69c415d8106019c200831f18622a5205dc2f7086e1312041cb8b00cf019c0b2808281733b5437286eb0daa0a24156408380ce2eac08b406780ce00f403c8a5d07e9019e0418601017211fc03384010caa0a5405d8425022f011c35940bb880210ac0f389d281732d8c03f8bb48107020c20080ba810701fc20084a3170e140c5ed8b6280cf019c0418b05013a0fd2041c15d0542019c2008da713ea365c120807f084a020a033c067080210ac21481990a0202e46c9837c80cf100421581d117fa2ffc08b8d2d00cd066620082a117e2011c3b2842902ba06641fa80bb02660a5c28742ab846a00d46ee8c3702660e9c6708858854336f4300429f92e217320a6c14d030b06146878c6c80e7214403989ed05462132144c2890dd50a5e25d8c1f0ee50a2e55186b280d3157c5bd8068850b2d041bd427b86de389a13cc76510e609ba13bc531033109be4b789cc84d321cc496426785ba31e2131c2fd14f509662a18cdb163e160a127ca51008d08fe212827c833314fc29b879a8087010c0cc88b8847b) (ReplayFast.packedGroup 6 0x39a41738627110d0076704852103a223a413e8391027a39a41f7849b031211ac18789210e06011432386e50dfe0364302400f8a42094463781d1000e015c18182fd051a00545e28aa3048612847688d9108d605640fa400d80020944005800f001a102c5bb859f0522296462d80571da10036007801304a231bc0e8800d003a00c41b885268063190402d80cc803b094463781d1000e087c06286411aaa042c46a401384a231bc0e880071832039400e8d7d01cd003600680d504a207440098031153e0a4453e828e806309443cf8c6f03a2001c4828527168a397c64881028027383c006c00d04a231bc003810b00061962006c25105220a3c0b78bdf0cb10006000825d001a074400985a50022096c5de829500ba060c00080130022074412d800d177a09742d2829500ae039471b82a50002004412e800d03a2004c01885a504b62ef414a805b00de033402e81750436015c07282ed1c6e2f745a0854903e204a424380190856050c0f580ff1b62012441b883d021e16c4411810900ca0694418406f8002097400681d100261694008825b177a0a5402b80e51c6e2d0410f8841034604a2018c00104ba096c00680110026074400385a5177a042c14a402588da092400c86b08003035c01280310b7a01dc0fe81fb03e201bc029805b02420394147883706ca07a400380011b6620f2037c0d7004a00c403b81fd18de0744048806f17d20dfa037c09101ae00940188221068a01bc2458a51195501be012809b00ed00060ce8823054e30940378001017e2194179886c8137001c65c409180ee001c6cd828e80ef035c10f8c6f03a201dc147829318ba016c0488447087a287a03bc02501ae088410f803100ee017c14684870912055c00c8a9f054e294402380d880ef039402b805f80be0a42018c221043e0a9456b84e501ca01ec5878df506c6144475a83f502b217b2012cc6f03a2294c52c802501fa017c01881711c9e0dc46ca844f080e20440df405f83a229e422383711c9d00c607e80250062296452982fd03a201dc196805f0a1603242298e4e80ef035c5298a590062001c17e8135004a08840e8837d00be026c0648e4f149601da07ec02501ae2964529803103a233440e381ab0b2a05c42838e4f06ea0e4475f80fc80ef27dc03b892081fb04d4110821f0286248402280d9127e0aa44164025800e36cc06b8031043e04d4312802503d603f2012c03101ae009410f862514b204d452981d101fa06c47508a8d110d03f60fe821f04d9009601281271ac5009e16a83ff02cd009655f821f044204d40038a5914a607f401285f302fe00540138c7904ce2d7c57b80fd0a1610b401c812b8c4a098207ecc2b1252224413640259b020124012826c8063296452981d1000e03f401880c71afa393a018ca5914a607440038031002a2ef41b88d7d020500c606b81e7006101de0228186806301dc09a803101ad03f603b813514b2294c06b81d102de113416a81e7006307a401840d798de001c0978a5314b203f46be8a5914a6035c0e8813919c604ac1b88e8d004e00945c8413998de2964529813501fa001c17e81d102e2399c2d7822b1a7a04de1018658825731bc52c8a5301fa001c0e88ce318d62aa4581812b06e22bb4131850b027a0fbc0cd413580fa0392097cc6f000e04bc072805705220a3c6be80fd83a22e6407e8214825f07440038841025e04d453c843d088e1e1c469812b06e205b412241358b7a02260448290825f2a8c4208c6f0912122c1ff8447190a071c4d4824f157504a62a484450911049600382408077027401d411d8b3e2e1a089c081161903f61b88e6681e32d2c14f40e58c3e08ca06ec0dd01c7001c35a40dd896e0f7c35440db848209a2010c1610041036609a866a81af0d140ec8e67032d02e62128bd4800f036400380d704422fbc05c40d981ae08bc00340b9800e378c05c40cb98322b5c21540b9800e299c09f8aa30cb2105405c80d903d2032a06cc007186a11ec5518a670036150c0f581dd15ae30945628345190229e444f40b9800e299c551801b186a02e424280d903ba10842fd40d9800e04fc05c8415186a121406c83270396387c0a589231256227c0c982e11105036609f80b90d6210544a480d1862e1aa205cc00701ae089411080b9029e11f400d8d5d01b204fc20a80d101b6248c49580dd15a2064c44140dd847a0f5415340db800e035c112814f0442006c06c813f082a034405c8501153609640da818a81b30ef4310850107d90346003814f01ae08840bc40b983ce035a045c415011502ce48789e501c6236a057cb7f0411020e15783af010502b611780a592ba2c1a051c8bd02e5020e1ce8b3880ff102c649406b8a4a01aa038c08d0239019e017883a80c72c1c11183f507de23dc52e8d3d001204b4069405188f2056a026c5590c5e18d42e3858f14620d3c27d4035857e136a015c0db03fa2062010c9e9053e165a00cc02b08fe001c0108051009a019c03f8021003200ac231847f08f21d9414586d50e261c643758c990c26173c30c87c303e61b9415789f9039100ae010807f005601c401a8011115100d6010807116ae01fc015839300c60c9405183b5051e020c01a8c388147187c373408380fe008403380f080e332840414035950a22a2015c33b172d006602883ef00fe019c01084590ff6))) (q (ReplayFast.packedGroup 6 0x105411e402380260884245800100060804006855308c2140c263801505be2934443401583ce00bc2a981d10172051c67c8166802700342a9800103a201fc009801500921f42009c00d0002000c100845b0fae004c60c81490a0a079c54780ce8027003400980010aa6000c003803913ca08043eb845b080e13ac29081c70fd62a3c62f88888027154c55c400d801a004c2428023044202a40cf4023801a004c242818f1832000c1328001000e008c01886590d6201140fe8073022600aa022c4b3030e01a431c85e1008a301c356404583f22bac3af4031801a004c4bb402583a208041aa81ee8047003400981e912ed004e0068c190026000c704802303fa00040128007084610040238161097e061c2194025801a004c5d48023800630640068013000207440038723004607bc2118031004a084414f86ac804b074401181ef02c6108c01780030a4e02642d280588047003460c800100261c8c0018e09011a262c00489e480272a8c244400d801a004c011842508fe0064023813f01b207a44994013801a30640018001000e382400982491832001c0008003002607440a48025063e01c462d85550091009609f82ca802702340168019016a05241ac82751a6e03342aa837b05fe03ec1eb400d9832000c000800d1c12004c00c813f022e058c01287230c7604046698045126a20a41518930808b036470e804501e22aaa012c1630846074410282071789004e0068e091832000c00082490026009413e805f063e052202fcd6100862542012c003002600347048001172a092460c800702922e8c089802514b6351c43440259c623afa009c00d1c12004a006c00d0047121c1108b07033d003600181d1000e1094023847f003207bc6b080d903fa061c49d4003800630640068221004a008c24384890032196409f8e04809318ac024405d8816095c024c44b1d35008e00681e9004a00341108003183200040e8800700462d0c6d98db10b2a071c72785a108f208f41fa804380be0362011c05d0092154c012800d0442000c60c8001000e008c6be862500ea196440d8abb1b9a03bc0214075800e35f4312804702b2122c1058ce114da2b7a02fc0dd0ded008e0e88e4f0092292c02e80031832008a02ec04903a2154c012800d0442000c60c8001000e00a44828c5f0c76014c02b8d7d00ea393c0b78443087e143c2d288ed0916314402380d9047900960248003183200040e88007004a154c03f805f0c5601dc02e8e4f14960244444890504c102460018c190092017c0e880250aa6000403f862b00ee001c02e8e4f02e233440a44077805a112c088405f804a0124006822100be01dc617803880ef00b40128049000607446648981015601be1ac8bbc80bf003411080030cb20004012807f009230646178039035e061402f81490c763344021405f82e2134a02ecd7d02550096024800d0442000c60c800103a201740ff805f00de011c32c876503d2001c4688c25004a2242037cc190492196474d88d080bf01944c4805e80cb1484730405f800e30645fb8527196610a46be82490255017600681e900063064024805d03a210a432c851b080a309410e8b4502e901760018c19001a088412488d10cb101260f3800c806327ec0b0820d060231f46ce400d80060744006855319c605bc01880158c5607bc016844b0f4200541ff825e806305bc2a98c190002074473b80310172332c4f24031823639f2006c003183207440068217042615240188ab5168a04da018cc19003a121c24480190cb204fc101401d975a004e12489e4801b000c60c80071afa196431282028007001c0068d7d043e000c2a985490a3636cc62f800f002607b44b640139a5210a4594825f050609f474180ae801f087c45189aa801b000c2a98549043e084c5f5800d11462f9c4af89951aee06445998896801b087c10980030aa6152428d800d15622d6c4f280610a223a42006c0030aa6087c10985490a36087c07a80b103da34cc2148cd312ed002602280250ec9000e001821f03a208640dc80071afa324407280f680030744003800104a231bc009800d001e002410f8003043206e412387e08013003c00680010026094463781d1000e002400e8bc5002a00a40168a8d1b66008e0218658803b0004128800703a231bc006800f003a00c41488009043a085c02f844d0dda05c41108bfd19e639d41288291022200a40828023030609f424f895919a2142c01c8920803b00241288c6f03a2001c3208a751a0e2c44529876900ba016c085802f005200b410e8131153e38b428483f11d4e0b9c0ac818c80130944637826503a2001c004801d0c82355453a8d0714a6017402b805b0216087410b844d1c5a39b4733822111da2f64198828304fe044418587d5035a248428680e9008a340c3bb8bed0fa500761288c6f03a2001c00e803180ba042c14683d8803b09446b281d105220ffc53e825e801f0034000825118de0744007801d1afe00c41b88d94803b094463781d10039003e006800104a231bc0e8800f003b03043b4802f1a51003e0008251001e19046aa8a7514a600c402b83ff1da2388a007c521001a00041288c6f03a2031c0078291003a07f4630802d13750076000800d018e03240078eb904a20a4420383ff03a214845a88c6f04720a0c5ea827d003a00a402a83911c2e) (q (ReplayFast.packedGroup 6 0x2600485731305004e26186af039e00ac1fc8027002a12ec005801d000606dc11b800503e2049400d86590a6e10bc4fa8029016e07dc29d85cb074e005c009837a805708dc00281f1024a002c00e801b0976130c0138659002a10bc3ac89f50052312c0834029846e00a40e0850f07062cc45fd40299842164c1d3817d189a0e12013c4c10d61008600a86b08037006c01040238046008200fc0010249006e00f801a801f012c0074025952e003a011c561001d007e2a3800e8037002c00d401d8036008200cc12504fa23ac4f540118046003a005c00f044a0082002c00f0016001403e80108017003c112803f008201540058b4d15ae2b4407540058002001c120800515ae2c3c60c81ef1d6a117429180cb11d6013a002c00f000a004630f803d003e07bc28f8566800b003c583800f00f2001c00280631a41001603c805315a20004003824107e600445718b8d003a1e2c00c8a75000900760008007048223ac1f040198002001c120878b05361ba2008c00f045201e41f9846b00f6015c0298055004a118c0008007048203cc069801103aa0a3c0f78a7f00ce39f40bd81d70476074c00e87b900321bf2012c56b001d00760078a6707c202f44ec4003800e02940008003048222ec6db40198386034427f401583ae003a009c3410d4d000e0018872801f000c359400d85b62e7a001c00100260074023816302ca003c2ab8003001a109400a8051003227d4012850114ba37ec0138227027e022a013cb9303ca060a012c16502c60d7c0f580b1161e13da00ac01d001e004c001800d0d62001c023842502be013459e8784801b004c001801d001e2c9c0068855000e011c0b281630052057c0154013801e00742318477001a1ac2001c02500060074023800f0aae00540098488802b10040038bb101d9004e00e800f002a00b4023816302ca1094013801314ba274a009c01d001e011c0b28163002a009c2128003004a071c016800709ee027401e8abd0d1a004a013c98508821c02012c003005e0094001c02d0062001c00e8047001e05940b187f70052156431785fd0b9e00b40e38035000604644d740038aae0074007802d008e05943fb800702c600a42ac862f0b9e17f401a848d13ba12244ba8027130a156431c85e104821df44e18b6f049601b400181c3033a290c08680ba806b155c007804702ca1fdc0e381630802001c01b8027006a1a9c62b8265084e26140bd81a7176a000c041808e806f100404f8489038a1a9a018c01d001e011c2ab8051001a228c4fa817b13a500be00e80190746380425c86a0805b08c400e402b809a1ac2014cd19004e1e12012c0071b1a001c01281150e6500960038742802b028c00a401b8002006a011c0ad004300040038241010d007601b86aa802b054c7254013938608fc4e08299053a271c582883e801f000422c400d8002056c007800d080229c404984bb0002038c0038a410e3e11bc4758ab2801f075c359400d803200341a6846b03ae0004003845903e9003600084591906075c00c800d0e82075c000800708b21d9413b80191b9e05540918d0b195a09044398009001e194c0e6400f901e201c21a880c801b0004003813f044e036406d400988120652001c1c30ee100060068009043e021400080090442000c0ac86b28007079c00440018006000461c85b3001a002411081e70ba9003600481e70012088410f813f001a000c000889f127e250409a82991291003606c804700850026001800113a6001c072800900c2015453f8d7d002a084a004c00303a2001c5c8800915a2039409a8b0f0076038417580531afa029c1fa8aa302b205a407f8b990f6a17a2004c0030002274a001c1d1001a087c00980031a522ca458a8aa30aa6121c00e40038026003400180b703a200bc00480a101622c542a48553090e09240594009801a000c0098023005e059c3f78a4718ce05440068223043e000c00980250186000400380f9108e0d74482808105b61e1c581814109462bb467c8009063e003c01040238186087c00380e501c2018402a82450fde1e1c1ae401380060034061821f000e004c07280e100aa2f9c53f8245002b0e440de4013801a087c00a827100060744315854904ae0954107825304e6004c06080c5120222a46af802311462ed43ea80df0341008e001800d018a074400a862b0a9209cc13880c104aa094c4548d5f008e068200ac003001a087c00980c1000229445f38b291bca2a8c423863b16fe37a40074013843e03040e880070aa60ffc5e0862b14a22f9c0358246801b004c00680010aa6000c60c801504023074212804707fe07445e084790442071c55d8023025a3afc5b0882e8047008c04b836f1d76036449540239ac2047c04b836f1d7d00561ff855303a22f043158099002a29440f7401586b22592009c00d0aa6000c00081d1002600540118b91005a02340378e9a8047000c00680130aa60744110848b004610ec014805b00ba36c4287831b1c4609f45ca80cc8053000400680130442122c0e885530c56008c21d8407183200a416488ef0a1e2d0c5c58043047900a6000800d00260054110848b03a2154c3158023080e148401582830ffe00a42838811110d00ae032802383a200342a980010006080431580130442122c60c820708c2140401187ff19e6033460b83ed023e) (ReplayFast.packedGroup 3 0x80250009000600486ad000a001c00580010d6a23ac29b80030aee195c2f0824d02662e2c20a4009800a005400380010012004400c400980221ca2002c0070d6a08d400f81c7012a26ca001c4c10042130c00980010e4200240098001000a003c005842f090a00cc2b8801d00060494011871b0e3a23ac13589ef12320064006825f0a42355a007c42f001212ec26084c30026000400b8721090a167c24e8523001d005e00a811d0f2d00160008571000a0494475884e801f008c7388b4101110026000801309861c8409284bb0986004c0138017085e003c6418008802f10bc3908e710a11))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22213 : (runProg 6 (evenMask 217) (s22213,get4 s22213 0) p22213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h44 h64 h84 h90 h94 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u22 := (R (R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84) u86 86)
  have u29 := (R (R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u32 := (R (R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84) u96 96)
  have u36 := (R (R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84) u100 100)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22213 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5871,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1375,Z7796,Z1375,Z1375⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨(R u71 Z369 71),Z6912,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1761 u100 100),(R Z2713 u100 100),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z7266,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u71 Z2013 71),Z2910,(R (R Z5041 u14 14) u78 78)⟩,⟨⟨Z1062,(R (R Z7608 u44 44) u108 108),Z1062,Z1062⟩,(R Z2239 u108 108),(R (R Z3258 u125 125) u128 128),Z5476⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6753,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1424 90),Z7830,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2590,Z3824⟩,⟨⟨Z440,Z7021,Z440,Z440⟩,(R u36 Z1825 36),(R (R Z2769 u118 118) u125 125),(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z7393 u44 44) u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2071,(R u121 Z2961 121),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7683 u44 44) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2360 62),Z3386,Z5712⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z6840 u28 28),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,(R (R Z1601 u93 93) u96 96),Z2645,Z3874⟩,⟨⟨Z522,Z7111,Z522,Z522⟩,Z1909,Z2830,(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z7470 u44 44) u108 108),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u121 Z2121 121),(R u57 Z3034 57),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z1182,(R Z7733 u28 28),Z1182,Z1182⟩,Z2435,Z3500,Z5759⟩⟩,⟨⟨⟨Z334,(R (R Z6865 u44 44) u108 108),Z334,Z334⟩,(R u65 Z1704 65),Z2665,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z574,Z7185,Z574,Z574⟩,Z1963,Z2868,(R (R Z5017 u14 14) u78 78)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z7529 u28 28),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R (R Z2187 u110 110) u122 122),Z3106,(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1319 90) 94),(R Z7761 u28 28),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,Z2463,Z3619,Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6493 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1379,Z7802,Z1379,Z1379⟩,(R u121 Z2547 121),Z3775⟩,⟨⟨(R u1 Z392 1),Z6957,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u36 Z1773 36),(R (R Z2717 u84 84) u100 100),Z4866⟩,⟨⟨(R u7 Z707 7),Z7276,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2021 71),(R (R Z2925 u118 118) u128 128),(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z7630,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,Z2308,(R Z3263 u125 125),Z5489⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6783 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1461 29),(R (R Z7845 u44 44) u108 108),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R (R Z2608 u118 118) u122 122),Z3841⟩,⟨⟨Z470,Z7042,Z470,Z470⟩,(R u36 Z1834 36),(R u62 Z2777 62),(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7434 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2078 u100 100),(R u62 (R u57 Z2966 57) 62),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z7692 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2402,Z3422,Z5723⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z6846 u28 28),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u32 Z1614 32),Z2651,Z3878⟩,⟨⟨Z538,(R (R (R Z7133 u28 28) u44 44) u108 108),Z538,Z538⟩,(R Z1920 u69 69),Z2853,(R (R Z5003 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z7479 u44 44) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2128 121),(R u121 Z3048 121),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2441,Z3572,Z5767⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6878 u44 44) u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u36 Z1724 36),(R u36 Z2669 36),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨Z583,(R (R Z7198 u44 44) u108 108),Z583,Z583⟩,(R (R Z1975 u110 110) u118 118),Z2874,(R (R Z5022 u14 14) u78 78)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z7562 u44 44) u108 108),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2210 u44 44),(R (R Z3121 u108 108) u122 122),(R (R Z5187 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),(R Z7768 u28 28),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R (R Z2480 u44 44) u64 64),Z3675,Z5844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1387,(R (R Z7812 u44 44) u108 108),Z1387,Z1387⟩,Z2556,Z3782⟩,⟨⟨(R u65 Z421 65),(R (R Z6988 u44 44) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1814 u67 67) u100 100),(R Z2741 u61 61),Z4875⟩,⟨⟨(R u7 Z716 7),Z7298,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z2041 36),(R (R Z2930 u118 118) u128 128),(R (R Z5051 u14 14) u78 78)⟩,⟨⟨(R u22 Z1082 22),(R (R Z7639 u44 44) u108 108),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2334,Z3337,Z5497⟩⟩,⟨⟨⟨Z87,Z6794,Z87,Z87⟩,Z1553,Z2619,Z3860⟩,⟨⟨(R u90 Z482 90),Z7075,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1879,(R u62 Z2786 62),(R (R (R (R Z4918 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z754,(R Z7446 u28 28),Z754,Z754⟩,Z2083,(R u57 Z3020 57),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z7696 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2423,Z3430,Z5736⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6853,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u65 Z1689 65),Z2657,Z3882⟩,⟨⟨(R Z544 u67 67),Z7146,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1925,Z2857,(R (R Z5008 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z7484 u44 44) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2159 u44 44),(R u121 Z3058 121),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z7743 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2448,Z3591,Z5784⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6895,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1744,Z2677,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R Z594 u108 108),Z7227,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u7 Z1986 7),Z2878,(R (R Z5033 u14 14) u78 78)⟩,⟨⟨Z961,(R Z7590 u28 28),Z961,Z961⟩,Z2230,Z3211,(R (R Z5191 u20 20) u84 84)⟩,⟨⟨Z1341,Z7779,Z1341,Z1341⟩,(R (R Z2504 u110 110) u128 128),Z3710,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6727 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,(R (R Z7823 u44 44) u108 108),Z1391,Z1391⟩,Z2582,Z3803⟩,⟨⟨(R u65 Z428 65),(R Z6999 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u36 Z1819 36),Z2761,Z4896⟩,⟨⟨(R u7 Z723 7),(R Z7353 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2058,(R (R u57 Z2948 57) u61 61),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R (R u22 Z1098 22) u30 30),(R Z7651 u28 28),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3372,Z5506⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6818,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u29 Z1566 29),Z2634,Z3864⟩,⟨⟨Z503,Z7083,Z503,Z503⟩,Z1900,(R u62 (R u22 Z2792 22) 62),(R (R Z4956 u14 14) u78 78)⟩,⟨⟨Z791,Z7456,Z791,Z791⟩,(R u121 Z2112 121),(R u57 Z3030 57),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z7716,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2431,Z3470,Z5747⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6858,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1698 65),Z2661,(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z548,Z7158,Z548,Z548⟩,Z1945,Z2862,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z7510,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2171,(R (R Z3092 u44 44) u64 64),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2452,Z3615,Z5810⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6905,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1757,Z2693,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R Z598 u108 108),(R Z7251 u28 28),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u7 Z1997 7),Z2897,(R (R Z5037 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7596 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2235,(R (R Z3234 u61 61) u64 64),Z5468⟩,⟨⟨Z1369,Z7788,Z1369,Z1369⟩,(R u57 Z2509 57),Z3722,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5872,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1376,Z7798,Z1376,Z1376⟩,(R u121 Z2541 121),Z3757⟩,⟨⟨(R u71 Z370 71),(R (R Z6942 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1762 u100 100),(R Z2714 u84 84),Z4811⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z7267,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u71 Z2016 71),Z2911,(R (R Z5043 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z7615,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R Z2240 u108 108),(R (R Z3259 u125 125) u128 128),Z5479⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6760 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1430,Z7831,Z1430,Z1430⟩,Z2596,Z3829⟩,⟨⟨(R Z462 u14 14),(R (R Z7027 u44 44) u108 108),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u36 Z1828 36),(R (R Z2770 u118 118) u125 125),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z7407 u44 44) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2072,(R u121 Z2962 121),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7684 u44 44) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2362 62),Z3388,Z5713⟩⟩,⟨⟨⟨Z247,(R Z6841 u28 28),Z247,Z247⟩,(R (R Z1602 u93 93) u96 96),Z2646,Z3875⟩,⟨⟨Z525,Z7121,Z525,Z525⟩,Z1911,Z2836,(R (R Z4963 u14 14) u78 78)⟩,⟨⟨(R Z809 u96 96),Z7471,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u121 Z2123 121),(R u121 Z3045 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u32 (R u22 Z1197 22) 32),(R Z7734 u28 28),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,Z2437,Z3505,Z5761⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6867,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1706,Z2666,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z575,Z7191,Z575,Z575⟩,(R (R Z1971 u110 110) u118 118),Z2869,(R (R Z5018 u14 14) u78 78)⟩,⟨⟨(R u90 Z899 90),(R (R Z7535 u44 44) u108 108),(R u90 Z899 90),(R u90 Z899 90)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,Z2469,Z3620,Z5835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6513,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,(R (R Z7804 u44 44) u108 108),Z1381,Z1381⟩,(R u121 Z2548 121),Z3776⟩,⟨⟨(R u1 Z398 1),(R Z6972 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1805,(R (R Z2718 u84 84) u100 100),Z4868⟩,⟨⟨(R u7 Z710 7),Z7278,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2022 71),(R (R Z2926 u118 118) u128 128),(R (R Z5048 u14 14) u78 78)⟩,⟨⟨(R u22 Z1077 22),Z7631,(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2310,Z3326,Z5493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6788,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z7849 u44 44) u108 108),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R (R Z2611 u118 118) u122 122),Z3854⟩,⟨⟨(R u90 Z476 90),(R (R Z7049 u44 44) u108 108),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u36 Z1837 36),(R u62 Z2780 62),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z7440 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2079 u100 100),(R u62 (R u57 Z2970 57) 62),(R (R Z5139 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2404,Z3425,Z5725⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z6849,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2652,Z3879⟩,⟨⟨(R Z540 u67 67),(R Z7135 u28 28),(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1921 u69 69),Z2854,(R (R Z5004 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z7480,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2131,(R u121 Z3055 121),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),(R Z7738 u28 28),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2443,Z3574,Z5772⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6879 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u36 Z1726 36),Z2671,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z586,Z7200,Z586,Z586⟩,(R (R Z1976 u110 110) u118 118),Z2875,(R (R Z5027 u14 14) u78 78)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z7563 u44 44) u108 108),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R Z2212 u44 44),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨(R u90 Z1328 90),(R (R Z7772 u44 44) u108 108),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2489,Z3677,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6717,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1388,(R (R Z7813 u44 44) u108 108),Z1388,Z1388⟩,Z2560,Z3786⟩,⟨⟨(R u65 Z422 65),Z6990,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1815 u67 67) u100 100),(R Z2744 u61 61),Z4876⟩,⟨⟨(R u7 Z719 7),Z7300,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z2042 36),(R u57 Z2939 57),(R (R Z5052 u14 14) u78 78)⟩,⟨⟨(R u22 Z1088 22),Z7641,(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R (R Z2342 u110 110) u125 125),Z3341,Z5500⟩⟩,⟨⟨⟨Z141,Z6795,Z141,Z141⟩,(R u32 (R u29 Z1554 29) 32),Z2620,Z3861⟩,⟨⟨(R u90 Z486 90),Z7077,(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z1893 u5 5),(R u62 (R u22 Z2787 22) 62),(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z758,(R (R (R Z7449 u28 28) u44 44) u108 108),Z758,Z758⟩,(R u57 Z2086 57),(R u57 Z3021 57),(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7701 u44 44) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2428,Z3446,Z5739⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6854,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1692 65),Z2658,Z3883⟩,⟨⟨(R Z545 u67 67),Z7147,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1928,Z2858,(R (R Z5009 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z7485 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2160 u44 44),(R u121 Z3059 121),(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2449,Z3596,Z5786⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6896,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1746,(R u36 Z2678 36),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R Z595 u108 108),Z7232,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u7 Z1987 7),Z2884,(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7591 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2232,Z3231,(R (R Z5192 u20 20) u84 84)⟩,⟨⟨Z1358,Z7780,Z1358,Z1358⟩,(R (R Z2505 u108 108) u128 128),Z3712,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1392,Z7825,Z1392,Z1392⟩,Z2585,Z3805⟩,⟨⟨(R u65 Z430 65),(R Z7000 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u36 Z1821 36),Z2764,Z4898⟩,⟨⟨(R u7 Z725 7),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2059,(R u121 Z2955 121),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z7654,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2351 62),Z3376,Z5508⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z6829 u28 28),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z1597,Z2640,Z3866⟩,⟨⟨(R Z514 u3 3),Z7084,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1902,Z2825,(R (R Z4958 u14 14) u78 78)⟩,⟨⟨Z802,(R (R Z7457 u44 44) u108 108),Z802,Z802⟩,(R u121 Z2115 121),(R u57 Z3031 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7723 u44 44) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2432,Z3471,Z5748⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6859 u44 44) u108 108),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1700 65),Z2662,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z551,(R (R Z7168 u44 44) u108 108),Z551,Z551⟩,Z1951,Z2864,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z7518 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z3093 u28 28) u64 64),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),(R Z7752 u28 28),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2453,Z3616,Z5812⟩⟩,⟨⟨⟨(R u71 Z366 71),Z6906,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1758,Z2694,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z599,(R (R (R Z7253 u28 28) u44 44) u108 108),Z599,Z599⟩,(R u71 Z2007 71),(R Z2900 u64 64),(R (R Z5038 u14 14) u78 78)⟩,⟨⟨(R Z969 u67 67),Z7598,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2236 u108 108),Z3254,Z5471⟩,⟨⟨Z1372,Z7789,Z1372,Z1372⟩,(R u57 Z2512 57),Z3733,Z5866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6217 u44 44) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1377,(R (R Z7799 u44 44) u108 108),Z1377,Z1377⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨Z386,(R Z6949 u28 28),Z386,Z386⟩,Z1763,(R (R Z2715 u84 84) u100 100),Z4812⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R Z7268 u44 44) u108 108),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,(R u71 Z2018 71),Z2914,(R (R Z5044 u14 14) u78 78)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),(R (R Z7623 u44 44) u108 108),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,Z2241,(R (R Z3260 u125 125) u128 128),Z5480⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1436 90),(R (R Z7843 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2602,Z3830⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z7032 u44 44) u108 108),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,(R u36 Z1830 36),(R Z2771 u125 125),(R (R (R (R Z4912 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z7419 u44 44) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2076,(R u121 Z2963 121),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z7689 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2365 62),Z3413,Z5715⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z6843 u28 28),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1603 u93 93) u96 96),Z2647,Z3876⟩,⟨⟨Z529,(R (R Z7124 u44 44) u108 108),Z529,Z529⟩,Z1914,Z2848,(R (R Z4964 u14 14) u78 78)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7473,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u121 Z2125 121),(R u121 Z3046 121),(R (R Z5161 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z7735 u28 28),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,Z2438,Z3527,Z5763⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6874 u44 44) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1712,Z2667,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z578,(R Z7192 u28 28),Z578,Z578⟩,(R Z1973 u118 118),Z2872,(R (R Z5019 u14 14) u78 78)⟩,⟨⟨(R u90 Z910 90),(R (R Z7548 u44 44) u108 108),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2189,(R (R Z3119 u122 122) u128 128),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u90 Z1322 90),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R (R Z2475 u44 44) u64 64),Z3653,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6573,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1384,(R (R Z7808 u44 44) u108 108),Z1384,Z1384⟩,(R u121 Z2550 121),Z3778⟩,⟨⟨(R u65 Z415 65),(R (R Z6978 u44 44) u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1808,Z2719,Z4869⟩,⟨⟨(R u7 Z713 7),(R (R Z7283 u44 44) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2023 71),(R Z2927 u118 118),(R (R Z5049 u14 14) u78 78)⟩,⟨⟨(R u22 Z1079 22),(R Z7633 u28 28),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R Z2316 u61 61),Z3333,Z5494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6789 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z7851 u44 44) u108 108),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R Z2612 u118 118) u122 122),Z3858⟩,⟨⟨(R u90 Z480 90),Z7051,(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R u36 Z1839 36) u44 44),(R u62 (R u22 Z2781 22) 62),(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7444 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2081 u100 100),(R u62 (R u57 Z2971 57) 62),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z7694 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2407,Z3427,Z5730⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z6851,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2655,Z3880⟩,⟨⟨(R Z541 u67 67),(R (R Z7141 u44 44) u108 108),(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1922 u69 69),Z2855,(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z7482,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2136,(R u121 Z3056 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z7739 u28 28),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2444,Z3575,Z5777⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z6880 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1729,(R u36 Z2672 36),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z589,Z7203,Z589,Z589⟩,Z1977,Z2876,(R (R Z5029 u14 14) u78 78)⟩,⟨⟨Z954,Z7572,Z954,Z954⟩,Z2226,(R u62 Z3191 62),(R (R Z5189 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1331 90) 94),Z7777,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3707,Z5850⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6719,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1389,(R (R Z7814 u44 44) u108 108),Z1389,Z1389⟩,Z2576,Z3789⟩,⟨⟨(R u65 Z424 65),(R Z6992 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1816 u67 67) u100 100),Z2757,Z4882⟩,⟨⟨(R u7 Z720 7),Z7302,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2044,(R u57 Z2940 57),(R (R Z5054 u14 14) u78 78)⟩,⟨⟨(R u22 Z1089 22),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R (R Z2344 u110 110) u125 125),Z3351,Z5502⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z6802 u44 44) u108 108),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u32 (R u29 Z1557 29) 32),Z2623,Z3862⟩,⟨⟨(R Z488 u78 78),(R (R Z7078 u44 44) u108 108),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1898,(R u62 Z2789 62),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u32 Z777 32),(R Z7451 u28 28),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u57 Z2089 57),(R u57 Z3022 57),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7708 u44 44) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2429,Z3449,Z5740⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6855,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1694 65),Z2659,Z3884⟩,⟨⟨Z546,(R (R Z7148 u44 44) u108 108),Z546,Z546⟩,Z1931,Z2859,(R (R Z5010 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z7502 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2161,(R u121 Z3060 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z7746 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2450,Z3613,Z5794⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z6897 u44 44) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1755,(R u36 Z2680 36),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R Z596 u108 108),(R (R Z7244 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u7 Z1995 7),Z2885,(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2233,(R (R Z3232 u61 61) u64 64),Z5459⟩,⟨⟨(R Z1363 u28 28),Z7781,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3713,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6744 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1393,(R (R Z7827 u44 44) u108 108),Z1393,Z1393⟩,Z2586,Z3806⟩,⟨⟨(R u65 Z431 65),(R (R Z7012 u44 44) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u36 Z1822 36),(R (R Z2766 u118 118) u125 125),Z4901⟩,⟨⟨(R u71 Z733 71),(R Z7360 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2064,(R u121 Z2956 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7656 u44 44) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2354 62),Z3382,Z5709⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z6835 u44 44) u108 108),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,Z1598,Z2642,Z3868⟩,⟨⟨(R Z515 u3 3),(R (R Z7103 u44 44) u108 108),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1903,Z2826,(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7459,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u121 Z2117 121),(R u57 Z3032 57),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7728 u44 44) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2433,Z3489,Z5749⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6861,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1701 65),Z2663,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z557,Z7173,Z557,Z557⟩,Z1954,Z2865,(R (R Z5015 u14 14) u78 78)⟩,⟨⟨Z859,Z7520,Z859,Z859⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u90 Z1316 90),(R Z7753 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2454,Z3617,Z5814⟩⟩,⟨⟨⟨(R u71 Z367 71),Z6909,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1759 u100 100),Z2697,(R (R Z4764 u20 20) u84 84)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z7261 u44 44) u108 108),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u71 Z2010 71),(R Z2902 u64 64),(R (R Z5039 u14 14) u78 78)⟩,⟨⟨Z1023,(R (R Z7601 u44 44) u108 108),Z1023,Z1023⟩,(R Z2237 u108 108),Z3256,Z5472⟩,⟨⟨Z1373,(R (R Z7791 u44 44) u108 108),Z1373,Z1373⟩,(R u57 Z2518 57),Z3735,Z5868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1378,Z7801,Z1378,Z1378⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨(R u1 Z389 1),(R (R Z6955 u44 44) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1764 u100 100),(R (R Z2716 u84 84) u100 100),Z4851⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7270,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u71 Z2019 71),Z2923,(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R Z7628 u44 44) u108 108),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,Z2295,(R (R Z3261 u125 125) u128 128),Z5486⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z7844 u44 44) u108 108),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R (R Z2607 u118 118) u122 122),Z3835⟩,⟨⟨(R u90 Z469 90),(R (R Z7033 u44 44) u108 108),(R u90 Z469 90),(R u90 Z469 90)⟩,(R u36 Z1831 36),(R u62 Z2774 62),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z7430 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2077 u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z7690 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2401,Z3415,Z5716⟩⟩,⟨⟨⟨Z286,(R (R (R Z6844 u28 28) u44 44) u108 108),Z286,Z286⟩,(R Z1605 u93 93),Z2649,Z3877⟩,⟨⟨Z535,(R Z7132 u28 28),Z535,Z535⟩,(R Z1919 u69 69),Z2852,(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z7475 u44 44) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2126 121),(R u121 Z3047 121),(R (R Z5162 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z7736 u28 28),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,Z2439,Z3528,Z5766⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6876,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u36 Z1723 36),Z2668,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z580,Z7193,Z580,Z580⟩,(R (R Z1974 u110 110) u118 118),Z2873,(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z7557 u44 44) u108 108),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2207,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R (R Z2477 u44 44) u64 64),Z3670,Z5843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1386,Z7810,Z1386,Z1386⟩,(R u121 Z2551 121),Z3780⟩,⟨⟨(R u65 Z418 65),Z6980,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1813 u67 67) u100 100),(R Z2740 u61 61),Z4874⟩,⟨⟨(R u7 Z714 7),(R (R Z7288 u44 44) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2030,(R (R Z2928 u118 118) u128 128),(R (R Z5050 u14 14) u78 78)⟩,⟨⟨(R u22 Z1080 22),Z7634,(R u22 Z1080 22),(R u22 Z1080 22)⟩,Z2332,Z3335,Z5496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6791,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z7852,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,Z2613,Z3859⟩,⟨⟨Z481,Z7071,Z481,Z481⟩,Z1871,(R u62 Z2783 62),(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7445 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2082 u100 100),(R u57 Z3019 57),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z7695 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2413,Z3428,Z5731⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z6852 u44 44) u108 108),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2656,Z3881⟩,⟨⟨(R Z543 u67 67),Z7143,(R Z543 u67 67),(R Z543 u67 67)⟩,(R Z1923 u69 69),Z2856,(R (R Z5006 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R Z7483 u44 44) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2157 u44 44),(R u121 Z3057 121),(R (R Z5169 u20 20) u84 84)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R Z7741 u28 28),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2446,Z3589,Z5781⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6893,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1743,(R u36 Z2674 36),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z593,Z7204,Z593,Z593⟩,(R u7 Z1984 7),Z2877,(R (R Z5030 u14 14) u78 78)⟩,⟨⟨Z958,(R Z7588 u28 28),Z958,Z958⟩,Z2228,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R (R u90 Z1338 90) u122 122),(R (R Z7778 u44 44) u108 108),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3708,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6720,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,Z7815,Z1390,Z1390⟩,Z2581,Z3801⟩,⟨⟨(R u65 Z427 65),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1817 u67 67),Z2758,Z4888⟩,⟨⟨(R u7 Z722 7),Z7351,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z2047 36),(R u57 Z2945 57),(R (R Z5055 u14 14) u78 78)⟩,⟨⟨(R u22 Z1095 22),(R Z7650 u28 28),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R (R Z2345 u110 110) u125 125),Z3357,Z5503⟩⟩,⟨⟨⟨Z178,(R (R Z6814 u44 44) u108 108),Z178,Z178⟩,(R u32 Z1560 32),Z2632,Z3863⟩,⟨⟨Z493,Z7080,Z493,Z493⟩,Z1899,(R u62 (R u22 Z2790 22) 62),(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),Z7454,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u57 Z2095 57),(R u57 Z3029 57),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7714 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2430,Z3469,Z5741⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6856,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1695 65),Z2660,Z3886⟩,⟨⟨Z547,Z7150,Z547,Z547⟩,Z1937,Z2860,(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z7508 u44 44) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2162 u44 44),Z3071,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z7749 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2451,Z3614,Z5800⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6903,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1756,(R u36 Z2683 36),(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R Z597 u108 108),(R Z7248 u28 28),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u7 Z1996 7),Z2888,(R (R Z5036 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7595 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2234,(R (R Z3233 u61 61) u64 64),Z5462⟩,⟨⟨(R Z1364 u28 28),(R (R Z7787 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2507,Z3716,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1423 90),(R (R Z7828 u44 44) u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2589,Z3823⟩,⟨⟨Z436,(R (R Z7018 u44 44) u108 108),Z436,Z436⟩,(R u36 Z1824 36),(R (R Z2767 u118 118) u125 125),(R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z736 71),Z7367,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2070,(R u121 Z2957 121),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),Z7659,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2356 62),Z3385,Z5710⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z6839 u28 28),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,(R (R Z1600 u93 93) u96 96),Z2643,Z3873⟩,⟨⟨(R Z518 u3 3),Z7107,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1905,Z2827,(R (R Z4960 u14 14) u78 78)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z7464 u44 44) u108 108),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u121 Z2119 121),(R u57 Z3033 57),(R (R Z5154 u20 20) u84 84)⟩,⟨⟨Z1177,(R (R Z7729 u44 44) u108 108),Z1177,Z1177⟩,Z2434,Z3498,Z5750⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6864,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1703 65),Z2664,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z573,Z7179,Z573,Z573⟩,Z1957,Z2866,(R (R Z5016 u14 14) u78 78)⟩,⟨⟨Z864,(R (R (R Z7527 u28 28) u44 44) u108 108),Z864,Z864⟩,(R (R Z2186 u108 108) u122 122),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u90 Z1317 90),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2458,Z3618,Z5816⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6911,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1760 u100 100),Z2703,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z7262,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u71 Z2012 71),(R Z2904 u64 64),(R (R Z5040 u14 14) u78 78)⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z7603,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,(R Z2238 u108 108),Z3257,Z5474⟩,⟨⟨Z1374,(R (R Z7792 u44 44) u108 108),Z1374,Z1374⟩,(R u121 Z2535 121),Z3738,Z5869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22213 ok22213)
