import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s13116 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 972852292611670024) (lf 286725) (lf 286725)) (lf 69823350956091) (lf 1941693) (lf 1035927976698970166)) (node (node (lf 1220629) (lf 828752496087728164) (lf 1220629) (lf 1220629)) (lf 1728595) (lf 3522875) (lf 126452293746752)) (node (node (lf 1318945) (lf 8560262132181328658494) (lf 1318945) (lf 1318945)) (lf 15101304989) (lf 1116978477548437532) (lf 1130504670667014152)) (node (lf 7449468971) (lf 15906726093) (lf 136353669906516) (lf 138000118366250))) (node (node (node (lf 4630585349) (lf 828739301948194828) (lf 4630585349) (lf 4630585349)) (lf 14161584323) (lf 794689) (lf 954865381221597242)) (node (node (lf 1499283) (lf 7969822193439333613606) (lf 1499283) (lf 1499283)) (lf 119311307530437) (lf 3490133) (lf 1117015860944044104)) (node (lf 15235113123) (lf 15101304993) (lf 100067638165556) (lf 1130507969470382092)) (node (lf 12550840499) (lf 132506990739632) (lf 136354877866086) (lf 138001058218040))) (node (node (node (lf 73735) (lf 720657308937617428) (lf 73735) (lf 73735)) (lf 1026932878448541828) (lf 3326223) (lf 9150593969139103825978)) (node (node (lf 14563942537) (lf 7231979457584931782704) (lf 14563942537) (lf 14563942537)) (lf 66526426882121) (lf 3539301) (lf 9150566962934502342742)) (node (lf 88859811120685952352403462) (lf 130307766132933) (lf 136351656640566) (lf 1130496975293464602)) (node (lf 1499191) (lf 1728691) (lf 1080962874132135988) (lf 16845094986))) (node (node (node (lf 81000834017446539126980612) (lf 7969786158045244817434) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 57730333745161) (lf 3309863) (lf 1117009263874179136)) (node (node (lf 18143888236565) (lf 101161378562104) (lf 18143888236565) (lf 18143888236565)) (lf 16711950553) (lf 10469572636) (lf 1026943868799320160)) (node (lf 26941055082509) (lf 62129454243913) (lf 1032256) (lf 1103489671851704356)) (node (lf 16711622837) (lf 136905775456441) (lf 837769591081353270) (lf 7010591485112017682440)))) (node (node (node (node (lf 548899) (lf 666609715362562060) (lf 548899) (lf 548899)) (lf 12819316918) (lf 8523735103) (lf 100064014434358)) (node (node (lf 10182981059645553156100) (lf 7969849213937586257956) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 14430150867) (lf 3195205) (lf 136347898544192)) (node (node (lf 10625756950164884652048) (lf 8560262135479863541828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8265136760400524181660) (lf 9150548916650155622428) (lf 137997836664840)) (node (lf 62126769446957) (lf 15906676909) (lf 131955757547606) (lf 138000118693930))) (node (node (node (lf 2483200005) (lf 7231979437793722482700) (lf 2483200005) (lf 2483200005)) (lf 46734412161093) (lf 3178761) (lf 1026922976333267002)) (node (node (lf 1220745) (lf 7231979452087373643814) (lf 1220745) (lf 1220745)) (lf 9003002018649834406036) (lf 3359067) (lf 1080992560946430024)) (node (lf 99517413499043) (lf 6913040483) (lf 117659824472116) (lf 1103500665357533196)) (node (lf 12282388643) (lf 2056437) (lf 16644030584) (lf 1130531062570352702))) (node (node (node (lf 1188959098322862084) (lf 828743699994705940) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12027664485213765386246) (lf 3244315) (lf 1035930177333149754)) (node (node (lf 50029725442067) (lf 7969876242132420296752) (lf 50029725442067) (lf 50029725442067)) (lf 66526963769417) (lf 3359091) (lf 9150593984532266614870)) (node (lf 90067113590792198824411146) (lf 9003074083391570215076) (lf 123157785346106) (lf 137999044821018)) (node (lf 12819292339) (lf 2007253) (lf 1116991671688036404) (lf 1103509466550960216))) (node (node (node (lf 385041) (lf 828747000140202010) (lf 385041) (lf 385041)) (lf 12175328519691862294538) (lf 3244337) (lf 117656200593472)) (node (node (lf 1279039888305635348) (lf 1044936275599638584) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1558297154224275530) (lf 10470015004) (lf 1117019159881777254)) (node (lf 130303739125925) (lf 132506789404901) (lf 15033172040) (lf 1130496976098770982)) (node (lf 105015911211163) (lf 1121531563521802424) (lf 8264979114614571089974) (lf 8560117987306438590472)))) (node (node (node (node (lf 1597573) (lf 693631313126834188) (lf 1597573) (lf 1597573)) (lf 35738356228145) (lf 1040497) (lf 9150566945342316298294)) (node (node (lf 99516339626131) (lf 972867685371691044) (lf 99516339626131) (lf 99516339626131)) (lf 14698602707) (lf 3260743) (lf 1117009263874179144)) (node (lf 1335331) (lf 69825364451415) (lf 1008892086894460956) (lf 137997836861448)) (node (lf 1450156) (lf 69826572574823) (lf 126458467762266) (lf 138000521216048))) (node (node (node (lf 11074084997) (lf 972854491232124940) (lf 11074084997) (lf 11074084997)) (lf 97926090784102505085681668) (lf 3178765) (lf 102263037624378)) (node (node (lf 1515681) (lf 8560118005998136262698) (lf 1515681) (lf 1515681)) (lf 52232775721031) (lf 3539291) (lf 8265105231896812109908)) (node (lf 125905692565637) (lf 15369789603) (lf 136351522422836) (lf 1130488178797658132)) (node (lf 31339638464533) (lf 2023651) (lf 8264961099116549947444) (lf 1103509465208782916))) (node (node (node (lf 1122436) (lf 972858889681436692) (lf 1122436) (lf 1122436)) (lf 57729259987013) (lf 3522845) (lf 119852807815232)) (node (node (lf 85232590957989897477251082) (lf 855785088968278072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 136903762043093) (lf 3449251) (lf 8634112174264247173210)) (node (lf 102266125508770) (lf 61029942616103) (lf 14362001472) (lf 1130507970812559392)) (node (lf 1515577) (lf 7986798647) (lf 8265123228703135580212) (lf 138004279443560))) (node (node (node (lf 3288473613) (lf 792721500045443104) (lf 3288473613) (lf 3288473613)) (lf 14832738501) (lf 3424565) (lf 119855223881792)) (node (node (lf 8117414157133615939724) (lf 1044936276002537528) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1126020867820241050) (lf 819740898383806492) (lf 1130488177992351752)) (node (lf 103915460010125) (lf 131957033582820) (lf 1032264) (lf 137999849930790)) (node (lf 9224218816401005428890) (lf 2056379) (lf 9150422830154240180278) (lf 7969849198544423469064)))) (node (node (node (node (lf 106663500726404) (lf 720652910891106316) (lf 106663500726404) (lf 106663500726404)) (lf 4362592289) (lf 991329) (lf 1035927978309894198)) (node (node (lf 14295408773) (lf 7010591501604692099110) (lf 14295408773) (lf 14295408773)) (lf 48933972254741) (lf 3457357) (lf 1035947767908483144)) (node (lf 11208532131) (lf 12913288357382577635358) (lf 117659287601196) (lf 1130488178260787212)) (node (lf 3691421747) (lf 13503584177088541540398) (lf 15033417824) (lf 138001057923128))) (node (node (node (lf 13221601413) (lf 693635711173345300) (lf 13221601413) (lf 13221601413)) (lf 117111747289221) (lf 3211535) (lf 963872583295090746)) (node (node (lf 1777849) (lf 7231952435987167510576) (lf 1777849) (lf 1777849)) (lf 48934106603593) (lf 3342687) (lf 8634085149367948017748)) (node (lf 1026919682161262724) (lf 1603338648727339076) (lf 116560447045686) (lf 1103500665894404116)) (node (lf 9002857885867424759956) (lf 2056403) (lf 98960878862388) (lf 16442441798))) (node (node (node (lf 614411) (lf 720660607472500762) (lf 614411) (lf 614411)) (lf 57729259986953) (lf 3277089) (lf 8456306752)) (node (node (lf 119857237680274) (lf 7969876246530466807864) (lf 119857237680274) (lf 119857237680274)) (lf 16711885015) (lf 3383707) (lf 1053962168028708954)) (node (lf 128655344099490) (lf 135255434215590) (lf 15435874368) (lf 137999447474208)) (node (lf 66524816023605) (lf 16577781975) (lf 1008905281033994292) (lf 6789095448238279049224))) (node (node (node (lf 1812111379) (lf 7231979448788838760480) (lf 1812111379) (lf 1812111379)) (lf 1974477) (lf 3408183) (lf 1117015860944044096)) (node (node (lf 4228128799) (lf 972881979022819390) (lf 4228128799) (lf 4228128799)) (lf 14832853197) (lf 837755301054070812) (lf 1130496974085505032)) (node (lf 3288719399) (lf 61030076604459) (lf 117661971955796) (lf 137999850258470)) (node (lf 12685058205) (lf 2007277) (lf 963870381587300406) (lf 8560172030501967134728))))) (node (node (node (node (node (lf 548869) (lf 8560262102494514708488) (lf 548869) (lf 548869)) (lf 69823350956087) (lf 1810621) (lf 1053942375476887606)) (node (node (lf 46732801187861) (lf 7969822192339821985828) (lf 46732801187861) (lf 46732801187861)) (lf 5839167571) (lf 3277119) (lf 128651317035072)) (node (node (lf 35736342749213) (lf 972881980499361854) (lf 35736342749213) (lf 35736342749213)) (lf 14832804045) (lf 85770363207708) (lf 1130507969201946632)) (node (lf 4228243495) (lf 16175177957) (lf 14228111444) (lf 138000118399018))) (node (node (node (lf 1409392645) (lf 7969822179145682452492) (lf 1409392645) (lf 1409392645)) (lf 15235326147) (lf 3187075) (lf 963872580610555962)) (node (node (lf 1761463) (lf 828753597209968678) (lf 1761463) (lf 1761463)) (lf 121510599237829) (lf 3539285) (lf 1053968763756265544)) (node (lf 1351717) (lf 15101272225) (lf 12080119860) (lf 1103489670241091596)) (node (lf 12148170915) (lf 811091) (lf 15436071014) (lf 138001460543550))) (node (node (node (lf 319495) (lf 7969714097152671875092) (lf 319495) (lf 319495)) (lf 1026937276495052932) (lf 3195157) (lf 1008908579568877626)) (node (node (lf 14564139145) (lf 855780690921766960) (lf 14564139145) (lf 14564139145)) (lf 53332287332425) (lf 3285391) (lf 981902374967394390)) (node (lf 127005875298467) (lf 128108474179749) (lf 12214845494) (lf 1130507970409906202)) (node (lf 34638441930791) (lf 9224480056518695862450) (lf 1116991671687970868) (lf 138004279394378))) (node (node (node (lf 112711552966797) (lf 7231952423892539605018) (lf 112711552966797) (lf 112711552966797)) (lf 50032947060803) (lf 3195179) (lf 116556688949312)) (node (node (lf 18143888236557) (lf 1044936275599605816) (lf 18143888236557) (lf 18143888236557)) (lf 1117015867454570708) (lf 123155772080156) (lf 1035951068054077536)) (node (lf 97318390292645) (lf 66527500755017) (lf 13690830920) (lf 137999715745828)) (node (lf 136351858475188) (lf 136904835801273) (lf 7822257256844736544822) (lf 7231952413996934955016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7969660049559096819724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564858) (lf 8523604031) (lf 954863185017077814)) (node (node (lf 10537312403) (lf 882795691616272420) (lf 10537312403) (lf 10537312403)) (lf 14698586323) (lf 3162439) (lf 963886874261880904)) (node (node (lf 10625756967207516225552) (lf 118753564753990) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 53332690034775) (lf 9150566931048665137180) (lf 137997836697608)) (node (lf 11215908654132681342992) (lf 15906480301) (lf 136353804124246) (lf 1130507971886301232))) (node (node (node (lf 4630683653) (lf 7969849200743446724620) (lf 4630683653) (lf 4630683653)) (lf 55530505183301) (lf 3211529) (lf 1035930175722225722)) (node (node (lf 1515669) (lf 7969849215037097885734) (lf 1515669) (lf 1515669)) (lf 9002984002601856041108) (lf 3440987) (lf 128651317035080)) (node (lf 125905692565667) (lf 15504023779) (lf 123157382692916) (lf 137998105296908)) (node (lf 12550824099) (lf 2007267) (lf 1116987273641459756) (lf 138001460871230))) (node (node (node (lf 9740205138888510980100) (lf 7969822183543728963604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12027736542807803314182) (lf 3375389) (lf 1053944575842664506)) (node (node (lf 50031738724379) (lf 972874282441424944) (lf 50031738724379) (lf 50031738724379)) (lf 12691792317210438565960) (lf 3391859) (lf 1035945570495938646)) (node (lf 90068884532267569981440010) (lf 9003074085041038983332) (lf 12483280954) (lf 137999044952090)) (node (lf 12819292327) (lf 2007221) (lf 7896161325630509187124) (lf 138004279394398))) (node (node (node (lf 9961448981879765155846) (lf 8560117997202043240474) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 1679437) (lf 3260721) (lf 1008926169741606976)) (node (node (lf 1279038238836817932) (lf 972878680890736696) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1558297154224275482) (lf 810733699129049116) (lf 1117024657439916144)) (node (lf 103915460059277) (lf 136904835916005) (lf 15301640264) (lf 1130500274633703462)) (node (lf 9224227824150620029098) (lf 1121530463204868280) (lf 8412553067204515938358) (lf 828737105609293832)))) (node (node (node (node (lf 1335443) (lf 7969687071156861091852) (lf 1335443) (lf 1335443)) (lf 35738356228129) (lf 1040481) (lf 981884782781349942)) (node (node (lf 12147990677) (lf 972867685774458916) (lf 12147990677) (lf 12147990677)) (lf 14430134467) (lf 3293511) (lf 1053959967663112264)) (node (lf 2617548835) (lf 12913153249393756520478) (lf 9150638988642703196188) (lf 1103509461182251016)) (node (lf 1966257) (lf 62129856897071) (lf 14630764634) (lf 138000521347120))) (node (node (node (lf 13221568645) (lf 8560262104693537964044) (lf 13221568645) (lf 13221568645)) (lf 117111747289283) (lf 3195149) (lf 1116994970222919738)) (node (node (lf 1777825) (lf 7969849217236121141290) (lf 1777825) (lf 1777825)) (lf 135254427492562) (lf 3162463) (lf 8634040113371674230868)) (node (lf 125906229436549) (lf 15504007363) (lf 12080627764) (lf 1130491477332590612)) (node (lf 1387139475112869924) (lf 2023635) (lf 819754096684089396) (lf 138001863524420))) (node (node (node (lf 106507) (lf 8560262109091584475156) (lf 106507) (lf 106507)) (lf 40136939708425) (lf 3178785) (lf 123151745351744)) (node (node (lf 85232590957989897410068490) (lf 7969849224932702535736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14564384981) (lf 3187075) (lf 8855473103149164445786)) (node (lf 128654404575394) (lf 57731273252903) (lf 14630469696) (lf 1103489671583268896)) (node (lf 35737953558581) (lf 16712130791) (lf 9150566944242804670516) (lf 6789032397843495747592))) (node (node (node (lf 2214731785) (lf 7231952427191074488352) (lf 2214731785) (lf 2214731785)) (lf 15906480325) (lf 3506485) (lf 1026943867054456896)) (node (node (lf 8117414155484147122316) (lf 882809985267433534) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 137453652033690) (lf 819740902544556060) (lf 1103469878763061256)) (node (lf 8707709974640019669132) (lf 136355080093924) (lf 116561923440716) (lf 137999849963558)) (node (lf 12685107381) (lf 2056429) (lf 837769594705231926) (lf 8560145008904202862600)))) (node (node (node (node (lf 872488965) (lf 7969714092754625363980) (lf 872488965) (lf 872488965)) (lf 35737953509409) (lf 991297) (lf 1053942376819408950)) (node (node (lf 14295670933) (lf 7231952430489609371686) (lf 14295670933) (lf 14295670933)) (lf 1531272257522516036) (lf 3375445) (lf 1117012562409111624)) (node (lf 11476967587) (lf 1843297) (lf 126455380754476) (lf 1130491476795719692)) (node (lf 3959857203) (lf 1974385) (lf 126459138850916) (lf 1103500668310323256))) (node (node (node (lf 11074183301) (lf 7969687075554907602964) (lf 11074183301) (lf 11074183301)) (lf 125907840311429) (lf 3244303) (lf 8486484160886587736122)) (node (node (lf 12416360585) (lf 828759093157494832) (lf 12416360585) (lf 12416360585)) (lf 66526426882133) (lf 3514795) (lf 9150593983432754987092)) (node (lf 1026919682631049348) (lf 1603336999258325028) (lf 117659958689846) (lf 137998642298900)) (node (lf 9002839869819446395028) (lf 2056371) (lf 954862082686713908) (lf 16845094982))) (node (node (node (lf 1155085) (lf 7969714100451206758426) (lf 1155085) (lf 1155085)) (lf 57730333745221) (lf 3195173) (lf 1008918473160097856)) (node (node (lf 119859250954395) (lf 882806688343162936) (lf 119859250954395) (lf 119859250954395)) (lf 136904298930389) (lf 1053962166686400519) (lf 1080983765792981082)) (node (lf 1417261) (lf 1908841) (lf 15704342592) (lf 137999447605280)) (node (lf 12416639157) (lf 16577781943) (lf 1026919679543509044) (lf 6789122469836043321352))) (node (node (node (lf 1220755) (lf 855771894828744736) (lf 1220755) (lf 1220755)) (lf 1974497) (lf 3359035) (lf 123153758814272)) (node (node (lf 6375612447) (lf 1044939574134489150) (lf 6375612447) (lf 6375612447)) (lf 14832853149) (lf 85766739329052) (lf 1103478674856214536)) (node (lf 4228259887) (lf 137454793089250) (lf 123159530176596) (lf 1130500274902138922)) (node (lf 12684992669) (lf 2007261) (lf 981884780365217846) (lf 972852292208869384))))) (node (node (node (node (node (lf 286739) (lf 6789068428839538032652) (lf 286739) (lf 286739)) (lf 69823216705591) (lf 1126034063100707004) (lf 1116992771199598646)) (node (node (lf 10182836931262867980292) (lf 828752498772082724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6107603027) (lf 3350935) (lf 1117024657037197376)) (node (node (lf 53330676293661) (lf 972885277557702724) (lf 53330676293661) (lf 53330676293661)) (lf 14832803997) (lf 1116978477548503068) (lf 1103489669972656136)) (node (lf 7449468967) (lf 16175177901) (lf 123159664394326) (lf 1130522265135022122))) (node (node (node (lf 2483134469) (lf 8560117989505461846028) (lf 2483134469) (lf 2483134469)) (lf 124258908405955) (lf 3195139) (lf 981886979388473402)) (node (node (lf 14362787986) (lf 8560118003799113007142) (lf 14362787986) (lf 14362787986)) (lf 121510330671253) (lf 3178841) (lf 1080990361923141704)) (node (lf 55528894341157) (lf 123709823844512) (lf 12080185396) (lf 134699570216972)) (node (lf 12148170899) (lf 1666396739890462770) (lf 15704506474) (lf 138001460576318))) (node (node (node (lf 581639) (lf 6789149498030877360148) (lf 581639) (lf 581639)) (lf 1026937276964839556) (lf 3227925) (lf 1026922978078392378)) (node (node (lf 972878685320413320) (lf 7969849220534656024624) (lf 972878685320413320) (lf 972878685320413320)) (lf 66526963769429) (lf 3309935) (lf 8634085150467459645526)) (node (lf 15436406946) (lf 9003074085041039229124) (lf 12482773050) (lf 137999044624410)) (node (lf 11437512784544570728498) (lf 2040053) (lf 98964502741044) (lf 16845226058))) (node (node (node (lf 94568470126724) (lf 828746998529589274) (lf 94568470126724) (lf 94568470126724)) (lf 58829979623499) (lf 3178801) (lf 1008923970718318656)) (node (node (lf 15944730714125) (lf 101162452303928) (lf 15944730714125) (lf 15944730714125)) (lf 1794139) (lf 125354795368476) (lf 1080987064327864416)) (node (lf 97318390292621) (lf 62129454227529) (lf 14227767368) (lf 1103500666968145956)) (node (lf 34638576050203) (lf 1121531563521933528) (lf 7896044233139708969014) (lf 828737102924939272)))) (node (node (node (node (lf 1204357) (lf 6789095450437302304780) (lf 1204357) (lf 1204357)) (lf 1564854) (lf 69826438225983) (lf 8265105215404137693238)) (node (node (lf 12147925139) (lf 7969876235535350530084) (lf 12147925139) (lf 12147925139)) (lf 14295916739) (lf 3211591) (lf 1008922871206674504)) (node (node (lf 15100813469) (lf 1044953867785797702) (lf 15100813469) (lf 15100813469)) (lf 69825498701915) (lf 981870489130188828) (lf 1103500665089097736)) (node (lf 11216124826914795126800) (lf 62129856929895) (lf 14362329174) (lf 138000521019440))) (node (node (node (lf 9463472261) (lf 882782497476739084) (lf 9463472261) (lf 9463472261)) (lf 55531042054213) (lf 3227913) (lf 1053944574500143162)) (node (node (lf 1777813) (lf 972868784883286054) (lf 1777813) (lf 1777813)) (lf 9003002018649834291348) (lf 3473755) (lf 131949851967560)) (node (lf 125906229436579) (lf 15772459235) (lf 125356405981236) (lf 1103509461450686476)) (node (lf 12550824083) (lf 2007251) (lf 7822239241346715402292) (lf 134703328313412))) (node (node (node (lf 9740205138888510980100) (lf 8560117993903508357140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12027736550504384708614) (lf 3440925) (lf 116553870278720)) (node (node (lf 85231410240267290920763402) (lf 8560262124484747264048) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12691900407449987498056) (lf 3506547) (lf 1117010363788755030)) (node (lf 129205167038635) (lf 1892455) (lf 589888) (lf 1130496975696117792)) (node (lf 16577454263) (lf 2023543) (lf 8265096207105371308084) (lf 16845226078))) (node (node (node (lf 1140957193) (lf 7969849208440028119066) (lf 1140957193) (lf 1140957193)) (lf 42336231399437) (lf 3375413) (lf 1053962166686400576)) (node (node (lf 88521223348365) (lf 8560262128882793775160) (lf 88521223348365) (lf 88521223348365)) (lf 1558295504352788506) (lf 8264952078723155656732) (lf 1130480481410842632)) (node (lf 103915728511141) (lf 136905372803303) (lf 15435874376) (lf 1130504672680280102)) (node (lf 9224227824150620029082) (lf 2056427) (lf 8486340043499488362550) (lf 7231979435594699227144)))) (node (node (node (node (lf 1597587) (lf 6789122472035066576908) (lf 1597587) (lf 1597587)) (lf 35738356162593) (lf 1040449) (lf 1008906380545622070)) (node (node (lf 14295474325) (lf 6789167522324991524902) (lf 14295474325) (lf 14295474325)) (lf 14430134419) (lf 3162443) (lf 1117010363385823304)) (node (lf 2885984291) (lf 12913288357932669026334) (lf 1116978477951549468) (lf 137997836992520)) (node (lf 16107577516) (lf 69826438324327) (lf 126458870415456) (lf 1103489673193881656))) (node (node (node (lf 10000375941) (lf 6789095454835348815892) (lf 10000375941) (lf 10000375941)) (lf 125907840311491) (lf 3244301) (lf 102263037689914)) (node (node (lf 1515657) (lf 972870983906574378) (lf 1515657) (lf 1515657)) (lf 1777753) (lf 3277151) (lf 8855401042256591503444)) (node (lf 1026919682631049378) (lf 15504007331) (lf 102266795671606) (lf 1103483073708097556)) (node (lf 1387139475112869908) (lf 2023603) (lf 837768491032854580) (lf 16844931142))) (node (node (node (lf 221195) (lf 6789122479731647971354) (lf 221195) (lf 221195)) (lf 57730333745223) (lf 3211553) (lf 131948912115776)) (node (node (lf 102814874558611) (lf 8560145035292481929272) (lf 102814874558611) (lf 102814874558611)) (lf 136904298930391) (lf 3219847) (lf 1035947769519194202)) (node (lf 128655344107691) (lf 61029808136231) (lf 15033172032) (lf 137999447310368)) (node (lf 66524279136309) (lf 16712130775) (lf 8412724202890844700724) (lf 7231754255613330292744))) (node (node (node (lf 3288473609) (lf 828750297064472608) (lf 3288473609) (lf 3288473609)) (lf 13758931085) (lf 3522869) (lf 1035951066443415616)) (node (node (lf 8117414157133615890572) (lf 7969876249829001691198) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15101305051) (lf 837755296893321244) (lf 1130491476527284232)) (node (lf 8707709976289488437388) (lf 136355549880550) (lf 125358016593996) (lf 137999850127398)) (node (lf 12685107373) (lf 2056413) (lf 100060390490166) (lf 882780298453483528)))) (node (node (node (node (lf 1409359877) (lf 6789149493632830849036) (lf 1409359877) (lf 1409359877)) (lf 4765294659) (lf 925793) (lf 1116992771602710582)) (node (node (lf 99516339626117) (lf 828753595599355942) (lf 99516339626117) (lf 99516339626117)) (lf 1531272257522515988) (lf 3424597) (lf 119855223881800)) (node (lf 15235063971) (lf 53332690018337) (lf 136350985551916) (lf 1130494775330652172)) (node (lf 3959873587) (lf 7584210993) (lf 136354743648356) (lf 138001058086968))) (node (node (node (lf 13221666949) (lf 6789122476433113088020) (lf 13221666949) (lf 13221666949)) (lf 1026937276964839618) (lf 3260687) (lf 8634058113476532584506)) (node (node (lf 14563844233) (lf 7969822198936891752496) (lf 14563844233) (lf 14563844233)) (lf 53332287348809) (lf 3375461) (lf 1008922873220038740)) (node (lf 10846928735012479320070) (lf 128108474425541) (lf 123157516910646) (lf 1130491477735243802)) (node (lf 9002857884217955877012) (lf 1859795) (lf 981883680853590068) (lf 134705744511046))) (node (node (node (lf 80999653353768227677749252) (lf 7969732114849716273178) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 48933166948361) (lf 3162407) (lf 963886874261880896)) (node (node (lf 119859250946194) (lf 8560172056890246201400) (lf 119859250946194) (lf 119859250946194)) (lf 15101272277) (lf 94568469331996) (lf 1117012562812010586)) (node (lf 26941055131685) (lf 66527500755045) (lf 16107044928) (lf 1130494776941264932)) (node (lf 136901614297269) (lf 16577650871) (lf 1116991672091082804) (lf 6789149491433807593480))) (node (node (node (lf 1269907) (lf 8560262115688654241824) (lf 1269907) (lf 1269907)) (lf 16175079629) (lf 3440955) (lf 125352782102592)) (node (node (lf 4228112411) (lf 972881979022852158) (lf 4228112411) (lf 4228112411)) (lf 15101305045) (lf 981870486714056732) (lf 1130500272620437512)) (node (lf 7449485359) (lf 1126029664987136170) (lf 125358553464916) (lf 1130504672948715562)) (node (lf 1564735) (lf 2007229) (lf 1008906378532094006) (lf 1044909887320539144))))) (node (node (node (node (node (lf 548883) (lf 7010429357724455305228) (lf 548883) (lf 548883)) (lf 96114251527134608856825886) (lf 8523735135) (lf 100064014368822)) (node (node (lf 10182981046450943836164) (lf 7231979450987862016036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6107619411) (lf 3547567) (lf 131949851967552)) (node (node (lf 10625612834976808796176) (lf 1044942872669372484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14832738461) (lf 9150503880653881835548) (lf 134699301781512)) (node (lf 7449600047) (lf 15906676941) (lf 125358687682646) (lf 138000118562858))) (node (node (node (lf 4630618117) (lf 828739304632549388) (lf 4630618117) (lf 4630618117)) (lf 1613893) (lf 3318163) (lf 1008908577555349562)) (node (node (lf 1319061) (lf 828753598283710502) (lf 1319061) (lf 1319061)) (lf 9003002018649834406084) (lf 3277145) (lf 126452293746760)) (node (lf 10773132750418740527108) (lf 1859683) (lf 116560312827956) (lf 137998105133068)) (node (lf 12550856883) (lf 2023669) (lf 16107159664) (lf 138001460740158))) (node (node (node (lf 1122313) (lf 7231952420594004721684) (lf 1122313) (lf 1122313)) (lf 56630687899719) (lf 3195163) (lf 8634112156672061128762)) (node (node (lf 1269787) (lf 882802288686039088) (lf 1269787) (lf 1269787)) (lf 66526426865737) (lf 3482023) (lf 8855446079352376918102)) (node (lf 126456052375714) (lf 9003074085041039229092) (lf 119859250413626) (lf 137999044657178)) (node (lf 12416639143) (lf 2007269) (lf 963869282075738164) (lf 134704670687320))) (node (node (node (lf 112160656171140) (lf 7969822186842263846938) (lf 112160656171140) (lf 112160656171140)) (lf 12175256454401242972170) (lf 3211569) (lf 1035945568885194816)) (node (node (lf 18143888187405) (lf 972878680487968824) (lf 18143888187405) (lf 18143888187405)) (lf 52232909840411) (lf 136349911810076) (lf 1117015861346893920)) (node (lf 95119232770189) (lf 66527500738633) (lf 14362001480) (lf 137999716040740)) (node (lf 1414164371814629402) (lf 1121531563521933496) (lf 8043618185729653817398) (lf 7969822176946659196936)))) (node (node (node (node (lf 1335429) (lf 7010456379322219577356) (lf 1335429) (lf 1335429)) (lf 12819316918) (lf 1040505) (lf 963870384271835190)) (node (node (lf 14295408787) (lf 972867685371658276) (lf 14295408787) (lf 14295408787)) (lf 14295916691) (lf 3227975) (lf 1053958868151468104)) (node (lf 15033704604) (lf 69825498701911) (lf 9150593952646429409308) (lf 134699301978120)) (node (lf 11216124835161333678096) (lf 69826572574827) (lf 123159932829786) (lf 138000521052208))) (node (node (node (lf 10000343173) (lf 7969876222341210996748) (lf 10000343173) (lf 10000343173)) (lf 55531042086981) (lf 3260681) (lf 1116994970222854202)) (node (node (lf 1319049) (lf 7010591503803715354666) (lf 1319049) (lf 1319049)) (lf 1761367) (lf 3490139) (lf 136347898544200)) (node (lf 125906229502117) (lf 15369789635) (lf 126455917625396) (lf 137998105427980)) (node (lf 1482805) (lf 2056439) (lf 8043600170231632674868) (lf 1103500669115629636))) (node (node (node (lf 1188989884648439812) (lf 7969849205141493235732) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 48933166964805) (lf 3490077) (lf 117653516124224)) (node (node (lf 85232590831888008332066826) (lf 7231979461982978293816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 123709622509781) (lf 3252619) (lf 9150593986731289870426)) (node (lf 129205167022243) (lf 61029942616135) (lf 14227767360) (lf 1103483074513403936)) (node (lf 9076653869361651925158) (lf 7986798679) (lf 9150539922645040398388) (lf 134705744560232))) (node (node (node (lf 2214731789) (lf 6789149504627947126816) (lf 2214731789) (lf 2214731789)) (lf 182524098199620) (lf 3391797) (lf 1117012562409111616)) (node (node (lf 8117414157133615939732) (lf 1044936275599802424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 137453719216338) (lf 6863008536317934354460) (lf 1103463281693196296)) (node (lf 103915728511117) (lf 136905372803301) (lf 16643981384) (lf 1130507971215212582)) (node (lf 9224227824150619963546) (lf 2056411) (lf 8633913996089433210934) (lf 855758700689211400)))) (node (node (node (node (lf 1597603) (lf 7010483400919983849484) (lf 1597603) (lf 1597603)) (lf 4362592305) (lf 991345) (lf 1026920779055136822)) (node (node (lf 12147925125) (lf 6789194543922755797030) (lf 12147925125) (lf 12147925125)) (lf 1744981) (lf 3195211) (lf 117656200593480)) (node (lf 2886000675) (lf 12913288357932668993566) (lf 116559775957036) (lf 1130484879725854732)) (node (lf 1466419) (lf 61030076833839) (lf 136354475212896) (lf 134702523007032))) (node (node (node (lf 11074117765) (lf 7010456383720266088468) (lf 11074117765) (lf 11074117765)) (lf 125908377247941) (lf 3162383) (lf 954865384040333370)) (node (node (lf 1777801) (lf 972870984309342250) (lf 1777801) (lf 1777801)) (lf 53332287348821) (lf 3318163) (lf 9150548947436481200212)) (node (lf 1026915284114751620) (lf 15772442787) (lf 12214337590) (lf 1130504671472320532)) (node (lf 9002857885867424759972) (lf 2056419) (lf 8264979113515059462196) (lf 134704670638150))) (node (node (node (lf 352267) (lf 7010483408616565243930) (lf 352267) (lf 352267)) (lf 48933166964745) (lf 3244321) (lf 136347495497792)) (node (node (lf 102265051635858) (lf 882806686732550200) (lf 102265051635858) (lf 102265051635858)) (lf 15101272279) (lf 3416479) (lf 8855491117547673960538)) (node (lf 1053944578930204834) (lf 135255501365474) (lf 15301640256) (lf 1103500666699710496)) (node (lf 66524816023607) (lf 16712130743) (lf 8855446060660679245876) (lf 6789068426640514777096))) (node (node (node (lf 3288604689) (lf 8560118000500578123808) (lf 3288604689) (lf 3288604689)) (lf 1062970472097415308) (lf 3359031) (lf 1080987063388209216)) (node (node (lf 2214846491) (lf 882809987951788094) (lf 2214846491) (lf 2214846491)) (lf 14832853205) (lf 8043618171436002656284) (lf 1130494775062216712)) (node (lf 3288719403) (lf 136355549880548) (lf 13691240524) (lf 1103509463195516966)) (node (lf 12685058221) (lf 2056381) (lf 954863182198341686) (lf 7969876220142187741192)))) (node (node (node (node (lf 2483101701) (lf 7231952416195958210572) (lf 2483101701) (lf 2483101701)) (lf 5033746499) (lf 925761) (lf 102259413745722)) (node (node (lf 7822230220957683957892) (lf 828753595867791398) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531270608053633044) (lf 3473749) (lf 1053965465221333064)) (node (lf 11476983971) (lf 6510338081) (lf 11543756844) (lf 1103483073171226636)) (node (lf 12282405043) (lf 16175145137) (lf 15301853284) (lf 1103509464403476536))) (node (node (node (lf 13221798021) (lf 7010483405318030360596) (lf 13221798021) (lf 13221798021)) (lf 954875284410613892) (lf 3293455) (lf 981886981804605498)) (node (node (lf 12416458889) (lf 828759095841849392) (lf 12416458889) (lf 12416458889)) (lf 66526963769431) (lf 3457381) (lf 1117009264277127252)) (node (lf 10847144907794593103878) (lf 125909316706469) (lf 126456051843126) (lf 1130494776270176282)) (node (lf 9002857885867424645268) (lf 1859763) (lf 1008905279020466228) (lf 16845226054))) (node (node (node (lf 81000833945388945089052676) (lf 6789149501329412243482) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 57729259970569) (lf 3227943) (lf 1008922871206674496)) (node (node (lf 1286173) (lf 972878680487936056) (lf 1286173) (lf 1286173)) (lf 16711885013) (lf 98966515908636) (lf 8486529217773582450784)) (node (lf 26941055131661) (lf 57731273498697) (lf 16643981376) (lf 1103483074781839396)) (node (lf 16711622839) (lf 2039929) (lf 837769590544482358) (lf 6789194527430081380360))) (node (node (node (lf 1728659) (lf 6789149506826970382372) (lf 1728659) (lf 1728659)) (lf 16107962572) (lf 3506491) (lf 1117019159478976576)) (node (node (lf 6375596059) (lf 972881979425620030) (lf 6375596059) (lf 6375596059)) (lf 15101305037) (lf 1008892084880932892) (lf 1103483072902791176)) (node (lf 4228243499) (lf 15906726117) (lf 126458065109076) (lf 1130507971483648042)) (node (lf 35738356244535) (lf 1941725) (lf 1026920777310011446) (lf 972852292208902152))))))
set_option maxRecDepth 524288 in
private def p13116 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd642c84141822e1e3408b878b01fa01540208793030e01ac21c84d5092e002c36d811f0ef6050438d413d80aa0104035843b099e117c005892b027a07042f346db875e0edc1ac83ef0f161dac3c987910daf10341aa86d48da70fbc1f686db0dae0e5436941418f16072c3c94117822e24cc247411787e2082c08b8141023e1c76005840b8f021efc3d187bb03970fbc1f881e5081a18fa08bc14107e2072c0a0811f00aa010408b817f00d610e426a84970282047c38d41178282047c0058055008205fc035843909aa125c08b877f062b10fc34e87a4822f0154020806b00160fbc1f8840b087a130c25a800b07de0c5408b471b801601543e687870f821a7610f8952891f03f407f87a682830fc410581410f4e03fc0a0876f0016015402083ef076e0ebc1f687a50f460d644ae843f043e0d5403586d10daa10ec1c784cf0da6123c1cf824b04b21ea2323c0e30a1905064ae848301fa0154020806b087a130c25a800b07de0edc1d7835902821dd43bc840d0c8e1b54123869c828303f402a804100d610ec267845f00160fbc1f683f10e360d5431d86d503ca081420687871286050238dc0fd00aa0104035800b07de0fc43e6811708170794205863e8c97135424b4647881a0c62241c00b07de1eec3df8425881a164a1cec769129e1c72131c721129e1dfa0c1c789129e1cba0a5c43709a610a402083ed07e2056408d89570eb9045e21b84d3085225644a5401f82f6060c3b5400b803e1f341db83af07da0fc43e0800b00ea01b43c8872b12661e9c4a7878706f207943dd874306ae1f2c1a7864681931dd43e683b7075e0fb41f887bb06b20d54323400b803e1f041f8800b04161e9a005c01f0f9a002c08f864b0f0d002e00f87cd00aa03f4020818700d610e426a84630eea002c3c3837903ca045c0a5400b803e1f3402a80fd0082061c035800b0f220e740c3806b086e134c4b2400b88721354212843709a610c400f805500820fb41f8894f02aa0564395815b0222006c103805d04c60324005443f92661eaa10bc0410f7e25843d942078036018200fc2e70f8a007c3c1818101fe0154020820700d601d43c789330f4a079420681930f6a0fc41cf87470f860d3c324420785ce007c3c183f10e3610fc25b84c5087a130c24187c5030203fc0f2840d040e085c3da87c503260e6c1cf8399069e1f0a36cc7c5076e0ebc1f886d8803f0b9c00f807500da1e3c4a787268db30d6436c8648842f085c3c7401f85ce1f1407f805500820fb41f8811f02b21dcc08d81850ec601ac00f893492cb119410b818e8e37082c3d24407880e1e9218ac40d062a10843384441888201aa325c1e507da0fc4325417f82fe1dfc0c087aa8ab7156c38d874a92c71c9c39782e712a70de4134450d87de1034173850c82ff05fc4a949618042094c025464b86f21024325495f886e01aa4aac95502f61dfa49ac935086d25764ae8185030e1dba4aec77903061eaa4a0c3ef0efe1e0c20682e70da924be1aa894089af24bc09f440786f2101a265c4d709960e9229ac2010a69179e1f783f10bce07fc101863e92b70fbc1f885fb0ce2081431249598082255e00f804892971e244a5876692ab05fc0bb878a92a7061c3c445e787de0fc430982010bcd25461cf87ca8bdf17bc316494b8236252a4a7c3ed07e205940aa494d887201aa4a5c3ed07e2058c0ab49498df2041a4a3c42d0869244e02b81488e8f0edc1d78356823f0fb41f8811e8e870e7c0c944af840212ba08fc11f02b116961d783b901660aca2adc3ed0ab6169239ec43f00d51a0e09d87428ab710542ad461b833606d2301c19b03cd17be1f683f10c0617bc489460387da180c0ff82050d05180e1f6861b0402180a2f7c2030bdd1cce0cd81b28e63067410281e68e371d041bc87468e33244437847178e361cc438b80e10e311cc607380e30e611c6e399873d01ca1c6a257c19b095d24a6267845e8df3115c216c4cf085912be0d984af03cd11ee26c847a8db31dcc1aa87b488671354219446192520632093c3a5024e12f2203c4070db100de01b806488bb02bc37c442780e205840c64423805a0192001c45d08c2108c21384290926000a026c43b00d5000e001804c928b133c2474943822205624a0c117027d00c60188050927f10cc49ec4d508cd000e001824a924f015402b8740841f012403589270851072e0e5820e9247072c491493b89aa111a245c4d3091524e62298108926f00b40284935884610a4024493387e2082a221c45503631354221412789b21322014c1b10052049a498c42708c124be230806b084e10fa09dc3f107de037209ac135001e04ea496c0a30411037603e80dc9257062c494c06b08ca249e2698436875301441f983b7075200c40198348924b00cc028492387e20822257c4af08f524861e482d107d1247e06580e888df135c237491d8796067c0dc447789b211da268c3c5034207840dc44af89b211b214ec28505391276268849c88ff12bc25d847e89531364254491b878a0db41f2444d889a11c6268847092330ae4141829a9193003400a823e905f20bc0b088c883e30fc40fa81f0922f0fc40f8491583e606840db44b389a612ca2d5c5ab03ea18ba1f5c3c507d5244e1f683f10c9504a604681290031244638582e70e21243e099812d00310a3e146828f0031) (ReplayFast.packedGroup 6 0x1140014129812e04a2103c053040d013e020804e80970104025406180a60182067c055019d092e022824a80bb014c02e4249808a092209fc0450499010e021813e84cf0164133405f80a6017a134c05904d10ea62678444874b134c4af439d89a612521bec48709010dee243847486f3121c2284359897612821a5c4bb089d0d262638498868f131c25f42a789b20a9a1a2c48509710c5625b84c485e7130c25a42f18986129a177c4c308b10ab626a84888557135422d42a9899a0e92153c4c9074901260398041009101ae07b806a84c70f54490421783e613420f7c3c7068d06ee1e581ba837b0f2c0de41ed87e207b20f5c3c507c9072e1e482a883870fb41be41bf87de0bc20dcc3ef05dd06de1e38344831f0f1c1a5417f878e0d220abc3c9055905561e482aa82970f24153414987da0dea0a0c3cb037104ee1e581be823f0f2c0db4119878a0f9a088c3c507d1041e1f881ee81e30fc40f540d387de0bca068c3d3123503361e58914800b0014380404992920122035c05500f20384066402d870e1012009c93d08c5002e09d800b023e156c01680f1002500b600980af005a07941f783f10a8e0014488402d8026002c08f800508b9007e08c81368027002c08f8927000a0fbc1f6848f00261c0c3d2877f0ea21e9c173843f02fe0de426d87a30d3a125c26a843900d601bc49b87208027002c08f800507e2004c38587550f821e0c0f287c5081a18c410980b50f31004e005811f003e004c3e68787038e0342009c11f0026007e01687590f0e1e740f28213003d00b6173802d03ca072c00f875b04261e82016c3ef0f121d343be840d042619c2009c2e702a9002e0058013000a1bc4016855a8027004c06980f1800a02bc38140d38026002c002870301a600b61fb83f307da0fc40188051001e00b40ba815681a71e943d382e7087e1d4407b80550f1601dc3b7804302f201ac21c84d5092e1dfc34e87a281a30fb41f881e501a1004e009800b000a0eec1d780f10e161e3c3e287c1081a02fc0e7879901a6084430340f18026002c00283bb075e041c0c781110e221dd405f81cf0f3a08440e180f082230b9c0588110820f001438a81410f99007e1f783ed07e2189431682e706f21f32009c00b003e004c3b9878f0eaa010c10a80770f821d543e280fd00aa0fbc1f8840d00d619c431884370196134c22981068027002c009814a81e310243034013802624dc00283ef0e2a1bd438c8711042a1034338401387ee0fd4078801302920fdc1fa80f100261d6c3ac82e70a1a044405d87168293085410b81490e56038c2048502842f0fbc3e6872f05ce038c27e4013800a1c5437a80130e21052e002814b0df907062098502831f001437e81410f21060e21e806a82971e440a4c2e7016a04420a0c2e7017e04461dd83af039e052a068c3790bdd004e32386ec80170344002870300160fc41f6801302b103461f8800b07da056400983af076e0d6400283ef0dee1c5438487190dae1c42009c01307760ebc1dc80b5039e029405b82b2819313bc10184f48017156c0058111076e0ebc1ac814101921e943e087c503ca103436c40c981a21e9c3e681e506f20322068c3af076e0d64173840b029203441bc843e82930fbc1f881e5039618ec3bc83530fa105061cf83a906e1044600283ef07da0fc4381870b0e2a07941bc87190c79002e3a08789076e0ebc3c0800b0f0e0d644a040d38ee6070c3cc40059266001434180d3027600143a240d38222047c09d80d2822f0854083411182760ebc1db8359000a1d2c39f8355000a1d2420685a281a700142ad400b8f120d543b44007891610a2002c933000a002c1f783ed000e10fc20387a681a31dbc21f83ef076e0ebc1f683590f460d54368400787e20fbc0058007000b002c002807507de03443c58793084a1e42068c00b000a01b4039818304c6034408f874d0f0e1034205878707de169405986c305621e12068c00500da0e740c1800b07de0edc1d783ed06b2120c1aa86d10daa03441c7840d04b2254436940d187de1a62003c1e50a8d0016499800b0222047c205818f091e01540208141022e044408f895500d610e426a849700160c540c7848f00aa01040a081170222047c4aa806b0872135424b8463088e002c0f280d301a2001c002807901be05240ad815f02ba0fc41f7800b03ca18fc02a871b12c61034032873b00761d9a0c7c48f00aa01040a081170222047c4aa806b086e134c232800b0f1207043bf895507de0fb43be82110cda19c41c7818e8383044408f877f001605560e3814b8bce256a09ec0410091044608887a302221dc4247895d027a044438e413d82820fb41f8813c8223123c02a804112ba01ac21d84cf08be10e426a8463088e10dc2698429028204440a581e50ede24bc21f414b875e0edc1ac800b00aa0fbc1f683f10c7a18fc06980d10c76001403c80df072a052439d821702b6057c01e80650e5d04461d783b706b2257424781410016015402083ef07da0fc40a5876f0efe10fc1aa86d109ae1b54088838f02ae056c230414b891e0154020895d00d605540a5876882ab0ebc1db8359091e0154020895d00d610e426a849702820fb41f881c1027b056409e815483831e2438d8355128104f6088815b0279050608b800b02821e34491876b0f260fbc1db83af06aa)) (q (ReplayFast.packedGroup 6 0x17c610182010be11976183842486770f5c19d42fb85f606e2326c5330ce615822e7c19b033217a22b1c5630aa9148629086650a6114862e785208a47148c1ef81d5057d0b0632682c10cb9177620a85dc8cab1ab420a86548da71abc20a86568da320bc44644dd882a153a1e1c4150aa50cce1ec83c30666137200bc017026d184633781d30c211b2625486908d170f4c34546b186f60a7a2edc4150b3112b60c182f3062512ae1e985da812b025416f81ca853708b414d8690893b074c2aa448d879e0a0c15441b18362123214dc4ab093a0a6a0e6c1cd09590da61c183688d430e0c0c74691850a0baa241c3c70656120a291c1d90bed148629081d70a450b2632f82c90c991a362e786658a82074c2af45cf83b2075429b45ad83b2153a2b1c1d90b2d0afe2e785bb03ae16b20d6c6650ac60afc0d641ab835603c2332c68d0cca1a42346c6b10d760b0434646918d420ae436441ad8d6e0af434841ab835606b400c444388860422361c3b3054207aa090c2890241019601a8064887f0e1421f412185a2048219ac3db066a0f0a35ec311061a1b220a9c153122d1ace0ec85608a1f1084287466588360aec33246a98d5e104c35046a783b2155a1d5c3a707560d5a352c2e101a1111e29184150a6508ee0c781ef0476111a351c2d907aa07aa288c1df08b912661ea8498838314440e084fe8a231054210851089770d2c25d468b86da04622edc36d0677077c08c41b3824a0ca40cc81d303660cea2eac5db08261752336c0830d16106c336469d8d2a16a434cc4150abd1a5620d840f0ac11a2e28a84150a010da6195836903dd10fe1f8843e86c70d8c2cd46878ad210842a645918d0e10542c846878cc6106c35f46838d061a1620c841b081e19ea341c683082a108437346838d12104c33c450d8d06106c28646838bba10542e1412187aa0aca08dc121023607ba1dec3bd07620aca33bc07d01b10dae1b5832b07a60d5a339c1d30a850e3e1c783950d490afe15f82c90d150a5614a83c28cdb103c2814647874e101231fc3c5082d18f631e841508421b8231ec67d082619ca2ecc5470ae715cc20a85d88c7718ec20a84210d7918ee32f84130cc5179e31d841f0842179a31dc63b0826104433b463b8d0e107433d462d8ae6176420a85be8c4b08b448c45d7883e10842eb45c18b7e10742e0439187221aa2303c2c3056e1a4a2f7c643082a189a2f3c6e5082a19da082c10501d1169615e86b28b23103c33045738842104c2e2456385860b1415b86948a8f170c286c40f0b890d26037834887e701bc1f944ef80e60422233c0250a19118623384ee87bb0f241ee444b821a118202fc02300bd081e036820680930684024437f86fe112a23ac09308e901260f980f08007007402440018002000a253c4a710d912562a3849510b5156e1c886a7071a1aaa1c8c391071e1a8a272c22f045a158a126c01b0499137e08d813689bb0cd400c424d80da093209ec07302790aae26e84e5024a137a014c0290556062a14dc28505350fce01183f28a8f039c0708812889308b415c890484bf097c3d6405f81ce01bc02f4087810e0ea422443f381ce0fca286c16100c113f627e87e504ba235a27ec257049e1f8a12dc25504b61fd2277c4ef120a098448344ef84ba097c486446784a6096412b890885570aac23344db8ffa093c3fc44d98036083a21bc25711c5099e133885901ca2062133c0e701c22042004c21f04cd00060048001086d135e1c484048873087421c44d587ae0442269c1f3080913460b18190899f0e240c740038006010a0f6c1f503d9133610e824f0491061608981850085132613e824087bb0a241ee83c288eb076c23a44c18fba226c129889c836706cc2604173871204bc0b944c785be0442262c2d50941130e170811085530aa41ac829a897f20f441a80e3100912ee08080e8897306640da44b785fa0b3c22844b5877e06f2174c26505d10dee1bd84a289330dbc0f54347868e0ce224bc4970931129e42780e51055125e24b883f01ca205a24cc49910ad12861ea8110893320dc073880e892f03840718806892b039440d448f87aa0b6408844899096219c0728822890f15f42b9822b0ac90e9602c83a4832b0e7c0ca448582c6054608d8150882f105c2428411082a1a12242c6eb083e1a2220bc417081e106c34343bb80560eea241c3db0785004e0bb818b0026244a240c07d014911d60cf81f9028107761eb81dd022111960f0814088c70b841f5446185c20c04192445f85fa052a22ec3d706de046222dc291037d0916145814a847b08f4008824488b307ac1d881ee83670dec0d9445585120552229c3bd03de06dc01f8221047d114614481ca889f067c0dd444b865a0522223c33100311116198832f003110fe0fa840481d7020c075443d88f6112a21dc11b02a50bb614282ec807300e403344398042094c21bc24b0867001c025442d80fa035a212c38b04ed0d2602e83490211012610a80f90091103617a81b887db0dfc1f6440b877208fa204c19f023d070e1c081c2880f00bc02843f580f602921f9c10900be0d26219845484df0ee412141cd869209ba0e4c1cd03920f0a1f6c32d03850fa600d813c87cf0f1420243e5874a24e21ddc299010d093602e824d086906360c6841f03150ee6111822107850936216813c8007) (ReplayFast.packedGroup 6 0xabc05180a7016202bc250802911ce1ffc45a8891042201d4009402982f603f4308804100ea01544758851116e224c10881150051015602a82e70959015e47f88fd116603fc173831305e6015c05787f080a70b5c2018325018e056c029882b014e02bc253824d0fe1014e16b8403064a031c22d81fb03ee07d40ad818b09e212840518053014e02bc30880e511d61224173845f09ed03960ea82e7049a0394428461190021f9c17381d480a70b5c0bd80fd08060c9405780530ffd13c616b8403049702c4192418b816212842118822821701dc0c5824b0215117e3088503040a13c21f4c06d07d10a26144845e80c301bc030462983fe0572308c20103fe13ca2ffc1d1091d17ae32d82290ca5174e27d82c309fd116e0fa81fb0806116a266c1d10941116e216845a86cf17ac2ff41778402180a04cc6990db9023e04780990031038e07b80e280af015c0bb401b80da006a19ac2b10999033e07080ce81db03b401a42cf85120b3a0d4c1a906690d8e1b3836283ab075430885d281c701bc07142e985a2098e17482628c4b1b040524347868e189224fc07f07ea072a1a3c347093d03a604180e889b31b74065851480a7014c020806d09b118660ed81a3012e247230bc36f0bf30e0c0f7457583c2123a1a0c34106e1139608f83b50221121e0ef848e886710cc2ba846b890e10cc114856a886713942434249863a0ac4124846b059507960ff82050cb1004e0f2801280cf10cc3724035806a019a2d7c5e50bf1135e34c86e6897f067c0ed809703750a1e46a88b103ca21aa132c3c709ad073613281cd050d1146169845089270f2c2d7417f871205fa1d2c0fb0749061625f8355092624c40c244bf86aa087409f418d831a12fa300c6010c9207fc30c45ff8c2e19f40ff86448bd717ac2ff82050c5117ae10182010bd517b63008203040217b22fec5fd040a189a331c6610a02020c2e1409f806a027a31cc279047918de2d184150ab117a610082030bd1183e20a86728b331664210856089bb13742c145cb882613a22e3c5670afb108420985608acf176c2aa4545840615122b2c60b0c6e07fc33145378c72183c0ff86688a6310542ab4525882a14da273c1db089d125624a870086af0ed41df835684cf099c37e40e381c604221c3c0b903d508ee1c3823a89c30ec41da86f088d30e1c0db4137819a18bc01d81368847028c290416582ca108a1bbc6f304361bea103c947040d05360a683c50d0505360a683c5079216420a6c377029a04341e2866c86ef0f2c1e2850c829b0ad4040814d018a0f141e581e301460f142c5841b0aa10766039804a829b11a40ec814d053224943a987b1053202041fd83c707fa0f141fc83cb126e00c41bb80f5124a0e7c3b084e10e450aae07382aa88d311a405a874e88d3053405a879f08d2048c04083fb078e0ff41e283f9079624dc1bb80f5016a139c38f44e181ce1382273c0e7073e13860ba82aa88d7122c2524469806202d43af42bb873e0dda003c0070dc9049e0938338808705e402141d9878a0f241e582bb0146076435b42c584ea08f2027c007009d0afe13a803885770afc2c041d987920aec1e582c503b20b1c2e542c587920f2c15d81d90b8d05361e282c5029a162c1638566858b0ad423484e7058e0b1423584690796149404184e088d70204235856889cf0f1415a8469079614c404184e7010215bc161859708d704341fd83fd078a0f2c07a89370da911a61e383c5079215f42c083670ac905361e48578826f05340a7813683070e240f74177808201d40bb818285ef0f241f782f708090ba60558450859f12dc17e82cf007a052a143c28705d10636340846b01ca2152038c16100e224a4234818c8d03039c235462b91a20d4c44c41cf8766073a300c6810c56081430046fd8dfa2022380c80b1076038c42146fd9082038c41c446b902a0384406424b85de11aa000c3530001090610f824a8037006c025407f80fe02920f3c00d048105760ce81e6802704540ae80128483005412046f7871206da37ac93704ee09fa25cc0830971068e0d18019011a0502378c11f080207ba376c403039511fe23f82ea8dd70d541a888e28dcb087c12440cf80f203dc06746e1863a03ec27746db83fe180a153c19b054d04e609c81370d7b07dc0cf81db028119761ea86bc860b018c32e409383f2024a04ac3050129119e038846682b30e240ac462f83e618ba122c2f704891b061eb81df09851af616a81ea8bf70e7c1ba45e18106186a2d7c1f7080908fe01e823e83af11843fb85e1100507560eb85bd03aa17ea0ebc1d903ae16ba291c18f03de0cbc11f42bf8a460afa359c93b08550566198812b03dd046e08d81588d331af436086ce85bb0b7419243d98d661a64160c40f0d650aee16082bb058e193a14ac3d905291b66441882302c222f236bc03f036d18be0d081408be3218410a885a8bc309443fd45ad8be218ba2a2c2010bc114d62a1854b03fe158217dc5450a6a14da0d2c5ad0a4d024604880188347068c0d2801885230a4417d4545840608142a246d5818a028c0f1462f8c5e081430246c1861e1b022b1c5630a551ace29986b30b5119ce20985548ccb1f9c12688228127024c09d41cf8782073a2f2c20104061792164c2c90cae1984161867885930b2416382c50ca517de31082050bed))) (q (q (ReplayFast.packedGroup 6 0x188a144c67f082a1ba2100c5650bee080410185e284b7094c43a40998d32135c04c830b0d9909561ea8118849b0d0c1b94017807e005a0ebc1d708c2096c12a418b852a062c00c424b849a23b2119c24b046509b6136835106a62392136c89d069e229a0cec19d0b29099645d88b904a61f7a00bc0170485098e0b1843a8497156c125425588c2136a126c4370fd108e611c88d884970e3c356423b84761a4c34782b70d3d08ee11d860705721b1211dc5a50d7108e63f3825311bd08ce1c886aa822b082400541058326045204ec09d0209018616a8060838308ec19781c080e305e4038420f8082083a000c259000108c6135846a8447029403d80c4837b17b43004091812206f210cc2550fdd0796138830883ab07ec13241c1846a11a2096c12d0c3106d6353852c833b10842ac409d86c602741b1856a82970f7c160408f860606740e5814b0466023a0cec303051a0a3c047823902ad066e1ff83a0832f048c399418b85260cca0bdc6d302ef103c20d865882d70bfc0b540c7818e17d406381e50c3d031e06381ff0a8a18220b8c28f039505be04d84e682d70e2c249415d85060f3c19482a882ab1aa420d84190ca502761ae856c812302740484141843a08c209ec22d06520d1a08ac1fb00c60e2c0ba410b910221fc1aa8884820b15bc2ce835f0b41040e1c1836f05be1162080c19b08de1ccc2658123064e17e207fc5150a160c4428440eb83ea03c2074c08f02a903960fb8140819f091c15c88f880c30bd4074405783be0f5c2634055848e099a013c0cf0d66009a012c02508be13e2014c8f10dd62292013c01d0279004e0fd801301fe00a4013850f002603fc22d8027005201540fb81f500ae19042b1840300c20394040811481cb1b3c065861b08da11cc23d834b0c06086448f40618d9e032c04185e108da11cc23d834b0209015e2108028804f00a4210845b002607ec0fa802900aa056c2c7840305d21524271857b01960abc14280830bfe03942f0810308da11cc254847b06960d6417682eb02ee03ac14f826d004e018418b84b3086100a602a80ff0026116c0fd81f50806100401486270cd613fc33c80cb05d2197c02b85ff0bc1015e041828508e60d2c1ac80eb053e016c11382770bd500a622d855302ba00a420182e9002618ea014c05501fe004c0fd81f703ea056c02b81c10806020c14e849b094612a41bc8101005216aa080c0cb123e0c7c348405780aa004c0fd81f5056a0b0c02b84a103a2174c30f80cb01ca178418e86c908d9015e14b8013059100a624382d9099a13d4014805706f60a7202ac01303ee01542e081f700aa004c2eb40558026116c0fb81fb03ea01540858101084213b2080c1f703f607d422d80550216004c08084210b6d04060fb81fb03ea116c02a810b0026032c080410b8b7a13ac06585b480ab004c22d81f700aa14ac2b9810b0b79015602a801308b607dc0fa840302de0ba42ea81710b7e16dc0b585d082e310842de85b90b760b0c14d416f86de1a8a0b5c5cd050a0bac258837d0c52121c2d8415d80261a0a082c177020a1b9a08ac4510d75042e18685c4820310842e840ff80261a1207ec467127e109a063c5450c69015600981f70bb1014e49286f48053020427a85b501061144310401383f607dc02980130052106c04084b70a1a105435f80830a2900a602a805301fa07fc0ce801308b607ec0fb80c70bba074c0da846d08f600a40ae40c78836014a02ac0530146004c20a841b0c39004e0518013056a116c0fd81f703ea100c06380ff0be613140e8861309e616cc06580550c3611cc25d832480ab020425b805481ff031c029845b03f607dc07e8533033a13140e884e90b26032c36d847d08e206d42f08081096e160a07ec0c703ea152a063c41500a7014c07e840300260ad4063826301461a32029c3f703ea031c07e80ff022a100c0fd845b00260ad413184b70102056c0da846d08f6014c0808501021619ba080c1b508e60d2c20785030ce2247c0808324822b065c0cc819b07ba177a085c6890196180c05185ac81ff031c00982b50806098c20b8013056a0a2425b82cf044601ec22284c881fb07dc2018013056a031c1318546818f004c15a8403018e03a612584c4818f164400982b508060c9407e80c681cb032c2f0844d01d1031e0fa81f703f6116c00980ff056a100c192815b01ca036c08080a3014e24b406382c70c3e16e42fa81e50196020c41b40c7818e1a2207fc2b508060c9407e866f058e194207ec0b10989039628082c709f50326065828508fe0572063c5ab0a02170c33786610c0a032c074843d0e61015e2ef84b90b6901562d984f30106182a029c5ab081e18c2014c41509b1009622f80c8802707d422d81fb01b60b5c0fb8013004a12842118866804b028c0fa845b03f6036c00982d7005205bc409816d10ba009418d815b041221b4058885b01f20d2405584948053028c16b81f508b607ec06d801310c20c6c104886d0052219c02980b10be1014e0ad817b00a602c442d402983a200a2029c0f9021500a625081f703ea116c0fd80db0a42219a009c2d703ee100c1928013014602c425080290a4222f2014c2d708060c9405884a1015e028c05380c702de07dc0ad852109121992009c1f5125a0b5c20183250636116c15781f702b6014c0b5817100ae) (ReplayFast.packedGroup 6 0x1162043c1ff03ea07f41c4807b80ee1204083407382b2051c1c486850b2e04641da83b10c2e083403981ff01d601de0b183a080e7006c038c28d0dc501ae1b786950b2d01a609e853d093a14aa001c853119a200c419890110fa039c001406783c2024a032c1e1098d00ae3de82530f61008e011802b0fa90106026838304fa010402c840c800323143f888f9000222aa02cc28b08a501060268041009f0b8434e40418706019c03683b103d60e0c033806d00220cac1de8059064a0bf4180827d06fe013c34a86a1044e0afc11f8677008203fc032404f8706019c03683bf00b20c94201806b001a003c180837f00d2048c098803b007e054c06281d703a2013a036c6d703dd01ae008800f0266023425a81ee80cf1a741c18067036e09f402c832505fa232432e862480cf0164034832505fa09f41c18523076207ac033406984fa01641c183c7009a00c40f786a1076e0efc1d8803308160bf416e4067867e075c0bd40658a0e144c28481cd0a15016634e836f064602c41f5403587e200d2020c04104cd013e0bb80708097012c130825711f5012e10c87f2808b15042af82030b5100a6136802880830a242c582470add00e60d682e30db2147201ac3cb09a5009e0f984d105990086297855903a614fa00dc62b11a90026004886f015e0024437889d0fba006c12b80b31141006e00d8845003a008444f889d009e1b92010c89d004202444504021801202cc4374009804e008400d88450012226c015889f114603ec02c87dd00e6083a013c0b71142009c252801b108a228c004889b05320c7401a82cb049e227201ac2b11139009e004889b1146122c19a889c8043008401387dd113a00d44514027808e00242608009113622740348439114e09b41c988a5004e1952010c06900362114004889b0056227c01087dd113a130403340218012226c00d8845007201e442f804101ba10b444e82910196093c0104039807222540c088a68073011444b80091136228c00d8845113a012c01c80208097006c42280df01ce059440e404582fa229a013c39f01d9002644f88a301f6016400d8845124a1f7400e8073004e217c00482e501ba083c020c8a7030e060404588988013012c49287dd00ca2294039804100d6227c45180fb00b22274022824700da0b544a6873d06360c3c3258315001209ac13f839b0732229a022c04b124a1f7403288a500da227c10f89250fba01cc02088a301f60164022894d088225143258345027e09a418c8395114d01b6453817d0e86225a032c2591139009e3ee801b108a227c45182e7004d012e035806d1142019444f88a301f6006c4228041003a01cc0258429085e122c1ce83a505de0424453889d043e1b94120830b072e09a2036c06b114603ec00d8845063a041400e81d90df213ba035c01b108a037c073810c80cb02dc3ee405b80f20384043806a807b01dc08b4039866a06c41dd40358562008605b88a08037227401c8035003602b412282971136228412780f30636029c33b886f10be02a43ee802100e6012c215842f055a0bbc0a080e304d600f201ac0f300721db401a805b103a019403d816b013d016e01a80390036016c13e82ff015a228444d824f01521f7413b806d070210e41a680d4806b02b445080f3006a207444f80a90fba0244003410d857e2072082c9250fb903ce0798039060202b419240f3821a00e2076c8a702fa225a01ec035103900e6056801b1136228420387dd04ba055445183df1142029c437801b11360c74150889c803700f444e8039015a228445182b1003500e605682af113a228407987dd007209d440e8007113d00e644e8257113e001c372881d092203b401c82ef10de037c37088a281e700f402840d58466229a00dc0cb04ae01443ee400784ae001c00d40918562228a045c1e91129018e0488616805b074c293400b8d3a002c174836f0209002e11a82b700c60c1c0fd83c7011603cc06a820b001600b2174c343060908d611a830485ab01cc1f242cd834203c2150c2b1049e0cd424882f10599090e150824285a7221445f8161104d062e1ab818a82570f4c1b84113897e0142065c697082a193a038c6570d361abc2e485050c66032c257404d86de1a7200cc13102560062022c04500b20132021c11300e2010a03ac4150a99000603a817900010b3e17d8534855314642a881890b11035e154855681a7035c069415381b2054a11cc4fd04710b2641087d304a6207a163c8490fae094c42342c183ee04bc20441b5836a16720d2c1a50b010ade0ac80190262070209ec13d0d821a7209ec68303a204f422e85e6827b04f431e402d860e00b209ec69d0d8204f215ac5a7082a157209ec3d703a2015c2f384ab0232121c1ad857d0af616542c2813d0ad10aa62a7822d0a990a7e15c848c853b0ebc3234207840e1eda00ac01501b1081e12987ae8107020c35884b8837b081c1f440c7840a031c12381bc8537100c0ba41f983b61022048c1f9077e0cbc19880908287050c0e7c20b039d0a561698454812f0be4016408d811a025c00c40c986160322149c6ed123907fe0ff85e90bf90a3e21d80f1841a03c2146c4150ce9015643d88c304362342012c025018e081402a81bc82bf057c457425b8fb6096c439422587660ec411241ff8c8619ec0ff8614840b14dc2d782050bca)) (q (ReplayFast.packedGroup 6 0x11e1e283cb07b20fe401483fd02ea00ac1fd83c707961e6c3af80e30e3e03043a7804581ea0aaa01bc02b018600da01fc17901f900de05d8738805718fc1fd83c7074e0f241d6802b00e2011401f82b3008e08f413e81b9006d011e103825d04ae1eb201fc0b9007d011601f804501721f1a022c0710056095c3dc403f804600ac31f8071078e0f243cb82530c721e5201cc25d00e100ae01583fb078a0f2405c80b101561c3419286ef029a0abc0d6402b8e1e0fec1e283cb0dfe00ac3868039055e053437780a70de60c9418e856280731bfc09e870f00720fd4377403980561c340a682b10e0d00ae37f813d00520fec1fe83c507920f2c05680b30dde0ddc015848101de1a54331402b87960f141e381b50792069401483770dde0fec1fe82d700e21a1411686630e0a0b1407a4029805601c41e383c5079600a41b9809d0e261f3c49280510f62003c0a287770f7a0d5412782890f92052c061879e805300a41d5402b805200e403883c7079200ac11e826b007e09d40de872c807f0f1c1e4823d04d600e4038825904ea06f4392402b808e00ac01f825f0e0d00fe12882590e0900e60ad8190806f0f1401f4029878e0f1415d4025845a01c2011c3c507960f6200ec0c3015d002e02086830003002c0008190803315f42aa400d80aa03ac108821310e1002e1b78383074100060268039009a0e240f7800102da0e82000c389009a1bdc00c800b000200341f783c7012e016446480d2801b0004005804d0dee01040f283890a22006408a83e6800301341c48001053a008a000c389009a1bdc15180d1001607bc00c8925054a00dc0ac814503d60f5c00082bf01b2082417b8041021e003401280190412007424b85ca80030134104804107da12140b3810f059e0004038400b809a1bdc014833b0d46013400586f711920292014c6c30129007602680410712006400e81ef025e00a200ec019009a0e2419680d9008a07dc0978063003a0afc0b94045809a0ec408c80410032077c0354019809a01141d8811903c20062022c04d071207bc097801880531444035401b8afa01a200cc01b0146006200dc019009a056400d806d028d006e34a8019009a00a41b48183077a083435180b907b20a24022801a8053006434a8029009a07d41f8838903360f9c34e402983ea01340b180f107820ed402b82b3017209541ec80290511015e026806c80970f4c34e4019809601341c481ef03ea006403d820d0033013402586f707e20f1c02b80190442072200cc1a7071201340f7801900b601f40f8405b809a0e2403b81ee80af069c02b404b877e012c02bc1ed0d3a1444240404b841a013419d869c807f1a5404c403d81961b2a01cc3b1070e046201bc2d10931008e16f81ea803f095c0384017803e005c0ee82e10d0d007e00b86d3002e05da00ec12f031d005e0ed813d002e03b400e8475007e008c00f86bd058e00dc16480e7021e096a011c017027a03b411c80ad002e04f40768239004602cc12d402381da005c09e82c7003a11d435e803700460b2431781af085a00e402f84350752021403c886510c6094c3ec403980de06bc01c83a903220544105843508ae099402e803d02bd00fe23a8017027a03b411c801d035e0c6c191825b003e1af4163862f085a012c01b82c9004606341f9803900de110a01cc089010a08a403c8862803f005c09e80ed015a08e200ec0ed002e04f411c80ad089d005e0cf83cb027a076c01c8017097e139c0fc816f015202b41fb826f03ba0f6c1b980cc802f00e40ed819f079604f401f8031000a005c040809b015a09bc1eb83db06e6027404f4017827a076c01c8031000a00fc23a83cb0d7a18bc09c801709be10b408e829700ae007c0598087035207241b9809d0fd2213443b828710d6007402d401f83b618bc01c801f039e0a4a01cc9250071027e47187e904ae027a01cc19f027a076c00283cb00720ee4046c3d70d3900e609e81db000a023416080a1014611d448784e702de02b411f81dd057e07042fd8038811b076c050819f07960f6c24183b901ca07cc48784e702860232072c12d03f1007e0cf81c70376039401f801e819b138404e824a8073076c09e837306ea093434a804102de00e2062c0b70221009e013820880930334062804880cb0b7c032809b07660ed40e5840308c903661c1811a815f0144492802f11ba213447788e301b2087414c824f049202bc43b40db849e01c206cc0b711d900560b484de801b036c06c800d002903b6018811280e70b840f084e5080601ca025c0f701f621a2001c355008500060258001000500560d58015020d03ae45d88d1042a21d2071c7350e6e1012019c157006605c2070c41d0dbd037e139827e81bb163406ac4150aa1032e20a8666818b121409b8262813f23b405588528127118c09584c28123107c15a408b8602075201ec0f90079021e110824280eb04f43264023803a008a039c2e1064901b61f8832b078e0e240ac806d031501c603a857080d701a41b5807100d618b403981e30d46021c2aa808b0c7602441e783d10c1902462f785690d46173c29e80910746040423c81c481231614141829f054e089c2368197099d022e31685cf0bde021c035807303c60b7c08181eb02460f34399846d08ee071420a8614810f01ac03981e30d4601cc1c480870172) (q (ReplayFast.packedGroup 6 0xac0368559000600ac000800b0a61000e0018001001a111c0028001000e00cc06a400780ba009400083d103320ca420a8551024e002400382810565001622381990035000e26e8003000e001401340038046015c02f83b30006072a006c0050a49000e05580028013014c00140078092000a002c03f0007000c02785c68007001403180070006003a002c005032a0182001c00500c206540258003001a0024021827b0a3615640c482b4801b001c00888bc8013000403180d4800700140308195000e018c001800911760aa4005813500522202004c00700c6238402283b300ca002400040078096018c0328001000600b40108043000e019c1d9802d001a016c0378016801b242c004c00906220c84240800c800f00b4010804300d20074187890a800b0194002802b04f60004001806a800b012c0028059006224940228061076205fc1b8400580c60184002839f04f6003a002c1930096018c0098007000a01841b8808b057e0d0c1a0817503ea08241678034802f005c2a7401380720102008c0db003e22e449287de801f004c13f80130022011c492800f126e036c46d88b900620ac4154804d0849003e0088925008e235c028800f005e023c4248071053215e2009c0590023011c008800b008a023401c805504f200460258007808e09fc01c80df04ea00440388013007a00dc0038371067a052411d838d11ca007c3f5400791d2209447180070fd1004601c823700220dc4471801f0fd1004e03886b500261b1a025c04b0089011e2f382790bce01640208045011a01bc023400986220024192402780ae009a01cc0730fca00e446b407381b6007c3f1407180b618ea037c057093d00b6016855080db1a9434e406789861a72032c4d50d39018e250869c80c30fac34e405f83d61a72029c3e10d3901261f1869c808b044434e403f83be1a7201dc415000100ce351869c805b04f40314017827a005a015c2b508220002014c5290b0e049428c4027807e127a011c2df0d3900062cc869d0002167c0138577002a14cc225802280031a740008560804f158413e809080471a740d780230b0608bc360803280471a7417e82db007e16342b0841f056a011406885a30d820f3c1948561035e01d42a181990366147c01182cf00ba0ce402f84bc802f00b429c40158d3a0784001400180020242001c57d000615542ed800380561a7400b802705c2118c00a8003041201241a1803b00521fbc01c88f88053036c01487f080931a7400182e1002e00541048065012609f411e8433007723d43f6801f11e500d63f088d3003e2342013c69d004e029c039402b802a005c16740278d3a019c0328015002e04ec0dd840307820ed424784c3085a00341678017002a159c209858309d2150c2c680c90a95000e34e8027000600c4028802f027606ec2008403076a130c029402783c21a7200ac69d03c201240138119044a1a740d081f303c2047c317803b002a005c0d1812900560a3a013c01504e609c401a40158d3a01240f084630d3a06840f981e1023e18bc01d804907e2005c13f800101e2009c00a819b07cd011e34e80470479012634e804907c602b431740498d3a005c0f085750c5e02a40538222804f06840f9811f002e009c024405980061a7202bc05705fa166202bc2fd0c1d01560f380a4808f000413f40418fce236401488de807f048434e401b80b600940ae4011856a0e6c00d8047002209fc11b80e08037006c31b8037808e0ad200dc0410c6e017400d402984a601c200ec2bd00e1004e161807080230d94038400d837e00da004c2f5006d000e4928061000600a4009839f00a200c40078011005e002400680e9052a01fa006c92500c2000c0148013073e00c4028800f005e00240a3893700020034038839b003a091c01f82b90a2e18ec13e843300ad00fe4478905115a232c4188231007d00762cd851b0afe08b415c86d0803714c42cf400d81ba02d42474009926e0f8c06082df05b20b840a3807100020e6c006800900360674038810b048e22ec41088d711ca05f411880fc803700f428c85790b0e0b4c116835511ad003603880010036085c10482cf001a00742a8857900aa161a00ec2470339003600680d711e5004e00981d102320fac1da80bd05c200c40dd801a802700a431b800100260074170807106be18f2021c24700e100ce2c1854300b214ca014c0d101861a2a001c0b70006004e05a83ea80070e14030892500020db41cf8051006201c449b800f005e01340ba81450046004c10480b7006600a4001827d00da18ec15c80cf111220ac4628043115501b6104806f00da15e2037c90311ea2224455818511f101b61618584800724940148209000500a60388205018e08042248366800724dc219802911ee221c45488f3000620a2035c41300d1018e29d81d30a5101861eb81df0189017e23b81c480af015c463405d86be01c202ac22d00a9016e15c807080b306bc03a84e901060a14141803700c2163202bc88b02c220b202ac8cf1182086c43c404d87fe0a6a011c023087d011e1b08070808b08ac03840378786164a015c337029e070a014c23d08662302011c023016a00aa011c02300e200a40158797049e24943ca4029805600c4015802907f60f1c1fe83f9079624dc0288175005e011c06180bf006e1d9439480450ead) (ReplayFast.packedGroup 0 0xa803b0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13116 : (runProg 6 (evenMask 217) (s13116,get4 s13116 0) p13116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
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
  have good : Claims4 f s13116 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6878 u111 111),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1557,(R u126 Z3208 126),(R Z5438 u96 96)⟩,⟨⟨Z440,(R Z7524 u99 99),Z440,Z440⟩,Z2083,Z3596,(R (R Z5646 u96 96) u127 127)⟩,⟨⟨Z758,Z7792,Z758,Z758⟩,(R u126 Z2390 126),(R Z4989 u96 96),Z5992⟩,⟨(R u7 Z1145 7),(R u126 Z2806 126),(R (R Z5155 u20 20) u84 84),(R Z6468 u99 99)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6994 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1694 65),(R u64 (R u62 Z3280 62) 64),(R Z5511 u96 96)⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z7593,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,Z2164,Z3713,(R Z5691 u100 100)⟩,⟨(R u65 Z856 65),(R u104 Z2495 104),(R (R Z5073 u20 20) u84 84),Z6068⟩,⟨(R u121 Z1268 121),(R (R Z2926 u119 119) u128 128),(R (R Z5185 u20 20) u84 84),(R Z6568 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7075 u99 99),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1761 u100 100),Z3390,Z5570⟩,⟨⟨(R u76 Z590 76),Z7697,(R u76 Z590 76),(R u76 Z590 76)⟩,Z2250,Z3783,Z5794⟩,⟨Z943,Z2598,(R (R Z5100 u20 20) u84 84),Z6248⟩,⟨Z1341,(R u121 Z2963 121),(R Z5349 u96 96),(R (R Z6664 u101 101) u111 111)⟩⟩,⟨⟨⟨Z270,Z7349,Z270,Z270⟩,Z1838,Z3505,(R Z5615 u96 96)⟩,⟨⟨Z653,(R (R Z7751 u99 99) u111 111),Z653,Z653⟩,(R u76 Z2287 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z5842 u127 127)⟩,⟨Z1088,Z2672,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z6370⟩,⟨(R u76 Z1436 76),Z3106,(R Z5419 u100 100),Z6839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6894 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u64 Z3220 64),(R (R Z5453 u100 100) u127 127)⟩,⟨⟨(R Z466 u12 12),Z7535,(R Z466 u12 12),(R Z466 u12 12)⟩,(R u121 Z2112 121),Z3633,(R (R Z5652 u96 96) u127 127)⟩,⟨⟨(R Z780 u12 12),Z7813,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2396,Z5027,(R Z6004 u99 99)⟩,⟨Z1197,(R u126 Z2816 126),(R (R Z5162 u20 20) u84 84),(R Z6492 u119 119)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1723,Z3351,(R Z5515 u96 96)⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z7597,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,Z2185,Z3733,(R Z5702 u100 100)⟩,⟨Z895,(R u57 Z2509 57),(R (R Z5079 u20 20) u84 84),Z6086⟩,⟨(R u121 Z1276 121),(R u121 Z2950 121),(R (R (R Z5192 u20 20) u84 84) u127 127),Z6596⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z7130 u99 99),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R Z1787 u39 39),Z3445,(R Z5580 u127 127)⟩,⟨⟨Z606,Z7708,Z606,Z606⟩,Z2259,Z3833,Z5800⟩,⟨Z1044,Z2611,(R (R Z5108 u20 20) u84 84),(R Z6284 u111 111)⟩,⟨(R u75 Z1379 75),(R u126 (R u121 Z2997 121) 126),(R Z5361 u100 100),Z6694⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7359 u111 111),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1897 u39 39),Z3547,(R (R Z5624 u96 96) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7757 u101 101),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2316 u46 46) u61 61),(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z5868 u127 127)⟩,⟨Z1109,Z2693,(R (R (R Z5131 u20 20) u84 84) u100 100),Z6404⟩,⟨Z1487,(R Z3120 u128 128),Z5424,Z6846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6925 u99 99),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1611,(R u64 (R u62 Z3266 62) 64),Z5486⟩,⟨⟨Z472,(R Z7553 u101 101),Z472,Z472⟩,(R u121 Z2121 121),Z3647,(R Z5670 u100 100)⟩,⟨Z811,Z2413,(R Z5041 u127 127),(R Z6020 u111 111)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z2830,(R (R Z5167 u20 20) u84 84),(R Z6524 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7018 u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1734,Z3372,(R (R Z5520 u96 96) u127 127)⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z7650,(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,Z2194,Z3741,Z5754⟩,⟨Z909,(R u121 Z2542 121),(R (R Z5086 u20 20) u84 84),Z6108⟩,⟨Z1302,(R u121 Z2955 121),Z5320,Z6622⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z7167 u111 111),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,Z1821,Z3458,(R (R Z5590 u96 96) u100 100)⟩,⟨⟨Z623,(R Z7734 u99 99),Z623,Z623⟩,Z2271,Z3861,Z5828⟩,⟨(R (R Z1070 u69 69) u87 87),Z2620,(R (R (R Z5118 u20 20) u84 84) u96 96),Z6316⟩,⟨Z1394,(R u57 Z3033 57),Z5390,(R Z6712 u119 119)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7437 u99 99),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u104 Z1961 104),Z3566,(R (R Z5631 u96 96) u127 127)⟩,⟨⟨Z702,(R Z7768 u119 119),Z702,Z702⟩,(R Z2346 u101 101),(R Z4953 u96 96),Z5968⟩,⟨Z1119,(R (R Z2715 u84 84) u100 100),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z6424 u99 99)⟩,⟨Z1498,(R u126 (R u121 Z3157 121) 126),Z5429,Z6852⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6939 u99 99),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u64 Z1616 64),(R u64 (R u62 Z3276 62) 64),(R Z5502 u127 127)⟩,⟨⟨(R u76 Z481 76),Z7588,(R u76 Z481 76),(R u76 Z481 76)⟩,Z2151,Z3675,(R Z5682 u100 100)⟩,⟨(R u65 Z840 65),(R Z2427 u39 39),(R (R Z5064 u20 20) u84 84),Z6040⟩,⟨(R u57 Z1239 57),(R Z2850 u39 39),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z6548 u101 101)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7061 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1756,Z3384,(R Z5558 u127 127)⟩,⟨⟨(R u76 (R u75 Z582 75) 76),Z7689,(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,Z2244,Z3757,Z5770⟩,⟨(R Z914 u84 84),(R (R Z2581 u54 54) u58 58),(R (R Z5092 u20 20) u84 84),Z6154⟩,⟨Z1337,(R u121 Z2959 121),(R (R Z5340 u96 96) u100 100),(R (R Z6642 u99 99) u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7300 u99 99),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1828,Z3472,(R (R (R Z5597 u96 96) u100 100) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z7744,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u76 Z2278 76),Z3881,(R Z5834 u127 127)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z2665 u99 99) u119 119),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z6340 u111 111)⟩,⟨Z1407,(R u121 Z3058 121),(R Z5402 u127 127),Z6769⟩⟩,⟨⟨⟨(R u1 Z392 1),Z7453,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u104 (R u103 Z2059 103) 104),Z3574,(R Z5636 u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z7778 u99 99),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z2382 126),(R Z4978 u127 127),Z5984⟩,⟨(R u7 Z1135 7),Z2735,(R (R Z5148 u20 20) u84 84),(R Z6448 u119 119)⟩,⟨(R u126 Z1545 126),(R u126 Z3204 126),(R Z5434 u96 96),Z6861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6879,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1560,(R u126 Z3209 126),(R Z5439 u96 96)⟩,⟨⟨Z459,Z7527,Z459,Z459⟩,(R u57 Z2086 57),Z3610,(R (R Z5649 u96 96) u127 127)⟩,⟨⟨Z761,(R Z7793 u119 119),Z761,Z761⟩,(R u126 Z2391 126),(R (R Z4990 u96 96) u127 127),Z5996⟩,⟨(R u7 Z1146 7),(R u126 Z2809 126),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z6472 u101 101)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6997,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z1695 65),Z3318,(R Z5512 u96 96)⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z7594 u111 111),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,Z2173,Z3715,(R Z5698 u100 100)⟩,⟨Z864,(R u104 Z2498 104),(R (R (R Z5075 u20 20) u84 84) u96 96),Z6070⟩,⟨(R u121 Z1270 121),(R u57 Z2945 57),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z6576 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1762 u100 100),Z3413,(R Z5571 u127 127)⟩,⟨⟨(R u76 Z592 76),(R Z7698 u99 99),(R u76 Z592 76),(R u76 Z592 76)⟩,Z2253,Z3823,(R Z5795 u127 127)⟩,⟨Z958,Z2602,(R (R (R Z5101 u20 20) u84 84) u127 127),Z6260⟩,⟨Z1346,(R u121 Z2964 121),(R Z5350 u96 96),(R Z6668 u101 101)⟩⟩,⟨⟨⟨Z293,Z7354,Z293,Z293⟩,Z1876,Z3519,(R (R Z5616 u96 96) u127 127)⟩,⟨⟨Z654,(R Z7752 u99 99),Z654,Z654⟩,(R Z2289 u100 100),(R (R Z4914 u20 20) u84 84),(R Z5846 u127 127)⟩,⟨Z1103,Z2674,(R (R (R Z5127 u20 20) u84 84) u100 100),(R Z6380 u101 101)⟩,⟨(R (R Z1442 u84 84) u96 96),Z3117,Z5421,Z6840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6897,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R u64 Z3221 64),(R Z5472 u127 127)⟩,⟨⟨(R u76 Z467 76),(R Z7539 u99 99),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u121 Z2115 121),Z3642,(R Z5663 u100 100)⟩,⟨⟨(R Z783 u12 12),(R (R Z7827 u99 99) u111 111),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2402,Z5034,(R Z6008 u101 101)⟩,⟨(R Z1203 u20 20),(R u126 Z2818 126),(R (R Z5163 u20 20) u84 84),Z6500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7005,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1724,Z3352,(R Z5516 u96 96)⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z7601,(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,Z2186,Z3737,(R (R Z5704 u100 100) u127 127)⟩,⟨Z897,(R u121 Z2535 121),(R (R Z5081 u20 20) u84 84),(R Z6092 u111 111)⟩,⟨(R u121 Z1279 121),(R u121 Z2951 121),(R Z5245 u96 96),(R Z6600 u119 119)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7133,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1788 u39 39),Z3451,(R Z5583 u127 127)⟩,⟨⟨Z609,(R Z7714 u99 99),Z609,Z609⟩,(R Z2264 u12 12),Z3835,(R Z5810 u127 127)⟩,⟨Z1049,Z2612,(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z6292 u119 119)⟩,⟨(R u75 Z1384 75),(R u126 (R u121 Z2998 121) 126),Z5373,(R Z6704 u111 111)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z7360,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,Z1924,Z3548,(R Z5625 u96 96)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7763 u111 111),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z2318 u46 46) u61 61),(R Z4939 u96 96),(R Z5872 u127 127)⟩,⟨Z1110,Z2694,(R (R (R Z5132 u20 20) u84 84) u100 100),Z6408⟩,⟨Z1495,(R Z3123 u128 128),Z5425,(R Z6847 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1612,(R u64 (R u62 Z3267 62) 64),(R Z5487 u127 127)⟩,⟨⟨(R u76 Z478 76),(R Z7561 u111 111),(R u76 Z478 76),(R u76 Z478 76)⟩,(R u121 Z2123 121),Z3649,(R Z5676 u100 100)⟩,⟨(R u1 Z814 1),(R Z2423 u39 39),Z5052,Z6022⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z2832,(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z6532 u119 119)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7032,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1743,Z3373,(R Z5530 u100 100)⟩,⟨⟨(R u76 (R u75 Z579 75) 76),Z7656,(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,(R (R Z2236 u99 99) u111 111),Z3750,Z5757⟩,⟨Z910,(R u121 Z2547 121),(R (R (R Z5087 u20 20) u84 84) u127 127),Z6112⟩,⟨(R (R Z1310 u30 30) u58 58),(R u121 Z2956 121),(R Z5326 u127 127),(R Z6628 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7168,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1822,Z3469,(R (R Z5591 u96 96) u100 100)⟩,⟨⟨Z625,Z7737,Z625,Z625⟩,(R u76 Z2272 76),Z3866,Z5829⟩,⟨(R (R Z1072 u69 69) u87 87),Z2623,(R (R (R Z5119 u20 20) u84 84) u96 96),Z6318⟩,⟨Z1395,(R u121 Z3046 121),Z5395,Z6721⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7445,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u104 Z1962 104),Z3569,(R Z5632 u96 96)⟩,⟨⟨Z703,(R Z7769 u99 99),Z703,Z703⟩,(R (R Z2347 u101 101) u111 111),(R Z4965 u127 127),Z5970⟩,⟨Z1127,(R (R Z2716 u84 84) u100 100),(R (R Z5138 u20 20) u84 84),(R Z6428 u101 101)⟩,⟨(R u126 Z1533 126),(R u126 Z3197 126),(R Z5430 u127 127),Z6854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6942,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1623,(R u64 (R u62 Z3277 62) 64),(R Z5505 u127 127)⟩,⟨⟨(R u76 Z482 76),Z7589,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R Z2157 u46 46) u58 58),Z3707,(R Z5685 u100 100)⟩,⟨(R u65 Z843 65),Z2454,(R (R Z5068 u20 20) u84 84),Z6044⟩,⟨(R u57 Z1242 57),Z2878,(R (R Z5178 u20 20) u84 84),Z6554⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7064,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1757,Z3385,Z5561⟩,⟨⟨(R u76 Z586 76),(R Z7690 u99 99),(R u76 Z586 76),(R u76 Z586 76)⟩,Z2245,Z3763,Z5772⟩,⟨(R Z916 u84 84),(R (R Z2585 u54 54) u58 58),(R (R Z5093 u20 20) u84 84),(R Z6168 u119 119)⟩,⟨Z1338,(R u121 Z2960 121),(R Z5342 u96 96),(R (R Z6644 u99 99) u111 111)⟩⟩,⟨⟨⟨Z247,Z7303,Z247,Z247⟩,Z1832,Z3489,(R Z5601 u96 96)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z7745 u111 111),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2280,Z4633,(R Z5836 u127 127)⟩,⟨Z1076,Z2666,(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z6348 u119 119)⟩,⟨(R u76 Z1423 76),(R u121 Z3059 121),(R Z5407 u127 127),Z6783⟩⟩,⟨⟨⟨(R u75 (R u65 Z415 65) 75),(R Z7454 u99 99),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,(R u104 (R u103 Z2064 103) 104),Z3589,(R (R Z5637 u96 96) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z7780 u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z2384 126),(R (R Z4979 u96 96) u100 100),Z5986⟩,⟨(R u7 Z1137 7),(R (R Z2766 u101 101) u119 119),(R (R Z5150 u20 20) u84 84),Z6452⟩,⟨(R u126 Z1546 126),(R u126 Z3205 126),(R Z5435 u96 96),(R Z6865 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6891,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1566,(R (R u126 Z3210 126) u128 128),(R Z5441 u96 96)⟩,⟨⟨(R Z461 u12 12),(R Z7530 u119 119),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u57 Z2089 57),Z3613,(R Z5650 u96 96)⟩,⟨⟨Z774,(R Z7799 u99 99),Z774,Z774⟩,(R u126 Z2393 126),(R Z5000 u100 100),Z5998⟩,⟨(R u7 Z1148 7),(R u126 Z2813 126),(R (R Z5158 u20 20) u84 84),Z6480⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6999,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1706 u99 99) u101 101),Z3319,(R Z5513 u96 96)⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z7595,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,Z2180,Z3725,(R Z5699 u100 100)⟩,⟨Z882,(R (R Z2503 u111 111) u128 128),(R (R (R Z5076 u20 20) u84 84) u100 100),(R Z6074 u99 99)⟩,⟨(R u121 Z1271 121),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5189 u20 20) u84 84) u127 127),(R Z6580 u101 101)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1764 u100 100),Z3415,(R Z5576 u127 127)⟩,⟨⟨(R u76 Z598 76),Z7701,(R u76 Z598 76),(R u76 Z598 76)⟩,Z2254,Z3824,Z5798⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2607,(R (R (R Z5102 u20 20) u84 84) u96 96),(R Z6268 u99 99)⟩,⟨(R Z1364 u11 11),(R u126 (R u121 Z2992 121) 126),(R (R Z5351 u96 96) u127 127),(R (R Z6672 u101 101) u119 119)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7355 u99 99),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1879,Z3545,(R Z5618 u96 96)⟩,⟨⟨Z657,(R (R Z7753 u99 99) u119 119),Z657,Z657⟩,Z2295,(R (R Z4915 u20 20) u84 84),(R Z5851 u127 127)⟩,⟨Z1105,Z2678,(R (R (R Z5128 u20 20) u84 84) u100 100),Z6386⟩,⟨Z1461,(R Z3118 u128 128),Z5422,(R Z6841 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6922,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z3231,Z5474⟩,⟨⟨(R u76 Z469 76),Z7542,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u121 Z2117 121),Z3644,(R Z5665 u100 100)⟩,⟨⟨(R u76 Z797 76),(R Z7828 u99 99),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2404,(R Z5035 u127 127),Z6014⟩,⟨(R Z1205 u20 20),Z2826,(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z6508 u99 99)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7009 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1726,Z3353,(R Z5517 u96 96)⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z7614 u99 99),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,Z2188,Z3738,(R (R Z5706 u100 100) u127 127)⟩,⟨Z899,(R u121 Z2538 121),(R (R Z5082 u20 20) u84 84),Z6094⟩,⟨(R u121 Z1280 121),(R u121 Z2952 121),Z5317,(R Z6602 u99 99)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7135,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1791 u39 39),Z3454,(R (R Z5588 u96 96) u100 100)⟩,⟨⟨Z620,Z7728,Z620,Z620⟩,(R Z2267 u12 12),Z3840,(R Z5816 u127 127)⟩,⟨Z1058,Z2613,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z6304⟩,⟨(R u75 Z1386 75),Z3018,Z5375,(R (R Z6708 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7366,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1931,Z3563,(R Z5628 u96 96)⟩,⟨⟨Z689,Z7764,Z689,Z689⟩,(R (R Z2320 u46 46) u61 61),Z4945,Z5956⟩,⟨Z1113,Z2697,(R (R (R Z5133 u20 20) u84 84) u100 100),Z6412⟩,⟨Z1496,(R u126 (R u121 Z3155 121) 126),Z5426,Z6848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1614,(R u64 (R u62 Z3268 62) 64),(R Z5493 u127 127)⟩,⟨⟨(R u76 Z479 76),Z7568,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u121 Z2125 121),Z3661,(R Z5678 u100 100)⟩,⟨(R u1 Z817 1),(R Z2425 u39 39),(R Z5056 u127 127),(R Z6028 u119 119)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z2836,(R (R Z5173 u20 20) u84 84),Z6538⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7058,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1744,Z3375,(R (R Z5531 u100 100) u127 127)⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z7674 u101 101),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,Z2242,Z3754,Z5758⟩,⟨(R Z912 u84 84),(R u121 Z2548 121),(R (R Z5088 u20 20) u84 84),Z6130⟩,⟨(R (R Z1311 u30 30) u58 58),(R u121 Z2957 121),(R Z5327 u96 96),(R (R Z6632 u99 99) u101 101)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7297,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1826,Z3470,(R (R Z5595 u96 96) u100 100)⟩,⟨⟨Z631,Z7739,Z631,Z631⟩,Z2274,Z3868,(R Z5831 u127 127)⟩,⟨(R (R Z1073 u69 69) u87 87),Z2632,(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z6328 u101 101)⟩,⟨Z1398,(R u121 Z3047 121),Z5397,Z6723⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7446 u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u104 Z1963 104),Z3570,(R Z5633 u96 96)⟩,⟨⟨Z704,Z7772,Z704,Z704⟩,(R u126 Z2377 126),(R Z4966 u96 96),Z5972⟩,⟨Z1128,(R (R Z2717 u84 84) u100 100),(R (R Z5142 u20 20) u84 84),(R Z6440 u111 111)⟩,⟨(R u126 Z1535 126),(R u126 Z3198 126),(R (R Z5431 u96 96) u100 100),(R Z6856 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6961,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z1663 1),(R u64 (R u62 Z3278 62) 64),(R Z5508 u127 127)⟩,⟨⟨Z483,(R Z7590 u99 99),Z483,Z483⟩,(R (R Z2159 u46 46) u58 58),Z3710,(R (R Z5686 u100 100) u127 127)⟩,⟨(R u65 Z847 65),Z2461,(R (R Z5071 u20 20) u84 84),Z6052⟩,⟨(R u57 Z1248 57),(R u64 Z2887 64),(R (R Z5181 u20 20) u84 84),(R Z6560 u111 111)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1759 u100 100),Z3386,Z5562⟩,⟨⟨(R u76 Z587 76),Z7693,(R u76 Z587 76),(R u76 Z587 76)⟩,Z2247,Z3775,(R Z5773 u127 127)⟩,⟨(R Z938 u20 20),Z2589,(R (R Z5095 u20 20) u84 84),Z6236⟩,⟨Z1339,(R u121 Z2961 121),(R Z5344 u96 96),(R Z6646 u99 99)⟩⟩,⟨⟨⟨Z268,Z7316,Z268,Z268⟩,Z1833,Z3498,(R Z5608 u96 96)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z7746,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u76 Z2281 76),(R (R Z4904 u20 20) u84 84),(R Z5837 u127 127)⟩,⟨Z1077,Z2668,(R (R (R Z5124 u20 20) u84 84) u96 96),Z6352⟩,⟨Z1424,(R u121 Z3060 121),(R Z5417 u127 127),Z6808⟩⟩,⟨⟨⟨(R u75 (R u65 Z424 65) 75),Z7484,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R u104 Z2070 104),Z3593,(R (R Z5642 u96 96) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7783 u101 101),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 Z2386 126),(R Z4983 u96 96),Z5988⟩,⟨(R u7 Z1139 7),(R Z2770 u101 101),(R (R Z5151 u20 20) u84 84),Z6456⟩,⟨Z1553,(R u126 Z3206 126),(R Z5436 u96 96),(R Z6867 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6892,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1577,(R u64 Z3219 64),(R (R Z5442 u96 96) u127 127)⟩,⟨⟨(R Z462 u12 12),Z7531,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u57 Z2095 57),Z3620,(R (R Z5651 u96 96) u127 127)⟩,⟨⟨(R Z779 u12 12),(R Z7801 u99 99),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u126 Z2394 126),Z5010,(R Z6002 u99 99)⟩,⟨(R u7 Z1149 7),(R u126 Z2815 126),(R (R Z5159 u20 20) u84 84),(R Z6484 u111 111)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7000 u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1712,Z3326,(R Z5514 u96 96)⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z7596 u119 119),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,Z2183,Z3729,(R (R Z5701 u100 100) u127 127)⟩,⟨(R Z885 u20 20),Z2507,(R (R Z5078 u20 20) u84 84),(R Z6080 u101 101)⟩,⟨(R u121 Z1274 121),(R u121 Z2949 121),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z6592 u111 111)⟩⟩,⟨⟨⟨Z141,Z7129,Z141,Z141⟩,Z1773,Z3443,Z5577⟩,⟨⟨Z599,(R Z7705 u99 99),Z599,Z599⟩,Z2256,Z3830,Z5799⟩,⟨(R (R Z967 u67 67) u84 84),Z2608,(R (R Z5107 u20 20) u84 84),(R Z6272 u101 101)⟩,⟨(R u75 Z1375 75),(R u126 (R u121 Z2996 121) 126),(R Z5354 u100 100),(R Z6690 u111 111)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z7358,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R Z1893 u39 39),Z3546,(R Z5620 u96 96)⟩,⟨⟨Z663,(R Z7755 u101 101),Z663,Z663⟩,Z2310,(R (R Z4919 u20 20) u84 84),(R Z5852 u127 127)⟩,⟨Z1108,Z2680,(R (R (R Z5129 u20 20) u84 84) u100 100),(R Z6400 u119 119)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z3119 u128 128),Z5423,Z6844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6923,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1605 u79 79) u87 87) u127 127),(R u64 (R u62 Z3265 62) 64),(R Z5480 u127 127)⟩,⟨⟨(R u76 Z470 76),(R Z7548 u99 99),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u121 Z2119 121),Z3645,(R Z5668 u100 100)⟩,⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z2407,Z5040,(R Z6018 u111 111)⟩,⟨(R Z1207 u20 20),Z2827,(R (R Z5165 u20 20) u84 84),(R Z6512 u101 101)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1729,Z3355,(R Z5519 u96 96)⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z7643,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,Z2189,Z3739,(R (R Z5707 u100 100) u127 127)⟩,⟨Z908,(R u121 Z2541 121),(R (R Z5083 u20 20) u84 84),(R Z6100 u119 119)⟩,⟨Z1288,(R u121 Z2954 121),Z5319,Z6614⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z7141,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1820,Z3456,(R (R Z5589 u96 96) u100 100)⟩,⟨⟨Z621,Z7733,Z621,Z621⟩,Z2269,Z3854,Z5821⟩,⟨Z1067,Z2619,(R (R (R Z5117 u20 20) u84 84) u96 96),Z6310⟩,⟨Z1389,(R u57 Z3032 57),Z5380,(R Z6710 u119 119)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7413,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3564,(R Z5630 u96 96)⟩,⟨⟨Z701,(R Z7766 u111 111),Z701,Z701⟩,(R (R Z2342 u101 101) u111 111),Z4952,Z5958⟩,⟨Z1116,Z2703,(R (R (R Z5136 u20 20) u84 84) u100 100),Z6416⟩,⟨Z1497,(R u126 (R u121 Z3156 121) 126),Z5427,(R Z6849 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u64 Z1615 64),(R u64 (R u62 Z3275 62) 64),(R Z5498 u127 127)⟩,⟨⟨(R u76 Z480 76),Z7578,(R u76 Z480 76),(R u76 Z480 76)⟩,Z2136,Z3663,(R (R Z5679 u100 100) u127 127)⟩,⟨(R u1 Z823 1),(R Z2426 u39 39),(R (R Z5063 u20 20) u84 84),Z6032⟩,⟨Z1235,Z2838,(R (R Z5176 u20 20) u84 84),(R Z6542 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7059,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1755,Z3382,(R Z5550 u127 127)⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z7682 u111 111),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,Z2243,Z3756,Z5759⟩,⟨(R Z913 u84 84),(R u121 Z2551 121),(R (R (R Z5089 u20 20) u84 84) u96 96),Z6132⟩,⟨Z1336,(R u121 Z2958 121),Z5333,(R Z6638 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7298,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1827,Z3471,(R (R Z5596 u96 96) u100 100)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z7741 u99 99),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u76 Z2275 76),Z3875,Z5832⟩,⟨(R Z1074 u69 69),(R (R Z2660 u99 99) u119 119),(R (R (R Z5121 u20 20) u84 84) u96 96),Z6334⟩,⟨Z1401,(R u121 Z3048 121),Z5400,Z6738⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7451,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1975 u101 101),Z3572,(R Z5635 u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z7775 u119 119),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 Z2380 126),Z4971,Z5980⟩,⟨(R u7 Z1132 7),(R (R Z2718 u84 84) u100 100),(R (R (R Z5147 u20 20) u84 84) u127 127),Z6442⟩,⟨(R u126 Z1544 126),(R u126 Z3199 126),(R Z5433 u96 96),Z6859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6993,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z1672 1),(R u64 (R u62 Z3279 62) 64),(R (R Z5509 u96 96) u100 100)⟩,⟨⟨Z491,(R Z7591 u101 101),Z491,Z491⟩,(R (R Z2161 u46 46) u58 58),Z3712,(R Z5689 u100 100)⟩,⟨(R u65 Z849 65),(R u64 Z2464 64),(R (R (R Z5072 u20 20) u84 84) u127 127),Z6062⟩,⟨(R u121 Z1265 121),(R u104 Z2923 104),(R (R (R Z5182 u20 20) u84 84) u127 127),Z6562⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1760 u100 100),Z3388,(R Z5565 u127 127)⟩,⟨⟨(R u76 Z589 76),(R Z7696 u119 119),(R u76 Z589 76),(R u76 Z589 76)⟩,Z2248,Z3780,(R Z5788 u127 127)⟩,⟨(R Z940 u20 20),Z2596,(R (R Z5097 u20 20) u84 84),Z6244⟩,⟨Z1340,(R u121 Z2962 121),(R Z5345 u96 96),(R (R Z6652 u99 99) u119 119)⟩⟩,⟨⟨⟨Z269,Z7322,Z269,Z269⟩,Z1834,Z3501,(R Z5610 u96 96)⟩,⟨⟨Z652,(R Z7750 u99 99),Z652,Z652⟩,(R u76 Z2284 76),(R (R Z4905 u20 20) u84 84),Z5838⟩,⟨Z1079,Z2669,(R (R (R Z5125 u20 20) u84 84) u96 96),Z6362⟩,⟨(R u76 Z1430 76),Z3071,(R Z5418 u96 96),Z6829⟩⟩,⟨⟨⟨(R u75 (R u65 Z428 65) 75),Z7491,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R u104 (R (R Z2082 u72 72) u100 100) 104),Z3595,(R Z5645 u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z7791 u111 111),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z2388 126),(R Z4984 u96 96),Z5990⟩,⟨(R u7 Z1143 7),(R u126 Z2803 126),(R (R Z5152 u20 20) u84 84),Z6460⟩,⟨Z1554,(R u126 Z3207 126),(R Z5437 u96 96),(R Z6870 u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13116 ok13116)
