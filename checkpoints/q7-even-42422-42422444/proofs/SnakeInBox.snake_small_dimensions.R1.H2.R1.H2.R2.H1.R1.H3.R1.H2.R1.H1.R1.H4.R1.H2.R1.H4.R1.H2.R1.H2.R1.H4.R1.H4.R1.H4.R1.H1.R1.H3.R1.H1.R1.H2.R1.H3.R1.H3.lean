import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 1080949679992406044) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 1053952271081717832) (lf 5033746499) (lf 5033746499)) (node (lf 1576312102153994270) (lf 7969687075554907602964) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 40134926082057) (lf 112159246352395) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 94566053412904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 15704342614) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 6272631660065350516762) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 14228217940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 675614717875765256) (lf 130306155323533) (lf 130306155323533)) (node (lf 991345) (lf 7453250308979743342630) (lf 991345) (lf 991345))) (node (node (lf 86871553228934) (lf 1080962874132037656) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387139475112869924) (lf 1026922976333217846) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510599237781) (lf 7453151215494289850380) (lf 121510599237781) (lf 121510599237781)) (node (lf 3408169) (lf 972878681561825336) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 8855274910680699322396) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 116561923440716) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 7453367392674450538516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 1080949681804935196) (lf 614411) (lf 614411)) (node (lf 26940786663461) (lf 918844280247222312) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 14630715482) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855504637150434525356) (lf 828747000811290650) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805715081) (lf 16107044875) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 954857685848326188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 6789149491433807593480) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 882796793409601574) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 1080966172666970136) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515577) (lf 1026940568519524406) (lf 1515577) (lf 1515577)) (node (lf 12617969311018801217558) (lf 6051225687487578062860) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3375413) (lf 972886378143219782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 8855392004271011168284) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1080976068271980620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208364209366475784230) (lf 720658410730946582) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 112711552868493) (lf 900814492802809900) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339370061833) (lf 1080980466318344232) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 1080989262411513956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 7305793446681575456800) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 1026906483658555416) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 1053936878858616876) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 7969822176946659196936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277077) (lf 7969822195638356869162) (lf 3277077) (lf 3277077))) (node (node (lf 102815008792731) (lf 116556286296088) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 900822188109135930) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564360392) (lf 7969732107153134878732) (lf 14564360392) (lf 14564360392)) (lf 3162431))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 8855464061865049227292) (lf 55528894308389) (lf 55528894308389)) (node (lf 109964519030918) (lf 131955623329876) (lf 109964519030918) (lf 109964519030918)) (node (lf 57731139051561) (lf 828744801788035094) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 131948912361512) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 7969624018563054534664) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7453250307880231714852) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 8053391384) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795094032) (lf 8412670159695316156468) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080978823360086160) (lf 936823496263729160) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3391773) (lf 8781623053369664536624) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 125351171489816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 131953878499386) (lf 1564859) (lf 1564859)) (node (lf 122060556427466) (lf 828739304229896204) (lf 122060556427466) (lf 122060556427466)) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 111063963566275) (lf 13422608456) (lf 111063963566275) (lf 111063963566275)) (node (lf 6913040483) (lf 7969714097152671875092) (lf 6913040483) (lf 6913040483))) (node (node (lf 79791760605869319544422404) (lf 1105944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 56628003282983) (lf 98964099989544) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333810761) (lf 1053967664244621398) (lf 57730333810761) (lf 57730333810761)) (node (lf 129758144315562) (lf 6789149501329412243482) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 8412553061706957799468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 7969714090555602108424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227907) (lf 792724800862027814) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 112155286749208) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 13690830902) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960776315028) (lf 666609717644263436) (lf 120960776315028) (lf 120960776315028)) (node (lf 3195179) (lf 891817186803892286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1080976068271849548) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741613220) (lf 891794097059708948) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1663115) (lf 112159514787880) (lf 1663115) (lf 1663115)) (node (lf 31339370061863) (lf 1026930672914726952) (lf 31339370061863) (lf 31339370061863)) (node (lf 936859236700815496) (lf 119854821326938) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076833871) (lf 7305649331493499338784) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14027071633) (lf 1053967666459263076) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 11543429164) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 8781397851398063046664) (lf 14027448523) (lf 14027448523)) (node (lf 3260685) (lf 7969903258232626429990) (lf 3260685) (lf 3260685))) (node (node (lf 31338296188937) (lf 109958008471576) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772715033) (lf 15704342582) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603545) (lf 6789095450437302304780) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506485) (lf 972891875701358672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 6644129827) (lf 1026906483659030556) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 14227783764) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 7969732112650693017622) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 12080021511) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 89464347826477860678582308) (lf 8053768232) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129206509461699) (lf 128650914381926) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856913457) (lf 891800694129475616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 85769960259608) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 1026919677798301748) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226405969936) (lf 7305793433487435923464) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3227927) (lf 936842187961401386) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 6845808664) (lf 120409073885339) (lf 120409073885339)) (node (lf 12752216218) (lf 116560715481146) (lf 12752216218) (lf 12752216218)) (node (lf 1777864) (lf 6789149493632830849036) (lf 1777864) (lf 1777864)) (lf 3350935))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 88255274414891845003001860) (lf 8855491083462813499420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 1053958868151615572) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 882787997316579350) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 918844284475113544) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 131949449314344) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301387) (lf 6124985639985762959368) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121032793) (lf 7010555471708161441828) (lf 8121032793) (lf 8121032793))) (node (node (lf 954848892909928580) (lf 94563771711512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16174686383) (lf 12080300084) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1071931485487693832) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 7453367412465659838520) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 128649974824984) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819308721) (lf 8855464078357723643962) (lf 12819308721) (lf 12819308721)) (node (lf 122060489179290) (lf 8191327223218675843084) (lf 122060489179290) (lf 122060489179290)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 8855247889082935050268) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1026930673049174088) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 6789149498030877360148) (lf 6913024035) (lf 6913024035))) (node (node (lf 900799099506311300) (lf 85771235541020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811084653856798556166) (lf 116553870131240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 131948912361558) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726093) (lf 7010528444612839030810) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 6493992579054663139336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3326211) (lf 7453313359374526644262) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 6845546520) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217803412) (lf 1026937269984591926) (lf 101167217803412) (lf 101167217803412)) (node (lf 48934106587207) (lf 6124994649384040972300) (lf 48934106587207) (lf 48934106587207)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 18143888220177) (lf 8633995046589074866204) (lf 18143888220177) (lf 18143888220177)) (node (lf 117111478853765) (lf 125358016593996) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 972858890352525332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 125353654517800) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999399) (lf 109959216431144) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 131956697071716) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 7674593220167616217120) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812111379) (lf 131950724448368) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 981879284820557868) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 7969759126551875895304) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 972868785957175334) (lf 3211535) (lf 3211535))) (node (node (lf 84628054252196339615170568) (lf 1026932871938015256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 1053967664244621366) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 693631315408535564) (lf 66526426865737) (lf 66526426865737)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 981870488727535644) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 116556286312532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7453232285785140805654) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 112159514787894) (lf 139275) (lf 139275)) (node (lf 32438613270563) (lf 15301640232) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634004080183119200394) (lf 5534653800828964536328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192107185) (lf 6494001601647080685604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980732527781374738436) (lf 102258474024984) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579145) (lf 882780300735184904) (lf 132505178579145) (lf 132505178579145)) (node (lf 3522841) (lf 7969876242132420296752) (lf 3522841) (lf 3522841))) (node (node (lf 6862900449933387776138) (lf 14630469656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 981886979388653626) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275530) (lf 7969759128750899150860) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227973))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 900814488306286632) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 1053958869091172436) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 7969903249436533407766) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 109960223309896) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 7822230229749414133804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 666607518621007880) (lf 130305886871749) (lf 130305886871749)) (node (lf 1693419987324829752) (lf 828752498369429540) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1237015) (lf 94566053412888) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 125356405981236) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 6051198665889813790732) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195173) (lf 7969885253729721565240) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 128650914381848) (lf 121506572230805) (lf 121506572230805)) (node (lf 12752191664) (lf 1053944575440011322) (lf 12752191664) (lf 12752191664)) (node (lf 14832804045) (lf 6272568606372032331796) (lf 14832804045) (lf 14832804045)) (lf 3490125)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 1026906483658768412) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1080973869248725064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 7969786154746709934100) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1138699) (lf 10470088732) (lf 1138699) (lf 1138699)) (node (lf 95668720124038) (lf 8053506088) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455614601) (lf 125358956118106) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177901) (lf 7305703371390492999706) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 15704580202) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577765) (lf 954857684774584364) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 7969732104954111623176) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 828753597881057318) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 954865381221548056) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 704566) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178801) (lf 936856481612562500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 1297054836638023696) (lf 8043735265026314502172) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907840311429) (lf 13691191372) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 693636812966674454) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136398098442) (lf 131948911853575) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57727649128485) (lf 112158239719464) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 983142) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 7305739403486046912544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 900805692213133336) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 792708308187611144) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 7969786166841337839658) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 14227767320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515700) (lf 8053899318) (lf 1515700) (lf 1515700)) (node (lf 12691760790363645214744) (lf 7969714092754625363980) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 131951865233436) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 981901275053113428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 7969759134248457289750) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647185) (lf 131950724382774) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 983080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 747687705076613156) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 5771690008) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 900818889574252596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118984) (lf 7674755336560062316552) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3277083) (lf 7969903263730184568880) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539877081226) (lf 15301640216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1432179319744348190) (lf 119859250413626) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610379350219) (lf 7231952416195958210572) (lf 122610379350219) (lf 122610379350219)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 1026915279751708712) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 1080983764853276758) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 6272613645666841002010) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 13691347020) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 7231799291609604079624) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958079) (lf 936838889426518052) (lf 1958079) (lf 1958079))) (node (node (lf 84022336846697872777953286) (lf 12080021528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 12080578612) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522515988) (lf 6789068428839538032652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227943) (lf 7674755362948341383224) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 900805692213231644) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 116561655005256) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 675621314945531924) (lf 1826911) (lf 1826911)) (lf 3260753))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 990879889489035404) (lf 85769960357916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 109959216545864) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 6272613642368306118676) (lf 14967070927) (lf 14967070927))) (node (node (lf 79790579942186610048679940) (lf 85771235328024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682631049348) (lf 98959670804520) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745221) (lf 16107044950) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857723322570) (lf 6493992588950267789338) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 1187857) (lf 1106006) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 7822257251347178405932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 6272586614173472079880) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162371) (lf 765703203097755686) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 98964099989528) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387139475112869908) (lf 102262634922038) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 7674512144379207122956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457321) (lf 999900279326097464) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 7527172387765978988572) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 8855392030659290234956) (lf 117111747289283) (lf 117111747289283)) (node (lf 15839568068) (lf 7674728321559367811092) (lf 15839568068) (lf 15839568068))) (node (node (lf 1155211) (lf 3624206347) (lf 1155211) (lf 1155211)) (node (lf 31338833174565) (lf 954873077803057192) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 1026940568653824090) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 7969876230037792391194) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 16107266160) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 8855392013067104190508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 7453232278088559411208) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 7674737338654227218470) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 102262634922008) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 119854821228598) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 3391797) (lf 8191327257303536304202) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 954848890963263516) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 112158239932492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 6125057705276382412822) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112710479093893) (lf 11543830572) (lf 112710479093893) (lf 112710479093893)) (node (lf 57728186064937) (lf 116556286296104) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410416455883) (lf 125352379465828) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913600174) (lf 7969876233336327274528) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46731190509587) (lf 85768752300056) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 1080958476622889004) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 828737105206640648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326229) (lf 828755796904312874) (lf 3326229) (lf 3326229))) (node (node (lf 120407194837147) (lf 119852807929880) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 112162668904506) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564360392) (lf 738667311682322444) (lf 14564360392) (lf 14564360392)) (lf 3244351))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1026906485001322524) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263121064070) (lf 14228062292) (lf 113263121064070) (lf 113263121064070)) (node (lf 66528037642313) (lf 7969849206241004863510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 8053899304) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 630578721601978376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7969759141945038684196) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 810742494416699416) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914660876304) (lf 8634031088580233429044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823225868432) (lf 8191327221019652587528) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3490077) (lf 7969849224932702535736) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 1053967664244621336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 12483231802) (lf 1564847) (lf 1564847)) (node (lf 122060556427418) (lf 7969849200743446724620) (lf 122060556427418) (lf 122060556427418)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 4228128799) (lf 98966515908636) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 128656283091016) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 720657311219318804) (lf 7181475939) (lf 7181475939))) (node (node (lf 79791760605869320014209030) (lf 1138712) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628540153895) (lf 102258474139688) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 1080989262411497558) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857655943338) (lf 747682207518474266) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957261) (lf 1026940571136852058) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 8633913990591875072044) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 720650714149552136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3252619) (lf 7010591501604692099110) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 116553870131224) (lf 13745439023113) (lf 13745439023113)) (node (lf 12349513892) (lf 1026932871938015286) (lf 12349513892) (lf 12349513892)) (node (lf 118761551593620) (lf 8781316788803793485836) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244331) (lf 7969903271426765963326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 14966579351) (lf 900805694226759708) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 112158239801420) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741613220) (lf 7674755343157132083220) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1155085) (lf 119856096297000) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 109958008471592) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 1080983765390327898) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833839) (lf 738678306798600224) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202705) (lf 1080989264223535204) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 94566053756972) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 6494019600652427411464) (lf 14027448519) (lf 14027448519)) (node (lf 3293453) (lf 909818391173873702) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 1053952271081603096) (lf 48930482233353) (lf 48930482233353)) (node (lf 66524279136297) (lf 16107044918) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 7010456379322219577356) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522869) (lf 8781623070961850581072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 87650737709102135901454371) (lf 1080949679992782876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56629748359235) (lf 1026937269984608340) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642343) (lf 738672809240461334) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 12080701492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 89464347826474012186542088) (lf 14630469672) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 129207314800843) (lf 131949449314406) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 7969903254934091546656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465157) (lf 94560953106456) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 1080962874132054068) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 7453367386077380771848) (lf 114912858317001) (lf 114912858317001)) (node (lf 3277079) (lf 972870984980430890) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 128649974693912) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155389082) (lf 8634031091878768312378) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564360392) (lf 747674510937079820) (lf 14564360392) (lf 14564360392)) (lf 3547567))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 1053928082765594652) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 1080980466318491732) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807456308923179341512744) (lf 7674737329858134196246) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433745) (lf 954873077803057159) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 810742494550982700) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323595) (lf 6493920521460625080328) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032761) (lf 7969786163542802956324) (lf 8121032761) (lf 8121032761))) (node (node (lf 954862087519248530) (lf 11543085080) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686289) (lf 1080962874132316212) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 5534689831825006821388) (lf 6107586627) (lf 6107586627)) (node (lf 3277089) (lf 7674728341350577111096) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 131948912361496) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819308705) (lf 1026922977675739194) (lf 12819308705) (lf 12819308705)) (node (lf 14832853205) (lf 972854492306014220) (lf 14832853205) (lf 14832853205)) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 810733702887145500) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 8855464086054305038408) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7969741118750436147220) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 900805696709787676) (lf 109960357789828) (lf 109960357789828)) (node (lf 88859811120682653817520134) (lf 442408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 8053899350) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 7453250302382673575962) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125925) (lf 900814491527741484) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 6789140484234552836104) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188951) (lf 128649974431768) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 1053958868151468086) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 6789077436038792790028) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440941) (lf 7969885260326791331908) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 10625473221738958618640) (lf 8855355975473992138780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907571875973) (lf 13691043916) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 8781623037976501747732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 9060532264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 954875276826345512) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 15301804132) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143398363182) (lf 7305676353091263610912) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 774704900767711256) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 765686710423339016) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1080976068271767576) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 1080989262411497526) (lf 66524279119897) (lf 66524279119897)) (node (lf 48933972287513) (lf 6272613637970259607564) (lf 48933972287513) (lf 48933972287513)) (lf 3277113))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 93469629776035) (lf 125354795368476) (lf 93469629776035) (lf 93469629776035)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 7969741119849947774998) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 139271) (lf 1105974) (lf 139271) (lf 139271)) (node (lf 58826892337187) (lf 835624) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478226456714) (lf 5682227753418909384712) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 6789149506826970382372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83418980840614172431630340) (lf 109955994943512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 8855274923874838855732) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 7674737322161552801800) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162395) (lf 882802290967740464) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 1026940568519524376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 12482953274) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558297154224275482) (lf 765688909446594572) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260741))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 954857684640038952) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 1080980466855444564) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 936831192845123606) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 1053952273296474184) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 810742496698466348) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 5903633718300100444168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941725) (lf 882795693897973796) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 98959670804504) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 12080431156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 6124985642184786214924) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 8191246182614638837816) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 131949449314328) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752191648) (lf 1080966173204283450) (lf 12752191648) (lf 12752191648)) (node (lf 14832803997) (lf 6789077440436839301140) (lf 14832803997) (lf 14832803997)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 1080949679992520732) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 109959216676936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339044) (lf 792714905257377812) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 106507) (lf 10470121500) (lf 106507) (lf 106507)) (node (lf 11208507526) (lf 12482723880) (lf 11208507526) (lf 11208507526)) (node (lf 119310502125705) (lf 14630568026) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676941) (lf 8191147086930162090010) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 15704612970) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 8043735273822407524396) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 738665112659066888) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 8781478932684030279718) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846103) (lf 102260353220632) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835947558) (lf 125351037157430) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 47834326425623) (lf 7969669056758351577100) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211569) (lf 972885278631592004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829789) (lf 116558702215196) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 1026932872072429644) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208364209916567371814) (lf 6789122477532624715798) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 81000834017453136196747268) (lf 131948911853579) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31338833158153) (lf 14227767336) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 131957099724906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 7969822190140798730272) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 918820090991050776) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 11543707692) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7231952413996934955016) (lf 16040845519) (lf 16040845519)) (node (lf 3178773) (lf 792726999885283370) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1026937269984591896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 128650914381878) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 6125057699778824273932) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 10469965852) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986883) (lf 125358553464916) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227497) (lf 8781415873493153955862) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385035) (lf 9329115190) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 125351171489832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 7231754255613330292744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919390896) (lf 6494019616045590200356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670547) (lf 327704) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 941365585509941392) (lf 7969903241739952013320) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293467) (lf 7969930285327948841008) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 15704342552) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 125356808634426) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 7453313345080875483148) (lf 122610379350171) (lf 122610379350171)) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026919682631049378) (lf 94564845453352) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 119854821228630) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407546245323) (lf 6789122479731647971354) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433759) (lf 1026932874555457612) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 810742498980167724) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 7305586267904576503816) (lf 130306155323589) (lf 130306155323589)) (node (lf 1827007) (lf 972867686445547556) (lf 1827007) (lf 1827007))) (node (node (lf 84023517438318590189256710) (lf 1026919677798285336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 1026919679140855860) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 7010429357724455305228) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260711) (lf 909828286778523704) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 10469310492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 8412670170690432434248) (lf 4765294659) (lf 4765294659)) (node (lf 1576312102422495310) (lf 8781325800401094754324) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 6641602571436743295004) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 119860189937736) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 6789122476433113088020) (lf 14967070879) (lf 14967070879))) (node (node (lf 79791760533807327459983364) (lf 9060139032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 900818886352863272) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166948361) (lf 983126) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723322538) (lf 738675008263716890) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 1140957193) (lf 14630838362) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 8043618180232095678508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 6272613635771236352008) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 6789194543922755797030) (lf 3187075) (lf 3187075))) (node (node (lf 10134634630) (lf 102258474139672) (lf 10134634630) (lf 10134634630)) (node (lf 1387137825643986964) (lf 13422362678) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 7969660049559096819724) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522857) (lf 1071957873766760504) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 900805693153017884) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 954875279242330188) (lf 125907840311491) (lf 125907840311491)) (node (lf 15839568036) (lf 7969876226739257507860) (lf 15839568036) (lf 15839568036))) (node (node (lf 1269899) (lf 9328574504) (lf 1269899) (lf 1269899)) (node (lf 22542605918217) (lf 109956934729768) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819716) (lf 8855464095949909688410) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856929895) (lf 972862188887408666) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 1106040) (lf 14026940553) (lf 14026940553)) (node (lf 1062944631225090188) (lf 954857687056285740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 7969741112153366380552) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 109956934729752) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 15301640246) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 6272586616372495335436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424565) (lf 972888577166475338) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 981870486714236956) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1053954471044661324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 6272631657866327261206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 119852807929896) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 1053967665184194660) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 7453376406470775062560) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1053928081825431576) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 900818886352879668) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 8781478916191355863048) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162391) (lf 7453340383171314171946) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 704536) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 8633995063081749282874) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777876) (lf 6272640659568023879692) (lf 1777876) (lf 1777876)) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 1080949679992913948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113263053914246) (lf 8855464092651374805076) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642281) (lf 7453367393773962166294) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187979) (lf 12483387450) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 1080992560946429992) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 5534689829625983565832) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 765702103586127908) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 94561624227864) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8855392017465150701620) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 972852293282758664) (lf 5839167571) (lf 5839167571)) (node (lf 3178785) (lf 855785091249979448) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635340) (lf 1080989262411497496) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564831) (lf 1026922976467779642) (lf 1564831) (lf 1564831)) (node (lf 999920078253801626) (lf 7969876222341210996748) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3178841) (lf 548871) (lf 548871)) (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 131954818023496) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 8781388850795878055956) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174032212100) (lf 9329115160) (lf 79174032212100) (lf 79174032212100)) (node (lf 56628540203047) (lf 109955995058216) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 125352379449430) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177963) (lf 6494019610548032061466) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731785) (lf 1053962168901124186) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 6125057697579801018376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3260675) (lf 7231952430489609371686) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 442392) (lf 31337759301653) (lf 31337759301653)) (node (lf 12349513876) (lf 112158239719478) (lf 12349513876) (lf 12349513876)) (node (lf 120960574849172) (lf 5682272791614206427148) (lf 120960574849172) (lf 120960574849172)) (node (lf 3309867) (lf 7969930293024530235454) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 14966841503) (lf 8633977032190565351452) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 119860458373196) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273482311) (lf 7969903248337021779988) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42334217707533) (lf 1105960) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128487) (lf 1053952271081603112) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211819656) (lf 15301656676) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503521126143666995278) (lf 6789149504627947126816) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1204243) (lf 131950724382822) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 6789167505832317108232) (lf 14966989007) (lf 14966989007)) (node (lf 3326221) (lf 7969930279830390702118) (lf 3326221) (lf 3326221))) (node (node (lf 48932092911641) (lf 109959216431128) (lf 48932092911641) (lf 48932092911641)) (node (lf 66524279136281) (lf 983094) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106505241) (lf 7305604284502109274124) (lf 48934106505241) (lf 48934106505241)) (node (lf 3359031) (lf 1071975465952804952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 8412697168098940895260) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1053958868151484500) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 6272640665065582018582) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046286980976582794) (lf 12080021515) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 89464347826477860678565896) (lf 1026940568519524392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314768067) (lf 1080992561483350122) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454063665) (lf 972865487422292000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 98959536488472) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 98964100005940) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 7674728314962298044424) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293463) (lf 7969822198936891752496) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 131948912230424) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550750362) (lf 8855392020763685584954) (lf 12550750362) (lf 12550750362)) (node (lf 1794139) (lf 6789167508031340363788) (lf 1794139) (lf 1794139)) (lf 3178821))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 1080949680529866780) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 116556286443604) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 891795196571336726) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695889) (lf 981894679258415176) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 6862999537914772619308) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 6789068426640514777096) (lf 114912724082829) (lf 114912724082829)) (node (lf 8120901689) (lf 792723701350400036) (lf 8120901689) (lf 8120901689))) (node (node (lf 7822230220957683957892) (lf 1026915279751708696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 98964100268084) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 5682263784414951669772) (lf 6107586579) (lf 6107586579)) (node (lf 3326241) (lf 882806689014251576) (lf 3326241) (lf 3326241))) (node (node (lf 121506840682651) (lf 8053899288) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819243169) (lf 1080966172667330618) (lf 12819243169) (lf 12819243169)) (node (lf 14832853197) (lf 5903633724897170210836) (lf 14832853197) (lf 14832853197)) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 900805692213346332) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1026930674257133640) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 747678908983590932) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 109960827576454) (lf 918820095219302428) (lf 109960827576454) (lf 109960827576454)) (node (lf 88859811120685952419553286) (lf 125351036895272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 128650914381910) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 7674611231267590848538) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 1106022) (lf 5436088337) (lf 5436088337)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 7010501413119470108680) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 7969822193439333613606) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 131948911968280) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638441930775) (lf 1080980466318344246) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 7231799293808627335180) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457325) (lf 891820485338775620) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 10625473221738958618640) (lf 918820093944234012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 128656551526476) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 6272586621870053474326) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 9328967720) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339370061861) (lf 13690830888) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829174317131) (lf 15704342630) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194347) (lf 7305703374689027883040) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570224147) (lf 85765531074584) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 11543560236) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 6789194527430081380360) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 999890383721447462) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 112158239719448) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279021593) (lf 125352379449398) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426865689) (lf 6789122472035066576908) (lf 66526426865689) (lf 66526426865689)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 10469818396) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8634058127770183745620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 747680008495218710) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253969) (lf 1138742) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15704342568) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 6124949611188743929864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057660081) (lf 7010510435711887654948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980840616371454885892) (lf 112155286634520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 837768494790950964) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579089) (lf 7969885227341442498568) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195163) (lf 7674737344151785357360) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539944263818) (lf 1080983764853276696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 1026922976333447226) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224209946) (lf 7969786150348663422988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293509))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 94563771711528) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 14630469718) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 972859989864153110) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 981896878281670732) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 8043591158634331406380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849485) (lf 6272568599774962565128) (lf 121509793849485) (lf 121509793849485)) (node (lf 1933532) (lf 891802893152731172) (lf 1933532) (lf 1933532))) (node (node (lf 47832447000599) (lf 837768490630152216) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6272559594774731063308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 891813888269008952) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 774704900767809564) (lf 121506840682645) (lf 121506840682645)) (node (lf 12752126112) (lf 112163608428616) (lf 12752126112) (lf 12752126112)) (node (lf 14832738461) (lf 7453160227091591118868) (lf 14832738461) (lf 14832738461)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 85769960472604) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 1053952272021405768) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603336999258325028) (lf 7969822183543728963604) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 1026906486276390940) (lf 221195) (lf 221195)) (node (lf 11678310534) (lf 1080966172666970152) (lf 11678310534) (lf 11678310534)) (node (lf 119311039013061) (lf 128657491050586) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676909) (lf 792718203792261146) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 16107044871) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 6272640657369000624136) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 7969849215037097885734) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 12482723864) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579666835947542) (lf 8053768246) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 52232641372183) (lf 675616916899020812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 8412670146501176623132) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 1026932873280389196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208337187768711561254) (lf 7305631311597431685142) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 95118293082253) (lf 131950724382760) (lf 95118293082253) (lf 95118293082253)) (node (lf 57728185999397) (lf 1026937269984591912) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 15704457322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 828750299346173984) (lf 16175194287) (lf 16175194287))) (node (node (lf 84672462880915) (lf 954848888546885656) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 1026915281094344748) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 7453313342881852227592) (lf 1712209) (lf 1712209)) (node (lf 3195157) (lf 7231952432688632627242) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 1053958868151468056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 131949449314358) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495359512) (lf 6272631652368769122316) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 1026906483793362972) (lf 55528357437477) (lf 55528357437477)) (node (lf 927851487757353094) (lf 14227914836) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 7969786155846221561878) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 900822189384204346) (lf 385055) (lf 385055)) (node (lf 90068884532267570048622602) (lf 1080989262411497512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 7453115184498247565320) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 6789167521225479897124) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283283) (lf 125351036780568) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 918833288083767348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855378520966094717072) (lf 909801898499457032) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326235) (lf 936845486496284720) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 16107044888) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 12483084346) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 7674674273965792755724) (lf 121510733373595) (lf 121510733373595)) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026915284114751620) (lf 1053936877918584872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 15301640278) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245291) (lf 7305631313796454940698) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695903) (lf 1053954472319729740) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 11543167020) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040845503) (lf 1071946878650482724) (lf 16040845503) (lf 16040845503))) (node (node (lf 84023517546408279848181766) (lf 98962892029976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 1080962874669400116) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 7231790286609372577804) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309863) (lf 936849884542795832) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084564) (lf 1026906483658653724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 8634031099575349706824) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 6272586620770541846548) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 2214846491) (lf 7822194192156302082076) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 125357748158536) (lf 13624729795) (lf 13624729795)) (node (lf 122610177917086) (lf 7305631310497920057364) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 79791760605864921497911300) (lf 9060401176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 12080021544) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 125351171489878) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458493610) (lf 6272640667264605274138) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 102266124582956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 6789122469836043321352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3195139) (lf 7969786164642314584102) (lf 3195139) (lf 3195139))) (node (node (lf 10604437638) (lf 109955995058200) (lf 10604437638) (lf 10604437638)) (node (lf 1387139475112755220) (lf 109959216431158) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120960776315076) (lf 8191020978444014092300) (lf 120960776315076) (lf 120960776315076)) (node (lf 3162411) (lf 7674737351848366751806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3277151) (lf 1138823) (lf 1138823)) (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 13690912844) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369535652) (lf 882786897804951572) (lf 15369535652) (lf 15369535652))) (node (node (lf 1400971) (lf 109955994943499) (lf 1400971) (lf 1400971)) (node (lf 57727112241189) (lf 13422362664) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1026940569861783642) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856897071) (lf 6272631663363885400096) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 1138808) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 981879282807259180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 747672311913824264) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 891803992664358950) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 13422362648) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136309) (lf 835638) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 6493947545257412608012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473717) (lf 8191327260602071187536) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 10469687324) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1080976068808933452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 6789140491931134230550) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 704552) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314784459) (lf 1080989262948466788) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913489) (lf 7674737335355692335136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 1080949679992307736) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 12080037940) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 7969849198544423469064) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3211543) (lf 891806191687614506) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 125351037157400) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752216234) (lf 918836586618650682) (lf 12752216234) (lf 12752216234)) (node (lf 14564360392) (lf 6494001588452941152268) (lf 14564360392) (lf 14564360392)) (lf 3309887))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 85769960865820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1026937271326900308) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 7674728322658879438870) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187975) (lf 1053944576715079738) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 128650914381864) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 5903624711100845686792) (lf 114912724082885) (lf 114912724082885)) (node (lf 203416228479026) (lf 6789194542823244169252) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 810733704834072708) (lf 954857684640038936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849709) (lf 954862085102796852) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8781623031379431981064) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 7305793459875714990136) (lf 3211553) (lf 3211553))) (node (node (lf 1279038238836817932) (lf 125352379449368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 8634103149472806371386) (lf 12819325087) (lf 12819325087)) (node (lf 120960977551514) (lf 909804097522712588) (lf 120960977551514) (lf 120960977551514)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 13422755912) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 6494001592850987663380) (lf 6913024067) (lf 6913024067))) (node (node (lf 900799099506311300) (lf 85771235426332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 112155286749224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 128649974825046) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726117) (lf 6789167515727921758234) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 1080983766665396314) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577771) (lf 837764096744439852) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 6272631650169745866760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3318163) (lf 7305739406784581795878) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 125351036895256) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148048020) (lf 14227767350) (lf 12148048020) (lf 12148048020)) (node (lf 990910679573102740) (lf 6051207673089068548108) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3375405) (lf 972881980096708670) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 900805695434719260) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 981896877006602316) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482279) (lf 936830093333495828) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 42334217674757) (lf 1138728) (lf 42334217674757) (lf 42334217674757)) (node (lf 31338833174537) (lf 1080973869248479272) (lf 31338833174537) (lf 31338833174537)) (node (lf 972891882211803272) (lf 128658162139236) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110620845065368920025317422) (lf 7305658338692754096160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 9329115238) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 7010528434717234380808) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 936839988938145830) (lf 3162383) (lf 3162383))) (node (node (lf 48932092846089) (lf 13690830872) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 125351171489846) (lf 31339638497305) (lf 31339638497305)) (node (lf 66526426882073) (lf 7969687071156861091852) (lf 66526426882073) (lf 66526426882073)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 8855419025868775440412) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1080980466318360660) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 6789149499130388987926) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046286980775231620) (lf 12080734260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 119854821228584) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 5460866824533992112136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192107217) (lf 6272640672762163413028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83417800140907063963435012) (lf 3624206360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 7822257255745224917044) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 7969876220142187741192) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326231) (lf 828759095439196208) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 8053768216) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 954865383637680186) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3195205))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 94561624227880) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 8855491114249139077204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7674755344256643710998) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 7527082324569524437036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 7969660047360073564168) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500640313) (lf 7969822192339821985828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 954862087519248516) (lf 1053936877918584856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030833297) (lf 119858847760436) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 3359011) (lf 7674737348549831868472) (lf 3359011) (lf 3359011))) (node (node (lf 86322065875085) (lf 1080992560946429976) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416589985) (lf 102262635282490) (lf 12416589985) (lf 12416589985)) (node (lf 14832853149) (lf 6124994653782087483412) (lf 14832853149) (lf 14832853149)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 10469425180) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1053952271081848904) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 7969759133148945661972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 109960827576452) (lf 981870490002604060) (lf 109960827576452) (lf 109960827576452)) (node (lf 88859811120685952352403462) (lf 131948911968296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 131949449314390) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177933) (lf 765696606027989018) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 835595) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 918828890037256236) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7231862342004387381256) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 8191183122324250886182) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301641) (lf 8053506072) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772698647) (lf 116556286296118) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 7453160222693544607756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522861) (lf 7969930296323065118788) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 1297054836638056464) (lf 954848888681562140) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 6493947550754970746902) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 128652189450280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 1026932871938015272) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829040083011) (lf 16107044966) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090831) (lf 792721502327144480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 128654404042796) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 7969786148149640167432) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 1071947978162110502) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 981901273039798296) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 128649974825014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426767385) (lf 7305631306099873546252) (lf 66526426767385) (lf 66526426767385)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902627) (lf 128653330300956) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768226848774) (lf 8855419056655101018196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 7453250300183650320406) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385041) (lf 125353654517814) (lf 385041) (lf 385041)) (node (lf 32438747488291) (lf 16107044904) (lf 32438747488291) (lf 32438747488291)) (node (lf 8634058124478159274122) (lf 6272523563778688778248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124990160) (lf 7969741127546529169444) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 83418980840616371656237060) (lf 116553870016536) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941055115281) (lf 109963242962996) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178546321) (lf 891787499989942280) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244315) (lf 891809490222497840) (lf 3244315) (lf 3244315))) (node (node (lf 8043618171440365453450) (lf 119854821228568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432179320012783646) (lf 102262635151418) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558295504352788506) (lf 792710507210866700) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 11543085096) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 1026940568519524438) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 8781623039076013375510) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 13691314252) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 98967589650476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 6789077433839769534472) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958111) (lf 909817291662245924) (lf 1958111) (lf 1958111))) (node (node (lf 47832447049751) (lf 900818886352863256) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 6493920523659648335884) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211559) (lf 8781541992974418231352) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 85765531172892) (lf 121506840682637) (lf 121506840682637)) (node (lf 12349472928) (lf 918844283200045128) (lf 12349472928) (lf 12349472928)) (node (lf 995415378645057692) (lf 7969669061156398088212) (lf 995415378645057692) (lf 995415378645057692)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 7822257242551085383708) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 1080973869785677896) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727093284) (lf 7969849205141493235732) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 352267) (lf 1053928084040663068) (lf 352267) (lf 352267)) (node (lf 95668720124038) (lf 102262634922024) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455598217) (lf 131956025983066) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 7969822186842263846938) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 16107233392) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 6494001586253917896712) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449))) (node (node (lf 31338296188949) (lf 1026922976333217816) (lf 31338296188949) (lf 31338296188949)) (node (lf 11437233557518980268054) (lf 14630469686) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12617996333166656897094) (lf 8781325796003048243212) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3309873) (lf 936857581124190278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 88521290514576) (lf 8634031075386093895708) (lf 88521290514576) (lf 88521290514576)) (node (lf 7822338331541218279556) (lf 1053954470105104460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208364209916567142438) (lf 7969714098252183502870) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 112710479126669) (lf 9329115176) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112224777) (lf 1053958868151468072) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 16107110512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943823) (lf 7305766425083811184672) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 10469212184) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 94566053888044) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 7674674271766769500168) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 7453313361573549899818) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 1080980466318344216) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900403601361141784) (lf 6493992581253686394892) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902597) (lf 8634103132980131954716) (lf 29139809902597) (lf 29139809902597)) (node (lf 927851487757353094) (lf 128657088397396) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738601) (lf 7969822184643240591382) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 918836587893719098) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 125352379449384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 7674476113383164837896) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506990543024) (lf 7010528450110397169700) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 99516339626117) (lf 131948911853592) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360118928) (lf 7969930263337716285448) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3375389) (lf 972874283515314224) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 983064) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 128655343566906) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 7969822179145682452492) (lf 122610245001371) (lf 122610245001371)) (lf 3260743))) (node (node (node (lf 22541666230281) (lf 85771235328007) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 1080958476085461032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 835670) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900137643) (lf 7969714100451206758426) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 94566053494828) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 7969669054559328321544) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973728446) (lf 6789167522324991524902) (lf 15973728446) (lf 15973728446))) (node (node (lf 84023517546408279781031942) (lf 1053941275965161496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 12482723894) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 7305577262904345001996) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326247) (lf 8191327247407931654200) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084556) (lf 85768752398364) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6644342851) (lf 13422477384) (lf 6644342851) (lf 6644342851)) (node (lf 1576312102422429726) (lf 6789095454835348815892) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p37170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc43b88670e2e1f74042800908a1135e05484d6a21b01d41a08100a21712042a05109a15a08e2881c211013a440a883c2f906b544161cc877ca20704cc1cc90a4a1e743cc26b5101807e02da385c10f0a3a1c2a87fc2ab06c23fd482150fd8a2a01a4200847508a51c6e38d886721f71e741b050f9821e148c31a870aa1e343c407150f78fe6150a87ad075016543ce0168100a1e31ccc85580868e731ce407150ef80d206440bd50ed8ce21302875d0ab0fed1c2e162847b00d21c2a874c72f01c5439e3cc8360a1cb0ef41eb50e3a08e0a4286bd0d701c543867fa836090bb21ec42e86e6a1bf01a4152804301054376855879ca1b713f42ad50d983220434155832d0ef9422e0348045090e021282bc20507b11df6034908b10521df41478015000e415a845c0690e3e1d34845507da0fa0a5286bc7350f8b214c3e2505f8036038c82f87068f1b20a43c65063814e418a86ac0730456060a3e8c8670fa11f8e3e487e2a1a740a485c5075a0ea038a868c05d0622433e1278278a19b1cc40715061877a038c83081b89f8f038c2a38fc70e5d432e1a286d6a1930104034810d03ba021439e814ea18f42b41195035826e40d2862c069020a02cc04290c3a1561c9a860c13302f140de03a903685b3027c16c47a390f61e8a3dbc87b0f6d42ee3a48768a13b01c402a903096c701c485d4a0f8ffa1f24396472b8f1a20a4395497f8146047418b909c928b25144bf8b63028e283a4a2c945028a052451f4945937a05344a2429986820a6285fc7a70f0721643c1508781d203d48435037868240da40cc87b103121b6437886c8e6f1cdc071480190f6200285ec377070542ee0919086a1730ddc1c050b787ee41ce08d90728e7b1cf443c8718a16b14bc080477582321dd281dc0e901de40ea81ac073206942ce1c4827887830ddc1e0478981c6417c3c4478790ee1e1a858c2470c720a5a857c8670ef142b63b490ab90ce1c6a854c1dd0465428e03682ab2145429e0c88232a14b01ac071907f02fd0f061c0902307811ed643e87b4a1131e24844835ca147010404147a38f460e02392c8790e49428681f835ca13f186c825c6e7209620ba84ec05d018d426e43c8788a0fb41f43bc508f80da423a84cc20703be038c05a90758e5e21dc39147758146014c063471380a60154100470f8fc6038c38987388e0b1dd43be87050e1e1c5c3f09074a12f1ccc071470b81c61cbc39987050e161c5c3ee9075a0ea021a84ac0e308a61ccc849c8670fb942463be88290fc1423e1238290a11b10042ce8458953b2b9416a8a9ca117020c0028178a0ef41dc071508990f21e6a843c0550119421602a808ea10702a4840c529020141ee83d80e28e93219c3a4507f8e9241f64338732a0f71cd47f48178a0f3038c36590778e6e0d7c3cfc70f0f3d41d60048452a0e7028c0f9903a8e8b21dc3a2507180d6010c086819120df020c81ec0e3207a1c5a836c34d20d701d414c475990a61d62834c4910881414e8298774a0cf083c0bc506590ee1dd23aac8790ea9418e12782f68fb321dc3ec50618eaa417e43c8730a0bb1d9411a41d5814a075282dc1190119416609b81808e971d2c429877aa0af05e404190558e8a414e43b8716a0a308cc0a7904f8ece413643c873ca09721f442d4283814e0a0a7f1c0a91fc54126387877c909321ec42450478efa038c387873685070d24179427b84f6008c14150458942024a0ecc0a503b1410e123828e83b304ec0ec504186b640fe0718799207b21dc397503b80b6031a81cc075069a40de1268298a06b08a40c0409380e2024a819c025007209e27e0c0591f8140c6090808ca05f02940ec502d88521ec62f885868e2b1c543d85023a0461ed2807c5f5201d40ae0ba828b1ca540a6435902790f61e8a812c05d04f91eb643e87aca04721f43d050218ace15e280fc5ed0de90e760ba839c90bf217c37348178aaa1b6a401c86f10051d7e40b887d0ebd407609483f6903f207c41687bca0371ffc80cc87d102d405e2e990158dce206c437885e901721f440547a590de1e92809c3f520230dc41b48100a01f08f405f81fea01b0d24177456d868e0bc22b1c5670ada105c00d87cd10ee1c0a2acc55901da158a805c6230de6161a804c5650aed401e0108037087d40161e483cd2007029c127834905e140061f083c89fff01c4091808c9ffb08fc10f83f09f8b101c7e24ffb815214c420384d69ff33fe46af84731aa93fe67f78d6108ee354a7fbc35d1feb1dd443b87989fe70cbc1af83d70f321f0643b87c09fe303b407e823e9fdf12242388d56811f01c4090808e9fdb002400280010a2e11c42cc845102f63fae3ef8fe990a61d2a7f3c0f301f200ea7f2c0770a6211727f1c53309ad3f8603881290946023a7efc53b02013f762968fdb8442181a7ecc121043a08fa7ebc1211fab01c40464fd382423f4603884a1011d208643b88209f9f04dc0b44fcd80e2048c0484fcb8a823f263ec8fc790ee1fca7e2c0a90a62133a7e1c221047d3efe05484051f7d117e29580770922100c22f4fbd80e23ef27e0c071024a127c0474fbf89ce14a42674fbd8a56126422e4fbb84ee09bc01d4fb98bea1bd27dbc34b05e519de25c8676906321ec4184fb58972175a7d9cc610b4e320a14fc251068e0a7a7d8c5690ba13ebe5cc85ab1709) (ReplayFast.packedGroup 6 0x146441651d5805e060a8e9c4032329474601a8166a39f00fc24084e1239b02148e5d0c3016947263488688a38f00847ea51c5803e3f528e1c6b50d0d44ae039912a8dab1b5437a51c1866e425a8dfc3bd042206e28dec3df020146ee1a1822d223d46e634b8fb8a36f08b47ef51b5871605ba8d9c3fb08a146c635b8100a35f1a5c37a514b845201cc8a551ad846a02d43928766a3570e5c83351a98522006422951a7865a18cc36486ae9fbf0d447ef51a58a6e118a848d09108ad468e39f8726a343077c119519f893e156a8cec53708b90ede1db9114a3371d4c0dd472b85fe1caa890d0ab0e7e1d248908084a3330ddc1df519789c202d28cac52b08b9464e0bd870d9fd21c328c8c52b0ab507e608f81f909fe03228c7c71b010d463631086f4a31700e422051898782053a7fbc32d0c661b247fb8290a30f0a443bb877f0f9e1f8c422841b08aa169c33651858b3a05fa82ec82d20b943de41690f6a30715d40a85181880611928bfc5f10de945f68558086a2f714e48bcc40308b943be087848b21dd45de38887a0a2eb1b2c1b051738c6a45c61fd8452a2df14ac23247b38a02032a1dbc77b0f660eda8b6c35122d714e408051698aa21b7a844c32b21120b6a8b3c4990e69459606585f503f9458e3f98540a2c310ac8afc69b0c4545768638084a2b71ca48acc76b0465455e2018440a2ab1c543735153823e13f406551518d260c8a395c049048a02cc39582daa24305442d2817aa22f1c7c3cf835aa21704a411f510383ee1bd2880c05d063a141406550ff863a1bd287cc213105943be365851b0a8543b63d687a0a1d301547ea50e38252156a86cc19120cd432614a90c5a122114a84cc06d21c541f6036907c8ad7041c84c45638ad6158a385c0a10e1542ce19690f8a1630cb487f470580de1c12838c20920e14236088910a9ffb14642a34fef865e0d8243ec0a121d921ee050911690f30ce4881487780de42c2437c51f2119219e09890c890cb026c86248638bea3ff2430c0772241217e10490ee90b3082486c48578136440242ac0612165214e2458fee810f01a4043408380d2020a044c069011102160348084811701a404541b9813a06e2147c06d051d02de04d80b68177026c05d42db813e0b6a0ddc09d037506f604e81bc88ab01bc22a445380de114a059c09b016512f605084bc88a301bc228445980de116222bc06f08ad0a4e0368292852f01b414b429180da0a4214ac06d052905fe035817e82f701ac0bd417d80d605f20bcc06b02f112ee05084ba897f028425f40b5813602d205cc09b01710b7e04f82de8983028426042dd813e0b72427c86f10bd20ce43788328fdb21ec3f6479190f61e423b0c87b0ec11c2643387089023219c408477390ce1dca39fc8670e7d20b643b90e88e0721dc38147e590ee213a3e5c8770fc91efe3e587be8f571f2c3d547978f961e5a3c2c7cb0f091d463e58750900f20b440347f1905a1fc23b1c82d0ec5213642c884c907f216441f47ef90b21fba41ac85910691c4643e8710849721f4125484790fa211a41dc87d10751f263e48856908b1f24422482b8f9220aa40ac7c910291ff63e487fc8faf1f243eb482990522152421c8291085209e42988269027214c40947b390a61eca3b5c8530ed51c1e43c87068f9f21e43e7477190f21dc2373c8650dcd216e43186e68edf2184373471190b61b9a125c76f0495006e388801a8e1b1c3400d47098e12006a383c70700351c0e381801aa29f0ef4108833507a945361a486b507c20bda88ac06d2229419e099806b20cd45161039144853301d414c456d814e15b2806c0a72019133e05484ce819f028c06740cb8146032a268c0a909a1135605484d4853701d414d429d80ea0a7217bc0a705ed0bbe05382ee85e3029c17842f3814e0bca17ac0a705e9061e0398186812b01c404a40c981460322063c0a3018d033605180cc830b01cc0c2418380e6060a048c0710121074e05281d283a302940e841d7814a075a230c07708c1118e03b846288bb01dc22e4fe5880e3f927e6c0571f993f4e02c8fd2853f01d414f514b86a242d2851c207214540c60399030a29306ac11a5147843a41660399058a28b027409881dd0371428e087819d03ba431c85151438d221bd28a0c3070f4e1e5642c8794a27f043c851513d8d1a1b7a89dc1db047d44e634d86f4830301cc0c0503180a640c2860c21100da0e6486051378eca08e286bd0d707b5119603b84648f871d243e151358d6a1bfa3e3c8290f8d410e19c806d20851df61cb877ca08708441de904307b61de63bc88670f851fae3e487eaa267154428351318e461d4e43b8752a25f026c0848301009202ca896c0a5044e447a0c0c21d030144ae10e8100a25300e42225127849a09f23c4c78905bd3ede0538fb68e6b01c402b809081c71cd4071505b80a601c482d512580ae3f5a891c0571ffd4486095852b0201447e095808d8a5a0402015c02b0046023204bc059012d1d064298740a23b1b2c2a1511b8fb21c5a87fc06921fd446642e883c8e63038c3f38730a17742ec11c5117880243b283ed07d01c544561999042a22704ac88751118fb61f9e43c87e6a21f029c19f810089a702a4269472f80d2038c39788770e2e021c00390e286df0dbc080507f824e08fa3eec0e320fe05ea399c0e30e5e)) (q (ReplayFast.packedGroup 6 0x23f444f88b704fa1ef4494488381e200c483582f901ca02a405180a7014a369471a8e871d26220c74083011d1a0fa41b986d50dea3a4434b8e95073213744684883814e029473c803110aa23ec6fe8189110524ae05180a505fe0bec6d3490f84ba2436305861a91f7029c95f88fb03be078470148fba57e028c0538d7503ba36ca458c0a3014e36f40ef8ea6912f028c4508897121e22ac058835904ba36fa450c8b10e022282458c0a3014e02940da80b11d06369c17d8da48f7b02c412e8da08ec700c417c885501ca43a47a292dd1a1e04fc07880a9014e1d8c1f483730d2a1a3447d890b1cae24a23b1cd0f0152028c05380a507ea0f3c3b191f10d1a23ec44e88b1121624ac05881b506b2369a3b1c0a3014a1d8c16a889f116e23f448680b11d06368c1528cd28ec70df41df87bd0ec6345434a87011dd1345644e8d1512153ba6450890f1a2b029c05281b503ce4b447414d0f85f203c4072869b0d221a5c1b98d151a1e1c044954d158e0222f2687c0a704ba3a0c48682d51db6343c1558ece921b243444f402781ca007c7ea80f1006241ac07980ef004e029477488f90bea403c96783ef07d61bd434d88d5115e244c12e8d149dd303c4018906b05f2028c0528ee90de617cc2f7890125c607ec1f592e50152029c46a89071cae246a972c0a9014e1a22971c031027e215444588d5120e16d41be8567257a15e43ff91c30e22246c305862512253ba6072801f1faa03c4018906b014602940ff92cf07de0fac37a88d5115e345412e89130d2a4af268ac0a71a293b5625c86729a2b3a0c76f83bd1daa34541558ee89dbf3b7c72283991d9d4b8632d861aa5bf12e42e852dd815202942f585e6a5b70394077823ea5b315942d48578a5af02a405285e69e8b00bc00f81689caf0b5425c8e571e893c0625c8ee09caf395c1cc8f00a5ab182c16a84b90cf14b4e1c187ab10114b461808e8c9d07028c05380a51b423a0417e8e82a59f028c0528201259b0e241dc52cb8ad23ed28eac0ef23a94b2601f8082a58f1a6419152c585aa0f0c33a87bb909a1eea961c8350c314b0612e9264a57f028c05380a51b4a39e40f18dfca43b147490e490d836a24328e1c0a9014e470a95ec70112454aee1d588aea5733f341fb450d8ac2143295bc03f010a430c42b4db983c236e274fce1d1d3e07846ef4ab380be032a551cabd15661044551459f8dc2167a95ac7b5077d4ace126906aa56304ac2af52af80da090c38152ad8142147c41652ab858a4a5478c52a98672086484b52a7823a0c3406552a5844a0f140e852a3824e4a8610f8100a53f049c94ec22102014a6e29c8462a5330cfc1859297849e0bba94ad2951a720abc784529585860aa41608d26a527197432b8c189827192c3288645182548363288fad1e6218e47d04e778c161872719c4dd09b635f26fdc6090c1a2ec26fad20d08a137c66fa8df10316069473b86711cb137c670b81991be219c46fd4e179c2e19c471952919b0a06646b5528f8252046c6c1528d8ce24222945c03f09ba02d2944c5cf09754a1e8758542a50b430c0595183809e460a941c0a706920402940c5750b7149f6242857524fa021293fc12f026635b293ec73d02a149ee28080cb0d32157a3eec7070e311de603587dc85b30bf412382d887b30cd41238399052e1de41ec52798656091417d82daa4ef14943188452a4eb03fc076906b00460242939c22324e304ec0c1526f878a4032936c31b24d70474065526987e6499e0fa86f4863b0c740f9838e872b3c541ca8e52a4cb182430d5263907620ba930c8310c35427e304909e82df04e40e8416b82de00840b5525f8d1a1bd292ec8331095496e34a86de888f09b4312443d887a00942235259823e032a92bc405087d49563d58380a4a717ac2c45251900220c430c86e10aed493e139838ea49b213433c524b886a18a2924c1c90bc5491e217900aa48b1f3c3fa524382c216321b7c36706dd490635e8100a47f058c1c7523d86da0fd291dc2e90d0948e617483c6a46f0db436d5235849e0bc2919c60b0cf148c62b385d6a45f01b43f090932092425c0088290a45b0284290882ca457028c08d8100a453008413c500f8bea403c08080a303fd489e2f685e6a44b100c249845ca233446431d522380be0322910c7250fb5487e162921d880211ec90dc4532236021a90cc22102520232437c06b0b3a21bc7f5817ea42f0cbc1ea5215808a043c1628487010d484e19790d6a423042426f804b016d483e022846f08a6483688d8084a417014c0645209868a1b4c29786c2a40f04ec0c05205844604ec0e852038d8e18c43575201872a05e28ffd15b016547f61118182a3f708541cc8178a3f304e410d81e903a147de1c6827aa3eb100c8ce51f38216012c27080b6a3e31a3c344508985f6091484451ef86e603fc2ae51ed894602528f5c59702fd47a63698560a3cf0fbc093907303e6016c18d8317019245fc8da4df59bea062c0d28e709beb37d40cc8e2ca3cb17cc37a51e388ca12a28f0c399229d1e2604f83350f121ce400c87e308a1418604f833520c11e2604f8335077a1e22829d053052143061cc90c10e960a3a8efc4ff03ee03223d9c31b0f654776427881b0ba14596029897f062e459286fc24321be414c1475091a1220a4a8edc49b0121476629b8464a3af) (q (ReplayFast.packedGroup 6 0x486e3f38776a42f0ce48824e2f9d261bd2713c46f08f638bc7138e8f8ab63a4c747517da04e0e1a7b3cf67090e11bc7ba4f679ece11ec7b64e7d83c645f26d6cdad1cfa07846db4dad83c607746d64e0780ee01cc71e818b1c0d483e2638682a3ab119c2e451c581f200b48b751c388ce172a8d1c401097545f605a91a302a145be34b868d09a144e600c8007243533ee03b807300e234042398cfa9d93123476451318d2a188a86ec045010a417e20c90538f9e1c62822c6090c31405e1b683f6a01f1a7437a4f4587f6483a79fd17707013ba615082a51a6d22c645892649dc343741ae4edf9112240c2d688ee9dbb1f3c20b4edb91a6245414588ac9d9f33cc0cd8d069d4f064c6724e05831233da6f6cded035206440ce8df29bdb3a9c70281971bd93a9e0c581a31c753a5e14b874b02fd3a562c086f49d2703e407385610d2e156a69cc2a11a713a4623d8e729d1f13e437a4e8d80ee01d423d82b31e4534461568d109d0f0f841fa4e838bde1bd270dc149217a1ea440392d899d7386c67582b31c1d3a0615582a51dcd39e6139838a8cdb1a5c8bf42938d3e407a134c2430fb61f843b89049108609a414983a70cd9395e7ea802320d5391638e87df08ea114400480849c07082c90b4dff865a42623bec1970ef91c1638282909bfb042c10981e10b9e465c8988d0e9b7f17bc1014dbd87f611ac2284db3848636ae19d82909b4f15046d1d17d0fed24c602989309b4301648224d998a2a136c25d84171b2b1f443f44d2f8a721172695c4f31a2b10142674d0f826207840dd4d058662042484b4d038b9e06f21edc219067a0f6a67ac20f026605fa66bc06b042e1cda669c3eb078d30ee2ef8fc496c30ccc14b4a3d80c611042228583095928360f7816e92630464048492f909a2072496c8470f4118563d087ab0e2221d430a86f0925724ac4968941029228f2496c145029a26ea495c97b141a051c5b0492980e6060c0178100924f0df40da90168ebf182c3068c3a83cb1d7c0f24923895645bc257491380aa024a485c41311fb182c30c48fb843e4a0a47ac6f311cb07fc0fe805b0195236e312862300ca495a46cc2e30d09235e0ae838e91ab1a94306867291a31084219803a918f017c06748bd9a423c342378f0e916b3bfc78886711e35223645a80f1006241ac0198285004e223446c88bd125a22fc498488d8e02223245fc3ab05163c62446c8b501e200c48358027125e236c45f828b1e320ea444648b580660a1445a88bd125a194c49848b5918e199432588b4918f22fc327892e916f182c30d88b1a4aa20e2457d053010d00ce01988e49157051c96c40338066249a454c25d0c3d229614591189137226c6cc84db1b29226e26e84df1ccd223e200905e91170dcc1fb403391aa009c46380331116226c96e888f257a12dc48d488f920e06d44474033804e231c44580a9014a00cc44d92bd096e246c44781b50bce241a44bc6a30dfd12de34691c28067009c463888b0de6009c44d80330bda241c0da84b7111f029c05282d525763a3a019c0272576226c47c80b1120202a40518033003e029c6e682d5123647c44898445082a3762445c8d5111e235405480a711160eb444b86f30bea17bc47c890725ca246c16a84b91e7d228620a889f90b622764038576912f240444585b511aa0eb444b891b0dea1a3495e4897814e0b542e28f40912b201c42d48918d2a1bd2447c0a90146029c05292dd0be6241c100816311160eb444791f112360b5479f84b9227223e2447c8cf003e029c018891305021c0413189231dba0b5437a868d1235220e7028dff03be35e2343c68d0d0d009e4938027118e0a1495e48558c361d8e41a87a6850b028c053836d258d02be1ba8145070502b61ba8382804f009c47240998d6620a439b4027924e475405180a7014a009c04c8763015a223c05788fb1e8a4b742f888ab115206d40588da4815f223c00f83ef07d63f5c05781b5110622aa056c03105f203bc072828510aa08fc0564285850a03c4018906b014e3b3c4488edb055a3b92448c0a5014e3a04078803120d60fa41f7889e850b03c4018906b014e225444b82851a3a0afc78142858146029c152828519ea335c1f483ef1a5e34141cc81df1121225e07291c4912b029c0528e87054e3a5a441c0ef01ca17ac7a2823f11f51ef66c68da3073236aa3b1c099124e0b5437984b79236470c95e4099a3aa249c25b8098815f03c4018906b014e029471a8e871d1a3a446818399015d12de01392da850b0a941508d2a815f0aac4524099a3aa249c01382f900621ef4441809910aa02b647d889a81334af445087bd112e220c078803120d602a40518099014e1bd434b869512361d8c44e8edb11623b846de8ecf1d4e3914196889110fe223c44a84b5096e02b4057820902660a1482f48a18f7a220c078803120d60be407280a707d20dcc37a86950ec6227444fcedf1162224244ec25d115d1d8e078803120d6235c44e876311f5225e17c80f101ca225a441c2f901e2039416a8883113e225e92f8373112d227e16a891a912f4b5c92f80a9014e47c444b9143112a06d447a48979142225c48548838152007c0538031113d1ef617c80a9003e029c018888305aa1ef44958e83113f09f48f8891a8f7b0be407880e50146007c01880a506e61bd434b868d0d2a) (ReplayFast.packedGroup 6 0x473e08591ce9ffb04547fe4fef82263fba43dc51d10f521de19b887690cf06744334865807e2192924c5eb249133ee28a8cfaa60f089c73652f9808e4be246cc69311b14c163219264a5ff0d3c83552fb8d2a18923d9c11f0f65477e08d91de90af041442b52f38d1e1a0a0fcc05b03f14bc6030858ca5d31344202858ca5c318e448b52d98c1a19e2963c6390e094afe07580ed05e200e426852af8a760d2c080528585e20d241e4520b8a6e48928eac3c507e944fe1318306a20f052496c50db84c24b82868c64925813fe61a0829c9fbf192412e82cb24ca20c43c04fcf806a008413f47338e66000c0098df49f13093414d4f878d1e18927bdc191242d3dbe08787049ecf41540424f5787f611527aac11f019939fe29a834b0d021b0a382d1390e092d861238b609b733dec7c286711e85339620a8e76910f221c6dc8e7e834f069c6724f2393ca26cc20a89be9d8b19647624edf88ea0b62764cec90c9619945554ec99562193c60d4ec79c523fe2429ce291ac2214c6b24e29a58e38a2762c6670cc62b7a550c41508262a82760cc6d082a310a75fc6430cb2195c60d4c13982a304c6084cf9807e33e275cc07102323f7a748c4a31261399e08c920a9c7b01547e74e2f849e09f26d5c22702dd33ee1fe84db097515b6128856c99f3041494280828e7b014423f86170831055e220844508ce15bc042873d02ad334617483208f370cbc08b86cd1f8d1dce67781971bed172e2d485af18c511be012845c81eb18e46d5406780e6019c3cd80f508de11e423d8e7488df01cc0388cff08ee340207ac07300e21e6c033846708de172c67980f50ee5172e233847b00e6399c07a8e4088df01cc3cd806708ce172c237847508f6334467c8e2f1ce533e60398cf909f239a267cc0731ce53346233847b08ea01cc07c80e70ab639ca2e5c22f0f36019c2e5813f08ce03e4073807300e200b400e8cfb19a2078c71e855b19f210fc44c857f040538f62e5879b00e601c467d8cd103c608bc09f889919fb17d41014cfb80e21e6c03980670ee601c403984671c7a4bc23b9ccfb19f9099e393877304cd399e03984751d2133e60398cf908de11d47334eb58be21632759c1eb01911e6e8ea879a9d5f159c2bb4ea9808e4bca6acc2431ab13a4e2bf86f49d1f13bc37a4e8d8b9a181a736c5df03a539ae13c862891ff11bc7cc488783c607746d7479b8f36172c0c588888f37172c3cd8067031e1664443479b80e2019c47f806708ce4ba43cd4e3d81f2039c86d4e2789ce156a703c2171b6f16740bd406780ee3b7c0338f671dbe01dc033846701f2039c7ba848d1d1e3dba6d6c4e71f7e2206929843e80cf119c2e58edf00ce03d44404885842e05e2440c3ef1102062c1f5888100ee01d44428f271f3e3d5c7c4832d02220aac95f488580ee01d42468e8d1e463d547c3832d021e4afa440c07700e639ac2468e6c81eb03e407a80e71d2608fc7dc855a881b0aac19692be85b3389c24084871f3d019e76f85cb00ee4bfc75c80671d6a04fc703807700e638f403a8eaf07d222141cc8ebe80cf172c03b807325fe38f409780751d5e04fc76f8e0701ea00a489f832d0e2e1e1c3a291fb1d7e019c0ed840d1b6e36b495281d11d660eec16c440d8b963b7c97f807700ce076c09f8e0700ea3abc89f871f0f3e0cb4155810f01ce007488380c680cf01dc0398e3d025e04fc70380751d5e44fc38b8719209a1c94087804108ce019c0a8814f0ade0dfc7648ec7260a3b04207840d016a4bec6db8eb321a23aa495780a1110213b4762530580ee00b400e843f09b213f405a8db69d9301dc76453038ade0542980c5030a0a1bd297fcedf0b96067444452fd89fe1bd297cc1e325f14bee04f82470e0d4be608380b4a5ef011c0f08150a5eb1cfc3ab4dfd809e37f2979c1e3235939f602381071cf93b7e038807708ce3b7c2e48d5499f301cc0388cf908d233f292ac47324a94bc667c846d1a014bbe1cc8858a5db0c0405b4e279c4e3e42975c5fd10561d3a974c0f901ce3a3a973c74f10561802972c44d1e494b8e08782ab065a20b43bc8717000a020a3cdc07700e24b1c3cd52bba5763e4c2478f94a577121495d52db88de11ec23c8f9aa5a3091c84c52cf8ec6187a963c47908f611d47d4508f8666423a86fc2a521bd4afe10a91048f373fe46b2807700e23fe42388d608ee31dc43cd51c391fe35526acc2a11bfd337e6ac84df19bd389e2468f9492071a6c7dc45cb8b962454226890291ff353c2368d648b97249403b80710b96389c47f85b1238635547c992bb890e3e82713d2bf1c4e4aec2c085cb00ee01c46a492c71222104447b91af123f247c49252c7924a247c2c08890a57701dc03892bb259e355295dc5cb08ce03e40738077259e3e4c2408f9d0f62156a2e5c92508ce4b1c47f85b10b96249403b92bb1f414b1e7138925258e01dc2c18435122219747d092cfa59e2492963d2c7259f16ac48152c788ce03e4073855b005a007421f858300ee01c46aa8e299c52122c2468fa09c533e742478f9e923f1c0448f4e279c4e01dc71489252577194448a4e2788ce03e407392bb08ea389a95fc889010222b295dc071257611dc67852bb80e24aea95ec6f10e2221a295dd1d519dd495e3ef90931fd2425c007817aa4ab11b46a64d399a72349a2b5c09d0ad5)))) (q (q (ReplayFast.packedGroup 6 0x30d49e28375074e46342b393db0972138c20793d50c1a3022271ceaf2036201440481b30fde1eac2718383070202ac09f825504021bcc31253db9816103c7578cb5100e194443986f0a78b4f145d48b8527b312e420793bd203530d661a8bf5171216c41ba83a71866194430692bca7af07b480953d5909e206c9ea53cb8ba2318c5c78bf906ea0e9c62e8651279621ac37885b713714f2e81393cb07014f569de8fb4a7a707f4100811b01954f462b38fb4a79f008c01c843ea79b0dd41cd53cb9576096c58e53c99942159c63153c796f22d5c2d88b5ea78b2e3c2d88b848a1b028c05480e501e614329e1c56d078d4f069e0918d22654f066248c630b562fe28c6c5a70b622ffa899cc0f0b4a32120b6c16d226517469e085f30ba2058c8c6838ea78317cc2e881630b1917462f988910ba22de49dfc70116ed4ef60d99000a75b183435286748cf325e42d78b688ba317cc2e886792492072430193ad0bcd19e62e88427086a135421785f3112219e29ddc0a5014e0f2a33cc5c9277204fc0ad81850cf24edc38093ba8cf3277c5d683a50cf14eee65d8c37193e320c5d589dd097205d473853b98be616229dbd3b70b5e16dc5ff53b7934e16ac4e253b581da181a9d9c0ff01da0dca9d8c3e107e517462f985d12492072430185e71206134401c92848ba317cc2c685d107420f841f981e920014c7e19f82f08ba317442f9858d027e240c4488679994232f465f8bad187212e41ba83830f4e213446a8cb88cef15a45cc45d18ba217560e490008ba317cc44887011976240c61b86770bf20f8464f84b90b1a04fc4ee83b317560dd41c187a70f42213480c85d10baa1b840d98679059e0f2a33bc3e124920f1c37f8c9f17560b3c3518c83196e0dd433b85690c1a4c7a9d7c151209e08d29d6c4352757101426853a9847a0fd29d3c25b07014e9620284d49d8f3b1c9be53a380b6031a9d0c79110d54e7e34c86f4a7332d8c36e536984c64da29cbc3410db147168e2939709a614d49cc539d806e00940b3539b823a031a9ccc3e10dfd4e5e336816ca50b4a141e65395874e0ec454a4f918912120c23b8f90a38b05b42f585e3039a471437a5393881616329c8c5eb0b0e494c202806308814e3e12d8ad8a71b21541c3538b8a6a1b729c2c5eb00ca4bc2995cc5b163a434455d5237a6560bc2735c69509a613542948535246e39aa9acc2f107be0f1a95fc569163105b695f83e126b21bfc0b69384913b23f444e8836a713159c2b28c7aa70f1a6436b53858a6a134a9acc3e10dfe0f1c29a86bd26b2135a0b6c69702d94e0e41487e0a7030e8c1c05251882a49429acc03905e14afe9ac86f3257d4dfe2ce8d869caf048c72b52bfa6f247161f08697238a1a6405486ff078e14d435e92bf02014df61f083c6a6f7210c3f0535ba6b620da9bcc1cd0bc54dde3068710a6eb0dd43885373909620cc8688a86a5a70dd41c047638ec60e1a865d0cb0dbd441e9699106a6e3154436b536f8d461b5a9b6c25b15a14dae02e80cea6d3098453b4e6b8072009473553678162138a9b2c0b1060d4c4e98982f09cd71014735536380ba03229b0c02501914d7e190832300ba032408f86dea6bb047c064535b900e15f2998c52926614d6637a85dd20014d5e29484d0a6ab10548045353880e14c426844f5894a0164256416d82da13d29a7c5670aca31da9a5c5a7190113d61b68321064613d487f5345879e48f2987c0e9261d4d0660393358b6e2762987c1d301da00dc26b52438be210dc9214e0d909620cc47e416da03e3ee499a816c903f207c1e1416da69e4d049889345261e0d2417b8023049e1bd49a5816d09ea0c9c1f48e0d26a33184926c70118c538369a8870114b649346598b7919722b640a686a504c238329a8ccb7175632fc45f8ad6a66b4cd4763534f806a00dc17b80ff09ad4d362a98100a6971bd498784ef06924cac17b53498af64d1e4038836a68b4d0437f834905ee00e426b854d246d4d0629a834b26814d0e2028622a46306d4918534185ee00e426b533f844604ec0e9533d90d6409c40083830dca15e299dc1290ac13b1e1f0930e90a73b1c429501b8ace48c480d8576a673182465a5337822e43da926ccb5175232f445f8ad4903b493440e533586da1bd427486dea66713d437a53318a6a1b6a997cbe1260a2f72989c33f2625408e81190b8a65b213c4258678a657093c31453298bda178a993c0650a214c961d380ac887310e413a8628a647154421584a8a6431e941c1531f909e212a98ec21b02014c6e3288caca6330dac19353178292053449f47bf8f7e0f0a98ac3a7129f0ecc1d8894ea6270d2c36c531184a20d1c17b530f9cfe1bfa986c3b907e54c2e32188b09b4f04446d352ab80f24aaa90fc51d243d47fe08391fea0c308448305165823a4592754c1071d5139160888e448efb0abc3be4d9987fa3662682c09b1a0922fe32988bea613045c8ba52a980da4aa28a4c10d22910f6610a83d8a5ef1464300486f842e21ba901c5252405430619c90c09fef0ab47fb50b1821e42c276fc53d1dbd3ae60518eb899a31a4c66852ed82624bda96dc04925d93a061578e809caf0d0472b525588f6495295dd2db2575340e1098d02a3d7085c8f5527b823e49ea949c6452525465e0859196a5470d0c9515201842a48028b4c69722d1) (ReplayFast.packedGroup 6 0x50749794d359a6a344c7408ed29e9b096c1644f4184b642e2777cf4d1dde0bec7a0541d8d121ae4177541582b200ea8a9c05f22a534d6a0a8d34a83714b42ad54198dbe156c29786d8a5c701b4971541790d620049e5c5771d5e4f2aa0ac2b705423482a09cd431e9e0aac78c41bf837e07eaa08c5f30076056c2c4540f9cc6062c6a34d359e0a3a0469a473380de1cca5e8c56517a14a5694a82c705860ac468f540d8d261bd2a00d4011e0a0acc69a540b9d922abc60c8653183d50262f785e0a80f0ddc1ba8b7ea80b22b43298914a8072b641458cb8a8030ab41628d20a37b1e1c3b243dd87ba46f29ffc7011f654ff605e836b0645300619f8372963314dc25645a58b4a4ff24e5cc7313e616a464b49699396169c2da896893972c642d789668b6713ac37a45a58b66272c2d289aa8b6716cc2d48c00a7fb31344de85ad17f94b3e9678380a04b409441753f7860233e29eac26304c22a029cac40308c143ce29a90f2a68f191c665530590d61bc295fc5670aca31e2562c565158945de0ba8e5ea0570dd49ed50258ad21c42802d3471d5d1966209865911393836825930496930f9c0e083c8903b15a48bb41f18ace4afa0e4c9d90b5e31f20b6c16d03e232bc6598701196240041f091b9036607246188cad193212e41e38c7d0c1a0b3c2b4881c925f24bc7da497ba72a2d241d6897a99cb093c8124c9da0220fda0b6ce0d19ca2cdc131816d200a327465e8c810ad22ea465a860927f1339667287010c1605b48028e0d20562ca45968afd167215a41ba866d27aa2c5240ec81d1f6940ae7068ce5262a3834131816d0be60dfc1f083c7059e40ac3c9830306a64fce1dc83f099cb383459d826302da4014650860b190a15a45d6837519c94f863ff8578a6e70ed44c64f3f92b60eb45494e0d82da3cfc7068b749e7f05b479f87011c1a2bdc5bb83e1200246e41e381c916b60b3c5b98b6f09724dcc91953d18bf21bfa9dec4230b193cfe79f8b78a67301942209249807209f2815c8330f4a0e1c1c0813f0dc64f842c6500583920f2437d92489e7f05b4706c163071e40140e481c1277a0f8412783c699cb1b9c3d583810c2b0e8c56c45d3882a4d6c672416d83e205b42e98caf18b638345b89001039232645d2856706ea1c046588cad0c1a4f5430a4e0d83e232bc80083e1036607240e083c713b232649de85b50ace093c1c7813f0af21ffc80c870127a232c430ad1b91861174e0b681f11965141e70693de82db40040e493f720564fcc0b68c8116522da45cc8c750c16098c1ba83a70ace3cfa0b6d3f320561c049fb9001039207042d385650a0e05b45d493390c2905b680081c903824fdc815870127e6141c2b285a70366182c30a8afd173e2eac1318ba70c8a499444e8e71105e102c2098b8920322e142fa86970ba617e40b6461586ea0e9c388889f0c2a21a41c086170de1141e2b285a716ea2ddc5b98645113a39c4205841316b62d5c2fa86970aa205b48b58506a7e740ac9fb9001038207241f083c7277a093c9fa838b071e0e8409f93fb0de221ac40093f2a7f7191432f8ad2a0574fdc800927307c20f1c2b685c520554fce2bc8567279540ae6428bad13be2b6465c93f320554fe61ba83a71e7d4fde5c78c49163a400493981c103920f841e393bd049e17144dc85cb02ea2aec12e8e48a7eb16d42d389c4a7cb20c4400890d27ca15e29f9c5b50b52321242dc37510b54fc69d48100a7df1594305889ea7d710549f553ed851639529f5c41317e94d1e9a38e76a7d314b430350f3815243ca9f3c375109d4f9609f8255071d4f8e0c58e5ca7c3102c30e53df8c1619d29eec79710714f6e13188b6968b2d141d48976a7b31834352934d851618ea2f2c603098617928b5c5330c0d152e2a5934c9c5b01dc8b5457b8af64d1c47e4c4b84c64b4a5c8cb91137605d462544e389c638b2765c4151d5e4d1c30f4e71882a2272271ce7103123b2a0f8c4e320020f840e481c1078e4ef49c0824f071e07c40f4889107ea0dcc07686c3220d4f5e2b2889ea797159463a53c381fa156a9dec3e1078e4e04178538f8e02327a9c0c0ff0696441a990c53b0c0d441e30386fe9cd714a42694c35a09a1f6a48dc15f04ee0e3a483c37504b64e02465d3d300be0802401c149220d138e2ea84e28ba314cc26844e38ba22de42e884e30e02233c46593d716ed174627185d119421c04482890727ae327a2e8c903100617446318c39279232f45d684b906ea406c4ef881b074a052499048f9a71e0e02401c90309c61c049de85671236200c37486ed11f212e480d881b0f4a30d45d58b3906ea4f2a61ac3e10d2a224473593c527764f0c1e48f2b1db630d2401c4e30e02246c48193bd0ace23e425c901b10361e944018eaf081644c45d58b3906ea0e9c9e5c38104b62b5a47cc3e111ee23e49e58c369237246c48c8cbb27af0f849e5c69511224f1461a9000a78b1aec2a786d6a77b174462f8c21171e31741ba860d27aa15a46245377849e4c7a8c6c7030f9a1062899c6950c55138e48185d109c64f1c5af8b5b16ae2dbc9ec8b74a0374ef42eb4c3583824f5a271d3cb120617442718bad1872303c9e48ca1197a0dd42078c3522663aba61ac7ff26ee32e2271c4e3180a2e7c59685b106ea0e9c64d86510de221ac813838104b62b2a271c5d10ace)) (q (ReplayFast.packedGroup 6 0xaf41588ed0856b0aa415182b51e1153ae94a8d3485533bb476c82a91de143162f8858e9c13465401280909c03361470081df1c1136d66be8d731afe149412183fb08d643126d4cdb503ba36a25bdc64b29d62b7c574864315c52b7656f8a8904c62a02332c25b04ba2dea325c66529da2b743258adaa9df1c0454b54ed8c8a195c57046658ca6197c3328cc0a9d753ac663864f198553ae324865b1995099e024830104ce4b6aa74c2ab1b95539e1c483f6a9ab010ca6a54e5858a022a0d6d4e5035a06540c98d40835b539467b81ad19fd53960d581a90322397aa71cf5902cd538601f80b2a9bf1a3ca23911ea9bb14cc2ef8d14a05316ac33483b10de240a49d354db8a6634526fcc1911bf1536617e832b06b5535e07d8372a9ab0adc04154d38802147422954d1807e0212a67c52927552be657c90bd1619533611381d09d4f08ac0c3419f833e08bc6f68ea71a0d40fe198903f2611532e6158175171953264a48701128d531e10490bb02f153160c481931af1530e04f832b05f64102a60c7d70e5947b609291eca97f1a7431154bd822a08d2a5dca1713f60a2c52a54b9830e061407494b780420242a5ac531080e1192422c6331b661dfc422866a84d318d41348452a96748bc22994b18026006484c54af88e21502a56c4050ba14e0e9c186aea9571a3c34254a98c9618f2a53c06b00da0e7aa52c6450c79525e34c83208e1b0e7ca4b806b0e19528e09b8184a9430d3c14e549f8452061aa4ec3dd078e443c1f840ad829a02b2770c10f1dc2021a401c375074e200a894c06522520a02a4dc5150a8552660328280a92f0e6c1cf821502f5525629984ce9cb7058c92948238bfa06ec3aa88229b3f396c17f8d9ea92717c42885331a6621adc341549187960fd410d946680cf182c41a884d00ce186aa47c065287152362e78e889eeb18e43198f749edf0cb47b7548b85d60b840b65081843602940949080a23b045c88e50f180d243c2a2bc0410262077408681bb28ae0212a44c4db0e79521e1cb82af2229521610b85971ea1520e2918dbca903145c2cc8dbc82a71d1c8268152811b0494038822d011951fe28e840108a151f624891f4a8f704c410381baa39b121426f91cca80b08348a4532382764c1a93ec04124f9498e107817aa30b085c8c24e9b87f611ac74cc575082d38de08f852909da032401284ce92233a6471b859d1d3519063208911073d457635a86d89ec71ad43424edb8bd6178a492c28b0c7d247e1cc8f629233043c043491584c24c2a488c59b0e2124163e8841891ef0a3431d48ef8d021342469c10d22b9230e2179130915b3c3c2ce8f169133062c0c48d0a91130ddc38847dda4c618f207cc7dd010d0076456892511a60072039c83110924994033d3df04aa0b3c190401da80a01d40398071003a21ac3788edb1a4e39540cc8888803b019c4778915123e039c00e884901f21a641b6947722d21a8c35a88f71232183433a8673059e12e41908323120a43fc2f780c881f3247c418806711de501448a80f901ce01dc03a8071005a007446190d112221a5499188f701963b6c6e580b111321bd42f78905099e3cac25c891928f31ad497954778d320db436c547582ea3952469c3ab11a551ce2ec8682a4771a4c91d530986624c22722c1891c8917962f685e488731a7c21c524b8d36492a75cc22d1d714b6e08492da838f17bc0e344478d3a111a92bc5eb0b0d055e0208156a243063c890478984221e2282bc33d20ad09a615e8268a0f701ac83d52138416484a285c06b24ad142628586f30a11431631c90c501e939161048f509beb1204022808490bf064472284751fd2217c00b80051be951c61b58365020151be031900702d151b602a8090a8d7482437f5469829a42f2a33c1292169490635d9240a8cb130c2f05463868a4a7aa30c3e507c60402a2fc1a31c3a35040c58e5ea8bb0c9c192836505ed4c6605e9318a577511c1b9450f814602a428751c3a576470aa2dc119019551662138622a8af1d5438c54558a52156aa29c21b205d514694c82f701d603fc1a5855b0db9071601d81c50791513e77d8d65054a3cc27a0cb5f1d5e2dba702c2d50605341e6f68d071c0a33b2496c2d51e8224b433a544d8f5621d4378544b884e16321e6c0a5014e0f32a1cc0a928714e2e11683c89e7315349c54dc19b823ce46ea82ff1dd537066e082fb060237426e0cdc105fa3b8a0e3c1c70bc5512619f82f2a88f0cfc1a28684a87750ec97d5445867e0bbaa21c05901254f0e07493c2a88330243298aa6a32f012c8cb543f849e0bd2a1ec3a9075e2d323b9c3eb0791068e3b981a3031a33faa1dc69511b650a2914c225205d3d6601a92289e533ca46ad82ab1eb150e6202803aa86f101499884ce8b632efc2d88bc89d47135420286289bef3a8c7048cef032237da851cabb051631727a8c12f02f53b0e1b683269d473a8c67f819d1c7d3a8e0c4818b1a1138967618f1f1a9e3d4471290a31d4519de33b8b9ea86b0db419083f528670d2417b54318ce20b6aa17c567113d50b67668d651ebe39d442c8f30a85708ac09e54298d2a4bcc344824f28393f9e2f781c71fce509e2e885e69fcf17bca0485e309a2071c7f354258386178aa07d33109a5387ea078e1ea8473eec0ac838ca8430104042541f908e19d2740c69505ea) (q (ReplayFast.packedGroup 6 0x36147e98d7c8adb02746b680a11b02027c6ba835f0c6a362c6b985350d0239fc269856d0bba4e7aab9c6311afa34a4236927726f74dec335557188020ff46bf8d7d2adb125404b52d1813e4b4287dc12521f6119c39a50fba1f6044c8928d6ea1f73624364833b2ade55b487d556f855a3622ab6c6390a4a424c8578453003203d2ab5c46701254b1e08b833b055611d496354cf89ce533a7fbc113041a3fdaa09d54b236d480e28e85171b02360c054808ca1c343846ba908f0efe1f24357866f0ce236048c7c5df1ff5438629b822d00e24a0c0908d6f0412480a850c0d50c660ab4847877f0f92428433786711b0255ac7fd50a18d920ab4aa5832d234e146c2938d831b0e428400382471aea0d24046918f199d42863648633055a0cb487082909fef1b2431982ad065a428404f809d002235d46b68ff705220f141a482f90efe0bcc3e4866f0d5d4286196806d21321cdc8508241048e20a417c8d750d5e49bc806866f250922be31988af282555ae10280df2ad614f48b3928f1ade081c106956ca2cf14c403b86c90c660ab419692831aea091c8478ff70efe419417d87c90e2e35c4357866f26a6139c6be921522ce333aab6cd870bbe35b2ab5cd8306be55a6a5a8d7e915f000c00888aea94b028428a872ea6130854901d2731ad544166b592912209429e14f8d749d9f0d7c6c4479b856e35c21afc51700de11cc7679309058a0ab415c8ccf1ae635c489290391ade35ec105835f24ee004c3cd435f9d9e4c2415c8d71058a333c8928d6f055a35cc81c8d7b04161b2c08b833106be0be428b806f0fc2424c41490972406027c337856d1ae93b3e31883310d96145c3cc87e50d653aee3f0871f24ee00240434e3f9b1238ee15391231ae136a6aa586c70d92360c6bb834310c123d634b88f49a1301840b448839b52220a578c2c5056e3bea503ca071a123aec0cb8e3e940f3b3c0cc81af1c75281630494a492cf0434853496392d22cea499c93312c6281c0a48a0492c705140a38af09267259c499814d12c550962f794249c4738cc7114e2baad238ac26f8d82aad3138426d8d809b4704446d1946caacf0fec93b55658a724bfc01c84649d833b046615563841216640be55618a2e11c42a3555f882a15ee2b2857aaabb019422252b7820a4adaa74c4db28da19c4a4dc7f50fce12f2a36c4db2935504e19d82b30e5d4a56051955106493b46088848b0a8e43ac0424e0f941e150a6f6c4d92321371e27693529a3f07341e44d138ef2142c686c01708a1338e66c8ef11e320a946a14cd999b20acc1538d1299b33b4c15f8d2085770aec76c82c71a190aee15d82bd1a4d33566718d1f19b20ab466a4d1f85660b146e34ce39bae53a46714d11a52a5004a094d07844e176c0ea4ceba3da1dc2674c11f09fe506a673cceb19ce33c41558e1499cf383c1568ce88ee31dc46738ed11a2133ce092946c97f7185c5fd4ce78ee20ae415f82a71a3d067e34694470d721b620c6cded1a0e067c673818d19e5556e1d18952aab311d42348d509f3b11fc7ce55578246025246dc8db0879555627785d929b53b563068ed49c0315942d385789b4b159c0a3857891cf0b5405480a3014e02940588dcf1b4a12e40da88e6910f221c700555388ca1292aa8c01f006209faaa7c5ef0bcd4dc634b93709c1f0acc1628e0ea83f1a7c7dc478f9c0a0b54a0f878e89cb02c4272554d8c1a15a49ba42d988f60b62768c2b3058a0afc768488f8a3a223a287c69b0a1a10ac287554b879a2232694cd710c2e35f2688cd111a19347668e86711a5155268498452aa8f1a6c31253e78ad212e49f3884b0ce555162f98890a99b00dc91394cd0bc147568ea8322aa87029c05491f086f70c9408e80c882830dec0a08382aa831c045d5553f861a1dd29eec30927ba1872a9ed12307ed54ee0908734aa730a1401955378bbe3f6a9b6ca8716e2097457b5369a6d24db459946e38dc60e023d1c7a30f5d210638a8840aa6b1f644065533a70e05b29f8d47127e154c69c18456a237446ca3f552f8c1254b68258618aa571c9497c55298e2e020aa93c7d90f9954967e5947eaa4713f49115521842a3d42a8fc1111be9284e52181491425547601a906aaa37155c36f4e9b809e3a6a81fc117207d54661bb951785aa0f0aa8ad4a11ff21b62a89c21b20fd42fe85f8f4caa23086c800463b86ea0a2c1d193a70c7620ec3d0550f84c20e8ca86c375116d542e1f083f0a317008c8c5550980b6033aa83c70113b9541634e8624aa07048411f55018be210d42c354638a76518a9c5c22727153c26145837d073534e688185050d3a2aca3b8c7711a72346a3b8c77105560a9477647719db20adc7844265821e0cac122804305f60adc1ad877104c95356a6a82b7222d53fe2f586f4a75f04bc10493aea9eb1bcc1914d9587fa12f46ca8418a8b7014ca2d52df80ba496273dc56925bd059e0308167039e0f226d4d4f51b52078473d54fd8d3618aaa7dc1390bc553e62f9858ca9e70e4ca7954f7814e0d2ca3354f583c636a22d4cc9313da16a463654f386720a52864c63506724322963c525258d53c62cc8e44a0bf01141fe84df20be3d3e08280869dcf082c08a873885870d2c17b42b58a56118a154c2b505860aa47a782a11e310b0e16182b9054e3c12161cee7055a3b4a15ac2b50586) (ReplayFast.packedGroup 6 0x36146bf8d7d0c6a0feca5995d50a461dfc6c387e3045611542cc8d6a9f7b18d47de8d7ea183415c8338ccea12308ac6b5506781d2025282bcd892b9235cc1599167021a35bc10e821b043e35ac6b68d7b0732415c83390c11fd2001c38e95caa0af57246b995d122ce04346b7821d1ad608846c3821f1af642446bf810f1aee03f407490572b76362c24b91e8a1230e64159863508f6167486480192121459eae895c91ae60acc10291671afe18d423d94b3067235ec9048db720ab41540455167abb2459c82b929b1b15482610f82291ade06446b55167abb248246c080a12b9235cc1598f7b1b0e574410280fd22ce362c9318d852bb6422c9128d7cabb757246b9806d040a03f40748717255a0cb48f48d76a4c757246b982b31ef6361c2479262abb348246c080a12b9235cc1598f7b1b0e574423384971b0a56ec931c08b0e2e42ac3a292a91af608a41128d6b1ada165c93f9262a41357246b982b32ba208147f28467092e12446be8045115e362caeb8333065a35d46bb86812411575eadd95c91ae601b4102906f013a35b411182252bad22be159833b115d5746ae48d73056603647bd8d870a4657446bf4f7bab9235cc102822b045a08846b58f7b1af5575e8828d7aabab0384ae48d730c6a148c14a8d87045608b46b595d3873235eaae8c0d92b9235cc10295d31af657446c3822b044235ac7bdcf7b1add574e1168d872ba3147cab555c7891a571aae7c113021e57366b78843199d36de1028229044a08b46b5927f1b6e361a8b6c33122d9572e04180890222121c23d8d831afa117c6bf5067843a086c6b590671ad9535610f8229044a35bca6a8d6aab9303ec14e55c78a3243c2ae2c0fd01d2570e24d95c188de0242adfcd71057e3622118c0e901f656ec6678fd5004608c44ffd06b1ae508c66c295bb199e210c6b781951ad6088c6b6809d03f603a47ea80571ae2081419c82431b120a9cadf9099046227faadfd5bb199e03a47ea8d89004a03f431a84651afd56f630088270fbd56ee6c29291035608746b750579b1256ec6b7821d20ae4a42addc1ab1b0a415eadc80fb20ae0a746b955b98a4a146c2908d7f1b063604adbc4971fc9415e31982b30676081482b8d6b043a35bc08688af08ce11ec243848d1afe35f48e98d82a0af0cec0c88d6f043e35ec1cc82950ef61f1482b55b58b3a115aad9d4a11b15535686c8d6ca14f333c6bd832f021a4acc6b894d505f6429a838d0712b630a7c04f8d74a34f0c2c1b9516d8d920d828b3c069067618cc84c882d000e54a2850c0772a9604049418329069a0d0c6ba8d731aee027c123916d0522043c6ff877f21421f2424691a71b0619c48b38d80ab5f0cec28986b2ab5b0444878557b9faa333aabac53908c9461e093912a9a5314541fe84bc908b1b1c6c448439fae008c14d808e8ddf126470442bd8d9a51b2134c399222a1dfc3f185991ead023e6b98d890242023c6c582691aee448c04a8fd51ae2119c02c82a71a520af44228d850d8e36d424c8d8284d31bbc6bf8d890d920ab40908095224a119c24a8d711a522112047cd731b1204841348d77055a1bbc6bf808f1aea02548928495093235c4694831f1b060bec42186cd0c561a5453f46ef9b120ab415e8d852af6360c7e08d7d07f611dc31a832d02423f54892803d1ae234a41219186857b362409091ed012a44946c1849b1ae20af46bf42699b12048437791ed012a360c24d82691afd1bbe6b98d851b120fbc1f68d791af60e4c15886ef15310af615e957b2ae956a6233848708ba100c6be51eb87fa5222047c539024201c405388fb069635ec080912b0672088410d8d6b1b0e0e6493f808f0e9a4124ad48243051e0a9c6c4408fa3d6361424d808f2b570094697516daa9618d43198d7f22da362aad4d1251ae1569e3648d88ab4b085403583991d2e425c85290af002a0a5a74bc00f00223a5a67ac2970e9633d299bc6cb266d568e2ce95a18dfa361aacfcd792b3b0fa46bd559b8322395aaccc32b05f65352acbc59d1cad565610b8213041a35ac6b692071add564e23d8d889f8f14647e355918efa563e1f48d78ab1b40e46b8558b8cde0bdaac4c6331b11561e0388123020156161dd81db03a1560e105832f1059560604f8335212d55fe28b95738a2a35fcab5d4b51b01444e19683331aee444c6ba537f880e3ef2922c4691afa0164ab552038c6a362272bc1831ad500ae1268d710e7a00aa421cd751ae235dc18f82fb10851cf61288255024635dc18f873c90870ae453c473d84a235d417d8d89057229da335c5232406361a2b6c021011d0af61fd95770a2e552c15e82690c2e35dc08b86cd1cae18d46b9834f0ada114433585351b0251b492294888cd70484038912b020235ac110937e8adb185c02883fb0fb61f3ca44873d1b0213643f187210fc2210cabb937b199e0af413485351aee1b342b6866aa6f70444043456d8c62362c31a8d73069e01d43f187212126552c28b806f022e48542b68ccf02420404102821f212e0cbc6bd4e57a6f6114a134d57b1b0a3f4c6be83fb2aee145c8918d711a5201441f78d7904d2395c6b942bdaaf636147e98d7d07f6362c1af86c71aee448c6b89573057a55f61f78d78aaf70484224853d0b4655ec2528094aaf701647eb5579822e1b342a3557788ea11c42348ccf2aeb))))) (q (q (q (ReplayFast.packedGroup 6 0x124c6be8d890d8e51b248cc2ab1232001c1474f679086126c7b38d6e8e971d2c5b0475b8eb61f1c8f05549855655eaa8ec2c51b113566ae786391ab235c476790fb1b0522be4578d88a9ab00dc23254c79ae6498ea4d8d889a07144c09680350a7214ec29a8d7f1b0e36042e78d030802498aa4dc08f055a0acc6bb9587199d4ca626b932909a1522637b8d86a86300a4017808f0206217c080852f1b054bde0478186a4ff0f2417b514f8e6e1f1c8a7526389820eecac544bf897e0ca4a8e417f82fe3faca3f524588ea491466744bf865200a40178035011e35cc19d832d0666362c6bb8d7524c612fc178836f0d8512fe6b983391af60cec6c595a11ae60ccc6ba833b1b161a046c0866f067235ec93f83c51ada0eec1968d77011e00bc19492632b0e333c01492a31ade444c6c180e1025a00dc2e78d030eae1d7485587eb098212fc00484011c6635fc9128d2f1b0a119c833527f9ae60cb46bb808f005e0ca493183391af600a408083331aea00d41b5900ca4c735cc19d8d8b0a6a360429d8d87066635d419c8d7b01c20374194812d006a1afc17b83bb078a35b42e78d030eba20ac2ff51138676362c047852f222548261f48d76a3f70fac6b750c18a3614f46c08e2b218219c41fe949a9f8f08347e351738c660cec15982910efe1f24ad75167872e0e64acf4cf58676167431c8cf4a213146c19e909692330aac48c48459afe21143188d88908b35fc1fd851708ce114c84987f7108a3ff2864cd7d1afe0fec28b806f0152119c42f808f0a6643246c591091ade459c03881232b0e443488783431ae635d46bd863904165524ac051678a7a12a2884cd7f0a2e119c42f808f1086049c667910d1ae618e419d8705055e55f2864c5330a7a023c1a295870951430642f853d1b0238ac85dc5150a8142d629c808f068a552cac35091868a42d2833c10d20ab06ac0424f7b8efe41943f1871708a600240444827866e50c2285c50b08a11cbe092809488ab023c19483312b0e35da144c6fd1af5023e1448ccf011e119c8334289811e11546c180db891a3622047c4551b06217cae48d73011e14646c380db199e3ef47bd40db88aa360c04785151b02209c6bf80db1b0a08c624d8fe481b757246b984551b06023c28c8d87045a35ec1158d6b073208846b7822724fe217c0ca94c6811f11546c1885f040a0a240478d6f0e5e333c1188d7b045208941168d6b24fe361c06d90551b0a165c0bd874f0ffa20547fe87010b7941563978ccf104e57146bf40db81b611546c1885f104e35fcae48d73040a03a40ca8d8509361cd4aab8d711ab235da118c4551b06217c144872f199e036c0478d6f104e35fcae48d7300da081407e80e90672038c3b582392b8608c27b3c1951b09036e22a8d8310be209c6bf95c91ae603f4050809d01b636046b68407044608941138d6b1af6361cad2859708ba126c6c2472f811e35bc22a8d8310be57246b9872f013a000c0078d6d044608946b58d7b03223d9c8fd472f811e35bc22a8d8310be0a24ae48d73040a3624159872f067235ec90491090115023e22a8d8310be0a24ae48d73040a023c10d821f199e35b46bd809d06723ef4397485f82220454ae64289904e35fc1448ccf20aa12546c48d7d10be209c6bf94b508aa360cae48d7300da081407d8d811c560ff42a087f70fea1fcc3e887e7105a522425e8333065a35c43378d751aee093c18582f0a0ab209c6bf80fd01d25702144c8271afe57246b9820501fa0a24848845d1fca100c6c08d7d014201147de90f0851357246b98339051a0a246bd920920aa5352848d5c91ae642446c295bb1b120acc93180032bad42464138d7f2b9235cc10284931b1235f4159804521e2217e050956a904f57246b9885f1ad608a46bd833908aa360c10e8d6f022a209c66784750a2e42443828fbd85663622413c82720cd36de23491b2904f11546c1851710be35ac1118d6d013a0814ae48d7300da08746b78115045235ec19c80e3104e425c849822b1b0e415c6c2859525ed217e22a8d830a2e57246b9806d040a36dc6c28fbd1ade045442f859d1b0e08b41138d7b1ada49fc19c8399013a425c83d90930322333c833905788ce12846c491731af9217e22a8d831f7a35bc08a85172b9235cc036820501d2217c66790571af608946b6809d212242ec84b909308ae119c04a50bba12211546c190571af608b46c385172b9235cc102832d1aee42ec23395bd08ad42ee22a8d831f7a35bc28b811510be555c6675091ab92480c6b9505788aa360c7de8d6f0a2e0454ae48d730672480cad24fbd88aa360c28b95c91ae6023c10d8221043e333c6b68d871af604442ce88789b6f11546c185172b9235cc2cc8db71ade023c10d821f199e35b46bd811110f136de22a8d83040a04540ca90bb1b6d38ee3b4823888ab57246b99057199e362422a8d771c76415c66788431ade459c6c290910e9e3ef46b58db71afe12648604db7832a57246b995631b6e574a7dec4551aee415c66790c91b1257246b980e90452448c6bd8d711faa0ce412180251f7a0a428b3c4551aee415c66784a32aad43263bf90918fc643046c49057199e57246b984670946126424f8d851afe35f431a8f570b2a16648488d8688ab362482b8ccf108635bcae48d73040a0ab419681132182119c2518499093e) (ReplayFast.packedGroup 6 0x73c03a82891ae635dc3be86d31af2567403b8d7f0a3a360406c80e100ea35cc07b80e70a260e6486f8d7106e60c6437a84e90abd073eaa5808f039e0d1488f428980ea0a246b941cf9ade333c6bb82891ae61bf466781cf0322429a144d2ef0511073e1a783511ae64bbc6bd4029915e35fc01480f58a4a148ca448d8a8053558c6b984c11b0e22bc6bf808f0052217cae786011b0635dc07f8f67068a0cfc3038d8b1aea18e45b0921b0eb500a64578d7f25ee35acab18d730982361c014802f01ea082410a8d6f1af6210c37e8ccf1b160f8c90c8d83258e0fb46bb40f5aac635cc4578d7f052e35ec07a834306920d446bb8d751b16027c12386392ade37fa07ac0f5039e1f0c6c540f5a5ee35acab18d73052a0e5c6bc82971af622bc6bf920301ea55bc90440f5aac635cc07a8d6d25ee35ac03584bf006a4b4484c8d7504860f149378d7125320be48208d76852b22bc6bf95631ae6130414a8d86852f22bc6bf92f71ad6558c6b984c11b0e0e6414ac295052e362c0e7853b240612fcab18d73005e498c83e4297852a558c6b984c11b0e03d46b688af1afe4bdc6b5806b097e00a431c87c3212e41f484990af2ade0a5c6bb8019048644b42298d711b0611d48918cce8f8722bc6bf956325c235ca14ad5631ae622bc6bf8295013e35d41a592e11b150a563e18d7701d6558c6b992f71ad601ac25f8021212e42bc14a8d8b069635d4aa49114852b22bc6bf84bf0c7255bc14a47c3aac635cc4578d7f25ee35ac03584bf068a0cfc6c58d750c72027c8238b608eb703d46b688af1afe17342ef887b1b011d2e29995368cd714cc2ef86068c0300a4017808f0206217c080852d1b05130626095631ae5130697b8d6b09820e643a58d7a898313046bb88af1afe18046c586390cd64bdc6b582170b3a12fc096886f1d2e42923a5c4c11aee4bdc6b583972b1d19ae4578d7f25ee35ac096833f068635d46bd83990e964612300c4c11aee4bdc6b58217115e35fc2ce84bf025a0d14a1881cf214a18041cc8d6f07da35ea0e7c0f51ada00dc01a809f014235d40e78d808c0313046bb834528624bdc6b58217115e35fc2ce84bf025a1de4852957b2989130697b8d6b042e22bc6bf859d00d612fc09680212b9e130466788431ade19ac6c586010ef21ce40ca87e31b0a415c0494601806a027c0508d751b02180439bc681058519aeae792f71ad6085c4578d7f0b3a12fc0dec6392ade06f2300c0f51ada22bc6bf92f71ad604b41dd83c51af60e648c287c31c051306ae792f71ad6085c4578d7f0b3a12fc15592030379073e29a868105ee073c26b41bda45e52c422c40f5837a03d46c595631ae64bdc6b5820f013a22bc6bf84bf025a00a4017808f068a50c426081012b0e049c0958ccf1ade360c3be81910a2e35e4abd907a898303d46c592f71ad6083c04e88af1afe01ac25f85130a6a14ec29787391b02361c6c187e3080216749228450837b35dcae792f71ad6083c25f809d00d6130439c882b2ac635cc0de83991af603d46c586fd1b0e22bc6bf92f71ad61674107860089834bdc6b595631ae606f41cc8d7b01ea362c4578d7f0a4656820decd77037a558c6b988af1afe4bdc6b58029005e023c2608d7b0e6e144c28b866b02024a3c66788591add1cde6bb84c11af6573c07a8d8b25ee35ac107809d115e35fc25f812d2b464292260c1bd2b9e03d46c595631ae64bdc6b5820f013a22bc6bf806b097e00d40478737219a21e48a790d70eaa1f9c2ce8d750776361c68182f70cde1a046c084011d1a130239bc8af1afe4bdc6b58029005e023c28985170202360c092928f199e4bbc6b741bdab9e03d46c595631ae64bdc6b5820f115e35fc096803701fe0d441a58d7b1aea0e641de875b229e06f428e85cd1b021b0426b40f5aac635cc97b8d6b041e02744578d7f097e18e429280f50e6e35dcae78d592ad6333c1cc91e11af51cde07a80ff115e35fcab18d7325ee35ac107812d011e0cfc1a18d751af6091c1de839919ea21dc6c387770eaa3a340de40f5915e35fcab18d730c724bdc6b580f52b9e21bc8b38d7681eb22bc6bf85252ac635cc31c92f71ad6083c04e806b097e1cdc39c90490fc655acac58d772ade356407a8ccf0032001c22c817520dd562e97b8d6b2ac635cc8b3956aaaf70e64ace556b915e35fc29292f71ad6083c25f809d00d61ce43f187372092558c6b98639025a41ec83e82972ade00641218d7708a635c423380811f9a333a437c8af1afe4bdc6b5812d005200bc047810310be04046c1852d0a52361c4378d80aac700d414d54d587da35ba86bd2f71ad6027410784bf00d6435a8a7d2f71ad6027410784bf00d6453a8f0c343069235dc6ba95cf05564b427b3d2f71ad600a4017808f1ecd22be01b88af08c93d9e8dd812b1af644341cc8d72915f478497b8d6b097e04b4010803501fe03b428985370a6214ac29c906b1b0e36046c18d8b1ae6085c050885f07320e5c6bd8d7929aa1de4457809107d6333c0c88d6e915f35ac2338f67115e333aa6ac52b1b06217c97b8d6b00d6144c29b8d87042e12fc2988d81014220b438b91e1006e05d42cb84611b0a124c24d8d7d1bea333a8f0d2f71ad601ac25f812d006e535428985370a6214ac29c8d871b02360c6c582170142217c39c90a50ffa165c6c2846108ce)) (q (ReplayFast.packedGroup 6 0xac6678029011e060c1a04195aa9600ac667808f01ee0d146c1810110be123428985390a6a14ec6bf8d811b0e43f405090930fc61c84153921d008635c481b81951ae50a9e0158ccf04d30acc15f8d73206e35c20cac02b199e00a404782b32552022c6bd959b29a900ae1538d7f1b12552c15c8d73005603ac0768123024a526c6bb81951b0500ae1538d7f1b120ae46b986350056362caa588431ade01c40478269055a35dc07b8345115e360c0808d810a2e11cc29d84011b0e114c7e48ffc855b35cc153802b1b163624aa58071011e0ab422a81010a5e21e46c144559b120ab41538d7f0c6a00ac6c588431ade0d2c1a88d751af6423c7fa8fee84d30a9c6bf8d89057235cc31a802b1b16552c0388029011e11546bb86cd055a360c2978fc1020235f41a5835108da35d46bd91ed1b0a09a472b4455854e35fc0158d8b1b12552c038808f01ee22bc6c18d8110be145c239840108a6424c3fb85411c660f5602c8fd4857300acad942a78056362c15383d51ae20ae46b9873d25fd0ae66c4802b1b1642d46bb82a7024a360c36682b887ab36240158d8b216a35dc15381251b061b3407592b31ae60ae619682ad05721fec3cf850a857336240158d8b216a35dc15381251b061b34ae782b92ae90d7601d82b98806101c6be8d8108fe51b2153c02b1b1614e4aa58071011e04044218d6f0056362c1a88d7b04160d2c6ba809f216a35dc6c4834f1ae60ab403683292b9e1bbc6c186cd1fde1e6441685151b02101caba402b9b12552c0388029005618cc3188d731afe0a7c6ba86ef1b06217c28d86c7057235c402b824d256600ec07583f90806101c1538d7d1b02119ca7442b99b1200ac3198d73057203ac39e906a8573362401586311afe1bbc6c186c70a36217c3198d73053e35d419b954b011e0a9c23384951afa151c86087fb0a621e7c8868d7705720c7e17d835c854f024493a846e8057362401583d51b063f048f68d85063e35cc22a8d71054e36d222ac3d51b0600ac6bf85251b123f046be846d07f6114c3f0904908aa0c7c6b9812500e2023c87d8d770ef635d471f908e8ef7443c19f830b0a9e0dca18fc29f1aea36247fc8f891aee0c7c6b882b905f629ea335c331212d11561ea872f1b050f560158d7f1b120d7c6bb955708aa36140158d7f1b120d7c6bb84730d8e217c4218d6f094235f443d88452126361c3fb90c907a9115648b802b1afe362423986c710be1494037954b108655843fb87fd2126114c22b84010b2a36046c3866b0a66115439c43d5a8da3602015c02b1b1214ac6c186c7196e00ac29583d515a614c49b786990d2a1a5c3468b35195a30cc65a825d0c1638ac9ee43d5805614ac6c18d890d8e1a8c1a986dd15c20d4c2958d8301fe362415688591ae500ae6c4802b07aa35dc15682b91ae61dde7c48d7087ab00acaa5808f0246443471f8d728057552c04783d51ae600ac6bb8123221900ae1ea8d730056210c6b7906d1af6082c3778d830a361dda377c1250ddd1dde6c486c906a61a8c6c186dd117622e481f43d59b12552c22a88431ade0f546c3820d0ef635ec3bf8d772b9e1b243bb8fee8eff0f546c388431ade0834293954b08aa01c40478123221e35d484792d10efe217c3e48d830d66126436285608ef7149c6c4954b108635bc0478ff71aee0d0cac343d59b12552c22a88431ade023c1ea80df0416081c6bd8d6d1b5243821eacd892a9611541ea8d772b9e1b24285877780da552c03880290f3a1e64857922d052236cc6c082411ae2101c02b803a87ab552c22a8071011e048c88795871aea0d0c6bd83d507324bdc6b543d5a11e1dec3e287770fce048c014808f20860f546b683bb205e17342ef8d810a4255c443e450bab9e0d820cac32d0a2e11cc31a95790fee424c85791a88027145c104819508e2166428580131a25142e0ca84710a1522be29a83452b0d19ae6b7808f041a081c6c3866b1ad9142e10485990a15024e02b809290f7145c234917090f335fc6b9832d10be144c7678d8b0a76361c9229595240652ca43bc2171cad21be6c585351b0214ec6c3924508020284037885f0a2600a404782511aea0cacaca90972126565c22848599aee1b34ae785390a62362c6c0906b049a09446b88d7505724a323e1cff90a6e35dc23287c31b0a122c42f803907f2100c2038d7d1b02145414f92ff1aea362c36594e88f87482c06d8d7d296a01146c08d891ff235dc16286cd1b451d6e15595cf0052023c855808b03064a42300cd6b042a4412260cd75254a35b225fc20b04710d061a0954b2b9e35dc42f8d83011e01e400288611afe04346b780d902060fb41f78d7b1af212fc6b980752122447c37f44bf858e11ec31a8f7b29e50d066b5810d1ade573c6bb81972af9001666795cf1aee217c6c180d9020600a404780ff068a0d0419f8d8b1ae635d431982b3211e1dfc3f180051afe11ec14b8f7b08020fec6c08d7d0306139c9488349893a156a002cccf25ee04346b795cf1aee35acabe95cf1aee0d046b982b3068a362c319833f1aea423c83287170ef63fa41a18d7b10be360c0cb9201000a0224233848723a635f214bc47b24ed0a5604780750e3e1e7caa58101221a0d3c6bb8d8b2b9e0b148b64289841a4ab20e7cd6f199e06444ad40f782564242070cd6f199e064406c80df01c2) (q (ReplayFast.packedGroup 6 0x4484b90af0e9220b43b2871701da03846be80771ae60e6490b891900ea01f413491811afd01de0158ccf00ee05de021877681e3093400280eb20d501de97b8d6b1af608540158ccf00d200140818011105a1c5c0758029011e41bcacd8d6f251e4acc03b8d7081c300ac667804501e100466bd92f71ad6001407580e70052027c0508003002235d46c080e11ae2093ca478d7d02ee03c438b9065048e4acc6b9424787320a3a0bbc00501d600ac66782ab13fd03c600281030056333c014808f052a020c947824681c34bdc6b58d7b0056333c15b95b11ae60e6445140778056333c15b80050206036c0434075a5ee35ac10a8005020600ac66780690052023c6c1928f025635bc6bb90d9242635b4ac28966807b3ef490b402d891606ac04540058052023c0168d7f00ea001429b88771b0d001603a80f11b0600b46bf8077007a35cc002802b199e023c97b8d6b042a083c10b8d7b1ada361c94180a5236e35d46c586cb02ee03848584177805a35fc0158ccf000a00f46b982ab00ea4bdc6b582151af6023c03b92831aea0ab438b9065222a05dc4ac42ad81e2360c0168d7f0056333c002803d1ae60aacae78295011635f4233917880eb03c46c18075005a35fc03b8005007a35cc196802b199e0aacae78029011e0c7c6ba82ad1afa0114240829521e21c5c050801120ca3604147853125060d02156c31f1aea029c03a802d1afe01dc002803d1ae60cb40158ccf2b9e01a40478403055a425c0508d810a6204041a58d8b007a35ccac48916855b00b46bf82ad08ba00ac6678069000a573c01e8d73065a00b46bf85311b020aac29b8d87255a1e640788d830a7245d46c5431f81e2360c03a802d1afe001401e8d73065a00ac66782ab2b9e01a404f909721560a546be8403055a34bc81f8d8a855b00ac6678005007a35cc15580f11b0642ac14a8d7d005a35fc23384930eb50a56022848126f503c603a802d1afe01dc002803d1ae60cb40158ccf2b9e01a4047852b01e23624aa58101069635d404f8295212e42ac90a845f1af90a56078802d1afe01dc295808f2a9604041a88d7b04224c246b641bd841235ba078cd89037a03c46c08d8b005a35fc2958075000a00f46b9832d0056333c15595cf00d2023c8508295245a1e648b642959af608648d28d86837b362c0168d7f000a00f46b9802b199e0aacae78467092e1d6c6c4879d22d903c6016956880eb00b46bf8077000a00f46b9832d0056333c15595cf011e144c97b80f10c024a446bd92831aea01d46c181bd1b16117c6be804501061c5c6c490650c66423a0dec1bd1b0e001401e8d73065a573c0158ccf05564bdc07886011af600b46bf8077282506f6002803d1ae60cb4ae7802b199e0aac97b80f10c0235ec0168d7f00ee023c28c85270a3e360c6c58d8106a2420a078d5b91b1600b46bf80751b06125c94d4075aae600b6014808f00ea037c01640e18052023c0b98e5680eb00ac66780052b9e00f46b9832d0556480c1568d88805b060c6b58005007a35cc196802b199e0aacae78069005a362c31c8525037a245c84c907d105a001c0ba9528805b35ac03a8d83000a00f46b9832d0056333c15595cf06a6023c6c4852f0c6a11ec48b8f6f0e1642cc6c08d8701c200b46ba908f20ca1c5c0459215252235f424e8e26805b53dc73f8681005a23c48b485d080eb001401e8d73065a00ac66782ab2b9e11d428b92030e0900f601e835f069e362c00282951b061b2c1a9802b199e362436e82c5091a2aba01ec35f069e362c00282951b061b2c28d83471aea027c1a68d7b065203c403a95cf0056333c233831f1ae209341b08ecf1afe362401e835d8f86361a01ec02b199e01a401482192b8e20b401e87f306b90d860158ccf2a3a001214ac35f000a00ac66782952a3a0d3c6c595a706520d3c6c583471aea0d84ae7845521ce11be3f286b088ab0ca41a78d8b0056333cae785251afe12446c48d7d0e3648521b0c02b199e573c233866f0ce23604a678d7d008a021c38f879f2b4e0d8218fc043056e0bec88b8086852b0d7c1a38d75069e362c00295cf0056333c6c482c50d920a546b89089063e19bc338879d1b0242aca6792151af90a56002835f069e362c6c4802b199e0b1403a95cf0052093414a948f1afa485422a871e852b0934002802b199e0b141af83471aea0d3c6c580ff01e201d40148d810ce20a5490a8d7d00ca00ec2018d7f0d1611ec556435f800a00ac667835f1afe5474237435f86be360c03a808f0a56552c080446f8056333cac9835f1b0601d46c480052b9e00ac667808f2a9604042978d8b1d7611563cf916c86bf01d40028353011e3624aa5810110b235fc1af886f20d50c7e195831e800b35dc0028d88868335ec1cc8e56857301142408da2854f0cfc8d3426988ea4dea123d59b1add00160ca80052a96023c31986351b1635fc121c3451c5900160158ccf000a01d46b982b3116500160158ccf04d200140cacff91ae500160ca8d8b2a9600ac667808f0676090c88781011aea001484790650e2e091c6bf85250559091e0158ccf2b5200ac667808b010e011497b8d7d244a4a42121c33b2a9600ac667808f01fe144c15382ad1afe218429b85311b06361c6c086c7091a52948b982130432091c6b68d7b1aea0f1494c82431ae10ab623d8704854f) (ReplayFast.packedGroup 6 0xd4c9554d81821e487a30ac3a70c2935fe1d393cc9afb18149bc4d7b8cba4c6a6bcc4030b1935de29590e29aeb4bac7a84d7384f609fc12794f49ae3046c9114d6f892246426b6c11b1d650d1e2ef83469ad7041c8d0407d862e01f26acc2fd29c1110602f840509e611026a5c5df1fc5345e1a586812469344e24b91909a0711b4ab340998432026267bc34d05392a8630486450b4e2a8267ac40320d133b634c91e499c7507c0b649258caa2492667c6090c224632609c5f9089a167a5b2c3710d2a546a550caa120112d862579181095924962268924873b0df41ce4ab78d3e1bd2556c60926992a8e297808e95434b0c402428d8a5e47a20bec105007e020c38b87450fb2026c03482170a46381c2ce906f002e05f4146845894f710ac8984a118516281e0ba839e93ff193c9ec476384c21d8c86d49679d5a393c0c88d2092b33bfc1de8f0a8ce712e4497867292331a447dc48f58d1e18a2478c37d10b922ee28b85428ddf012c20b94c101691b8e1318831204e1b8c30d42bb80de1bba151c2bb054521f620a887c9173082411a48b38da21bd20d0c1a1297922c60d0918291470674a2b488f8c121b9a43ec377259d21e621594fc90ef1914458459f8b3e18f2437c1d103ae089c2f0485f9a9a13746a5484191363992288c51110822ada42cc03f0092012c68b4845804600d40b4484380724f3caa3844290832a8c288840f155114465508aa289af14442f684d70a111fee09088fa81b316e440688110fb21da422880df01b208d23f5c5230b2a11443e4d5350b711f0e7e287bb094d0afe15f86170112414c20d47bb8a52133a3cec51f0bf91e6e2429405215a419a3ccc1a1297a413c8c1478f826249f2152c339054a56b23c0c51f25111dfe050888e8efb0b549d646759e1221049a643bf8cea1eec1df477b8d3253fa3bbc27304d11d7609c81d28eb704e410d81d28eb3046c39ec05b01911c6e05882d50e1f0a2c6e2470584c2197c9c642bb99c60ac415d401180223b14382865d0ca23302382cec50e0a331a151cce305760abc1518d1a8e171a4490747058c263b149a346efaace149438746b18d3223d2335c035004209f230cc69305d20c9222ac15f08a9180634c836d0dbd172e35c91b08abb49843c0450b882a1862263cf651e860ef475044c184c222da231c69f064d1156138838e86c30d840a3814914210d86520814516c90d762e5835d0b6a31221afc52909da134a17dc0a90a664a72015c02b1bae370c17d8dd286bb172c642434f8436540a199c33313bd0d1e113916a8683517c07083411be6069467b43418332063c6764333a7ea26e2196c36d07e10c7e34c869f0ab906b60d68a06855b16141c7429182b2493a147c429218909a634e862884a31cfc0a842478b4e4d520e7c2d51e9506f62e48588834f17cc2c4849d29f1068e11d81ed030e04f20cdc02102b24f4a0cac69305d21a220bbc165270a0e3a07ac4c7239103c61388165071d039e352860d0f1d03860d1819b035e069a06dc519043220b2047c351254101f608e805d01963ee44bf407780e21284a084075822619aa01ec05523b500b628c810b09ba173c0dd875d0eb21fac39484bb001202d2015c02b1e760bfc776402b86020bf47724029822a475a008cc1325263afc60f400780be50e2002c011032a00b40038029011e0ce41998d7b1aea00146b683c5254a36fc8174005a5ee35ac03a8d79000e001407391131b0600f40158ccf005a35bc0c8810323563fa438e80db011501d600383391af60cb4904403d800a03b407580e5298e001c01e8d7b065e01d46bb402d800a049c008cd77000e0cac6ba832d053e35ca003c005000e004403b957f251d00460088d770056333c155802d1ae501de01592f7039e35aa016c0111aee00ac66780f10f35004600380df25ee35ac002810301da03ac072802b199e04ac0938d831ade00440c88d730efa35e41f48d7b24c6485a008c0f51afe00ac667851906b9001e00880071ae600b401ec02b199e40e4adf402d80224bdc6b5802b199e00f497b8d6b00fa06f4002807d25ee35ac1078d6d0022001c6b98077005a35dc081802b199e00a40708d752b325632070c23d254901f600880071ae601dc00281030056333c034817720dd01de014808f013e028404e8d751b0235b412883c524de4c4481786930bba1bd2003c0110056333c97b8d6b000e00f60cb8d79032247ea003c01125ee35ac0028103000e1c5c38e807d0ed635bc1048238800f00f400281030056333c04180770006001a03ed0650e8a4bdc6b580050056333c01483eb047a35e4a4391ab098101de00292f71ad608246b7928f042e361c081802b199e37d40458d7d2aee122c6bf920b1b09001e03b8d77007a4bdc6b58005020603b40158ccf00d220b484b906f25c61c5c857800701160a44233844d08c635fa03bc01125ee35ac00281030056333c0938d6f04125642016d2f71ad600140938d6f041204ac6c1810301da00ac6678069105a41bc38b8045011600b46be84751b0a48946bf403d800a03b407580e524c5004697b8d6b000a040c0158ccf1af608540088d77024e35bc0c88077007a35ca03bd2f71ad600ac6678005002235dc0938d6f206e35c483880758056333c81b95be802300ac667951d000a040c0158ccf00d24bdc6b58d7b042a)))) (q (q (ReplayFast.packedGroup 6 0x485e76385e0a42704740664fc98d320dbc36f401d803a3f2282bc01d20ad3b1600e8ec49547007455142fb803a0bea809c01d2025172e00e85caa10700748414007803a001a907c01d291d03de00e80f6811f00740475209803a4fc2901c01d29bd480600e94f6a3f70074a3851e9803a51828f0c01d28cd420600e9080a3b70074a4e51d7803a49028e9c01d28c5471600e9490838b00740e251bb803a50e28dbc01d28450f7600e83dca3630074a08454b803a152a64ec01d1939234600e88d091f7007447d510f803a443a8d5c01d253d46a600e9282a34f0074951436f803a0dba8d1c01d2455463600e9218a30b00748db5179803a46ea896c01d2259404600e90109f7700747dd4101803a040201dc01d007545d635a923aa2e720f49a6516b909220f26f2c5ed235d227e4038e00912b441444f8697203e2252385c6b50e15227e5fc889f22d610f488286b50d1a4f042e08c0722da45c45fa93eb14522c440588de4a2e33d54066811d0db545b635a9476a2d722548829115113f2efc9e08c0727d62ffc6058b850aca182c1be889ea2cf17bc9cf51158bde497a706c6091c19306e9289304912b2fe49e08c05220a22545df8c1b222945761278dd2a22b301c51481b50ace2e141be8b1122ba302c30582d5222a1ee41e1515d836a457481087ff0f6a0f0c1678dd2a2bb051c4d34c1b983646e4882489597f2306c88293c1283e2efc6028c070ace45445148b851816269c1be860b112a36928aac60d112945469cf914f8d6a1a5c88984e90dad448635a86d6a23f0b3c3424e059c0a243288ec70118193816702883898372fd45df8c051836301a88ac37d109d306e5fc84150ace445460d8b870c120df4323952ca22b445488bc65f0c8a2aaa88ac56718121054304952d06fa2e12554c6531551444e34686b50d05444609f93e083cf02c40f35105981a1c0460750fd8a160df482550fb819e231c02e88f4a1f3098c985467d8cfa1bfa876c5ed22853f8e346915c9c83514c1014d0b878a075266dc59d1fc5057e00e815f2829217e42f8cda835334040d48e408327065c0c98d0aa1cf0fec20b50e184e65412193c273064d379e26d84e11bcd437e2b288f0a1b305d442050d7a4be05b2869c6930d090a1e1be828707a20e6a864c169071d37be0a38dee8cb3159432c50c18d1e1bd285ac5eb0b1938669f18e18a167145c22850b18b9a06ea857d155073d429e34e91e488c7058c84440c5818a118a852cf0705663d7a850c0d5010942664028609258542561068234a123058ca7c4f03882a2a82667c60f199d355e2d39008982b0adc69246478c8e305466186611835305632a86491829191e5588adf0c8e2b8a47fcd571ac223fc7cf4edf9e060abc6994eb38e022b5a6abcedf1d66355a847c37d06ee2d1a844c5f30b1d41f60a38e00a0f7093414d5071a1da0e7a126c24d0c4941a665782d517b541969b4936c9ec31b1c3668f60a0af029498e4e058f2e3812829c1fb02da40ba7cec46d1f393ade7cd8fa108d23ea274ec4e1009611a41fd887b2a4e10626ebceb71bae077c74e50518a4a115a359c51b06621b2c359417f8b3a05fa507c51509ba150450780b686bb243441a88710de10cce1ae83329cdf01bc29290949b2f15d43f5489b8aea013c20d4841913621046cb84e11cdd413e891912507ed41261ae893ea08f169c56350438a361b2c2a345038a06488a820c1950a6a48ea81fc5b70b5627327fbcfb313950b9e34982e70d093fd60438e03008200127f3c2e922a123be29a88ee857b045c23f82bc9fc736dc91091f29f93029c9574fbd813a43e2144c515022a0a248b14fab81d203f42b04fa7a1a61bc27d1d1c51b7d01b6035806d1ca93dee02c844480e3087c0908071047d3d6e1b08947029a26023fdc0b11b391c4e28d933689973eac3648f5a80e306cc3fd8071024217bc265954f0152023c34286930e2603d47bd47fb8bde1fec265c4cb0bcd3dee84e93d29edf08a410e83f29ecf40341f84f6583c6041c8284083808204340ce80829ec7027c19590969e9f04ac2b04f3ba76e303a772c26310ed3b3e72b911128fd3b1634e8623088e2342705c41526b6142a610cdbf09a24e7497446738ad206d43394b678a6a34525a7c22703a9287e306934c942704149644149942605244ba4a13828a051c5a749839306284c0a3814516cd260e4e08949029a260a4ccce0b1132390249bc5b5184105264cc8a1f029224da4ccc14d028a266219cc339066a3bfa761c701190537a67d18fa71bd2358c6b5c4dd256d21be43785e699c7081c6b54aa382522a8a48cc91919c5228e10388a28f3701143cd4ebf8a4656d2009c11500253aee08a95609d6711ccaac4ea1898a533274bc10929b13a3608794e49cff146c88e4e658d1a4cc26c3c0351b0d361607d8d849b070aac6c14e578a3a468a6bbc4971aed38fe26d8d28851b04ac14647fb80e21fea6dbc5171b6d33961888ce4915f02a44574e338be24ef2716c10529a1389e1b694969c0700fc7a74dff831e52126fac595290537ce0ee947a9ba71a347b14dc58d323b0a6dfc5eb0bc11d660f9875899e7128c679475b83d21d6a6dac68f0c45076611181d89b67047ca914da98d3250d26d1c24f28a1362e09791208f1301bc3c44d898d1a50726c3c0211fcd36161f193809b07) (q (ReplayFast.packedGroup 6 0x1aec36e49c78c8a271a4a2c60d25891bae3028dbe8d6303a41f2823b0d620fd411386ea9267289c0a488c3222d1bae36886fe839718140e585e88293289c88b8695278a552c5b291e9029219a41dc916116ca1a54aa5891b0c4a032c13793152542475c01b823b25dd19a61f883f304764042317c4b925110526aa58a27222e1a549e28b6523d229ec0a490010dea17dc0e685db23ae1bfa0a4d117144e2d9453d80cd0dd637443178a27222e1a5453d9515029118be34a93c514f6552c5b291e90dea19a498485f725f644c4137838908424a8426892ce8293194c2e2833302d60ee44fd8e1d1bbe3c54499894502920784319862f13ee0df49624dd1aa96445c5138b650b8a0ccc34a93c514f603348f4930914aa2f7465a8b35186603ec16a80b105e63742334c695278a29ecaa58b6523d21bd41c5838d26120fc41f985f7224609dc0b480fb20ae19a401b9304a637317444f8c7ea62b552c34a862504de4a8401b91b70dae1b642a783ef25de4042988c8d122614c2e9a994cf09554c2611f9012a60b153c9ab85e91f86327411683f2a19300e401b802504fa432297fc16307192a0e98a8a83129b0eb44a652f782be0e32977c26f1f76057c0df52cf839650ac2f440998a4e0262684c06100752a461c5838d0cd63422547cbd30b5e26724fbc9f715062a449678a8ea5130df494452eb8d2e53fa974c36d2431289e5139440a5c710ec213803aa4ab17cc6a9c1630b11352634f917e85b30b6492a8d4908fe354a970c11f26c5373e16a80b11b9d373616a8dcca5a31a6c80f52cf8162053400252c987724a3a44fd469029a227c3d452c3847648f2957c3ad12b904de09b90d4a55b17242c552ab884a457a94ed4ab23e21afc2674a9d9faa0494076955294ff2a7453f43278d3a0c9a60cc0fb01d20dca570c54b253a12a2334c5c516c1198e07580ff0abd19463288ec9155e194c60c46518cd2198c3288ae0a08f411c55d501da56240742af52a98c1a19ca951c57d028e2912511d27314454a86aa588d10c454a7e83592ff272d4a76a5a8508a5274d8c191529185e20cfc0759418a51f405c946d54b28ee1804551832ca40b1b7c2aac5550a9a0402513c6690ca22b4a4d8ca2718f925b64a089b1016225b27e4d54b1f91466601c802504f945b629786d30aae415c1fa5117a7f632b43298ad091cb3b6c2999104838708ec2f781c311c92aa66bd91171af62aa2882c5eb204721bc09c85e69dcb03b47ea4e51847a07f26d7c54f0aae040251eca3d0951301e93983c889eb12b427a8fd4945305945144c058de61b625fac22d02012efe09c81d6945b14ec1a281008cbf197ca764a2b990616bc4ee4a2982ba00ea513c5af0b4e26ea512c7011961288e09b8886942b04e40b449ab83124eba4bbd0232331207e1be82d5103d22562b491dc902f0dc440b44c18982303a3dfd23d0d6a44d47ee93868983130488288950cda1efc603897721ae28a45888bf518122d5c05886090c8a098c30d88390f2e0c1e18382cf26f925de6039105112a130433687bf21ae4df44bb8a29162230145fa8aa727f605dc058825d019e38bc6e14977912a44143df84c121ae0f841e481b326fa0a7c939866d0b9a487c07480fd27160334588913509a625dc4d58b8492ef288c5158a15145a289449c89f9103712e40ba828b1ca11efe44a910509820f8491e8ced0cda3fc48718600898313046038977103613043df81db220a22543368c050bd61724929939102ba21ba4bbd105112a1dec60247bfa20a13046038895251a1efc40dcb8510362efa3dfc77b19da289a260cbbf180e1efc2608b8510370df45ab83a7162230247728b5689831efc5df8c07170a0df440d897718122d5c32284c0903745b488247bfa20a2efc44a920510362c445c2928d036a36bc6038bbf251a2ffc0da837d0ad21efa6d7c6b50d1a45fc8b889ab97fe3cec2e489a717ea05d40588d9b24e636ba40dd105112a1a648bf916d177e2e149468c0717fe06d41be85691356182c4278bf510363ed2946c895240a28a26c9c0b1075a05d46c94c1784c60e9c43b4977875a0e9c4bb47bf9356182c16a87be935726ac60b85af075a182432292bca5130b54996492f836a15a44974c1186ea21da554caa91821207e25c8569036a207c2eb50d799da17cc86b528382ea2e1a0f2c1e50bad24be49792d48f7f1efc373520582c617249dc4e8b85163a2c9028e549ef33de41d683ab12a53de64c383b515193da616a92329d9f08740c34ddb838247ea6ecc37727b5337e2e78ece99bb210442f81971ef2337426e84db1bb133767b484e11bb5217e42f8cdf09b6138466e4f799bba3de426f8f6aa4fb00cc8f452758322082402288d2a4c71b0c37f4e419c820802930cd65032e39d2927c3b907ed130660584c1154d49060088f8082ff085c097817ea45f03f4361521d8aca383244ac895220a48bc90e951107724ec290ec895220a48bc90e83e127760ee4a8593b11fe24042917d21d07c24df41e4924101f64e2c10d9135247a48ba920c3e107924df49dd924106e20db480891d7243e491630186fea4830fd47f1823f025203ac300922fa46a0bc4915c845071d487e0e9875d0cd60e3a90ec3e124320db40b6921ba22644d41a39000a43317541f093bb07ea4ea411d91d7220e1bfc2968e652a65) (ReplayFast.packedGroup 6 0x27ba53fcae514fd38960e58f7c983f359c7184ae5a60a49847c04a7f93e227be38089ee934b1c0465d493ba492110a443c70115c9196681b903907e103869f280e12782171c49d8fc91c4a1964a8281cb1aca3bec1bf888705ea3d2c1328f5f0532513c3808a7e8cb303842e393c11276389431086f504e609dc2058fc90396359460f8f4b1e563de4378886b0cb220049a88d6720122692795cec9255613e427788531f4a34bc5c84ec9887e156420188529c4b24ec31380e12782072c2e38d6512be3de47c083891c62269c6b3c18b1d89307e14f91cd05e2400c7988e75067e0b1c7c7839928592e463388fac927703849e081cb0b8e13045c88c1f081646d41d086f110d620c440088fd1275307e9e085c712bd2e46260895f00ca10f42218039080609f442984f9156d257e6b28f9b2386120415a8fa8927b00dc012816892770e3c09f94a30afa2e4473a4939890246547d44887871e4a140318a148cb321ac400857d26a1103e4438e25127224f4207893a876f1c044af42c781d603ec11f41cf839e3e020d8c55927c64da2070c1b1074203841c541cf9cea3cc41cb83b681c306c41d085c727824c1432c90e104ee4c24397943f039e06b4070926102d200dc16346679d92307a163d3c10b8e3fc47b58ad908ba0b1c4298d3116260b545e041cf935a27cc4b089711346199c0e7465983620e846b3865903620e8498293c10b8e00449304659a78219644d64edf86164dda32cc9f30cb227026aed4d7047d347676f8d5d0562347276fc2c7055e3b7c79b86711e55359ea9d92b89ab7010401f80049a4734c46b386711ab5347668e8d2291ff043411c42d985b223fa6b4c06300ca0e426aecd5d1a6619c46b4464d8c9a06c2013c3cd004d47be09591eea7371a849cd85089edb25845648a9921b22ae269fc6fb07e934ee69f8f6d091a11fc69d4f6d9a8612047b6464d8c9a16b64ef85ad19094f8e07280f30ac11cbe48980930721193632693e50e5d45de34d917e8e5f17248bb872f27c24a6c9f153e59226024c1c753e3a7c60fa437f91a52aae214a397c2b50e5e4f829f1c4cb1f5a3d7c3658fa8a7c3470c429855927bb13ec8bf517793e6325c5de8ccb15d205d432a8ec48c9b17243269176911703fc0768ff111154f66514838ca6b705d45644c5182ea2ed2485cc5102ea2e5a404cab909722b3a32cc9cf0cb2279a326cf810cce19345714751828e104c9ad890a8363303c9e09351190a277c52d8ad9279a22ac0a3808110121d440d853cd93be05d45d6517793e6325c982917717794ef616a8b24a2ab0df48aa4c69868a1b0a44bc3cf112e4d325dbc9e9176e05d46474b939eee3c6c31a8f84957f2e4c55f828b18d13df660e8ccd0cce2b9a7b5cff1267534fe7be8d3f090e3daa8dad1b507214ee63218e0b8c12382a2f3d355080a179a935d25324d642d29d7c60d11114eb62d38c1aa753499465a4325814e028c1925397a04204fc1c753938de24f9443552958d32029c94a53918c1a18be2b3862ea71b1a747414d458756306a69ece0118f934b669e8d450ce234b29c0c26b071d4de6305952ca6df29ec2fb536d84aa22da9b4d2ab1f76551a9aad4271db51dde2178776a68f15c447e533780c238ba998c26125a529d60ba8a7492ab255c60d8954a6133f241c5838d250a09dc50a527f8516113431e4f5b86fa28425f3d039053e0f1a5e2cbe718362f121b0cf5b06c226fa93ec5c51f0147360c2818724e6527c01a80fb24fd26ae08a89aa9d8b39d40c394a3297208747188d65033a3b32148c2911d8923de30686ab11ed35e66bc8460a08704148e648178d2e205a554c3e124f9191e55486469d43045c8214d59820a3562685c115261102be1d280ae844b08946854d878bda3a82152c0371b0d07d60fa858102d5010e02182a4a0df01a4837531d8a2a53a20d1c1f5034503e603480f8a38b4eec8e242bf80860afa3bfc06f0efd1c161d8870480ef016403b471386621c4a8edc3cd23b5473602591cc9047084c4114d8b8082362a421c02310851e76106879c8f1f06943c753158226560a014c20d005100b6109802c9a73046c69c53098a2e52ba901d543240546de8db838aa36b018c8da5305a9460e32967c56527c9266e5e485a70b6a266a472d10509a203f40b788e4a58b018c22252938aca39c2935c4290b9146c612a83892726187a7b0c56911e131361d6835c876f3d2c7c083b71e6126f662681751379132e7b084ca98ef408463b4fc984de48aa0e1c0e9038537461be9516932b26541d683ab12bd2a5e18b926a932b2a5c1da899494b33f245c746459962191465b41cb8e02072a20dc70114b1006e00d87d70835289e2d38b6886df51ac1fa41cb839632dc3298ad68397289caa5893303964a4c1b785f302c61634218841f071e09ac8d8849d0c010dbe4998601039624cc949866d0d32289c9e2954b0aae0dbc1b694771ba247a491e95110586008c13580c91b894b0e2179132839724cc30081cb1266289c8b0c5570a9e4582950c3c9078e0704a458100a5274b244995161aa960dbc8f492c29f93169c5cc41cb9266289c0e580e901da155c7e441cb944e24cc0e5854f0c01445e3068a5c9ba31a649498e26839724cc513911706de552c762889114f600dc26881cb0bed0dbe34c954b06de475c36c49f78a9e))) (q (ReplayFast.packedGroup 6 0x18cc31a8f7681c33c3c3188f1a808739cc73484e11b3900be9f2802f01c23f8c07081690716009c9e085c7245600bc7c3868d06e20a641f481490dae4a6c2e5864710a608146b282b71df63e847d48f311f1e2a944538aab089e010a0a4d3c10b8e05220b4c02f01c2497c346826502d20fbc2e393c1180a1b7c35b82b521c613e46da854c82d3099401780e10d1a05a436f827107e105a6132816901c24a34017925f0d1a4a6434285c725361b4c429839884cb00bc070925f04ca301437c83f484cb00bc070836d06d209941f486b505b10e662608db5287613bca1442d98d1a1b5c16c83c9225a44d216cd3c10b8e4a5ca55814982921302132c0e1005e1ad4070802f0d1a1a149d8929881c300bc1bf80e12456171c9e08f870022359415b8efb05b23b3420683eb07de3e3c7af82651e960a7c798841307323b3c73a4413a9de2a62206c0e124564f042e3802f1f0e004415b91b515ca13047cd89570826257216cc5c701c24f040178f870022359491582b70582103c16c42c1a94639d40c882d882e33c3c23a8f1281c300bc07082c117ce171c9e08169071205c466983eb07de10346da939501c20b040b485c727820e243b9821b2216214c27fc9a72816103e60f8d64881b00446728f311aca39d47188deb1ebe3e3c6b38109081905a61c6806102d204e480042c181c200bc2e393c105820e240b88df7134e103c7f284ff1b6a45ec97944ffa782171c00894c91d9a38c40f18deb00ba33948e48195019d103e01780e10582171c1c493c102e237dc2078853238636cc0328fe712761a3c8e188530dea13e4764440f8b8e0fa41e382a7025622fa160d3b101c105c6a4f8c0681c300bc07082c104de09cc0b882c705dd0b0616093c101c20fbc1c485c7002235947af8e311ace0b641558f31058e4aca160c0e1005e0b04870826f0d1e0edc7b38170876f049c95d42c1a782171c0088f811aca2b9416c82c1055e3d7c81b8f3085b30edc4b040e1805e03841c482d904de09cc0b89445201a0fd20b8cdb50d1e05c216cd3c10b8e00442608d651d9a38c46b394c903c637ac02e8ce505b21a248e48693019d0b667f284412385038607083f7005e36d4347929902e347c474788da81c3171c98281ad278200446b283f71f020dfc94c9037039e0abc798409385b21302017c02f0126244c1c74093805e48ac070809302e20e2c1c78cd311d20b1c1784171812600bc07084ff02e21a5492d840f0c5505c6070802f2456024c2aa84ff0ee24f042e38171098119865378a75129513fe070802f2456024c27f855525f619822aac2c720d513fe71382c328ed024e01785c7278248ac07084ff0aaa0e2c1c788e9250a1d4446e813907ea1dc40b483c500b637045388a811266024a474c6011b8a07e49cf455581c200bc91584ff2782171c6d482f511ba1304040866102e305c436f8697087a14442d2417181c200bc46e8555087a05c48d745558b8e4f0446e85548cc300bc07083710cc1237601792fb01c1198691582f52782171c26080810292214c9ca88531fca169428886970a121b5cad580c68b4b3e6c7cb848d1a9d052636a85a5056a470a040d44f0cc205245f58cc5167a279c16a80811a61024e049894a8ea30da41f482f1078d13fe14c906d07e906a60d48ee91a320aac77541a99e0e305476b417189f251bc1c7409394f229f44fa875114e500be04980e1005e05c42e181a907de13fc36e925b219234bc431c853098113fe017817101c213fc898802f02e2170c9e080e109fe155615a854da386130227fc0651276103e448910b09f24f0a138c21f221506a60b880e1081e09c4982802f02e2170c9e080e10dbe1b5c1f6903703524a6c4298b87130e24cc572427182e20384138840f8d2a2a42138c02f02e21bd488593c309f2457c5484171805e03841b6860104d609c40b8939e86a30d441558e1886a3384c0c58e5282e3477c094910b1fe20b1ca7a855b04360bdc3b98862805f0384017854d004e171c9e0817107ea527c81c8df706a2103c92d86dd219234bc45f440f81c200bc2a680270b8e4f040b883f52072527c6fb8351056a269c8e1806512761a5437c86d886a30fd4300827304d609c434c939f28ee0d44297840f28660c8c27f935c881f1a641ef83dd0aaa047c2074171a782171c0b8802500ca09dc449c4c108c2470a0b8c89301c20db49e085c7005e23746fb8171030a061c762803701fa052422e8853181d237644980e106da171c9e088dd0d2a1b5c94d88bf90a6269a449c54d01c200bc36a82b50da60fa41b8836d0b8e4f0444991c3181e269c4998ec502e237da449c4f928361bfa207d1d5087a103a2a6c38d005f03841c4806129ce4c1480b8a9102d200dc09c802f07e6170c0d68891207211842a6885312a626a44d688bf130d15361b89179112617a42fb854d1551239e305867291bb24ec460c64712be1302443c6d50da6224c68e8887116a0acc696489389d25152443cd1d1b710e561ca8d248b4b13e421e439791e623a446e88c11126239c47643959e3e120479643939da6372417f8efe835306a41c9891f1cbd0e4e1cb83931cc506a61ca8f1c81c34f940704193832606a2070c0e10b86169453f922b1c4a32f444382b79aca3beca2782b705323d7a53fc0e10b4a170c7128d6514fe0e2465e8e311ace) (q (ReplayFast.packedGroup 6 0x250a0a9c12f02a63d420d8ce2b1c4638820d6c0f5035a121423e8d60835b35442458f98818b256c2db8ad881034f942e48081005e06c40d685f505620314212850f236d03160d880c500ca00bc0d682b125fe09aa158c0c5071200bc0d681b1283e240c032893b0bea1622062c1ad2a8e06c40628d69005e48fc0d6826b88861304201885309f63ee2062c1ad2a8e00bc91f93c10362210c0d6808100220adc062840f12b503166b294a305823b341f781f3018a19320d6c2b5005e06c4135925501020ac403286211d92401c0c289a7035a499c1a042b5805e06c492a8081056201949e08ec9071213fa158c02f036209ac92a8f87279e4f040408559272a214c21182b7154d09ae1358d53087906c61588db5005e118c9e08081056a39e427c91b7006e06c407a8c0f03963de47c042b5805e0ac4313838908c64f0415a8db5086e072c60742b5810203d48e19195006e06c2158c02f08c64f0415882ff005e0ad423193c10bea2adc040801123320e5c26042ff81023eac15a802f08c64f047dc85010bea2adc2608187238614ac7a780110c990ad60178463278202042ac82b1898203d62d280f508fe12046b240f59abe121c7d440818b9202049ca80f484d717cc2fa843c81eb00bc07a8d53112202048d7843c81eb020401786f30be617bc2fa93cf087a03d4139836d1c4e50dc90c8d8528f20bda07ac02f0be602042fa843d200e4f3c9e086f309f206141358d69237603d432c911325220ac492d86d706e21aec8f4866885630ab41b886d328361bfc1f681ad134e1b4c4ad888713e248344f442ad980a0fdc55183f084d700bc2f980810bea401c0c293cf278217bc07a8389241e444c1358df7134e214c8a993c320a509ae2fa86f307de09aa07ac02f0be602042fa92fb087902062e482ff010203d401782ad21224f0437a8697251e224426082b50b4a34ec32c91990a220e54158839685ff00bc07a9091278222442a642ad805e03d44488081071242249e0939f2332224a040c02f247e03d492f8891273e1bd426093c123861a5c0b682b50b4a144415686dd28923fe404042ad9f6e559404040f5805e17cc2e1913101e909c61f486fe84d708f4a0c40f5805e17cc9e088c0805f4f942e482ad01ea0e24017858901ea0ab41c4802f04e209ac01386f30be206bc17f842704e63eec19188c7081a214c36f86d707de1ad44d3840f1bee24cc5118a2e881b00bc13880f5055a09ac1c492530be20bfc3798427004e3eec139826f27861eec0c3813d03aa444c948937c85ff462c99c94770c020db42978db329ea438c8a6923c855b00bc07a88d7030a09c413580270b9206bc33682ff055a1624448939f1452231c20188630daa191c32642ad805e0ab4138439991323402191d1951a5e1b5a17fc66d23160e3c2c28890853325849ad8a9884d70c8c13582ff053209ac01780f506460e3c2608583006a06140118447086a3e1c06781af0732072c4d68a2f18062fdc58980b12506366a1cccd651cea19341f78ecd0322269a17fc26f098109ae01780f5064609ac137838905fe462c2f881bc84d700bc191838f07321614319826b231613ec37a426b873218cc6d9802f06460e3c2c18035030a111c21a8f8723de09ac206864d0e0240fa326cdeb1ebe3bec6b28e7506022bc43304633873200bc1c785830a7f4e544294399864600e431380110b9206bc1cbcf9b238624e46b2436fa3d20dba191c323098203d414c832307320e243108397035e13fa21bc40f134d0e6601780f5004e235c97184c0864700bc07a829907320c8c03283890b9216240d785f122ae4f82191c02f01ea0a6401388d70b924e544298323007610dc2ac43238b9200bc1918298873300bc07a8299004e109c21a8a29071e18841cc840d072e15644298fe51a5e4bca206c1cb04d50e6614c802f01ea109c0138a29071e188421a8397035e156420781491f510e5e749802e85330a6431384c105ff00bc1cb82990c4e0bfa1cbc5c90f610bfe2e4802f0b16161c3798397035e156417f43979d2a00ba14cc0f5005e0e24956426b81ea0e8432640f58e5e03d20a4c9dd0a7e26ba07ac38b04d600bc07a925f072e09c207ac26b005e09c414c84f9081a01941cc933900224664717869101ea1a240a481af09823efc7148d648b8f0d640da89108b5b14245c68cdd132d05c60b88d208aab210451a8bc7162e30bc16a81b51c6914364f88cdd188913e61e68032889f0bc417a80eb01f603fc8ed44238396199a209c97f216d09ae135838a85ff00442d28d6509023ea2135c2ff005e19b41358271267222441cbc585071909c601785c904e10bfe2e4802f04d60dfc1388065272a0bfc1379501084e15649ec885325ba0f341cb42ff835e191c33584c1248238bc8938d651e62214c1578fab03060bfa138d00b04e106be0d78f3a839f073c7c0440d84de109c9ec43998b0647da135c26b07150c8e9ca84230ab2214a17fd241039f49840e742d98e022652135c26b05320db434c9017065a087c1638ff1047e468c0948323229a1b6a14cc26b04e600bc2e48271272a130442985590d3e0a62138c64704e10a662f884230a1a4f62138c4c112be06be9db85ac832f065c78a81991c9d065e0d781971ca50996ad690f1020a37720b4ce431c9a0bfc6c841499fca34bc34540e181c2) (ReplayFast.packedGroup 6 0x1284214866b10de06b492f916f0bce03f40e841ad89623e2412a83a116f60bfc21e81ad13bd10f69b583ef087a46c441b87f118722cec9b38a5a887b298c56f8b3d187a02c466a42ff8de221ac418861f144909c61c6838f074209547c4808105fe10f4253869b0cd646640c28a610b8a0ccc44c85511ba632f44a38c631342102c221869704e126868028cb2928f251c4eb4899a33209545208aa089af33243248ae6894f020412a83a10d36466453085c50666268434b85511ba6072c378886b10622004253840b088609c626b85091e721aec29982708887416c02e8443018d129e0e584a71d5e187c62d44a78396226425390092545268612a8a4114e9265e0e58a5f183628c244ccc55121a314a34dc08126de2242253c9c31aae26da21ec2ff071a0e3c12a8899197e10f41c6838f04aa0bfc53088990b8e2cec25389a08b8f32fc4cb8b3a894f1a6c37a808108560e3c13b8cbf0b8a47c4a5594b509d2129c89291231faa0fd4074949f0dfa07542e349a1967632fc12a85f70dea1a3c4cbca7d1979226619985c504aa0e8444c866b16f61c040c286f11cea21ac4f2883124ca32da44cc081074222642158701132e26666da81ca932f1bc4435841b13ba200452788011b4a318244cc5f7218222624a5cbf3195629b41cc891f836a38e2287c94b13cd13ee9ff86f10e02143c43584fb1332214c4008a4f028e06d4611891f1645251e4a38c589133072c378886b10d2200440c87ad0e0222644cb89ef13aa12e44d94997949e265c6d28a69097228ca4cbcc6f0972308a3dec9b51292268c4cb89d70f7a25c24a3cacf174632a463d8a51051605d46f74899913226fc4ea89a12462251a44cca4f1132313c6d28a4a913315a444c85d7036a280450d8f5b14c9293e63c8c5720fa293a4e8d4ab252e4a6480680eb0dfe3f0c1fa42ff871a02041c78255074229c417f866d11862a844978933926607241cbc9db121a20bc4238397133a25ac4d792d513a10e5e1cb85af16522f4c96a8c7493b732042d789da954329d4497cb3b135232145f18ca1197a296c4978c3894eb24cc378886b10622064262890d275113166188c7d195e32645ed8a7514a50bfe1c6838f04aa0e8417f8b7b098a210453942ff94e2250c1c781bd15420bfa4a1d49f1d4e250a17fc13d05fd2a860ea8d0714ff03ec07e83e524c529f656c8cb917c6039e1ac80e694f3072c378886b10321c0420d89a51d8630dc64f8be114eb06d49654a71871e29846e9838f071a09545388a751082131253acb7b07421314539c7010de221ac4188ad7196232dc8688b3894e30204537c42f1b69171e56c8c8517c632842e38a5a94c3361494b41bd8b1a10bc0de4a41a2ba1552517d44b2331288e1f38d1e93cb2ecc4f28175191528869e68c8493eb0f243ae80fd2716498a4f5ccb9243a32124e6cb430732333416a8e5893972c645b049ad97de299c6498ca91772310c40f8b3e8e5f1cbc66249a9987a33145f58a63176a329c59e881f19191a2634486830d824a5a4ccca4f148228cc7658a6092bf21144434957882a1824a17494b932e268c1be894a92ab187473b86091991252e4da89ed139e2704450c6090aca2282453d113114e374a4a1c1870dfe03ec917493b98a2323249ccccd188e2ef464b8b4314da32ac40f8bf2923f02c46d84913996632f463193c91ce1244633f825291e72c5c59f8b2527722cf2476c43121691ef605887bc91d31814a1244c989921afc341444381da110a3dec1b50f7900166708d9b0316001246ec6f7292a1a0a288c4cf29b614422aac68d0d6a155436dc6db288a374a46dd00d0dfd15563dd8554918f380463b446388c628a2460cc411922091c63548bf8bd6058c81148a78d1a1ad47f186d7288a00e43dd45b58c1216d244ccbcd10a615e2449c60911e119f633e83c68b6b16d42b392bc910f4a1442f875c90e71a5c2a884292925217e07d93588a1710549a4850a881f272c207437b9c3e0dea420c701145506c60d8885f03162102431c41f1451214e5108bcd028e26821ccc5a513e506b60d6839919e1210e2f89142901323f482289e88ee749cc7538eda8e5f2fac16a8b3c8d2305d4021468b98e24ef45e74669824a157a333c5652a5d198634082f488e711cc7c886611f3211c47ca44739d6e3e747cb84731f25198623e846b1f3d18ce266840886f7378c7c68f8b1ad6351a190c37b064115f6791857d137d16965de8175192d15563468d890d0515365218bcf164a309462c890b016206d46c6450f8a1e1c042a68c6b189e2e546328bcd18ae1824932837d2049153695f8579100a201c41a88730de215341d68bb28a9b187c93284151881144635f86fe8a1f1c0427dcf2309f513fe38089a513ba2eac6268cb089f727344f589bf15422792262ccbf087b32145f18bad1966328465c837d0879118e266910488871194253443d8ad2383221bc701084f3b0c20d89dd17562ce46c98c36884b155466e81751855108e63290211949103e6238cc71996382c63941938326350c75e81911cc10f7e1ef83c8881b131491343978b5e309a1cacdd714110c8e7ae8f2f05423be2049c43d01250bfe7dd94590de6512a160cfa517223d2a15bc80915cd06b64cc819d1bf103d60d680f5091e120c2448d4c856b25744aa896085630f84a19426b8516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe24a5183a1027e072c15085c506661bc44358869106220043d6827106460e542654323995a34f499542a1810200ac6f281ad03960e842f588bf11ca12c420285870b461bc4435886910921eb4150832308c6132e4b58b3516522bf47ad8b0688c7072c378886b10620974868890d19690c8e6568b3320d24b6465742a183961bc4435884914ee2b4456a8f69153506b634694ff127a21142e292c5035a153c2ab846521d212aa015c0810712528c1d0813f005619b434b8551108a171419981ad05422cec56c8cb304ba288472442a1866617140e586f110d620c440082a106460e54596902116390e5612e90d11c9224345db4323995a231c99542a183961bc443588011576380456341ad8d6a1b6a015c19107120e84150893d108a17141998555005606b2150c081054224bc92f8581072906b659d89a9035a097455042a18712064404083a106460e54150802b1266072412e842392d616bc594402b87420a840e5802a85430a8456385af12b50e5634686b524be1a0c34285851b0a0bbc01c84cf0f862d8c7324323aa122efc0c880810712528c1d085a30b06160492f8aa103961bc443588190542131412e832307d222cc37f85f9165a2c545948e7b166d0c8e67583230ee227dc84e849b210e0e52207c3eb1fe23f6c37f42a183961bc4435884914ee2b4456a8ab515364b545654027827a0a6c1c4819129462dec01385c5066639d40158eb3053100ae7988efb289e0a845b18f5e804f00ac09e829b0712103c6c390ed02de1794232901f032202040138429117e28a427584a9213a2d8c1fa828304a5103e5bd838929460e845df840f0b8a0ccc77d8e7508461ef459d825d0531108e199869a881f2efc5bd819101020e24a518165108610a41a687b1081e2cec4a587bd15b20d64454440f977e2dec2d184ff1d6628943b88ceb0646097482d909d1faa126c84380ed072b181c1ca434da7660fa46348c19220d00ae14d813d07120644040802700560d3449e85c5258a248c02a8a9c869b22fca7f86a11222118a015c13d2a120a6c5bd94a3027e2efc015833308462b642a6840e83233fe414e834d087900ae09e950905362dec1c494a3177e00ac2658773129606443de8b3b06b209743268b631dd91ef63fd89e683232deca848773177e37ac0c887fb12d9132e015813d177e0a6ca848b7b0712528c7598a251082064677d84cb1bd63a9412e909d1d9a077c504402b827a2efc14d83892a122deca5185830b021bd4350891f0ee6252c59d8359032242745b18cf300563d747a98dd70cfe379c51a419196f61dcc1f788f307d23fe43de87fb04ba3aac72581911a35247e2d183a1123d0e561ca82a11caa372c7908f2719b63cd248fcb7b14e523ce1fa8cf70ee10fbe1f782c7053a1dc2454c25d1dd913ee12e84fb12a9201692e92d48afb2bfc59f8b0f11e220f44ff454d8a1e23cc2a693890af2201441a87fb115213ee8688ec0884704f4a84829b16f60e8409f8bbf09f64ffc378886b1002247c380857d0846293c12e90211645247e15a8701149e4084560464d923e279c4a489a30c9a275a48fc91f04ba1fee3fd8a62923f392c0cc8d1a8ff7329c5f5893b123d1dce14c8ab915021fec501464d84ba06d474244cba89e3fe4326429b827a0e2426592fb108a0a6ca5183a1135a0bd43b98cbd16762eb465c8be315b2288414582d51c9905be0b78dab14fd26b61c48f86899704f41c48081294645dc961842f2a1223d44d98cbd15b224e4472803909960a6c17a89ad19962ef45a1839902d126b659d8cb914fa28843528d9e927324e44d6860d0d4a30e452d8c8517c619cc65049b3aa120e24a5183a11d66265c472803905360bd43808ec316722eac65b89dd134305d40b4c28b02d1265e4208a78835b06b454048d1853e374a40fd04715b109c65688ab515764fec60d41ad959e2b9c5018ac915322a7c40f8ab8827b0e344468271071e04f46f281ad111a02042e2827723325574491912300ae27dc7ea84650aae1292437c997147d0bfe94b929907c610f213bc08116ca09bc13b92d10d2a22447ea93c50b8a47a45b082ff2616138c07d86050dfe45b42f444e3a3ae404460242ff8d6a274209ec88d04e20e3c0d6825501020dfc09e866b23322dec0c285c5066639d471882ff21da13fc51042ff825e4dacaae8deb12463e6c02591251d9a06241048f64827b2234138838f035a020496885c505fe04f4a5a84e30cd3129425585290cd1138e21094cf09a203b427a413d87422234138838f035a0bfc3b98cbd128650fc19985c5027a21bc27184cb0c4637c43798d230bc244948918d3e90df04f41d0888d04e20e3c0d692d105fe1dcc4a183330b8a4dac4ef8f9b1cea37ac7d284df2995214e53e8b3a89971be425393b31fe20fd209ec88d04e20e3c0d685c506660bfc4a183a10ee6020465e943f04de108431088d10dea04f4683886f128e1bfc1f483eb0996138e4f989610c9e27b2265cdf11a46138c7e08e17099627344294947aaea129c076852f09e921be4a187f1944239d23b9c33303961a6e378886b10024d44380841b1d8641f44ee44a78d861be4634843d858e0fd217fc38f04de274434786c10df21bd494b91f1099a17747dd813d030e03a410e81d186e60fd20d6c0810bd6494c85a94ff145e168c3b9840b085e) (ReplayFast.packedGroup 6 0x2e8c6fd86728b5b135c324860b14ce324c62186731951161665e857b80e632e22bccbef17062fc43248072898b03c41e18027005e2dec0c8894315b2104e5d68cb90516288472a43c3804e00bc078888d1a9206441e186990ef60db4a0784130ae21a8c2bc857b098a16145cf8ba91732285c4738b888b0b0df41d581cb0b0a21c437889db0c161dbc0398c9b0ad231fa039c60b00e645ca2c2c83f00ce2ab465a44c5898a2ec45d08b8b14322ebc9548b9a898b07240e583ab0de221ac40c84c48af72b445658ad513f62ad44738ac68af32a6c2bc8b7e8ae302049c385710aae48f47e186fe8af32f645ef899d17ba2f4c40d8bc28827527c0c3821d24790f0e01380f1005e2104aa083c3144a3acc0c88943082610963808cb68827072c1d586f110e220fc4358609051623c45028e550b363b0a1e1c9430322072caa08413153503c60138693078603c49cf84b70d6a10942b8c3230101153655a8ac71e062b4a212c6b528e644d2143ca9b1a8a2f0a078c027078603c42128b7b050e15346598bad052615561be9351187232e464284150ccd15365f1828781e24ffcaa082870a1a009c07883c3084a2dec9a8829307ff1bc443588010e02289492888c11852182486f43c381e2009c2a6842516f60f0c5f18cb30722207c52d8bad27920ffc41e8ca119723214304828b124e165431e439197c6318c9e4855507422eb41be8cbf197227ac30482550e2244441c8455594b60ffc3d7883d175a2dec650837d15b232e4642828b0c1218f41cf859d124d0ffe65c860911e22eb21e1c54d01e24ffc01380f10a9a10945bd850d144a0b640da428787563aca0dac1b526a109262b38565148906d6378886b0e024afc0da88f1175506d63048cb6828726c43788ad110d621a440087ad18b6231c5298801269e15dc0278143174a0df414394a706fa20043db857711e20ffc20c87d50f1a15540da83c304920b6a2aacca31212333a2a6c0f1004e4e7c8a785f68a1b1c045f044ff8ace2f42231c9c118da2b0c485888f05160ea438a839e886f319c56f8a63198632345da89e705160df445583a912761ffc3d6839e884f29745248a11128110961398f8688272f745e9899d06430a2ca3a40f1804e1a4ca7f8027005e03c4040888d076e06445bd8be319422b6452d8bad197228840da8e8a81e3009c01786930826020444686f5076e06445bd95411a923acc9c7884102de03c4378886b10d220c43db87ad084a0df4190893f2976281c5234321836a1c041e18cb7059e499412a8320884b2f74997828b04aa3cc42c0838e8827009c0178081111a28941dbc7bf0d6a0c8e1f183e51b5e4e1a017c777005d0bfe5f7828b17050a862b38b2684ef0ed44c7413d827a25720d6cb25162e2cfc5958b41082a19240aec56526f1051e46381470ace1c440ae8da513c618344f0415da22e297a0a3c9d3028e293209ecabd159a36944fe40e7a96a1292013c0270102039c09e866d14f62a4209ec0e7004e04f41c5841300c2095432c8033027e05740d691991c5e4b146e982770542207c19182ff0c9216a217fccbd121a20e43cb8a5b076e3214aaf8c3885430a8419182ff09ae192463685d318850bfe17f890d106e20e4403879714b60edc2e985790aca30aa1dbcb250d164d9461243238e5e30f45318cc3176a2cf4058870e85ff31c46648e0b18890a8655c8adf1586174c5734277839609dc40f89b114b225a44cd83ab06fa09bc305890d05aa20bc77f8f3d0e2215c4851427784ee0a841d58b8917522e3c2e98ba48543072c378886b106220041918463121a2cda13bcab515aa2aec2e98ad084df4d2c62f41ad912209dc2fb415d81ce009c09e838b006602040ae82ff02d246646e988e5125e009c1c58081006604f4073815d02d2466417f8dd311ca0954499802707160bfc073813d010200cc0ae81691ba64664472889902df3cfc1d5937281cf009c0b78a9101ce05bc09e80270716095409f92d114c206b42e38701134a4d44aa0829b17c232dc95f915481cf05bc0138a9102de009c09e838b0826095432c80e7054209bca1f8ad9187232f44298b4317e6332c5de871b14d90a862fb86f50d1e24e465e40e782de04f4013813f01ce09bc16c93ff03961bc4435880105373b0c700935084df0e2c137868f0dea1a240d685d90cc2236a073c16f004e04f41c5841304aa17dc37a868f2946039a0b7c027071600cc040813d11160bd40b791770852466415084650aa612a20b7c13d004e0e2c17a888b010240740b7919908ca28f20b7c29b004e222c80e813d07160bd417f94a30826020421781ad02de0edc45f94b509510ede26989df0a1a10942d642f5a13a54f2150c88b23d20fc46ae83f28537009c09e94a30716104c21b40e7884e3acc4cb83b5075625944c2899301ce26420d6c68f29561be41f883b707e505a6137931080571a3c83d4027827a0a6c0408191004e00ac6f281ad054205a42d1833324ae107c4724169aa120e24a51813f02d221142e282f515b20e5427f8b25162e2cfc5958b41082a19242bd44ff84ba153477182d509fd05a6a8483892946239401c82f502d22b622a6cbef1706268c4d08bd689ff29ac64a8bbb13e2311405881751b1d05a659d8bad197228840b44395998632345da89e70e5e0a2c0ba8e4c854300ac6f28081035a)) (q (ReplayFast.packedGroup 6 0x30bc6128c3d136a18241be828b0ace0ea4373871529960e7a0f8c067004e06448708081111a0edc5bd8ca103e232cc20a8cb90d2647948228837100e0ccc75741f180ce009c0c8869323ca318a0dfcb972792118a0dbca99153e2ae45618acf15be10dc571419180ce009c0db81bf03e206445408b17164a2cc45a08963167a159c7388649167d06460f881bf004e06dc033819104922f8a148c4d71989092665e824918862e346178c25187a1d7c868828786fa159c8254249997a0b5465084b904922ed46618c6706fa18342b3932c8493201427d41f1804e00cc03381b7037e05645d6819116762f8c6508249199a31cc6659391188d06fe0138033036e02040f886f3037e056435a85c50d061a146c282ef004600e413984cf1dca1f0a0dfc027036e019c0df80811b6a3e1c2108a61253907c601381b700ce1bd492f868f037f2eb456c8b7b17c60df46508cb3037e2c5c592896312ae2cfa0dfc37d04ba4d442b38c391d961054a9785a8833749cc0cd8184836f058c2f984ff037e39040db80e9205e39420dbc1f10195019e0138067036e46e416c41b7804e019c8dc9541004e019c48191b90a060a1c2fa91430396507c2e2894306663e0473a86f1069a21ac4348f5f10621eb475981b706fa0a441d6854d259e0a849c9454d83962edc59785b512dd0eb648790d1176d06de0e583ad06b206da281c5f50102058c214858c85230df44188169121e16b2143c02700ce240c8dc8a2484ef017454b4147828e0eac957414784ee2a52033c1470a9a15ec033833302de02044468579050e15545d24287810222342bc84c510d21eb41488503050d0a461488bda8af7051c0338271a08e05bc138457983960edc453457198ba306c6194287850e2f222a6ceb3028e192c0338333098a21ac2a683b50756262c4c49251131d153632584c510d21eb428684e30a9a15565c78c1b1711153632584c510d21eb4271850386fa140c60d8c33135e16d46164503937231248518a0689c72e94148c37d18fa32b450889d880cf051c01381630be6479403386990d6206fc720902f27a607c602e923e837f19ac46b4067a5fe0e848f281bf0d26019a0dfc64b0e0228ac262886b10d220c43d68eb3099628949608cb6836f2c345f492c117d905a658f8b1b164207c444941478102009c4468291036e009c44684ff0e02051c0acc08116ca224434a93c50c4a246c2718169019608ec0ac81be836f009c27f808108ce438445385030a9a15543808fb3167232dc64f8bab1242247414583ab06fa159c32986f110d621c44348801103223c43c187ad1d5e4e5c81085710c1e18441cf804f04aa06dc38382c905961c641ab818b010915c634785670bae4e5c25886888aab009c27f90e1114e4d422a6c8a70a19140e4538eb289ff058c2f981bc886f18242b390fc884f0a2c32487dd21a10eb65858b0516122c0c2b3939287230eb41c88a8a875b0eac1d6895087ff17e42d743278ace0df44524273a58a55741c74249997a32e461c8ca109720ffa0c8cae315322a7c5738ac3159e0adc540860d0ace4a220a3cbab134a4d4459c8cb717c2327c9c88c3682871c04759954126a232c46a28c36827b092451b8569147103c696e925710c6494a033c8410396289438084c5134a5504761886b17c2327c3058f60805f196c12e83591c0a2f8a013c02701e200bc040888d03224e7c34c836d04e615c4351806706662b6409e843722d2050c5cb8b9d17722eec5c684150aca192444e414386fa050c305857b0c92324c6368ec127ad050e6388c951992135c2b2828b0c12446209ec57917d5019e446802703224e7c1b685710d4609cc34c808108ce00bc07881cb027a0ccc19384c510e2109c6f284ff084e13640e584c510d21eb4438883f10d6200417c837d0286019c0a38c5a82870eac1be81cb0b5a050c5568a55191e22ac4f4442783961314438842709ff2ea40338ba4898b05bc378442783960df41d586f110d621c44348801107e1eb42628067084e316c50f89e120fa321a262c1cb07561bc443487ad10e220fc435880110de16b42c28c891156278a193c1cb111a4e7c1b685710d4609cc34c8bdf17920c9c6f28bdb09fe4e4c1d58391876a2612193c39116fd04f607881cb004e06449cf827306da1a64040802f103e2b542aa8a9b15760c9c6f28551098a4e1c351813d06fa2a4a193c54d15a109ce1b68699010209cc5b28503064d16165568c1b187d1556305860d15b504f6388876f0ffe019c09e439183960eac3788871107e06d40338a1f17c906d60e58bc5179506460da8bad004e00bc0da819117c603c465e8b7b0b0a0df42aa869f203e4f2465983911fee182c2d486a5114915565bd855519650ffe46a916b13fd0e661be828b0c1a446447886a50f5e0e641cf41b5805e4ffcaa0802f0b0a03c40e58191004e14349a883ab06fa0ffc378869f203e21ac43481b51002051a0c8c585005e03c4013869d04e6403c2e2833303223f24a2e905b03520dac281c5030c5116be30688971e1116b655f89bd073d161601780f11d662b9c5718a99153e2b245618a030c1a0df42b287110ffe22ac4b044c58ace2b121e1c60d11e21c044358fb30de100be0788027005e0f0c262939f0d3219b42f5888d06da15c465986a315b215e42d68585173a2ee450e8bbb171a) (q (ReplayFast.packedGroup 6 0x10c1f0937724360a9c07493b32562448c9b5824f200249cc04085c502aa1a3c21794ff0c0e019c763807e82ab09f40bb921e80cf009c1f0937d008604d49bb921b0b8a0a9c07493b325624dac800927301021a3c21794ff0c0e3b1c0334135804e010c1f0808107ea54448928ff1047e04a409a8b60828f2b1c4fd907d157504d601380431fe25444800937d0b8a04d430385db02ee06f47174135804e010c89285c507c24df412782c705e2486ca88823f02524dac80092731d8e19f437a857f00ce01fe4ef81b11871019ea838701186e2eac86c8c828087009c1f0937d0716010c90d806724561d4421e82f080cf009c02192fb07c202041c79001079a019c51185eb01ce0fd403f8ff1058e427482b812916c1039e80888b3248901fe013838f0b06010c1f08081243640049be83f51fe20b1c84e905702520bc401c91e280cf0f84040921b20020f343ae875b00ce03a407e938b210e0fd401c84650dfe0dbc45985810959010e0138081071e40040218a150b8a24f402a80631245010e013838f07c24df4021807f0d4253fc6c289f480ff0204217862680f71c0461b4043804e0e3c0b2856f010254248008139027e0e2c1d083e124e606cc9be8467079a0bac1768f870076218c5bd807b0b9a03c426686330b46112424b849b026a01fc3b9804304ba2bfc5958b170d2225c2021cc3d13ce24ec021407f8de221ac4388761107e039c03f41359df2370c7798ef710b23662073ca2504ba2cd457e8b390c120a2ca54407f94ee27ec0f38ab480f71d743ad80e903a1019e942885f243d00be9d086f0804f019c017829300f6009c03391b9005e0dfc968894316f601fca1f8f8901ce058c1c485c506660bd47c08f311aca0abc0e740e7a3724b445bd9199010217bc37a926b0b8a0ccc0738f4b1e6239d42f091d90df61bdc7d08f8f1f5a18e41ec407f804e00bc03380810bde1bd41c781630b8a01fc073c4eb09e2039a03fc02700ce46e401792d116f601ec1c781630b8a0ccc77d940900fe3d2c0ed86fb0dee489c7c78fad058207a40f7833d1d9a37ac083872a80ff0bcc141833f07ea47e4913407b80ce43b401740738d821afc0804067804e00bc033807b054a061403985ef273e2dec040888d00fe17141998e7500d6020423385ef0dea4e7c474813528123e9437d86030dee02847c791fb24123eb410a8f5f07ea198c18e8fa91bd613743894135a96a19a4202827280ff058c2c68431083e4e0401d407b804e00bc03bc6931d0501ce013802f0bde403c033c027005e02040e1806700e601dc0aa82a50306051c1998be30a1e01ec148807f176a19245dc407f86fa01fc6618ec119264fbc636407f87521924145860d02b101ee03d8b8d172e2ed45dd9293173901ee1be807b1992330c7608c9302ba31b203dc3a906fa0a2c0ab860d02b206b4306828b07520df416a84fb1fbe0974213882f00fe01ec702824b0f5a211c38883551e120e7c919813507a61dfa0accc67191a24ec2b290ae82af31146628c95114231c20a3c5ef03b60dfc0b18e5b216a232c0d3840b0862107c2508493036648fc12a8f89287e0e544aa882f0f6a051c148864917de2ee46e88b3e828f102c0a382ff02ae2bfc5dd82d51c0a141c7a48d33258e3d1a0abc37d05162cfca8b8cc882ab01dc0398067004e00bc2f7911516f6066c0aa85c506661fc20aac5ef03362dec91f8f890825051e7978e551c2a349c088818b02ad01de0338ad880e7019c013802f0bde1bd40e1803302b213fc34782a5030617141998ad917c601cc03b8bbd0c9e2ee203bc077199227b46658c9302ea2cfc16a83591cba512472c40778c9e0a2c4f985a5139a0a7c729407395b22f8c03989df07522eb2039cbad1972318c65e8c850aca0e62033c027005e019c03991150396055419984c510d620c4138819100ee051c1d583b51752243c4b240778396131443487ad10d620c403b4191839613144358831072206d45ed890f11fa2c0420a8b0282ab009c0178073222a070c15281830396019c0b18e5b25fe42d42d183a10816131491f886b10d209547c488310f5a187c56884e31702267c5ea832117c901ce0338027005e2dec03981438666050a03bc4cb09c643442b840738bde066c72d92ff0b46131491f886b1f1220c48d88eb30e0233045d989e527d9019e013803309fe00bc2f786f50d1e05642868701132a072c6418bab18c232dc65d8565078500be033802700e6507c2fa91432372240c5bd850319662f8c03b8cbd0c162b640178b4319562ef4143890e805f182c0178b310ace15f203bcac3164a31cc0178c7080e7009c033819103e24384040888d00ee01cc5bd91610c0101ce44681b717c6055434c836d037e09246218b8d187a311403986a306464e1c37f923d0a9e3f6a124cca10ace092420a8333113a15dc84c8cc88493279c5da8cc3198a0df41d4860d097221748ee87af107a0ffa0dfcb9718ce0df40df4155836e2f8c0aa8c43171a30bc6238c25188a1d7c352832682ab0ccc489407785f202040ed837f0ade058c2f991e525fe33b42c689df07422dec2058431083e2b6491f9381196609547c4831921fe00ec03b861f19ce33540968839008e1e140aa873f0e4e02cc03f8109059907c601381910d2647948708067010222341db8b7b036e2f8c0f88c43171a) (ReplayFast.packedGroup 6 0x283a0cdc4b9112906462b2888882ef08ac494415d8be600840b08e4082ab058c85a402f805e00140aa894f168d0556002802f074e0552017c02f25f655020acc43308420712017c02f25f63aca09acd8505e500be97d8841005e05dc97d8159026a429c0cc815c82ef1c0497d8fb30e0205dc0c881350de221ac40092fb03364d447578c9e8337102c134419182ee4e340174177a5f6056409a817727fe06620bbd2fb02bb1c0459c4159800a4efc0179545000a19e409a8005005e1a5474191330de221ac400840b1e8100be0178005150605649b9802e82b300bc1d3800502ab0eac4a6414b851636ea0a0c14d267a1bc2062c36d1b8a399c0a5402fa5f61c045d5802f26a21c04017800508362ddc056814d0f52201c14d402f800a00bc9618157005e4b0caa080c5005e10bc0a088f52586001438089a516ee32dc306815504d22ce20aac28b06ea096c3d193f9073e164c7614141805e4b0c00281350e02550420d950716ee05140ae40c5805e4b0c759402f805e1a7400280c51b8a0db40a0924e82970ee469a40c5805e1a74a7f8701181a40fc34e862b0dea15fc64f8c37026a031433784b91d463e920a0cd710c5103167c38cba805f00140b280c506a6001409a802f028205547d7815904b6241c3d387830f2a3d34184828b297602c46194141805e2a9c2d58ac6805f00bc57e802f0322052c09a83750de221ac4388869204e20fc3d6880b25a628244628b1104be095c0578141166a0a2c0bb8b291afe1a8c22683cf27a2167a017c191029603141a9813504b606645c48a17016200bc1844199a89a241a0c8ca77152604d475986f110d61e44062869502960d4c1ba89fb156a2b4c0588ac7060a0b3c0b98ad50c1a21742b494ff159505ce35a94aa8297001457b814b018a00149098135168e282c5ab8b5b01621bc44388869107e202c7fc8b7316d20a2c492844d1b921a8c2cf83e927a1052e0028a86818b05bc0a580c502b32c442db896a818b052c09a80c502b2096c0b98c09170a3e1c145890706ea302c3d387a30c1a1e0c41f8d7f073e18ec9fc82c9059623dc31e8199042a1aa42c883570e6505ce0a585ab184e052c2d58159018a04d47d7825b120e1e9c3c187ef148e05cc165828b18fd05ce242848b09c90566002815502970314002813502b22bdc5048afd118a2c4459a837505161bc4435887110d2409c41f87ad101602bc0a0932525a635fc0a58257079e05dc35186ff18262ca20acc0c5026a056412d8fa70de221ac3c89027120e2e2450b8b7f01620c1a0acc00516ae00140b980c5026a2d1c5058b5b16e60a2c378886b10e21fb441f815916ea183431e844d16d1056647a913d081605620bfc3e1243505de14588690f5a21c441f863f124a112c3864173818a00143809541181a2ddc59c83752052320a062ceb3000a2a1c53b8aa713f62a4c55a80b102e61a541dc80c51bbe542c77790fb1f6e45c20b9c1350b461bc44359027015e256a0b2ca8307560ed41d8897282c74e74472415d86ea0e9ca26838282b314f427241578e0255041d38b7682ab2da42d58b56828f089c08041359f0e072a078c2171ae901fe2118b3a8087550c039402781d24ed2002c027079a02049be83e1000a2d24021845505c20b9490481c501da116c03392e9200202040788409083e171427a40678a5e14b437f4043804e001448c8027000a0f845a4937d01020f34a45816d2436010c2e280671d0e4ecc958958716c1019e9be83e11692010c2e2900102da02041e6823d03d24a84039838f0dfe449429689ca808702040b184ff247e53e42188e2e800b009c800927326fa0a7c1f0804300fe0a4c6a485c506660014033875b247900169be82e105260ba417c84d90102119c1f09001079a0eec1c6838f06220c2c1fa9511224a3fc42078fdb20ae074c2a584a702064c3c01b86c506f611940a380051bd24adc10c8ff31ba900160a38005026a215c8618ff480ff0f849be807f0cda379490d8d8512be48d41c7407fa002020403f8155071e285449e85c5085a0154491415580fe0f84800937d01021714078815702aa48d49bb843c82ab0f3487682eb243e10ac0aa415787c203a4a8882a707e905560e9854b006e110c28440f1868e3b1a03fc3e120024df404083cd108645dc214917f0be201fc0b280f101f607344fa40f187c21d7490b85df01e20fd419f912d273503c6839909d058e2b8203fc08108523ad2021c02726fa0f84021807f06260c2ca8583f52a22442c30080f0828f34dc67f82151fe504d6794835119de355469b8cff1ac605fc0b98ff281e31bd49be82e105d20f8480080f10bee3fc42ed926281e353fc7f886c3081d01fe021802707c20e3c03f923d0eb2371203fc02707160e841c7937d00860b9417082e9200249cc14f83e101020f340338a2300fe03c450a8333127a016c02a806304d2051c30185df23f60fd40d4918d1eda072c09a414787c2251c37f413586661bc443588010352051c15a407f804e010c1c7806707164df417282e1200249cc1f08081079a171443194ff0bd60c3c18a921707ea177c8c6909d07de3acc7b64067a6fa0b8417483e113e9010e013900126fa010c127806700c20e247178a152762113c34794ff0eb5019e021802707c24df4040813522464ddc90d93b325622d8409a802726fa)))) (q (q (ReplayFast.packedGroup 6 0x106c9a88fb3028107160b48b75277e454412b416982d207144d2884304ad071612b866d02d106fe1a98fe282d305a40e2841b26a206fc0a041c5a77e05a60b481c502fe09220e2c17f16e905a60f881c502d2092659b8263049105a6309826904e209cc4b481410de22c0c0b4886a84e70dd4371826310d621dc378931b133509c6385825684d329640a08b8e838b2d1c5af8b5116d207145b941f19416285c1ba81f084bb1f2c8b141cda78e2a1c5b985510399095e309800504ba095c0e7825504d20dd41d38877186509a612b8b8884bb095c5ad41cda70e1a8c0e64257836a059412e81cf04aa09c4380825704f60954139877b04fa2e9c1ba92d3116e1e9c41a861f082209a4260427d90ee49943728375280e20bc5cf91752032406c25c824884e709cc5d392d30f4e20d430f841518b909a61348cb484e7182443b86e506ea2e3c0a6850a84e3073c12a8701168e4efc46788cd119209ec54382710ef62dcc17c860924ca0a2c2ae882f106a0b24165883b10e2043c9a6863d0de21a8c198852508f24e1c83b84c10a9e0814191910684e32d7c9d68b6884bb09745054269896e0edc13d425d84ba0e9c1d9893484bb073c12a8a1706ea21dc52a424b944e2d7a123c14b0395079e5b886f110d6409c0f341bf8dda1c04aa08b39037e32da101c6570c8907c650b8a55182e28220f3c9d914a602bc5d241d1873a2d4a0e7c16f009107363248aac8387269465e41a98bd6179a0cdc5eb26a906561d1933082bb17ac610414381de4bba04cc33d0131039e23682ba818b04547e3409387fa4c7203bc487057d012604986f9009101b600283b8809300bc0da80c50336024c1f0804902860fb403680e7038501b62f991e5063607fc10181392451012604983e107ca066c01781b5018a01dc152818302860fb41f482f903b633dc446806d1d7a3bc478c8f851cc247ec741833b0412144c187831b1e86378404f8049020e43d20a1c00501ce024c67b8eb307720aa2049c093000a00bc0da80c501ce066c9f9836b06ca06540e681a929423acc0ae8142839b1b0c29a853b281106560738eb3035200bc0da80c5033600149f98365032a3fe4073836b038605768f2831b02ba0ee47ea82a2838706d40a141a9805e06d4062819b000a4fcc07383c7061e47940a141958dfe17bc302860325ae4822049c19b000a00bc0da80c527e60dac073819501262234039823b2619024e34991e5000a4fcc1b2836b0dfe3a0c34186851f8a0d1ca6d853305f60c340fd855f16c612a4049419b805e06d400283b90351039e01781b5018a0014073869906da0a1498c93f303330f948eb947681cf00bc0da80c501ce1ad40e1819b02da06d40cc81e68387039c35a802f036a03140b686bd05e61aec002824b03371ad40b6888d0d7600140e181d123ad039e01781b5018a00140a5816d01ce0f3c0cd81cf048e06660b681cd02da0984a0381f1116e2ea41cb8198848f2dd41238a86839f052c017819b000a073a125c4d320ca2ccc6188c99195e41a4780424795ee243c5a8882f211e0b5495a419b805e06d4062814b02da066c12582470399092e0b681e7800a079c543419b805e06d406285ef0296039c1f283cf02da00cc0028b71033606cc2f1860323d2074611e83b91939066e83283c117b5039e0b68033036a00149f986ff06a617e407381cf03362a1c0e6ca7703a2098c0e6419b8336091e1309407039a07c20cdcb750c16091c5768aeb15de2bcc57a837d0335091e12e8e0516a1039e0e185ef01cd06d60e58b7b0297444c7f186b50d1a0db41b483710dae420c1f29135225a181480088a6818b031475980c5036a052c12382610e02501c1254247818a091a0a5c14b018a06d400283e1247255049df950f134903160a58e271b8a097c1678005018a09a454381d1153651dc35186b505862b54011860b01920efc08d934484d300bc56880c5800a052c713829f0189097e1f082e1247a54448d186bb00ce4e1a0e6d3db10ee32d20a5c14b039a091c75982610e02095eaa08375049721dc65b4247800a4efa0e6c14b039a091c12581d114ee098c43b8ad284970984a0388b710ee0e043d38795166a09246198a551ba602c4167913e848f00145438005029607340f3caf716a22d1c8478b730c1243441458427105e1eb4388839f0b362da20e6c3e12436079c0e68a7704c60924a868a92839b0f8490d9001036609840f886e310d61bc412381cd04922434a87882f0cee2e7c80c8fb5171109265d48c111969091e137950f14b107c657e950f166d079e0028a8707c2486c0028b75200206cc0f381cd15ee243c417901916b62da49658b6e83cf2bdc4878837100e2d6c5b4824716bd07461ba8377151507161be8609037906fe1318c10836b00bc512414b805e07145688a25005e00140a58b3320ca30c452981b520d206fa0a5c02f000a1ad43469171166641946188a5301622e94468814b1959071651283e1000a486c80081cf039a07120e7cb71195e2e946568c9918fa06d41ba860d103907361f093bb000a07342f580e727e507164d886f110d6409c0da41bf816245020dec5a70aca4af20dbc7a31e1106563498cd10c324c64051819520820f720cac2e9032a0f2c91d85351bb506d68328b7125a62e920d8c125283106b638083608353419477841a78216) (q (ReplayFast.packedGroup 6 0x3c2c37e8f1704e60cee82c8e4e816f049409480e9063101860928d21023e372401f81291d5a040c19d83511e2e018445e80b7010a0d764b3819d026e384205bc0611e1e14941a88f1702563c1419881251a4201a408f8dc9013604a475681030e2e02dc41682071d1101860308f1506a23c5c1adc49723490d4619d8f0d02563c140928d2100d2047c6e481291d5a149c1068d052156485478c406186763c340958f05066204946908069023e372401f809b02523ab4081848520ce1c5c0308f170a4e08344164061820604ac092811f1b9204a4756833b1e1a348401f848520ce0d4438c872503563c1407580b71d12077c8218d5901661e3c7888eff05f2384491a80610cfe188c71740b78e321c9438b833b1e1a04ac7828331024a3484034811f1b9200fc04d81291d5a040c1ad9315105a3c2c1048e4f027602dc26f8f110bbe4c8c0ec81db1ab20f1477f40b7816e02d417e81db254a3bfa1adc5250a423c3c7888c3b0aa63f921a8c71f0f3e3c14198835086b33a241a68e4e86a33b4c18094eb06b50d3609d90d48677117c787852502563c1419881251a4201a408f8dc9007e026c0948ead020603a419d8d052156360c837808306130c244b3433b82523ab4193c20704120c8e7448321a4e6393a18ecd831e090c6e97c8e1086333ab4690831392ce0c460ce8309a0b23842183c765021e08e2019c03312f507461dc81d08087010c36142bf800a0afa182cdaf0c010bfe495807f13050bd62ef949485e7041c11a42ed8a5a2fd2011c02323a1027e04f91c085cb1aac25e42d98d8e150a16ac2d515b90b2e9ea82ca85ab0b2c33293d515f50b362e488c30b890b2e56f866516790b2604082c9168a2a12164c2c92ab6261c164c3af074a2a32163c375051641c448342c386ea0b0c1e786751e121a8c3d188170093095402442c383820cb2160c64f06b20a2c85f8906857f0ee419642bb8c26130215ac47505410abe09788848543356c0424253a5321b620e0c0810771057e34a815f226a1ad42998db50dae1b6468a86052405057e34a934309a2174429a86fe82b301bc050851d212d050e0b682f2817f0a8406186970aa202fc53d8e2e8187093c15081431c5e018402e829f055e522c34680a7018607ec93781c1202636bc35b86d6818708ec11e80c282870a8412780a7055e36d4032842102be4b7c2ab854f053e522c0ac8daf11f6050c13c415f85420abc6da824f014e057c0ac929904a61b720afc2af05421a54053824f1b6a1084032926f0dae1adc36f8277234e07ec0af827885430a84157c16d287d0a8615085f524bd0a86127829f02da435c1578db505410abe803920f22250a86040827a853f093c1779299287e1ae414dc68d0db10a4e32486090c790a4602e92e124f63a0a143c4e11f9621ea141c1091ec50a0628a84db211909f623488ba84e71d143ec859d0a4634347034271808a0214a8f810d1d6109be27485b281eb14fc07a4027804e506a135c26b126909a6925802e84bf3c3c2918f168497092c4da41cd839a2ba2125c24b157107460e883f284af05940e240c39b5e030a0e2c1c515b1094e3308e8084970ebc5ae4249a72a188a101c28129324bc2061c68d0185074683f83f0839b2df41d789f2838b2de40dac3af13bd05860b088ec82d309ec0e740c38b961b5a05fc5f501864c9a03fc005006700cc30981b5015a17d401981cb24be197c019c165006501ee3019464806702b403d85f5156e080c03d80ad123200cc05f8169248617d48d7884300fe1bc44358831047a08ec1248eb502b607a40f981cd04aa07149f99449221a31a41299107081a00ea0e2c067038a0742124c40b0852411447e88090b922edc76241d18a1207cc75a4169840602b403d85f5235e210c48c80bf00fe1bc41f583cf0c2607442148eb5027e05a20e8c5c9248102fe986807b015a080c421891900fe17d48d783e30c260ee41fb8373017e33f40ad9065039901fe54789db00fe376433c41698e0221a43d6886b204e2be43718169169607445b54203815a01ec2fa86f500f61a5c9ff83b924f9071607f84c305f643cc37f41bd8a6e14e437f416990921b8c5ba897513021df44be407b815a184c0de804902d209547e781c500f617cc8f290ff0d2621040e6c5f30de20d744358b75106245f430f813f081642d4720407b8092184c0b481c504aa06f49df870100f64d4443e8be0838b0f849f9830b26f906f60568613009205a4aa8836d27e648647f186f906461a641b694191b464ff20b4c27b009102b6002816504ae02b40e5865d0c261304101814d8d6a4dc2056c00504ae02b42f88ab7015a05a412b814d0cda1c04aa0902b1671053605682570cda4efa056c169037a07140e680ad26a22e3c0f8837526d902b60a680ad0491073612b81c5037a05a45a393bf03e20954486882f106a20ec43881cd0de107c6713825f1b8907160b481f1038a2e3c1ba93db163907160a680ad03890536305814d142d07c60b4824b0c261bc4435883120ca24320dec169037a07c4124950f157602b61ba860b015a05043d387a1106a4d1c3884249aa1e27ea0f8c1bd02d2285c5c7860b029b05343828a92838b285c1ba93db141106f60b4860b16be2d4484781bd16d105a612b81690d3e45fc0b481c503e2317c52b826f028107c612b91510e02) (ReplayFast.packedGroup 6 0x3c42006c11f00c23c4c0818f19071e1b34943400180c23c4c78b8519023e000478780831b9202e47568121024e3484782803f01b63c4426e800d034e0d546d340db8242348401f81271e0a03740308f130a32047c08180db0a82369c3fa94eb0e4a215c17c82fd0705036e0938f050242348404d806f00c23c4c28c811f020603b407484d909c20a547868eff080a0cac268866f03b2426c3c690cd19ae084c06d41d985fa0cac03782db24f20904769920f018a0a0c10982171d1204ec72740c5a1560e3a05cc09b00de01847898519023e040c10680b9018a425c1438d210246030478240b981ba01847898519023e0a2469081231e0a0cbc1958f0b1dfe021c3fb87f521261f9c39280b91e22100426e947f0f0212ec2ce8e890b9a393c1e281d881730184789810301d61a0414a92db1da6093c91a873705f20f1418480b8852b136427088ef080a3c32144c20d00c23c4c28c811f020603b414387f7104a150426c84dd09c23c44786838b1a290a1e03c822f023e03a485583191c59037603780611e26146408f81031e360374782812702463ab469082871e22100426e854105121fdc3fa83110fce0b92143cf1b01ba3c140918d21024e3ab4037811f00c23c4c0748295050e3ff43fb90ab062638b2143c0dd1e0a049c756820d024634840308f130a32047c08180ed0d4e0a1c78683110fee20942a085ff09b2173468a4311823e03a484990ab1d7e38b41888e4e852b3ab478d809b00c23c4c08f80c5033b1b1c78c40dd813601bc0308f130a32047c08180e906623a843f9882d1f7a085c06dce8924e2393a041c0011e1e020c78b40c18d9a3c62041c11d1e0a01847898519023e0c7408d8ead0232348403780611e26146408f81030fe6036c08e8f05065e0cc478586f91e3500060308f131e2e146400080831e22101c06e8dc9023204746908f0506620cac0438f1b1dfe1fdc47790ab018213cc68b8f0d29d60a5206ecf1700c23c4c28c811f01ba1c9c39690ab0ffa021c782812702463ab46908e2d044a067470840dd9e2e00040418f11080e039406e8d21024604847828ead06620cac78d8eff11de1a0426c8ffb25b64be42f68ed31c2253ec1278d0881bb020c78880dd00c23c4c28c811f02060e5c78281271d5a0e54708819d03c6431c7164397880e047c198832b010e3c6c77f87f711de42ac26c8e0306aa215a1cac0831e2203740308f130a32047c08182250e2e1c8441087fd0a8213647e2838b8b9a17fa184c1df1d11089603c811f01d20894716408380c23c4c28c811f01d20e2c3fb87f521561f9c39280831e0a047409381231b923ab469084dd25f20c247164225a0b2259a041c11f00c23c4c197832b1e163bfc0418dc9044a3c341c783951a41089667d91970b9a173c0ed82251d110e5607683918806125422e438f9b06380a041c353023e046408d8d211d5a3c646888e8d0106259c81a8e108717047c0308f130206150426e8dc9023a0c74782400180c23c4c78b8519023e00046e48119023a046c782831d1a4201a475680611e26146408f81030fe6036e06d8fbd12ce0e269398e8881b701a43fb87f3215600a40018084810f047c030831d1e2500060308f131e2e146408f810301da026c0008e4f00d6085c41687390fe620ac2a084d909c213747868f111f8a17342fe8597244a3c52000c0611e263c5c28c811f020603b407580e500023ab409091871a423c1401f80db010e1c843fe831daaf23c6206dc31d1a410036690803f00d23c1404d80611e26146408f810301d613740d385411b4e0be417e87f329d63bfc7de80db252e3a241e28f0a8003026c0308f131e2e146408f80eb07121f2c01480690002003469081231e0a52d478884dd034e12f417c830105fa19bc76992351dfd0e2608f80611e26040c07687170fe6150427084dd1e1a3c449128fe51e2a1254690803f20a9047e0308f13023e3c541b2c4891e3104ae708812582723c4208fc0611e2603b408f8f1908fe4894786411f88ce018478981711e1e11a405bd4431e190186095811f024a3c146e48d21016e01846c18a1280c3049469080610702117c1b243819a423c3c1bdc47b1e310d967868351890e3c62094c48f1e3101860308f1b02523ab41b7871d0ed602dc0948ead023e3724081835106f638421a8c3510e321c9405b80611e360494690811f1b9204a4756812b1e0a040c1b28381071213641c7838a8273076c0ef8e89027239b21c7c7190e4a42ac690806909564c2c7df86811dfe3d8c6ac825f03be177c744438b8256049468880b712a50e2695b92db05f20bf476983839a2e3bfa1c0cfe5080e1c7c3cf80611e36049408f8dc902563c142a98d1111de3a5c77f43658e321c940928d21023e37240958f051e220d9478783810922344478684df2422417c96d82f905fa184c76993371dfd0e06788836507023c3a1b2c3511e2a1c5c3ec80611e3604946908069023e372404d81291d5a04ac782851d28fe4c542ca83648703018494d8f1a86a3040c095811f1b9204a4756812500c23c6c05b836f070238441a884971a22254a1c0c71d0ed60dee0f1823286df083410583659e2e0d8637e8f0a86a33c3c38e876b016e018478d81251a4201a40948ead023e37240958f05020603a41a8851d04be3c441a391a11d110d4638b809b262a))) (q (ReplayFast.packedGroup 6 0x344402a411b8182076c6e4800100963c341ea8d21007e3c14085818b1c22018c78c8d112a9612349bd87190e4a44bc9458d5901663b4c7888eff05f21014081c24f25ee433a060cf050182040c78c411985f2069a081c00100963c341ea8d211e0a372408580611d5a5004081848d071e27e438f87210f3e1ff47e18f170a32150c05883628207119c782804b1e1a372404d853d00c23ab40008d21280200fc0818fc30926097c11f8205043e09941978f0a820734840308ead018b3c540cb81a5228e384202bc10b1c1e02d202ac03f26f61c64392810b227602d2025c0010096119c24080951a41012e6e484e1081614f40308ead0096015406283ed00ad03160308ead01b63484034810b01360fb478580c505f247cc39387252156380c081907f040a433419c830b0545040e0308ead05f247cc3918f0b01b608ec8fd810306720cf41878f1b0dea49a48e9853503da384478b8f111bfa3a22081cf0b0216026c08140c580c23ab41f68f0b01b6348403484e10216026c00080c503b6465c391872d0ffa150c36283730652040e416821501d7084419140c580c23ab406d8d2109c2042c00080c50fee1ff48558e0300c23ab41f68f0b1a4201a404d907f2a26081460c873906720a8c1ef829e818b150c3628d5c80af3c2c05280a701524eec7448eff0a120ef446f4055809634847828dc9018a138439387e90fee215c96d8e7f05f20bf47698f1b1dfe093c68b834b05e23c443378d2880973724270804b00a2007c010805700aa3b4c7088f190c2e021c0758f0505524b6c133872700322412075c4e1009603ac0818f0f0fa2126c20e85751e29040e0308ead0e4e465c0ed81e1069e3a22075c4e100960184756844907f63a7420c80e10f9a474c3ec8f171b6e1674072c1811c9d036e28d85191e36474c78b40618002018469080db1c9e06248748e1080a300047ea401ba2464a9c7698eff00a2185c122801a81bb138437740db80c2348405cc001238e0612043c0010129018603c822f12ce3dbc03c822f0631004e41085fe801b173467d400989ba1014788400391463a22000c0b91e2a00346e4811b1d5a0184789811d1e0a03a40438f0f00023c6c1988013030e393a000c0611e26021c7878517001a372405c8f150012348408d8ead023a3c14000811f01b6419c0018361035601a41059315060d036e0068dc901723c540048d2102363ab40d5800102061c743b586fd097e3c2a043c0871e1a000420191d8810f02e478a80091a4200346e4811b1d5a06ac030811d1e0a047c138871d0e421dac3fe808701be23fa006c11901ca03b400080eb01b63ab48d58f050012348405c8f15023e018478980dd1c5a4adc39082f906020bf43fe8ed31dfe43bc91a8f1b0d020034090c5151e21046607280ed000203ac06d8ead23563c140048d21023e018478984d909ba13847888f0d295a19bc08c8f1b0a360cc436580dd1c5a11bc38b40dd8012348405c8f15032e069406e8e108233136400080611e26137478884e11e1a52b4aaa867b0de90376074905881b70024690803f01723c54000811f00c23c4c83381ab0e321c7439087250ed61ff46718e8901b63c3406e84d909ba0a2206ec11f00c23c4c08180e925f202d42a08e110a2a049206dc0091a4202e478a803f023e419c39087fd0e321c940308f13000203a4270919705024be409540098002047c0308f13020603a408c81211b923ab40048f0d09c2036c0ed81e303be384474481390eba3c442e6851504ba33ea06dc1191b92018478980091e1a13840918f05023e040c8cb872d0ffa03042a4400980123c3c0008403092a4672004c1191b92048475680b91e2a00040308f130206036c786800909b21374788840529b60bd42e68e8903be081c06e81bb025a04cc86a8e4e81bb1d4c3b2823680130184789851702423ab408c8dc901723c54000811f01d2342c3fb87f521261f9c39292f91c22037400484510b320cea06ec1191b92048475692f91c22040c07480b50506076c0ef85cd0eba3a2206dc1211d5a04646e4811f00c23c4c08184e10096342c3fb87f521261f44392948121ce3a6c05a8e4f0ade38440ed8e3c817300040308f13020602e4787806f0a2e03746e480db02463c141128f0d09c20a1c7858f190d9a09f43fb909310f61bf4070428782423ab40918f050136047c0308f1302060cbc10580c121ed08966d080db81ca03b400080eb01723c3c06e80db1d5a46ac7828d211b92047c062800101ba039407680eb01723c3c06d8ead23563c143fb80611e2602e47878517023e0c7206dcdc91a4201847898517023e040c117828701b61da43fb82251e1a150467184d909ba0a567448289a9ba3c42141c10301d24be405a8e570255089628b84e10a810376000811f0232047408d8d211e0a036c06e8e8d1e3103760308f13000202e408c811b1d5a047478287170e3e1f943cf80dd1e3234447f78f0b0dfa3c6c07086b281bb0474782806101823c4a06dcead06ba348205cc00100c23c4c9058f0d1e32036c6e48119023a34846888f050d9a02e206dc0011e32482c786811f00c23c4c08184e101b63c1409381231a4203740ec86f71e35076628d82d881bb3ab43fb87f521561c94112831a81b700049058f0d00c23c4c78c83530d9a469424d8d211a2202e615c8083a96a) (q (ReplayFast.packedGroup 6 0x6c2b780e71e1a00b400085290ab63c6424b8f0f07f601dc769855f2262160401c8005273a33b4101408d805a0004294855b0abe039c2b785a324ae133c7358fc507f23c3c2d184670152006c255819f213a1fac78b808d07e5039e016801b0002160c6b78f151e1e03144e240db8d8a19bcaa58f0f000204042e583291e3603842929530818b16642ca8e4f026e3c5a04cd5350b7500b601693dd0f61023e23b8f18810311e42cc8055a23638b2016c4d90ade006c67985831a423c340228055005a3c3c45e90e70fae1c8471680851b92043c8f38f04805b125c295802c80ab3c346798d211d5a0d4402a40619392271c4e74055821a0154022801b010a1c643e790e7082e3c3c1fc919480ab011400d8467092e021478787190f9e439a00dc0611d5a0154690801b018900b6336933a8037006c6e480551a420414034809b005a3c4c0308ead0002023c11f8fc3040a087c10e8f171e16393c0408467092e127478c8f0f04be3c342ce83fb08a2424c3f190970e420cf419783391c063c6c7828cd90da60a9a040c0611d5a00040168f13011e08fc02a8d21043a393c0c58e11010207d47d591af2785023e0168f130036372402a8d21007e041400081db011e02642b085590a5614a429784d91e1e3c4478d80b508021c9c84982971e3102660168f1300aa348478c8099090e11ec78680c388be3c3a04cc08f03b60184756802d1e26006c6e480551a4200fc08280c3013235dc26c85f5016a1c9c855838f0daa3c1204ccf1b1e32552c362801b1b920154690810500d2026c0168f1300c23ab40708aab1a220fb478580991e2e0da48c640c38036372402a8d21007e04140168f1300c23ab4146852f1e0a438c1c784d92395023e00d8dc900aa348401f802d1e260184756800108ce125c24e954b01b61b142a8854f01ce1b4c0478f051a223c2c1978ee105f20bf41808eff01863b4a073c02d1e2615443628f0d1e1e3c6423381db0036372402a8d21007e04140308ead1e3603842928d030fb61f843f1872510521c8405a80b3071e380c26f82f91e0a336478883ed017e44c4785833923321abc337935681b700b4789849d1e1a125c78783fb1e32552c23381db00c23ab400d8dc900aa3484082809b000204741c78e031e0a33641f680db054e08ec7858e89067203dc0f48f1b1c22039c0c580ea823b006c6e480551a4200fc082802d1e26000438b87190fb21c9493b80b51e361364297855e81b7552c787801b1b9201546908105013600b478980611d5a0fb411d8f0b01ee084478d80e1067a39ba02ac02d1e2647b40308ead00aa427470840559e2a00b47898fc11e1a01847568001027e063c727821d1fb2422402a85f501b63c4405490830a52198c80882ac81b73c5400d8dc909be24dc61c4055827e01847568f15031e393c7ec801b24e6080200dc02d1e26006c28080611d5a440c02a401b80c23ab402a81f31c2207dc0168f130002006c69081a500823c546bb8f0f01b6156c2ac85290a5e1b547888f1b1e323c143188d8081b70184756805503e6384400d8d210316393c0168f131d4e087405180db01ee0fb437f40db805a3c4c0308ead00aa07cc708801b1a42069478a8d771e1e127478683fb1e32119c0c58e4f1d4e097c0f58e89023a0874020809d0262028c7828d11021e03e4878913906524784070401b80c23ab402a81eb1d1202740f98e11026200b478980011262014c7e0945b08ce128c24c8f0d21123c5478c8f0f0aea01bc1fd801b1e0a4a3c2af8ff70a5e1b2478d405580c23ab4000823f20b63484034802d1e2636cc78680611d5a081410d8221043e08747448f171e16393c04e818b1c22479c3ac8f0509b213b4087832f1e220ff428f87310f0100b6016805520b6348202ac05500c23ab4000823f005a0184756821f043a393c0c583f123ce384202ac02d00c23ab40f98e1101b60154690411d84263a9c78b411b9a42044437a805f000244042828ed3156649b418a8f0529d6530c77f405180a6014206dd05b005901560c5804b9d9e393a016c04b1e1a046c01680fd024634840cb92251b920184756802d04363a241108f171e1e048c29e81710236393c2ce811f1e22012c7868d21032e062c7088583043e3c2c02a80ef01b603f4035810b01363c6408e823b1e163a24422893d07924ca439b866f0f123bfa091c04b1e1a00041ea411f89ba337a016c11b1c9e01540258f0d1b920184756802d1e2a065c0c78d211c22421478c8467092a047c1f68f0a823f3c3c2cc954b01b601ac085809b042a047c78b91d31e360384884909320a1047e787810b013604744578f1109ba549208ecf1b01c21b1c04c402d80aa0184756811b1c9e00040258f0d1b4234840c58e1107da3c2c10a806b1b92042c11f81db03d249a47448133023a3c5c28c802d20c23c4477f867f067e0c3c0a1411d8216026c000920b1e1e145c8308eff067e007417d8f1b1e220cf483a928a823701847678eac82070d1429a912a80ab00040258f0d07aa348402a80c1891a3c6202ac0c103b63724000804b1e1a0f54690803f1e0a015476994eb225e430c9bd40558182076c6e4800100963c341ea8d21007e3c14085806500aa3c440548405071e1c643928d5901663bfc17c810280ab0184756811b1c9e08746e4800100963c341ea8d2109ba) (ReplayFast.packedGroup 6 0x9643218379213d09c60168e1104bb04bc098832281bb465c393873f0216011c06e801702a109468cb87270e7e042c2ba9183002e0372119cf13021600b47088047003608cc78a825d1e1a11f42ba919701ba1c9c00b825084bb08cc78a86c51e2600b4708804704ba3c4426e851506ca015a12ec25d080608cc78a86c51e2600b47088047003607cc1388f170a32015c76884d91a423f1402c8495110109c612e81f31e2600041408ead007e09c2140c25d03e6100c000826704e355b46904267815200b47088047003638b407584d91f8a0bd4132c5cd02463a2212ec233005a38440238f131e1e145c78a86c50036000476883d51a41090e28b802d1c22011c238805709ba3c4426c810b00363aec3fc876b046a338c1068e8905ea3c5a11fc517048508ce11986c51e26042c0168e11008e08fc787849b1fca3c4426e8515016a1cb43fe8544847f1b14789802d1c22011c28b823f1e1a090e270846900ad08fe11980010942025a119c6c51e2600b47088047003634848e78f0d046638b407587170e42136426e87530ffa3c4405482371e1e08fc78b834729b63a242e68df302463ab211fc01b1ffa09cc0258eac846f124c7f242339e26030469042259a423b4c00d8f0529d64fda10fc4e7034a438c7564203805a38440f1803e8403038478c41f98002025a0fac09b005a384400d8001025e085c3bc8f5106521d1c82b872525f23ab20f9c4671fc9048e0168e1103c204c438b87190ea61c9409181ba833f00b47088e8903c23484082804100d204c404e801b00023c348e7878f1e263c542948d130abe3c3c45e83fb10ca38b478c87170e321f643a987030e4a0a5c12081231e3606ec0dc86cf0da617341dd82d1281e067c1778efe824700b470881e10002084c1088f171e1614cc47d91a7024507be0168e1103c6041c00d8e4f041207bc26c915b25f107be72781ef0e7e07a40168e11025e078c00d8fc11e1a460c78a84a303db00048c881ec83df07a40168e1100021c9c97c84d909be3c3424f8d6f03db506c45641e9841200b470881e3003639143a4876905e5061627681e91b921c9c39487250136041c3a4876b03da3a249bf818483db041c0168e1103c6006c1038232830b061411385df27d10616787806f005a384400d80011e2e097c1068185219a3d441948e4f0446420a0d2c529000206940f68d20834b07bc787802d1c22006c03c81f30e2e1c743ec876b034a076c0f18dc91c6e36cc2ef88bd1e2e09cc19041a58a52006c00081f51e1a157c78c8d031e361b4c1b781a483eb14a4000834883e704340168e1100823c3c00d837b010907be0168e1100363a2409881dd040e07bc6908041021a07cc3b4876721561d5404281bb032e22f20f9c1ef1a4204340168e111d12081c0ee801b046507be294800103db128c2ad419d805a38440ee813100363c540ce91831a42068478641e9805a384426c84ed03bf4be46e441ab8002420c294802d1c221d5c8a281ab1e0a443c1a189588357081c00d818a834f006c1a281a583163c120d0c40500b2127c6d6419d805a384410381a11e260434a02878f1e2e3c34a3e8fbf1e1e173423c88a2831f081c0168e110262393c0c78d21021a362c3c787571e1a06ec0cbc5cd1f7d063e0168e4f1c2204c400d8fc11e1a460c39d874529e24dfc787418b822608ca0c4c12f0b3a4b9c70341879bea30d48c141858b3a0c820c0d25b1f9a4bea0bdd54b0002151cabc86c71e0a090c78d4143805a384400d822b0442089c7278ead1d12077445c40958936025209cd51f21d60a02031c4af00c504de2418f18808b011483341338a66525469584d91b92042c2a0408b833a3c6a030c01b0002119c24a8d211e32044409287f72156022c030940082573f04690412589b213cc090c1210a8100fe082801b1c5a00fc38e8f170ed64252091ceff1ab23c1208fc209117216640418764823b3f0478640eb9c5a04148e540e7a96a3c3a062c3290201016e690801b011238b468882a312fe3722016c05b1e2a00b419940838fb21d14228801702f500fe08a801b007e38b438c871d0e4a1dac05a928b19c6136414a400d8a6e0d1c1138f11001a181a03ac00100ea0cbc78d91851e1501f6690801b000242ac716808b1b923444030c2a3220201f202dc02d0b8900f600d908b1e3100b600d802d1e2600f478a805b00c2269a031c01b2a3e1c843fe828101cd0186000847d09163c3469080630121016e01e802d00b6020c21780c5092a3c6478a801b16c2272c03080fd1e2e41642cb8e4e818b3c6401e8f1500363c3c062806081073c4c00d8f0d24ae12947e28f1109b626ba02dd02d007b00b4789856f0002160c786805b09b200f48748d20807b00f400d80452a3e1c643e790e7082e3c3c1fe808281cf3f94788403d800211a42408f0f007a348202dc02d1e26006c4d785831e1a00042708dc90eb2016c39e8ead03b607bc74480e71faa3482073c207022a006c863951e811b547c26d83fd1dba1c62016c0e7011a3c44786802d003603ac6e484df135d03ae07380eb03f2161a075c0e71e1a023478883fd005a15bc00d8cf31a423c6403b8ed3023a36d4075411d9e22006c0e589b513e2137c25c8dc913ae36fc301829081d73c648898b7a811b00b400085290abe02340a59356811b023478a8cf31a42))))) (q (q (q (ReplayFast.packedGroup 6 0x22c40ce8f0d0ece3efc3aa90b081171da40d540719e2a02a40168e110036022c690810501563c3c23c8e2d00e23a240f0878f024600240cb8f0c80e312c4045807101bb1d2c78b40ab8962022c0388f171a4202ac06dc3471d1102ae203802d1c2207840f982668117022c05580878932021a055c08b012e3c342988f15005a3844789800909c2076c0f08e891fb2393c05595371e2d02ae08585190b2e07d204bc0012ad9022e01680971e1a068404540979e1e3c5405580db1c9e11ac04b8f1881b7000410e80910042060a055cf15005a384400d8467011606847868f190aea025c7278fd9211227040e5807f1b6a26ea04bcf0f07f600b4708857500de011c04d801b000204bc2cc80971e2e08840558dbd1eae037c0708f5102a6464c00e87470e9e0de477f87cf102a091444d88770b7502ae2ba87c8812f37fc7f58df481173c3c0168e1100363c4c00481db03c23a247ec8e4f0e963c5c28b82170311015e2588071005a38440238f1500360004083820d03c646b4004823509b206843b48f0d212637d4787849900ad01c66908105007d018e78a802d1c2200042768dc71f8a494c031849109323c3478c8db51a4215d40878f0504ee3b4c66c86171579018e27680578a62156a01fcf151e2200b47088d210082006c01f8f13091614640428ed10e2e1f6403280571e1a37d40318f0e80cb3c4429a808a80af3c5401f8f131a42122c28c801b005a384402080850e421ff42a084d91a2a17346908f151e26122c0168e110036010404287170e8a37fc72780030e421ff4410851900ae3c3c2ca85fa80af05ec78c4003805a384410e822300063ab201fc5f91e2a00b47088d210082006c000852904de156c2af8467010a1c5c3ec87451bfe393c01f94cf1ade3c3c12f8f190b2a036c22b8205045203843998f0b0d020ce201fcf151e1a37d40734017801204ac004802d1c22011c00d80eb1c5a219426c87170e320be43e087d90e8a1d4c826803f1e0a005c744813125da053c2b7837f225201c4310802d1c2204c4000809725323b7c19f83bb0d06420c10281b8802f3c14032954b005a384400d805700e23c6c04b8cf51e1e0a5c1fc80172606557204bcf1b2956533c78880c308020a5a038c52f0da64ac202bcf0505f2019412a802d1c22006c1678e2f25323b7c127926f067e18841dd8f0b225a3c5c038814f06061e4c3d292d3055e0f6c72780571e3501c60168e11025a04bc8dd8e4f0d06015e11180f6807f0be4032802d05fa3bfc1c690ce801300b4708801b1e2608cc06e803f02623a24052809700ca002469080571e0a3c64688848d0d9a33e45008aaf05f20bf48fb8eff084246dc867405780120374119807105f2015c233817108064ecc22e40578012348406e809700ca00b4708803f02623a24052812f1c9e002c0968f130216011c00d800101d638b426c84dd21563c4420291bb05ea093c78b8eff0a32080c756810307da3c6c7858219013d002606e809700ca00b4708803f025e393c0988e89044608cc789804700023c64048846700121b1c3668f1b1e0a22bc1a28f1102320dca004cf1301ba000404b8065005a384404884951e1e145c2508f151fae3ab423380470486002402b4097846602ac0008ed3012e0be41c9830118023c1204bcf13021600b4708804701661c9c8498f1901ba025c02c803f02623a240528017003600040488fd708ce12547568f0f23fe145c229820b041a038478591851e2d025e119814900e3348406e801b10ca119c9ca8170807f03741198f13005a3844023801b007e3c5404b8405018201c469080eb1c5a219426c8719209a05442b7821102920194256843e842300b4708804700363c4c06e803f1e2a025c06080711a4238b438c904d029e0dfc0a8856f10ca0be407584d904664d4c0a480652252084478282fd219e3bfa108c68f00024aea0a4c2f9015600041128c01072501c606e80012ada01c2099c40511023f12038cf1301ba00fc78a8097018200b4708804700363c3c09984d90292054439d87430ea620540388f170b2a16e2038c405005a384417a94db0ba23a242e68df31a1e3ab410880711e15052609984d91e263c3c06e8059007e3c5404b8405015200042b78f7b1e3205242ca85991e2e393c29985d104561a3c08094471e0a1b341218fd71d590526789809701ba101409984d90ade3c647bd81490d8e1b3478d8f050a6a13448918f8682933c4c7878517007e3c5404b80c10216006c2a387f710221ba42de41339e263c3c28b803f1e2a025c060810b005a384402380b50e5a1ff42a040c188e207cc7874097807e3c5406e8f13005a3844023801b00023c4426e80c11a4204cc2338096826700b470880471e263c4426e810b016a1cb43fe90ba8183122c075403f9e2600b4708804700360524690803f1e22137406080ea807f052469080dd1e26042c01680ab003608dc7878171056a1c5c3a2803f1d5a04cc78b8e07009504ce016801b021602ac11b8f0f056a1c843fe8517080a02a4099834704c900fe789803f01b905266d080dd84663c4c055801b1e1a037423384691e1e3f94284814881bb3c4c78691970e4e1cfc00d91cf1a4200b4708804704a23c5406e856f0ae609c40a7823f1e1e126c2e1423fa32e1c9c3e890930e46138404d806f047e0fec43d84190e06) (ReplayFast.packedGroup 6 0x438c2af8f0f08ce128c0378d211e32006407d832900ca3c6c0708d030a4a245c7a280d500a10196276852901521b3c2e5910326c21342028cd210036424c3f190970e42043c0448f0504ee336200cc00f009614a401f8dc909da438c2338d771e1e001c78680a9005a384400d800105f642048958f1704be3a24727859d02620064703404b9e26039c028804a80af136495340518a2e015c00d80071e1a0144690951f0e2e1d14855811100d200047038f17068e0bec7448329013a083c84b4057805a3844096812f01c9014601f80511b9100fe003800f005a384401f8e8903c200248f6805708ce3f9445e4057805a003c0038e11007e3a240f0800923da3484786804f0152006c075886509b20be40cf403f800e3c340168e110036481c727812f0e963c5c01f80571e1e097c703859d0e9e1f8c8d9806388da3c6202bd5b7001d00fe00792071c9e1d2c78b8217005a3844097806b0136001c786804f0036000478980090216076c01f85191e1e14c47f2905708ce126c194903d00b500fe23485170077381c2ce80198e9e1f8c8d94007801e00b4708801b000e372411b8f0f00323c4c004810b03c607847568e891fa634840b882a10e2e481c727827301b9006600782370a52127410f4007880a003c0168e1100360004279805f0192076c00c8d21008200ec233849d1e2604440428719209a001c222856f04ba0542003c05f000213cc0648ab3088e001c02b8d2b0bde00fa02bc00f0076119c24e8f13003208dc7878d21022201f442885171e32017c00084f3019214cc29a81c71e3603849d286c70cde1ab201fc00109e62acc20280d88077017c00084f301922acc202843f214e110200cc05f00023f44007c02d00ae372401f805300c6003c78684f3092a04ca007c06503b6018c2038531007e003c74480191e2e084c0168e110262015c6e48f150036460c39d87450ea637fc0dd8e4f0b9a133c2768f130f3200ea032c0571b9200fc02980191e2e003c7448f15005a384400d8001019213b427990c51e263c3423e857500ca16e42cb8e4f20923f640ee8eac80cb00b470881310036203c406904d0e8a460c6ff81dd00c9018e02b8dc9007e014c00c8f171e2a00b470880011e1e165403180c909b213b42798f131e1a36dca938e9a80c7006478b8f151e1e165412f802d1c22003c744813100ae372400d81db030e3c3427988230b9a3c645b380e1139100fe00c8f1700ae372478a84b10002348401f8073021e04347898f051d5a14a4276806304ee3c3c23c807103ee1b542af40718b2a00b4708801b1b66073c7868575013237d2032ce4f007740c475640198032015c6e4803789ee4cca00cc533005a38440078e890262015c6e48f150036000400c8f0d006e0334065945b03b6009469091830f1e133c39d80d50b9a466a01bc02d1c220064786804f0a66003c7448131013a015c6e48f150036000417c8037004a014c02e84cf0ba2348476985cd0cde01a424288a31d5a0bec19482e31dfe091416d878b21561c24a8f808507f63c4c0318f0e806f00647868533005a38440078e890262015c6e48f150036000406481db23061cec3a980371d5a07dca0684d3054a17340dd820f01c900de0168e111e2a003c74481310036460c39f82070f323c4c045822b031d006602b8dc900022accaaa940d2959003e02b8dc9015200040078f170a66177c11381010032076c98381d5004200dc0638d4b2472461446c401980e23c4c78a80571b92003c78b85330bbe34ac786847d005a38442ba804f044e00040548101003600ec727812f23061cec3a187870fb21f5ca408f0f1f8a463c26c8417003201945a781eb13563ab2032c66f06520eec17582df1dfd00ee007834d1e2d003e0388f1300ae372478a84b1005a384400d807301a2034c0f58ead041a02ac08a82350ed21db43a487fd1bfe393c111813b001e3c3427980c11ffa01940548001020200ec268400f822a006c10682350eda1ff43b4873f0eca02a4258802d1c22000423e88b11ffa002c0078065018a00a2069c0d100ae372425880711e2601cc78a802d1c22399c2798f0d218a15d451d40d180ae372425880711e2601cc78a8519005a384400d81db1cce13642798f0d009e15d423e80d10a821fdc3e88811083a02b42df40d180e23c4c78a80571b92076c25880731cce13cc786847d005a384402784d90eea14640d9801b01a6034408a81171d5a3c147ec830d12fe393c77f8ed30b2e0914078856303c901ce6908111007d01c602b8dc9000214a427680730bba01c40ed80c91eaa009406cd40d09a101c6039800100ae37240388f1709da3c5406c94250436399c6d98ead1a421e6c78640d980e600b4929800100ae37242768f151c22420c06c8db326c63c340e7857514850366039800100ae37240388f1709da14a478a80a9096207ac0e38ead041a02ac268803b1a42043401f403b8cde0ca4029945b00760be4171824105ce3bfc16d91bd034d02ae0168e1100360fe420284071e1a3c3c2ba846b0b2a0362039c00100ae37240388f1709da14a478a802d1c22006c6958fc5099e3c3478783f90aea11ac3f5407189da02a42ef822705ea0d7c01b8025205e032c039923a80af01c475680571e2e036c0388ead00ae3c5c0168e1103c6002478a8131040e063c115808b0e7e)) (q (ReplayFast.packedGroup 6 0x105c30b84d904ee3b4a00ac0071e220284105833d004234841fe802d1c2215d4027801b212e4334916873f0fa2426c3b2841709b2137c6e480531cce516c0ed82f90316460c7828015254e209c77f402180d21214086903d0089005e0068f151e2e001c788802d1c22000411680210a5a46a477f80171e1a013c2ba83fd00ae34840348485021a011438c90ab0f9e105c26f8dc90146461478d809f040e08241ac4057805a38440068f15002e3c342ba8f17000e3c4400d800100ae3c6c75c91851b92029426f8e7d00c704c47444057805a384400b8f0d009e3c5c1168001004214b48d48eff001a08bc0038f11066e015c8bc80a501463a240fd88831b9221fc26f856a80af3c1477f8337000e3c4433886a3005a384478a8f0d0aea3c6424186c900ae3c3c24c8c0d180a163c3438bfc80af340c3189382802f0084095800d1e2a04a4086802d1c22010478b822d0002008429691a9001a3c5483387190e4a015c6e481e301660e4c00b8f1880af1c6482687170f0e42ac086802d1c220104034822d000214b48d48eff079e001c788801b0146454c6d9918505da45e417c81db1e3622d41948f05104e027c16e9279002a081c8c44021801a3c5478b80071e2200b4708801b00023c4c02581151b92028c8c28f1b0042348402081390916419c7688f0d0e2e1c84365805f0f0e1ff4782812501964a9c13b82f91dfe3b4c12288268043003478a8f1300023c5c0258dc90146461478d800f022a008478780071e22100478c86c724ee424c3fb8eba8043000405191851e3608b40038f110a6e04048d483431dfe3c14365809307223c32007c467126100360078f17001a3c3c01080631e19008678b800f001a3c3c6d0837b1a41003e78b800f005a384400d8001004201946908041021a021438c872500ae14b42ad84d909fa077a02bc01b005a384478b80651a42010408680850e421ff438b87530e8a42ac01080071e220034787851d00de0284789804b1b92017c0388e4f025e08240bc882d00ae089c1168e891e160f448a240719e2e00840258dc900be3c4c0068f0f003600b470880651a42010408680850e2e1c843fe90ab0456015c103838880af028c0038f110a3a10043ec845300de0284000882d065201d40808f050a763c6c04f86a71dfe015c2a140658042003c0fc404b805a38440f180088043003c010803f820e04346e4803792623482010c0370a5a001c788800d1e1e1474200800f1e1a00843b3802d1c2201bc050801b00020c9c8668329007e028c080822721523a2201fc001006e14b400d802d1c223c3402780071e220034787851d0802003c0108719010a348403780a1064e4334194817703de372201bc0071e220034787851d0802003c78680210fea00dc229806f01423c4c08a84db28da00fc19390cc807f1b140168e11009e001c78883290d4e3c6c29d86c30cde13043098d94806f003c0038f11001a3c3c20087db00431f3c0168e11009e001c788800100423c4c296855b09b20062010c7cf09b6006615d8418801f003c23380071e22003478784010a3a01bc0168e110036000424e84a11e26348478c811500820214aa5807d0e2e1da43ec845301c24614785820b2b023bfc009c1430039003e23380071e220034787851d00de02840168e1100360004786800f0a5a128c6908f19021a3d14845954b01c21c5c1b7882d06520404113822b1d12393c0ee9274801f003478680071e223c4c26d811508ce3c3c78c800f1d12089c009827d0fee1fd484987e710f633ec07085cd2641004eaa580010d9a1b1c7828a2d1e35003eaa580071e223c4c26d8115005a384402784010a3a01bc050801b000204c40ee80091b92004c15e81d9001e3c1478d8ed3068a46148f586171e161f346ca90610e0619bc77f8241061a0bc2009c1dd040e04548ac87f8801f001c78884db000209f415e81d90d8a3c1478d8345062e0dca006c0071e2202840168e110036482c786804f07fa0d6c78981150a2a136c8d284670936348478c951f21ba1c5c39086170ea61f2c3fe8ed3097a0034a3682bd0cde3a2432d8f051dbe04c4103914520de03e416b8efe800f00b4708800f00323ab40098dc903c60024adb80131b920064756802d1c22078c00480071e1a013c007801b034a13640c28d21117a03aa009c03700323ab40038f0d005a384400d8001007e3c4c08a804b01fa144c2998f1700ca083411a81db03ba399c0648e891a420084a8f81d30e2e1734009404b80e200fc78980191d5a003c0168e11009601cc7878fc51fca30ec2e6849b1d12228c690407380e63484a2d82f91cce076c029803f1e26145c037807100323ab408a802d1c220d1c74481fd013a04c410385ef0c0e134c1168f0b20c23bfc34092a71e363c1419e907880e700fc7898517000e3c341fd806f009601c42fc80191d5a04540168e11009e12c400d951f1e8a1c5c3ec87531b6e0d1c744809d0262081c0ee8867037645143818fb10ad20ddc308901480e30064756803f1e26045400d8f17041a08e4032c0071e1a003c00d87692156547c690806504623c3a032c7650096006c0038f0d0ed242aca8f8d211e2e09cc028c0b91c9d012e0038f0d08ce11a47f28f0e807f0064756800f2b6e069200cc02d1c22001c786804f001e006c000803f1b92012c29484ed1aee) (q (ReplayFast.packedGroup 6 0x4250807d0ed2004e3fb8071046900360ed92228007002c10680071e2200b4708801b001a3c3402780030026005423384a3092e3484787810d010a42ac0ac4015801a3c34005820d000e3c440168e110036008400a8dc88043004c00680211e1e00fc74888bc807f000c0168e11001a3c34027800b041a001c788801b007e056484990ab010a51fc01e8d20804300048ca80250a56005c97e9190802f140418f9258802b137c75440138006001c788800d1e1a002c28f820d014200b47088f150aea008469080171d1200542e6804300264cfc844813717f1010e0038f1101420034786800b0a3e083400180211a4200b4708857507fa006c23384990fd63c3a00ac0071e2202840068f0d0016147c10680031e2a0084690802d1c2215d400d8043101a011423380150b71011678a802d1c22001c788800b001a3c3400b8e890142147c10680030042348493980128087001c78880a1001a3c34005851f041a000c0108d2107fa00043ec87cb104237d425d879d1e1e136400a9190802f04c40ee85cf11624bd46f940038016000400b80031a42005401e8e091e1d00f6005859d00a1005624c84a31e1e165478a400381ae0ca40168e11001a3c3402780071e22002c28f801b002a010c23380850e2e01147878f4504e6393c01e80031e323c14aa580f701c10116233802d1c22000424b852b1e2a37fcaa58e4f00060402021c00d1e1a0d44006807900ae00b4786800b0002010c787852b232a156c71985c28087006c0168e11009e035c04287170652001c788851f000211247a282731c9e00f47828003040214bc36980430981000e0038f1104465234001401781ae003478680171a4201141a88bfe80af3484786801b1e2a12144d34045805a38440068f0d009e001c788800b0a3e006c23380850e2e1c743ec881323663c3c24b92811e29005e0038f11001a3c341fe800b005a384400d801708ce12642518f0f1b2e3c5200bc0171c9e00b47088045025a04c48fe8e88808b005c727803d1e0a011477f8337051a3c6a022c0171c9e00f47828329001a3c3400580071e2200b4708801b014e0a3478d833d1e1608a44308f0f008a061c78a8e911b92137c78c92f92442340a022c02d1c22076c0f1953f1b9100f6000832f06560cc47858eff1e36029c8a54017801a3c340168e110016391400a8d2103d23724498802d1c2204bc0038f110a3e006c233849900763c3a00acfe90e3a035c006803d1e1900360068fc11a423c6423d80c2801b0034095800b041a00b4708801b0082234a007c04120ce42b48a4400d805a38440ed81e31b663722005c0071e223c5c005851d0a2a3c3c789800d28fa3c32006cf17001a001c788800b0a2a3c4c2908f1b001e3c540168e11002a348402090670e3a1dac38c87cf0e2e1e1c06f8513000215d41fe841709b2137c25a84b31b92228c0518e89044e007408080f71dfe069c78281db24f24d8c76940159e2e001c788800b0a3a3c3c28a8f1309324692009c02d1c223c542ba80071e22006c727812f126201146e4400f9e2a04a46908fc1026e3c32005c00d1e2a002c0948d210026012c0078dc88027003478a800b0252348408e800d1e2a04dc005c0151e36005c785820b001a3c5478b80071e2202840168e110002002c6908041021a419c03a871d06721dac009400b802a3c6c00b8f0b001a3c5478b80071e2200b470880010116002c039832f06723c1400e9123044e3b4c744813103ba015c7e08f191e1a185c1fe88b111361f5c3a14057805a384478b80151e36000400b8f0b0116002c0398339003a089c74481dd026208ac727820b001a3c5400d8f1300961e646e4811f1e1a0194787400b801a3c5478b80071e2200b4708806b001601bc7278f0f01263c4c0258dc900ca3c342ba84db00ad024e0378f0f1e2a00b4708947d09323c342c5857511d5022e78b853b001a3c54117802d1c22006c08a810702263c4c6e48f050146014c07b86d30f66089c78c91651f823b4c31589311e1a4ac430b828f0aea26ea039c0171e16082c0038f110142006c4169136802b005c785820b001a3c540038f11014200b4708833d002a3c340398dc9008e041c025808b025601d6034807481170054786800d1e2a3c5c233808b1a4211e48fa8f0e8117119c00a80b680e70054786800d1e2a01cc045800f1a41022e000848b08f23c4c78784fd1add01ce00b8f0b067a082c0068f15000e3c44050802d1c2201cc69080690082043403ad03d20cd01ce00a8f0d002e3c2c19e8f1700020194787806f00e63c4c29684fd233d01ce10580071e22028400d8001022a3b9c82e87fd00e3076c092922280cb12544984015802e3c2c19e820b001a3c540038f11014200b4708801b081615d40108d21002a01ac005806f1c9e3c3c0228dc9001e015c26c84db1cce3c4c844849911d5015e0038f1107fa00b4708804f0036105c3e687d30f961d0425d81510b9a076c0ee933f1d11011626f8e7c802b001c78880a1001a3c5400b8f0b04160cf40108d21005a384400a800f1b92041c26f952b219900560038f110142003478a80171e16082c19e80211a4200b4708857508163c5c00a8115020e044c7898dc91e0a014c3d98f19008a1f343ec8d031e1e12647e68ce91da618ac2c78bfa808b001c78883fd005a38442ba804f1136) (ReplayFast.packedGroup 6 0x21438c904d03b635b4744813102a215bc69c8444801f006c0058d21001a119c0168e11008200240008f0d09223c4c08880850e421ff400381208003003c78a800d08ce00b4708800b1a42010400480031d5a001c788801b07fa15d40468f130a563c6403b8ed300021c64716805b1b92017493d9102800300b4708800f1e2a15d400d800b1a42001c78883fd001a01042338f1900ee3b4c0018ead00021f3c826841709b2137c6e4936303b607ac0319182801f00340058d210012001c788801b092e124c78981391e190036007800d1e1a002c1a88d20801f004c7898009001e1174012802d1c22002c690804100063ab400d8001002a38b46e480172206016a00ac0071e2200540068f0d07fa00b4708800b1a42010438c87cf003100560098f13001200046f64013800e3c440068f0d07fa002c690801b0222120426d82bb21b9003e0068f0d0016348400480071e22006c29581391e2500369ca80088017002404b800d1e2a002c78980071e2200b4708801b1e1a013c1fe847d09b615d420b87cd0fa61f2c4098e3f0cde3c640e585be801b002400080948017021c004c0031d5a3b3c78780031d5a0004727800d001616742cc8f171e2a3f0c0ed905b1b9247b4004400b801a002c0168e111c9e04bc0038f111e1e100428e806f00063ab4050801328fe003c3a387e70e4a395c25e85cd0cde005478b85cf1d1200740ed81eb1b92011c05a810901761c1c78282f904820b4c98f8efe803b000c756821b08ce15b40e940159e1e001c7888e4f0016003c3a387e71cae17343a687c70e4a1d540018ead0002088400a801d1dfe008437e8f0b00523a241e38b4e80530cd410790e48043000c75682210002007477f802d1c2204bc0ed80211d1246fc1b0402183b6000c756802d1c2202940f591d31b923c1402381090169005678780071e22100428e8e4f0016004c22c800f0e8e1f9c25e866f0e9a1f1ca3f8467001a00b4708812f00de02840008f1b116a1aac39a8ed3009a1c1c12080151d12083c1588f0b07ae0eec17b833f07e1005603780071e2202840168e11025e100402687070482000c756851d0fce12f43378e570b9a119c00080151e1608541eb83bb296e514a00ac3c52865003e7878e4f005a3844097801b001d004e0168e11025e006c3ef8fe9001f381ca908f170df63c2a006ce4f1e1e001c788802d1c22006c6908041001a0e04009947e801b0054690800b1c9e3c3c2ce8f1706f6000c7568221005a384402080071e223c3c200851d003600347898111010a1c5c39087d90f961ff4a698e57097a003c2a1400d9e1e000c75680071e22006c7ee800d0b9a13f472b8dc90fd242ac7164015805a384469080410016393c09780071e223c3c200851d00063ab400d8f0d117a00ec78b80151e263f742e68e570fd2424c85587d129a6022420c86491e3100560018ead0442001c788851d0036547c08887170e423d143e587fd1c7e33eca36800f8d4a17349908f1a801b000c75682211e1e001c78880010a5a3f742af85cd1e32395caa587e923ae424c07094d2801700b47088e4f025e001c7888f0f0a3a000c756801b000213640058f13001a3c3426f8dc9001e22f401d8f170a5a157c7ed82911da644cc78c82a32226185c0e58ade80271f7c3f18fe90e4242847a8400f805a384409780071e2214740018ead0036014c7338d6d1fc2076c7448f15041e11ac2cc918301061cea006ce4f00163c4c26c8f0f000200346e4800f1a42127ca0d8f17042e000c756800f1a423f4c78a8599005a38440038f1100363d443a787e3011e51fa007c0071e22006c00780811e29003e0038f11003612740f6837b00a90036727800b1e2613640038f111e1e14740018ead005a384400d8db303d607dc744820f001a3c147e08d210082043c0078f15093a156478c88910c8d003e23c8599010a020c38b400d9b66017c3d99102801713640168e11025e001c7888f0f080201bc0018ead0142006c00084dd09b63724786805f1ae22acc6b681db03ee3a24107800b0222045c6908f051fa60c3418b8f151dfe3b4c2cc8fed048a464a005c20f005a38440978f0f00063ab40038f1100161d1c3a4875502b206ec19485cf1e2e08848d1853b1e360cc419b8f05061a3bfa005c20f005a38440038f111e1e147403780031d5a006c7a885991e2a3f4c08d40038006012c6e4800d001601a401b400b8016000c7898115000e3c4410680a10036003c0149136801f003c786800d002a00848bd8f1b0662004c7824021801a000c0258dc91e1e008449881708043001c78884012156424c0018f13022a00b4708801b216600f4a108d20802b000c0058f13022a083400d8e3a8027000c0258dc9001e3c3402f83371dfe4c04953400f801a000c0258dc91e26001c788801b027200da006c00b00063c4c08a80071e22147c0168e110036119c0098f0f001a3c3402783fd09b604e42a08d210fee126c3e88e991e2900360098f0f08ce000c0258dc900163c4c106802d1c22000424984951e2a348400780610019004e2338003009637240058f13022a08340038f110036000420080211e1a005478a859521661f7c849876b002500860038f110802002c0018f13022a147c00d84db0272150469087f7007a424c859401588ce000c0258dc900163c4c08a820d0036)))) (q (q (ReplayFast.packedGroup 6 0x1ce70d89de80e301c4123401b8d6a006a038c14d039501be9be8d8507c21b0c37f938b220d01b685282ab058a3cc2034c0331531015e00283b9001900fe30186052021003603483f307e2049c0018057001a0da403785ed02be01b437f85e90d76415a006c06b001a00040389541007d01c60388eb3007d01c61458425197101be1b488b30dfe01b630191aa80af01ac0068001007e01fc036400380d600340008005007e000c196803d2a82109402b8eb280db32b4568828b1749000e006806b0002000c01f83f10bf21bfc1a283f3024e01a41b986b50d76475c82b9511026a072c2638012800701ac0068001007e01ac1f9800d00da01bc038807300020a2c03f8ba50e022eac34a800280e70014549803d07e60034036806b00de01fc565856915a201c403980091006256a039c00522ee09a412a903327f2183456a8eb30d1a237489a4071800a32e403f8ba700762b4c65c8375166a241c81487a91812201c3808cb7195a230c89880090816169c9e5406f801a31fc0008ac705162e62036c06f00fe0cb4038806d195901c6035806f065a1a74001842480df0cb40358cb900da1a74001c0010c4601c40de80030dee01ba038cfdb230201be7c186351ee501b60358b7b00da3e0c0de8fda80db2dec7c186f7000500865018a8104960adc0108dcf153d01ae002825680d34eec44640658a5a051a031c3b900ad014e029803c80bf007c02f406180fe289202fc0312a860176379827f0649007600e8cb880b73e8479282b31aa9015e14583a30001015603f8333276e072438088c31455014e85e8012806b00d40ad888680a30d9c35e86d8809f18240ca82610c922152026c37521f1012e2b290090c1a201c42d404787460b02022c68d2241010e2f6807a8083144426a401b80363e1a01fd403175900f601d803d25922dda01ec70116f100367fc800c80772de401bc03b006e02b45b84037806e4efc35a817302fe4bcc01e802f02be0f8c94b403d8d6a05cc44892f304de13bc89e929911e900de01e8b7316ea18340e581650e022ddc53d803f16ae00dc3788871107e2d1c543927f16d100fe01e8a7b16ae2dcc3368b47150e40cc7c493c716d21704230828b25c900f657b8b7502ca00ec5058b5b005e4dac05883b9007a542c1f08edf078d00f6009943f1b9900ee3808b77007a00ec0b980bf001d00f603f8b7080772bdc0b6801300fe2dc45a38b7516e61c043068b770d2a240caa28e8316b600243178b6e806f168c01788792a024f1a009ca9b000a2d445ee8013006e2f82009cbe30ca62dfc14583a3280e2384471807f17b600f46bf839f042a004c58389070f4e1e0c41f8f4d06ae0d541eb87c50076038c5ef86a9143d004e5f18b7f0516501c1d1865300fe2f6c01e80131afd00f638a87a310ea0954378802f0b46540443c85b080772f8c3298b7f05160e8ca03803b079e0e6c3d1825504b600bc8a88b0680772dfc1d182bf160e241c3d38783037e3d3201bc70117c500b60168ca1006e00ec01e870b029500f600292dd007a15442a7855702ba3f0c8f48605202500f600285eb007a35f41f081d0807b1dec01e887324d640ec9d18a0d102e1bdc76d403d807a001496e8155278a1b7c80893ab0dd500f600280290d2e05540b184a1035249cc01e95130772063201ec9f70dba4eac37b8dbe807700dc01d88e902c233b44618005222a4bac152818304ae09ec1dc8e47053200f49f98cf7055100f61b883691faa0a74151403b806e33b4461800505a900de0168ca115b200dc5d6837500520e946428cbf0b4600ec3d387a1106a20fc01e86e1007e436c0e18a6f196500fe4ff8cb8807700dc1d280af007e296c2ea8be2805b00b401d8bac807f00dc1bb90b9217a4e9c1308145167632cc8538a5a807700a46428569006e168c1d28375007a1e8401d80af14b500ee2d18029190a15a401b83a506ea00f43d08cbf0be6479401d8b3b0d3e403c3498c39196632f430593e70d4a32e201ec1750f5a202c388839f0b4218dc65c403b86ea00a41d288f8806f00145bc402d805232142b488c319662eb40028b79074a32e430493750f4202bc6258a5b19da2cea014c9df0e02277403f88c313b100865738b7507462eea00ecbc1183a2c4c5ac8ab10c1a24b200dc68d04a652aa00cccb9159211345584017849e4c4a001c00300010056002898d02ca50f40b28a890c2a2a62007c903005d003667b83f08017545476c400980122c74006800f05d2002c62d817326a1003e5e4800d00122c749a8800f00270f3c15f400f98c601fc62d8b8f000a2d7c1d3837500122c748a8802f18ba2aec12a81b6801b318c5c7800516be0e9c0048b1d1202317c0e5800d17924d4462e8abb0c1a0afc1f283e303320c14161400d98c6072c5c7800516be0e9c0048b1d12020f849be900105c21c04630923d03e2086c12a830525a64f04a264009a6a200240bf86b517922e3c1be8abb001a4bcc62e90a318c6001432983ab16be096c7d387a31afe0f3c9e08a7b02bd003662d800b80fe318a004cc630396317c62e860d171e318c62e8abb000a2d7c1d8825b120e428c16393f90f4e312441f859b0c79001e03683f680073dd45c9400180063ab400784d900023c34004800d09223c4c0038f1109ba37246b8840300be006c0058d2108ce00b470880410222) (q (ReplayFast.packedGroup 6 0xc65f405380062eb2028c003170501360018bbc8093000c54f404380062bea020c003151100fe0018ac2806f070c025803380062b9c6598003000a2dd465c804f177500c67418022805f007c69786d308e500b601685c88053098c1c34027800600b48164007800e2db2012c0030059008e0018ca0804312549ca401f981e007c88e80230981007e607801d2239003e001800e8023001401e400f800a00f40078011002700bc0094011990a00140e28072801f49340078011009631ca008c011005e00140e68c9700e62fca008c04b001f32cc5d68ad9009e32e2006c3e1007d001e5ce8c971656013464640038022003ca5f8011001e0074a82800306d60a9c0148005000e1084215842f253a072c02a85c500b1001e008800f003a403c0028651000e015402c40078afe1702001c005000e00340b28002800f00141d093f30007003c00e80030df2434c00f40038022003c34e80032a0a00a46c2906300421a0c167826d04aa01f48078005297e4d0c7df920f09de133c02080ed079e001c2fb857f248e024407a82c900f1001e008800f201e068c0034003805200141f083b90005003e0178011001e00a47c38a612956008637c8056801f00440148005039601540128001007a0084009816f1f4e009c12a800e804f002402a81cb0de20504434813d14aa4ebc52b40218022009400080090052020434a8055039600849be83a1246e1bc42059416804b00140ab801f800a00a402a81cb0de221a438093bf038655042128ec32a9a327a008c01f07ca004411d8042803f001400f8169002217d48d78060803f004401480050062009c349801f07c61bd437c941f0d06017c3dd90830a5247ec01280bd1ae64c62013c031002200a401383e125d2019c037402780aa001401981cb006e01fc0248026806f507c0084031805200dc01891070d46004400f8055000a00cc0e5807f283e1bc44358849195a32646188ed5195d010e002930c803f004401480050d2600fc00f83f5283e47ec35f84c911ba1bfa01fc0050772010c1f84037806e0f84008823d006247a4a9c80608063004401b823d00fe03cc018403780fe0044002801f006e03b4018ca2523ae4e1a00fc0a50062007c051805d03fd00de8fd800680230014019807f0022018403881c903cd00861f080028023018401f80050d32180494a836d28ee01447f18053002248f41f28077039e368c9af4011807e18041b694770d320144029807f002200140108d492682172401b82ff1c61014e1f091c51d0e01d4900403f800a01fc260934100fe00f46bd8b33174a0e9c378886b204e241c568401183963f8c008403780fe0014019813f09824cd4378886b204e014a014c0370dee015402d803700da4b7401f807b005201fc3bd802f000a4194013407b8536072a036c02900da073c002825500b6091c017807f1362009e013803c80db379402d404387da015a01bc07f005200dc0178005144a00f45d2870b0d1a1ad489a83a7039e0f3c12a911f00f100de03f802f0052001401b8a25007a2e94009877b074e00248b38a53113e31f201bc02f008601b40d981cb00fe00a40028037174a2ccc6578013074e54643dc886d00aa1bc2036c5ef0bc5010e0028029008605a2013cba5004e004a021c05b00f601b435186ff102e010c554407b800a01fc01481cb1db6015401b8a53174a00241d3814080db00bc03f8029000a06cc6568b33195e004c847894480b701fc0148a24805f0f8402b4029805e016c7418621133200a419985c5000a01660b2805880b700a42e28005005205ac199805b02ca0ee470e405b8052001402d801d0359016e0028037262e0022017d2d1005d00a613485eb201e001401483e10dea188434790b502da059a014d3850bd6403c002802924a6495c31091e529c500a6014805b216900a62e4806d11d2240c2c18db5133217ac807800500524164819819b259a47e4827819280db4e142f5900f000a538a02dc42f0b91012e00e801680772d341458a8880430a1430093c300f5007600292c8802f005c00085c4802f008c34a93c500d644c40028a7b003646042058021003a00045b0805b103e012c0e5802f04aa005c9be803a809732e45648a9915862b9c0258a8880b701ac0028083039632e4199805b0c6218d47998d250da601b2041c33300b30ee47c040238002001402c8021003a006c34a824917fe2a9c9e085c1002a016c01181c11f01008e00a81cb19722d645898b870c6a18b4318825b00450166000801b0d2a0014233824927821704233825707723e047b881cb0032072c32a8cb8804f0e9c7d3402386ea4b4c3d387a1107e1eb432040218d2a188c02c8fc11ffe496a00ec695049a4a7a000c695226210d4217801d29fe000200ec6950c4a3f340d8818080031a54312808125664794898843500364e94002801726fa0954217843b019e09e47ac80270042000436b86a3003a0b3407a4001800a47940eb93c30306008c00040278396020a000c027272a479400282570b9207040d780011efe0d0472f8d411d3e3dc46ef826b02f9020e02a808280430054010408382ca00ee01d8fa70025006e0bf801a810303ec07f83e30d7a441a03ec275087200ba03dc60123c251da03cc03d12ee004a00ac015075201e4002897880f30ec40da40778d2e481203ad5111d0d) (ReplayFast.packedGroup 4 0x5c0068045001e00040018037000a217c1e38039059e4f7c42588330036102c8328078803712940174017801e0034022816d0042005c92b858b0de6221c36b80392ae9003600683e701d203ec077801b0da61bfc0329000803701d400640178b0e003a006c3cd07c2003474380672021002e00b86972a2a007400b869700f60014005801b0d6a09ec832800f0d06009c7f286471dea3b6431c8efc8017005c012800f000a010c020807b00761a5c01380010c8e01dc13d800a804b01ec01b860d002e001400780270002191c001807d10aa01fa00bc07b000a00940368ab500de007458a89070f4e20d48688017000500960258005004a00748324025800601ec30480510f4e20d442692650c3a1924323840b082a012401f802524ae00740a5802314ee4b540194051800601ec304800500a200ec020805b00ba0054324837d0c36427c41787ad107601c41cf859b05250146001806b002a0654028407f80fe01ae024806b217101fe00a950f00a342e40284003800632ca016c0030059001e00180068077000c01d40198006006203ec003059501ee0018cb880f3000c4aa407780061992039c003190901c60018b6c80df000c5c6406d80062d72030c0031871017e0018a5a80bb000c5aa405b80062d3202cc00315b1015e0018b3a80ab))) (q (ReplayFast.packedGroup 3 0x5c004869d000a00f41bb85650322213c3d0884b1daa095c018946900bd005e853801700e619cc02f400b80260014005803c8043001401e802100b201ec002803d00a600ac03140218026002e001837700f6002c02c401f8022015c03d8053008e016200ed065000629dc020801d070a0dd4034401d84c62154014401b889a007a00bc5eb0045003600a87628017005448a40018016000400686008003003c016800d0002005c07a801e802f003400084ad16c20f840de400189f20004006800f0de616249cc800f001a01140b680050dee1be43688fa3079200d403a81d28003003486586d70dbe1aecac386f90d46) (q (ReplayFast.packedGroup 2 0x14007800116f600242f88027156e419413d800b002201ec001804f000e0132005c07b00061824832861b10721eac13d800f0032007477a813f1af1001e03d80030c12002400785f1156e00140138015001a04fc71984611dea006c00340098002015400f800b0026008401b806100f601cc80786a50c1a) (ReplayFast.packedGroup 0 0x2003c8bb80088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37170 : (runProg 6 (evenMask 217) (s37170,get4 s37170 0) p37170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h76 h84 h94 h96 h112 h116 h123 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z703 u94 94),(R Z4918 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5676 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7064,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨Z161,Z3931,Z161,Z161⟩,⟨Z915,(R (R Z5071 u84 84) u124 124),Z915,Z915⟩,⟨Z1831,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1831,Z1831⟩,⟨Z2761,Z7308,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4564 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5224,Z1088,Z1088⟩,⟨Z1966,(R Z6762 u116 116),Z1966,Z1966⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7572,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4796 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5425 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2175,Z6895,Z2175,Z2175⟩,⟨Z3509,(R Z7764 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z4976,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R (R Z5710 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2605,Z7146,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4112,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,(R Z5127 u84 84),Z971,Z971⟩,⟨Z1859,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1859,Z1859⟩,⟨Z2821,(R Z7360 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4663 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),(R Z5272 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z6808,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,(R Z7610 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z559,(R Z4823 u76 76),Z559,Z559⟩,⟨Z1394,(R Z5482 u91 91),Z1394,Z1394⟩,⟨(R Z2213 u59 59),Z6918,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3563,(R Z7828 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z5018,Z811,Z811⟩,⟨Z1761,(R Z5744 u115 115),Z1761,Z1761⟩,⟨(R Z2639 u59 59),(R Z7200 u116 116),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z289,Z4208,Z289,Z289⟩,⟨Z987,(R Z5154 u84 84),Z987,Z987⟩,⟨Z1897,(R Z5854 u115 115),Z1897,Z1897⟩,⟨(R u127 Z2866 127),Z7461,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z446,(R Z4745 u76 76),Z446,Z446⟩,⟨(R u71 Z1161 71),(R Z5308 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u48 48),Z6844,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩,⟨⟨Z628,(R (R Z4866 u76 76) u124 124),Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5530 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6955,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z879,Z5044,Z879,Z879⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5771 u48 48) u112 112),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2682,(R Z7255 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4393 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R (R Z5184 u84 84) u115 115),Z1051,Z1051⟩,⟨Z1937,Z6727,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7506,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R (R (R Z4766 u76 76) u84 84) u124 124),Z484,Z484⟩,⟨(R Z1207 u32 32),Z5376,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2081 u112 112),(R Z6876 u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3452,Z7729,Z3452,Z3452⟩⟩,⟨⟨Z657,(R (R Z4889 u76 76) u115 115),Z657,Z657⟩,⟨(R u127 (R u96 Z1583 96) 127),(R (R Z5569 u48 48) u112 112),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z6999 u116 116),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),(R (R Z4930 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R Z5688 u48 48) u112 112) u115 115),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 Z2509 57),Z7078,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z165,(R (R (R Z4022 u48 48) u76 76) u112 112),Z165,Z165⟩,⟨Z924,(R (R Z5086 u84 84) u124 124),Z924,Z924⟩,⟨Z1835,(R Z5803 u107 107),Z1835,Z1835⟩,⟨(R (R Z2770 u113 113) u125 125),Z7322,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5229,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z6789,Z1972,Z1972⟩,⟨Z3321,(R Z7586 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z547,(R (R Z4802 u76 76) u91 91),Z547,Z547⟩,⟨Z1328,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1328,Z1328⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z6899 u116 116),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3519,(R Z7780 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R (R Z4995 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z5722 u107 107),Z1749,Z1749⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7156 u116 116),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z975,(R Z5132 u84 84),Z975,Z975⟩,⟨(R Z1867 u116 116),(R (R Z5830 u115 115) u124 124),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2837,Z7404,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z369 71),Z4680,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3376,Z7619,Z3376,Z3376⟩⟩,⟨⟨Z563,(R (R Z4844 u76 76) u115 115),Z563,Z563⟩,⟨Z1402,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1402,Z1402⟩,⟨Z2246,Z6922,Z2246,Z2246⟩,⟨Z3569,(R Z7844 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),(R Z5023 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1765,Z1765⟩,⟨Z2670,Z7211,Z2670,Z2670⟩⟩,⟨⟨Z295,(R (R Z4285 u48 48) u112 112),Z295,Z295⟩,⟨Z992,(R (R (R Z5163 u84 84) u107 107) u124 124),Z992,Z992⟩,⟨Z1909,(R (R Z5864 u115 115) u124 124),Z1909,Z1909⟩,⟨Z2885,(R Z7472 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z456,(R (R Z4749 u76 76) u124 124),Z456,Z456⟩,⟨(R u71 Z1169 71),(R Z5321 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u48 48),Z6856,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3425,(R Z7680 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z635,(R (R (R Z4871 u76 76) u107 107) u115 115),Z635,Z635⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5544 u48 48) u112 112),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z6961,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z888,Z5051,Z888,Z888⟩,⟨Z1819,(R Z5779 u115 115),Z1819,Z1819⟩,⟨Z2686,(R Z7270 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),Z4472,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R (R Z5190 u84 84) u124 124),Z1058,Z1058⟩,⟨Z1952,Z6735,Z1952,Z1952⟩,⟨(R u64 Z3088 64),Z7513,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4775 u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1217 96),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),(R Z6883 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,Z7742,Z3471,Z3471⟩⟩,⟨⟨Z679,(R (R Z4894 u76 76) u115 115),Z679,Z679⟩,⟨(R u96 Z1637 96),Z5574,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7031,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4949,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5693 u115 115),Z1724,Z1724⟩,⟨(R u57 Z2522 57),Z7097,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4064 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z940,(R (R Z5092 u84 84) u91 91),Z940,Z940⟩,⟨Z1845,(R (R Z5808 u107 107) u115 115),Z1845,Z1845⟩,⟨(R u126 Z2806 126),Z7334,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4650 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R (R Z5251 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1976,Z6795,Z1976,Z1976⟩,⟨Z3327,Z7591,Z3327,Z3327⟩⟩,⟨⟨Z551,(R (R (R Z4808 u76 76) u91 91) u115 115),Z551,Z551⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5467 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2191,Z6904,Z2191,Z2191⟩,⟨Z3528,Z7798,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z769,Z5008,Z769,Z769⟩,⟨Z1753,(R (R Z5732 u48 48) u112 112),Z1753,Z1753⟩,⟨Z2619,(R Z7168 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z267,(R Z4168 u84 84),Z267,Z267⟩,⟨Z979,(R (R Z5136 u84 84) u124 124),Z979,Z979⟩,⟨Z1871,(R (R Z5840 u48 48) u112 112),Z1871,Z1871⟩,⟨(R Z2849 u63 63),Z7418,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4724 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5290 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6825,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,(R Z7628 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z570,(R Z4853 u76 76),Z570,Z570⟩,⟨Z1409,(R Z5495 u91 91),Z1409,Z1409⟩,⟨Z2256,(R Z6930 u116 116),Z2256,Z2256⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z5034 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5759 u107 107) u124 124),Z1787,Z1787⟩,⟨Z2674,Z7221,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),(R Z4328 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1028,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1028,Z1028⟩,⟨Z1920,Z6714,Z1920,Z1920⟩,⟨Z2908,Z7490,Z2908,Z2908⟩⟩,⟨⟨Z462,(R (R Z4754 u76 76) u84 84),Z462,Z462⟩,⟨(R u71 Z1175 71),(R (R Z5333 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2068,(R Z6861 u116 116),Z2068,Z2068⟩,⟨Z3439,Z7708,Z3439,Z3439⟩⟩,⟨⟨Z646,(R (R (R Z4876 u48 48) u76 76) u112 112),Z646,Z646⟩,⟨Z1564,(R Z5551 u107 107),Z1564,Z1564⟩,⟨(R (R Z2316 u46 46) u61 61),Z6978,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z5061 u84 84),Z907,Z907⟩,⟨Z1823,(R Z5784 u124 124),Z1823,Z1823⟩,⟨Z2735,Z7279,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4494 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z5198,Z1072,Z1072⟩,⟨Z1956,(R Z6746 u116 116),Z1956,Z1956⟩,⟨(R (R Z3095 u58 58) u59 59),(R Z7529 u116 116),(R (R Z3095 u58 58) u59 59),(R (R Z3095 u58 58) u59 59)⟩⟩,⟨⟨Z493,(R (R Z4782 u76 76) u124 124),Z493,Z493⟩,⟨(R u96 Z1228 96),(R (R Z5397 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2138,Z6887,Z2138,Z2138⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨Z685,(R (R Z4899 u76 76) u124 124),Z685,Z685⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5582 u124 124),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u126 Z2391 126),Z7041,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),(R Z4960 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5699 u115 115),Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z7124,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z194,(R (R Z4094 u48 48) u112 112),Z194,Z194⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5100 u84 84) u91 91) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1851,(R (R Z5817 u48 48) u112 112),Z1851,Z1851⟩,⟨(R u126 Z2813 126),Z7346,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4658 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1115,(R Z5268 u107 107),Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z6802,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,(R Z7595 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4816 u76 76),Z555,Z555⟩,⟨Z1358,(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),Z1358,Z1358⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,⟨Z3545,(R Z7810 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z5013,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1757,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1757,Z1757⟩,⟨Z2632,(R Z7186 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z271,(R Z4177 u84 84),Z271,Z271⟩,⟨Z983,(R (R Z5146 u84 84) u124 124),Z983,Z983⟩,⟨Z1879,(R (R (R (R Z5845 u48 48) u112 112) u115 115) u124 124),Z1879,Z1879⟩,⟨Z2855,Z7446,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R Z5295 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z6837 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R (R Z4861 u48 48) u76 76) u112 112),Z620,Z620⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R (R Z5501 u91 91) u115 115) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124)⟩,⟨(R Z2264 u48 48),Z6942,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R (R Z5039 u48 48) u112 112),Z873,Z873⟩,⟨Z1791,(R Z5766 u124 124),Z1791,Z1791⟩,⟨Z2678,Z7234,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z306 7),(R Z4360 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z1044,Z1044⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7499 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R (R Z4759 u76 76) u84 84) u107 107),Z472,Z472⟩,⟨Z1195,(R Z5361 u124 124),Z1195,Z1195⟩,⟨(R Z2077 u112 112),Z6869,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3446,Z7719,Z3446,Z3446⟩⟩,⟨⟨Z651,(R (R (R Z4883 u48 48) u76 76) u112 112),Z651,Z651⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5559 u48 48) u112 112),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2323,Z6993,Z2323,Z2323⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R Z911 u84 84),(R Z5067 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,(R Z5793 u107 107),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z7295,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4528 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5205,Z1076,Z1076⟩,⟨Z1961,Z6756,Z1961,Z1961⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z7559 u116 116),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨Z514,(R (R (R Z4792 u48 48) u76 76) u112 112),Z514,Z514⟩,⟨(R u57 Z1244 57),(R (R (R Z5401 u48 48) u112 112) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6891,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3501,Z7754,Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z4909 u84 84),Z696,Z696⟩,⟨Z1659,(R (R Z5665 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2401,(R Z7051 u116 116),Z2401,Z2401⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z704 u94 94),(R (R Z4919 u84 84) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5678 u107 107) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2441 127),Z7070,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z162,(R Z3976 u76 76),Z162,Z162⟩,⟨(R Z916 u84 84),(R (R Z5073 u84 84) u91 91),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1832,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1832,Z1832⟩,⟨(R (R Z2766 u113 113) u125 125),Z7309,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z4594 u48 48) u107 107) u112 112),Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),Z5225,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z6767,Z1968,Z1968⟩,⟨Z3317,(R Z7576 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4797 u76 76) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5429 u91 91) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,Z6896,Z2177,Z2177⟩,⟨Z3512,(R Z7766 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z4991,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5714,Z1743,Z1743⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z7147,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4131 u84 84) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z972,(R Z5128 u84 84),Z972,Z972⟩,⟨Z1862,(R Z5823 u115 115),Z1862,Z1862⟩,⟨Z2825,Z7373,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4664 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),Z5274,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z6812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,Z7613,Z3372,Z3372⟩⟩,⟨⟨Z560,(R (R Z4824 u76 76) u124 124),Z560,Z560⟩,⟨Z1396,(R (R Z5486 u91 91) u124 124),Z1396,Z1396⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,⟨Z3564,Z7837,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z5019 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R (R Z5745 u115 115) u124 124),Z1762,Z1762⟩,⟨Z2667,Z7202,Z2667,Z2667⟩⟩,⟨⟨Z291,(R (R Z4226 u48 48) u112 112),Z291,Z291⟩,⟨Z988,(R (R Z5155 u84 84) u124 124),Z988,Z988⟩,⟨Z1899,(R (R Z5855 u115 115) u124 124),Z1899,Z1899⟩,⟨(R Z2874 u115 115),Z7464,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z447,(R (R Z4746 u76 76) u115 115),Z447,Z447⟩,⟨(R u71 Z1163 71),(R Z5310 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z6846 u116 116),Z2053,Z2053⟩,⟨Z3420,(R Z7650 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z629,(R (R Z4868 u76 76) u107 107),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5535 u48 48) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6957 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5045 u124 124),Z882,Z882⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R (R Z5772 u48 48) u112 112) u124 124),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2683,Z7261,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4395 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R (R Z5185 u84 84) u115 115) u124 124),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6729 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R Z4768 u76 76),Z485,Z485⟩,⟨(R Z1208 u32 32),Z5378,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2082 u112 112),Z6878,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3456,Z7737,Z3456,Z3456⟩⟩,⟨⟨Z663,(R Z4890 u76 76),Z663,Z663⟩,⟨(R u127 (R u96 Z1588 96) 127),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7005,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z713 7),(R (R Z4945 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5689 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z7080 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z166,(R (R (R Z4024 u48 48) u76 76) u112 112),Z166,Z166⟩,⟨Z926,(R (R Z5088 u84 84) u91 91),Z926,Z926⟩,⟨Z1836,(R Z5804 u107 107),Z1836,Z1836⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7330 u116 116),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4628,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5231,Z1103,Z1103⟩,⟨Z1973,(R Z6791 u116 116),Z1973,Z1973⟩,⟨Z3322,Z7588,Z3322,Z3322⟩⟩,⟨⟨Z548,(R (R Z4803 u76 76) u91 91),Z548,Z548⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z5458 u91 91),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6900,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3521,Z7783,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z4997 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R (R Z5723 u107 107) u124 124),Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u122 122),Z7158,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z247,(R Z4160 u84 84),Z247,Z247⟩,⟨Z976,(R (R Z5133 u84 84) u115 115),Z976,Z976⟩,⟨(R Z1868 u116 116),(R Z5835 u124 124),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2838,(R Z7409 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z370 71),Z4684,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R Z5283 u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3378,(R Z7621 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z564,(R Z4845 u76 76),Z564,Z564⟩,⟨Z1403,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1403,Z1403⟩,⟨Z2250,Z6923,Z2250,Z2250⟩,⟨Z3570,Z7845,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z833,(R Z5026 u107 107),Z833,Z833⟩,⟨Z1768,(R Z5755 u107 107),Z1768,Z1768⟩,⟨Z2671,(R Z7213 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z296,(R (R Z4286 u48 48) u112 112),Z296,Z296⟩,⟨Z994,(R (R (R Z5165 u48 48) u84 84) u112 112),Z994,Z994⟩,⟨Z1911,(R (R Z5866 u115 115) u124 124),Z1911,Z1911⟩,⟨Z2888,Z7475,Z2888,Z2888⟩⟩,⟨⟨Z457,(R (R Z4751 u76 76) u84 84),Z457,Z457⟩,⟨(R u71 Z1171 71),(R Z5324 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6857,Z2057,Z2057⟩,⟨Z3427,(R Z7683 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z638,(R (R Z4872 u76 76) u107 107),Z638,Z638⟩,⟨(R (R Z1497 u94 94) u125 125),Z5547,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6969 u116 116),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R Z5052 u124 124),Z895,Z895⟩,⟨Z1820,(R Z5780 u115 115),Z1820,Z1820⟩,⟨Z2689,Z7273,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z321 71),Z4473,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R Z5193 u91 91),Z1064,Z1064⟩,⟨Z1953,Z6737,Z1953,Z1953⟩,⟨(R u64 Z3089 64),Z7518,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u96 Z1222 96),(R Z5387 u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),Z6884,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3472,Z7743,Z3472,Z3472⟩⟩,⟨⟨Z680,(R (R Z4895 u76 76) u115 115),Z680,Z680⟩,⟨(R u96 Z1638 96),(R Z5575 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2380 126),(R Z7032 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R Z4950 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨Z2560,Z7103,Z2560,Z2560⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4076,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z941,(R (R (R (R Z5095 u48 48) u84 84) u91 91) u112 112),Z941,Z941⟩,⟨Z1846,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1846,Z1846⟩,⟨(R u126 Z2807 126),Z7337,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4652 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1109,(R Z5256 u124 124),Z1109,Z1109⟩,⟨Z1977,Z6796,Z1977,Z1977⟩,⟨Z3328,Z7592,Z3328,Z3328⟩⟩,⟨⟨Z552,(R (R Z4809 u76 76) u91 91),Z552,Z552⟩,⟨Z1346,(R Z5469 u91 91),Z1346,Z1346⟩,⟨Z2193,Z6907,Z2193,Z2193⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u32 32),Z5009,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1754,(R (R (R Z5733 u48 48) u112 112) u115 115),Z1754,Z1754⟩,⟨Z2620,Z7169,Z2620,Z2620⟩⟩,⟨⟨Z268,(R (R Z4170 u84 84) u115 115),Z268,Z268⟩,⟨Z980,(R Z5138 u84 84),Z980,Z980⟩,⟨Z1873,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1873,Z1873⟩,⟨(R Z2850 u63 63),Z7427,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4734 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5292 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6827 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,Z7629,Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4856 u76 76),Z599,Z599⟩,⟨Z1410,(R Z5496 u91 91),Z1410,Z1410⟩,⟨Z2257,Z6934,Z2257,Z2257⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z5036 u48 48) u112 112),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨Z2675,Z7223,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1030,(R (R (R (R Z5173 u48 48) u84 84) u112 112) u115 115),Z1030,Z1030⟩,⟨Z1921,Z6715,Z1921,Z1921⟩,⟨Z2914,Z7491,Z2914,Z2914⟩⟩,⟨⟨Z464,(R (R Z4756 u76 76) u84 84),Z464,Z464⟩,⟨Z1182,Z5337,Z1182,Z1182⟩,⟨Z2069,Z6864,Z2069,Z2069⟩,⟨Z3441,(R Z7710 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z647,(R Z4877 u76 76),Z647,Z647⟩,⟨Z1565,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1565,Z1565⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6980 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5063 u84 84),Z908,Z908⟩,⟨Z1824,(R Z5786 u124 124),Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7285 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4500,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R Z5199 u107 107),Z1073,Z1073⟩,⟨Z1957,Z6749,Z1957,Z1957⟩,⟨(R u126 Z3207 126),(R Z7544 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R (R Z4784 u76 76) u91 91),Z499,Z499⟩,⟨(R Z1231 u84 84),(R (R (R Z5398 u48 48) u112 112) u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2145,Z6888,Z2145,Z2145⟩,⟨Z3491,Z7751,Z3491,Z3491⟩⟩,⟨⟨Z689,(R (R Z4901 u76 76) u124 124),Z689,Z689⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5584 u124 124),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 Z2393 126),Z7043,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R Z4963 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,(R (R Z5700 u115 115) u124 124),Z1736,Z1736⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7126 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4096 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z5108 u48 48) u84 84) u112 112),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1853,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1853,Z1853⟩,⟨(R u126 Z2815 126),Z7350,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4660 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,Z5269,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z6804 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,Z7596,Z3353,Z3353⟩⟩,⟨⟨Z556,(R (R Z4817 u76 76) u107 107),Z556,Z556⟩,⟨(R Z1363 u59 59),(R (R Z5475 u91 91) u107 107),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2204,Z6913,Z2204,Z2204⟩,⟨Z3546,(R Z7813 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z787 96),(R (R Z5014 u48 48) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1758,(R Z5738 u115 115),Z1758,Z1758⟩,⟨(R Z2635 u59 59),Z7192,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨Z272,(R Z4179 u84 84),Z272,Z272⟩,⟨Z984,(R (R (R Z5150 u48 48) u84 84) u112 112),Z984,Z984⟩,⟨Z1893,(R (R Z5847 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u127 Z2859 127),Z7449,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4740 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3412,(R Z7641 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z621,(R Z4862 u76 76),Z621,Z621⟩,⟨Z1447,(R (R Z5504 u91 91) u124 124),Z1447,Z1447⟩,⟨Z2266,Z6946,Z2266,Z2266⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z875,(R (R (R Z5040 u48 48) u112 112) u124 124),Z875,Z875⟩,⟨Z1792,(R (R Z5768 u48 48) u112 112),Z1792,Z1792⟩,⟨Z2679,Z7237,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4364 u91 91) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,(R (R Z5178 u84 84) u115 115),Z1046,Z1046⟩,⟨Z1925,Z6723,Z1925,Z1925⟩,⟨(R Z2928 u128 128),Z7501,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z473,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z473,Z473⟩,⟨(R Z1203 u32 32),(R (R Z5366 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2078 u112 112),Z6870,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3447,Z7723,Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R (R Z4885 u48 48) u76 76) u112 112),Z652,Z652⟩,⟨(R Z1579 u63 63),(R (R Z5566 u48 48) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2325,Z6995,Z2325,Z2325⟩,Z3644⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,⟨(R Z912 u84 84),(R (R Z5068 u84 84) u115 115),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1828,(R (R Z5794 u107 107) u124 124),Z1828,Z1828⟩,⟨Z2748,Z7297,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z330 71),Z4532,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R Z5206 u124 124),Z1077,Z1077⟩,⟨Z1962,Z6757,Z1962,Z1962⟩,⟨(R u127 (R u123 Z3256 123) 127),(R Z7562 u116 116),(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨Z515,(R Z4793 u76 76),Z515,Z515⟩,⟨(R u57 Z1245 57),(R Z5406 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6892,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3503,(R Z7757 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),Z5666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2422 u48 48) u63 63),Z7052,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,Z4921,Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5680 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2443 127),Z7072,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z163,(R (R Z3990 u76 76) u91 91),Z163,Z163⟩,⟨Z919,(R Z5076 u84 84),Z919,Z919⟩,⟨Z1833,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1833,Z1833⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z7318 u116 116),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4622 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5227,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z6781,Z1969,Z1969⟩,⟨Z3318,Z7578,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4799 u76 76) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5447 u48 48) u91 91) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,Z6897,Z2180,Z2180⟩,⟨Z3515,(R Z7768 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R Z4993 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5715 u124 124),Z1744,Z1744⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),Z7148,(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4132 u84 84) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,(R (R Z5129 u84 84) u107 107),Z973,Z973⟩,⟨(R Z1865 u116 116),Z5825,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2826,(R Z7393 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),(R Z5275 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z6814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨Z561,(R (R Z4840 u76 76) u107 107),Z561,Z561⟩,⟨Z1397,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1397,Z1397⟩,⟨Z2244,Z6920,Z2244,Z2244⟩,⟨Z3566,(R Z7838 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z5021 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5748 u124 124),Z1763,Z1763⟩,⟨Z2668,Z7203,Z2668,Z2668⟩⟩,⟨⟨Z293,(R (R Z4227 u48 48) u112 112),Z293,Z293⟩,⟨Z989,(R (R Z5157 u84 84) u107 107),Z989,Z989⟩,⟨Z1902,(R Z5858 u124 124),Z1902,Z1902⟩,⟨Z2878,Z7468,Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4747 u76 76),Z452,Z452⟩,⟨(R u71 Z1165 71),(R Z5315 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u48 48),Z6847,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3422,Z7654,Z3422,Z3422⟩⟩,⟨⟨Z631,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z631,Z631⟩,⟨Z1487,Z5538,Z1487,Z1487⟩,⟨(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z6959,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z885,(R Z5048 u115 115),Z885,Z885⟩,⟨(R (R Z1817 u107 107) u115 115),Z5776,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2684,Z7266,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4396 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5187 u84 84),Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),Z6731,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7510 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,(R (R Z4769 u76 76) u91 91),Z486,Z486⟩,⟨(R u96 Z1210 96),Z5379,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),(R Z6879 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3469,(R Z7739 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4891 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5572 u115 115),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R Z2345 u125 125),Z7012,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R (R Z5690 u48 48) u112 112),Z1714,Z1714⟩,⟨(R u57 Z2518 57),Z7094,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4044 u76 76) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z935,(R (R Z5090 u84 84) u91 91),Z935,Z935⟩,⟨Z1837,(R (R Z5805 u107 107) u124 124),Z1837,Z1837⟩,⟨(R u126 Z2800 126),Z7332,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4636,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5232,Z1105,Z1105⟩,⟨Z1974,Z6793,Z1974,Z1974⟩,⟨Z3323,Z7589,Z3323,Z3323⟩⟩,⟨⟨Z549,(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),Z549,Z549⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z5462 u91 91) u124 124),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6901,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3524,Z7787,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),Z4998,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R (R Z5725 u48 48) u112 112),Z1751,Z1751⟩,⟨Z2616,Z7159,Z2616,Z2616⟩⟩,⟨⟨Z263,(R (R (R Z4162 u48 48) u84 84) u112 112),Z263,Z263⟩,⟨Z977,(R Z5134 u84 84),Z977,Z977⟩,⟨(R Z1869 u116 116),(R (R (R Z5838 u48 48) u112 112) u115 115),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2846 u63 63),Z7413,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z387,(R Z4700 u115 115),Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R Z5285 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6819,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3380,Z7623,Z3380,Z3380⟩⟩,⟨⟨Z565,(R (R Z4847 u76 76) u124 124),Z565,Z565⟩,⟨Z1404,(R (R (R (R Z5492 u48 48) u91 91) u112 112) u124 124),Z1404,Z1404⟩,⟨Z2251,Z6925,Z2251,Z2251⟩,⟨Z3572,(R Z7851 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z5030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5757 u107 107),Z1773,Z1773⟩,⟨Z2672,Z7215,Z2672,Z2672⟩⟩,⟨⟨Z297,(R (R Z4287 u48 48) u112 112),Z297,Z297⟩,⟨Z996,(R Z5166 u84 84),Z996,Z996⟩,⟨Z1914,(R Z5869 u124 124),Z1914,Z1914⟩,⟨Z2897,(R Z7484 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z459,(R (R Z4752 u76 76) u84 84),Z459,Z459⟩,⟨(R u71 Z1172 71),(R (R Z5325 u91 91) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6858,Z2059,Z2059⟩,⟨Z3428,Z7693,Z3428,Z3428⟩⟩,⟨⟨Z641,(R (R Z4873 u76 76) u107 107),Z641,Z641⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5548,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2295,Z6972,Z2295,Z2295⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z5054 u124 124),Z897,Z897⟩,⟨Z1821,(R (R Z5781 u115 115) u124 124),Z1821,Z1821⟩,⟨Z2690,(R Z7276 u116 116),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z322 71),Z4484,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5194,Z1067,Z1067⟩,⟨Z1954,Z6738,Z1954,Z1954⟩,⟨(R u64 Z3090 64),(R Z7520 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z491,(R Z4778 u76 76),Z491,Z491⟩,⟨(R u96 Z1223 96),(R (R Z5388 u107 107) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2102 57),Z6885,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3475,(R Z7746 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z682,(R (R (R Z4896 u76 76) u115 115) u124 124),Z682,Z682⟩,⟨(R u96 Z1640 96),(R Z5578 u115 115),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2382 126),Z7038,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R Z4954 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5696 u124 124),Z1729,Z1729⟩,⟨Z2563,(R Z7105 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4080,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z942,(R (R Z5096 u84 84) u91 91),Z942,Z942⟩,⟨Z1848,(R (R Z5812 u107 107) u124 124),Z1848,Z1848⟩,⟨(R u126 Z2809 126),Z7338,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1112,(R (R Z5261 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6797,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,Z7593,Z3339,Z3339⟩⟩,⟨⟨Z553,(R (R Z4810 u76 76) u91 91),Z553,Z553⟩,⟨Z1347,(R Z5470 u91 91),Z1347,Z1347⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,⟨Z3531,(R Z7801 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z780 u48 48),(R Z5010 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1755,(R (R Z5734 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2623,Z7176,Z2623,Z2623⟩⟩,⟨⟨Z269,(R (R Z4172 u84 84) u115 115),Z269,Z269⟩,⟨Z981,(R (R (R Z5141 u48 48) u84 84) u112 112),Z981,Z981⟩,⟨Z1874,(R (R (R Z5843 u48 48) u112 112) u115 115),Z1874,Z1874⟩,⟨(R u127 Z2853 127),Z7437,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4736 u76 76) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6829,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R Z7630 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R Z4857 u76 76) u124 124),Z609,Z609⟩,⟨Z1414,(R (R Z5497 u91 91) u124 124),Z1414,Z1414⟩,⟨Z2258,Z6936,Z2258,Z2258⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R (R Z5037 u48 48) u112 112) u115 115),Z864,Z864⟩,⟨Z1789,Z5764,Z1789,Z1789⟩,⟨Z2676,(R Z7225 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1032,Z1032⟩,⟨Z1922,Z6718,Z1922,Z1922⟩,⟨Z2920,Z7492,Z2920,Z2920⟩⟩,⟨⟨Z465,(R (R Z4757 u76 76) u84 84),Z465,Z465⟩,⟨Z1183,(R Z5338 u124 124),Z1183,Z1183⟩,⟨Z2072,Z6865,Z2072,Z2072⟩,⟨Z3443,Z7713,Z3443,Z3443⟩⟩,⟨⟨Z649,(R Z4880 u76 76),Z649,Z649⟩,⟨(R Z1574 u32 32),(R Z5553 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6988,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z5064 u84 84) u107 107),Z909,Z909⟩,⟨Z1825,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7288 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4524,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,Z5200,Z1074,Z1074⟩,⟨Z1959,Z6752,Z1959,Z1959⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7550 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z503,(R Z4785 u76 76),Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5399 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6889,Z2151,Z2151⟩,⟨Z3498,(R Z7752 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z691,(R Z4904 u84 84),Z691,Z691⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5656 u48 48) u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 Z2394 126),Z7047,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),(R (R Z4964 u91 91) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,(R Z5703 u124 124),Z1738,Z1738⟩,⟨(R (R Z2585 u54 54) u58 58),Z7133,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4100,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5112 u84 84),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1855,(R (R Z5819 u48 48) u112 112),Z1855,Z1855⟩,⟨(R u126 Z2816 126),(R Z7351 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4661 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,(R (R Z5270 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6806,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z7601,Z3355,Z3355⟩⟩,⟨⟨Z557,(R (R (R Z4819 u48 48) u76 76) u112 112),Z557,Z557⟩,⟨(R Z1364 u59 59),(R (R (R Z5479 u91 91) u107 107) u124 124),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2207,(R Z6915 u116 116),Z2207,Z2207⟩,⟨Z3547,Z7823,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,⟨(R u96 Z798 96),Z5015,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1759,(R Z5741 u124 124),Z1759,Z1759⟩,⟨(R Z2637 u59 59),Z7195,(R Z2637 u59 59),(R Z2637 u59 59)⟩⟩,⟨⟨Z287,(R Z4180 u84 84),Z287,Z287⟩,⟨Z985,(R Z5151 u84 84),Z985,Z985⟩,⟨Z1894,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1894,Z1894⟩,⟨(R u127 Z2860 127),(R Z7451 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4741 u76 76),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z1149 7),(R Z5301 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6842,Z2030,Z2030⟩,⟨Z3413,Z7644,Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z4864 u76 76),Z625,Z625⟩,⟨Z1461,(R (R Z5506 u91 91) u124 124),Z1461,Z1461⟩,⟨(R Z2267 u48 48),Z6947,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z877,(R Z5042 u115 115),Z877,Z877⟩,⟨(R Z1813 u107 107),(R (R (R Z5769 u48 48) u112 112) u115 115),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,Z7244,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),Z4376,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1047,(R Z5180 u84 84),Z1047,Z1047⟩,⟨Z1928,Z6725,Z1928,Z1928⟩,⟨(R (R Z2929 u116 116) u128 128),Z7502,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4762 u76 76) u84 84),Z476,Z476⟩,⟨Z1205,(R Z5371 u124 124),Z1205,Z1205⟩,⟨Z2079,(R Z6872 u116 116),Z2079,Z2079⟩,⟨Z3449,(R Z7725 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z653,(R (R (R Z4886 u48 48) u76 76) u112 112),Z653,Z653⟩,⟨(R u96 Z1581 96),(R (R (R Z5567 u48 48) u112 112) u115 115),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2330,Z6996,Z2330,Z2330⟩,Z3645⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,⟨(R Z913 u84 84),(R Z5069 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1829,Z1829⟩,⟨Z2749,Z7300,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z331 71),Z4540,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1079,Z1079⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,⟨(R u127 Z3257 127),(R Z7566 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z518,(R (R Z4794 u76 76) u115 115),Z518,Z518⟩,⟨(R u57 Z1248 57),(R Z5415 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6893,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3505,(R Z7761 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z701 u94 94),(R Z4915 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),Z5668,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u48 48),Z7056,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),Z4927,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5687 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7075,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z164,(R (R Z4014 u76 76) u107 107),Z164,Z164⟩,⟨Z922,(R (R (R Z5081 u48 48) u84 84) u112 112),Z922,Z922⟩,⟨Z1834,(R (R Z5802 u107 107) u115 115),Z1834,Z1834⟩,⟨(R Z2769 u125 125),Z7320,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4624 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5228 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,Z6783,Z1971,Z1971⟩,⟨Z3319,Z7584,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4801 u76 76) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5452 u91 91) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6898,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3517,Z7777,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1746,Z1746⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z7150 u116 116),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,(R (R (R Z5131 u48 48) u84 84) u112 112),Z974,Z974⟩,⟨Z1866,(R Z5826 u124 124),Z1866,Z1866⟩,⟨Z2832,Z7399,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),(R Z5277 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6816 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,(R Z7616 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z562,(R (R (R Z4842 u48 48) u76 76) u112 112),Z562,Z562⟩,⟨Z1398,(R (R (R (R Z5489 u48 48) u91 91) u112 112) u115 115),Z1398,Z1398⟩,⟨Z2245,Z6921,Z2245,Z2245⟩,⟨Z3568,Z7843,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z5750 u124 124),Z1764,Z1764⟩,⟨Z2669,Z7205,Z2669,Z2669⟩⟩,⟨⟨Z294,(R (R Z4228 u48 48) u112 112),Z294,Z294⟩,⟨Z990,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z990,Z990⟩,⟨Z1905,(R Z5860 u124 124),Z1905,Z1905⟩,⟨Z2884,Z7469,Z2884,Z2884⟩⟩,⟨⟨Z453,(R Z4748 u76 76),Z453,Z453⟩,⟨(R u71 Z1167 71),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),Z6852,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3424,(R Z7671 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z632,(R (R Z4870 u76 76) u107 107),Z632,Z632⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5540 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6960,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3611⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z887,(R (R Z5049 u115 115) u124 124),Z887,Z887⟩,⟨Z1818,(R Z5777 u124 124),Z1818,Z1818⟩,⟨Z2685,Z7267,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z319 71),Z4408,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R (R Z5188 u84 84) u124 124),Z1056,Z1056⟩,⟨Z1951,Z6733,Z1951,Z1951⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7512,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4774 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1212,(R Z5380 u124 124),Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6880,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,Z7741,Z3470,Z3470⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4892 u76 76) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z5573,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7025 u116 116),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1723,Z1723⟩,⟨(R u57 Z2521 57),Z7096,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4052 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z938,(R (R Z5091 u84 84) u91 91),Z938,Z938⟩,⟨Z1838,(R (R Z5807 u107 107) u115 115),Z1838,Z1838⟩,⟨(R u126 Z2803 126),Z7333,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4640,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1106,(R Z5233 u124 124),Z1106,Z1106⟩,⟨Z1975,Z6794,Z1975,Z1975⟩,⟨Z3326,Z7590,Z3326,Z3326⟩⟩,⟨⟨Z550,(R (R Z4807 u76 76) u91 91),Z550,Z550⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z5466 u48 48) u91 91) u112 112),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z6903,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3527,(R Z7792 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R Z5000 u124 124),Z758,Z758⟩,⟨Z1752,(R Z5730 u124 124),Z1752,Z1752⟩,⟨Z2617,(R Z7165 u116 116),Z2617,Z2617⟩⟩,⟨⟨Z266,(R (R (R Z4164 u48 48) u84 84) u112 112),Z266,Z266⟩,⟨Z978,(R Z5135 u84 84),Z978,Z978⟩,⟨(R Z1870 u116 116),(R (R Z5839 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2848,Z7416,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4704 u115 115) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6820,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,(R Z7625 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z566,(R (R (R Z4852 u48 48) u76 76) u112 112),Z566,Z566⟩,⟨Z1408,(R (R Z5494 u91 91) u115 115),Z1408,Z1408⟩,⟨Z2252,Z6928,Z2252,Z2252⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z5033,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z5758 u107 107),Z1782,Z1782⟩,⟨Z2673,Z7217,Z2673,Z2673⟩⟩,⟨⟨Z298,(R (R Z4288 u48 48) u112 112),Z298,Z298⟩,⟨Z1023,(R (R Z5170 u84 84) u124 124),Z1023,Z1023⟩,⟨Z1919,Z6713,Z1919,Z1919⟩,⟨Z2907,Z7489,Z2907,Z2907⟩⟩,⟨⟨Z461,(R (R (R Z4753 u76 76) u84 84) u91 91),Z461,Z461⟩,⟨(R u71 Z1174 71),Z5330,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2062,Z6859,Z2062,Z2062⟩,⟨Z3430,(R Z7695 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z644,(R (R (R Z4874 u76 76) u107 107) u124 124),Z644,Z644⟩,⟨Z1553,(R Z5549 u124 124),Z1553,Z1553⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R (R Z5058 u84 84) u91 91),Z899,Z899⟩,⟨Z1822,Z5783,Z1822,Z1822⟩,⟨Z2719,Z7278,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4486 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z5197,Z1070,Z1070⟩,⟨Z1955,Z6744,Z1955,Z1955⟩,⟨Z3091,Z7527,Z3091,Z3091⟩⟩,⟨⟨(R Z492 u76 76),(R Z4780 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1224,(R (R Z5390 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,⟨Z3477,Z7749,Z3477,Z3477⟩⟩,⟨⟨Z683,(R Z4898 u76 76),Z683,Z683⟩,⟨(R u96 Z1649 96),(R (R Z5579 u115 115) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2384 126),Z7040,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5698 u115 115),Z1734,Z1734⟩,⟨Z2576,Z7114,Z2576,Z2576⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4092,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z943,(R (R Z5099 u84 84) u91 91),Z943,Z943⟩,⟨Z1849,(R (R Z5814 u107 107) u124 124),Z1849,Z1849⟩,⟨(R u126 Z2812 126),(R Z7341 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R Z5266 u124 124),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6798,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7594,Z3351,Z3351⟩⟩,⟨⟨Z554,(R (R (R Z4811 u76 76) u91 91) u124 124),Z554,Z554⟩,⟨Z1349,(R (R Z5471 u91 91) u124 124),Z1349,Z1349⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,⟨Z3534,Z7808,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R Z5012 u107 107),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1756,(R (R Z5735 u48 48) u112 112),Z1756,Z1756⟩,⟨Z2629,Z7177,Z2629,Z2629⟩⟩,⟨⟨Z270,(R Z4176 u84 84),Z270,Z270⟩,⟨Z982,(R Z5142 u84 84),Z982,Z982⟩,⟨Z1877,(R (R (R Z5844 u48 48) u112 112) u115 115),Z1877,Z1877⟩,⟨Z2854,(R Z7442 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),(R Z4737 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R (R Z5294 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6835,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,(R Z7632 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4860 u76 76),Z618,Z618⟩,⟨(R Z1415 u32 32),(R (R Z5499 u91 91) u115 115),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2262,Z6939,Z2262,Z2262⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z866,(R (R Z5038 u48 48) u112 112),Z866,Z866⟩,⟨Z1790,Z5765,Z1790,Z1790⟩,⟨Z2677,Z7232,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z305 7),(R Z4348 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1034,(R (R (R Z5175 u48 48) u84 84) u112 112),Z1034,Z1034⟩,⟨Z1923,Z6719,Z1923,Z1923⟩,⟨(R (R Z2925 u116 116) u128 128),Z7497,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z466,(R (R Z4758 u76 76) u84 84),Z466,Z466⟩,⟨Z1194,(R (R Z5356 u48 48) u112 112),Z1194,Z1194⟩,⟨Z2075,(R Z6867 u116 116),Z2075,Z2075⟩,⟨Z3445,(R Z7716 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z650,(R (R Z4881 u76 76) u124 124),Z650,Z650⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5557 u107 107) u124 124),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6990 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R (R (R Z5066 u48 48) u84 84) u112 112),Z910,Z910⟩,⟨Z1826,(R Z5790 u107 107),Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),Z7289,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4526 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,(R (R Z5201 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1960,Z6754,Z1960,Z1960⟩,⟨(R u127 (R u123 Z3254 123) 127),(R Z7555 u116 116),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩⟩,⟨⟨Z512,(R Z4787 u76 76),Z512,Z512⟩,⟨(R u57 Z1242 57),(R (R Z5400 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6890,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3500,Z7753,Z3500,Z3500⟩⟩,⟨⟨Z693,(R (R Z4906 u84 84) u91 91),Z693,Z693⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5661 u124 124),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2396 u112 112),Z7049,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z4969,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z5705 u124 124),Z1740,Z1740⟩,⟨(R (R Z2586 u54 54) u58 58),Z7141,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4108,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5113 u84 84) u124 124),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1857,(R (R Z5820 u48 48) u112 112),Z1857,Z1857⟩,⟨(R u126 Z2818 126),Z7358,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4662 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),Z5271,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z6807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨Z558,(R Z4820 u76 76),Z558,Z558⟩,⟨(R Z1365 u59 59),(R (R (R Z5481 u48 48) u91 91) u112 112),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R Z2210 u59 59),Z6916,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3550,(R Z7825 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5017,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1760,(R Z5743 u115 115),Z1760,Z1760⟩,⟨(R Z2638 u59 59),Z7198,(R Z2638 u59 59),(R Z2638 u59 59)⟩⟩,⟨⟨Z288,(R (R Z4184 u84 84) u124 124),Z288,Z288⟩,⟨Z986,(R Z5153 u84 84),Z986,Z986⟩,⟨Z1895,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1895,Z1895⟩,⟨(R u127 Z2865 127),Z7454,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z440,(R (R (R Z4744 u48 48) u76 76) u112 112),Z440,Z440⟩,⟨(R u71 Z1158 71),(R (R Z5305 u115 115) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z6843,Z2042,Z2042⟩,⟨Z3415,Z7646,Z3415,Z3415⟩⟩,⟨⟨Z626,(R Z4865 u76 76),Z626,Z626⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5525 u48 48) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2268 u48 48),Z6948,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z878,Z5043,Z878,Z878⟩,⟨(R Z1814 u115 115),(R (R Z5770 u48 48) u112 112),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2681,Z7253,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),Z4380,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,(R (R Z5181 u84 84) u124 124),Z1049,Z1049⟩,⟨Z1931,Z6726,Z1931,Z1931⟩,⟨(R (R Z2930 u116 116) u128 128),Z7503,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4765 u76 76) u84 84),Z483,Z483⟩,⟨(R Z1206 u32 32),(R (R Z5375 u48 48) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2080 u112 112),Z6874,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3451,(R Z7728 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R (R (R Z4887 u48 48) u76 76) u112 112) u124 124),Z654,Z654⟩,⟨(R u96 Z1582 96),(R (R Z5568 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2336,Z6997,Z2336,Z2336⟩,Z3647⟩⟩,⟨⟨⟨Z158,Z3898,Z158,Z158⟩,⟨(R Z914 u84 84),(R Z5070 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1830,(R (R (R (R Z5797 u48 48) u107 107) u112 112) u115 115),Z1830,Z1830⟩,⟨Z2755,Z7303,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4562 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R Z5220 u91 91) u124 124),Z1082,Z1082⟩,⟨Z1965,Z6760,Z1965,Z1965⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7568,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z519,(R Z4795 u76 76),Z519,Z519⟩,⟨Z1288,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1288,Z1288⟩,⟨Z2173,Z6894,Z2173,Z2173⟩,⟨Z3506,Z7763,Z3506,Z3506⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4916 u84 84) u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1669 1),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7058,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37170 ok37170)
