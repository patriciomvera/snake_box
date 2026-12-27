import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s17708 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144024264971190300) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 7305658325498614562824) (lf 96768164659336) (lf 96768164659336)) (lf 136903762043081) (lf 3522861)) (node (node (lf 9731940485) (lf 125351037141044) (lf 9731940485) (lf 9731940485)) (node (lf 12416639129) (lf 891789699013197836) (lf 12416639129) (lf 12416639129)) (lf 15772442819) (lf 3408249)) (node (node (lf 10201768082) (lf 1144039658134208576) (lf 10201768082) (lf 10201768082)) (node (lf 57729259987013) (lf 891795196571336726) (lf 57729259987013) (lf 57729259987013)) (lf 140203773452463) (lf 9060384832)) (node (node (lf 6375596055) (lf 1080990361923141728) (lf 6375596055) (lf 6375596055)) (node (lf 132505178546321) (lf 936857586492899398) (lf 132505178546321) (lf 132505178546321)) (lf 1720444884563640414) (lf 1116976278525345816))) (node (node (node (lf 1089541) (lf 125351037239324) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 7305766411889671651336) (lf 3154468903) (lf 3154468903)) (lf 122060489244826) (lf 3522881)) (node (node (lf 1695879) (lf 131948912312372) (lf 1695879) (lf 1695879)) (node (lf 17114325151) (lf 7305604288900155785236) (lf 17114325151) (lf 17114325151)) (lf 57731273252903) (lf 9060483083)) (node (node (lf 100615985488019) (lf 1080973869248675912) (lf 100615985488019) (lf 100615985488019)) (node (lf 119310502125765) (lf 792721502327144480) (lf 119310502125765) (lf 119310502125765)) (lf 16174940336) (lf 136348502523988)) (node (node (lf 53330676293649) (lf 8190984947447971807240) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704933397) (lf 972885278631592004) (lf 5704933397) (lf 5704933397)) (lf 3326211) (lf 5637505052))) (node (node (node (lf 11074183301) (lf 126450682724396) (lf 11074183301) (lf 11074183301)) (node (lf 131953275027600) (lf 7969903241739952013320) (lf 131953275027600) (lf 131953275027600)) (lf 105784551419033653416149022) (lf 3359063)) (node (node (lf 10805715085) (lf 1026920777310175286) (lf 10805715085) (lf 10805715085)) (node (lf 14161600707) (lf 101165002719252) (lf 14161600707) (lf 14161600707)) (lf 66528037642343) (lf 1143997877296545816)) (node (node (lf 10330573015638421454856) (lf 119853210615892) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14027415693) (lf 7969885242734605287460) (lf 14027415693) (lf 14027415693)) (lf 8121147495) (lf 900803493189877784)) (node (node (lf 11476983971) (lf 5903633718300100444168) (lf 11476983971) (lf 11476983971)) (node (lf 103367511432038939215052822) (lf 1071975465952804952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211535) (lf 125351036878876))) (node (node (node (lf 10268778629) (lf 126450683084844) (lf 10268778629) (lf 10268778629)) (node (lf 34638307581975) (lf 7969687071156861091852) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3424615)) (node (node (lf 12013707411) (lf 1080973869248479296) (lf 12013707411) (lf 12013707411)) (node (lf 56630687899719) (lf 828750302432985110) (lf 56630687899719) (lf 56630687899719)) (lf 62129856929871) (lf 109960223064116)) (node (node (lf 981871590588432522) (lf 1080992560946430036) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893198023) (lf 972868785957175334) (lf 13893198023) (lf 13893198023)) (lf 16577781975) (lf 1143997876691959832)) (node (node (lf 15503515811) (lf 6272613635771236352008) (lf 15503515811) (lf 15503515811)) (lf 53332287348809) (lf 3244315) (lf 109955995140124)))) (node (node (node (node (lf 286731) (lf 125351037141020) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 747672311913824264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 136354006221000) (lf 3391797)) (node (node (lf 647215) (lf 136347495596084) (lf 647215) (lf 647215)) (node (lf 136351858475160) (lf 972854492306014220) (lf 136351858475160) (lf 136351858475160)) (lf 57731139018789) (lf 3506553)) (node (node (lf 1237015) (lf 109957605916744) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 999881587628425238) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762365821102) (lf 136348502523968)) (node (node (lf 14966595743) (lf 9372026979807314968678) (lf 14966595743) (lf 14966595743)) (node (lf 6107603027) (lf 111063023288394) (lf 6107603027) (lf 6107603027)) (lf 140204243271902) (lf 9150548914451132366872))) (node (node (node (lf 4630585349) (lf 136347495694364) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 7453367386077380771848) (lf 12819243183) (lf 12819243183)) (lf 745557) (lf 3211591)) (node (node (lf 7600842271574581133446) (lf 1080989262411497524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356162593) (lf 7010483405318030360596) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798918) (lf 83571943833624)) (node (node (lf 7895918115861830975622) (lf 8634112164368642523208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 114912455598217) (lf 7305766425083811184672) (lf 114912455598217) (lf 114912455598217)) (lf 811059) (lf 1144031962157006934)) (node (node (lf 88521290481808) (lf 5903624711100845686792) (lf 88521290481808) (lf 88521290481808)) (node (lf 5704818709) (lf 909835983359918150) (lf 5704818709) (lf 5704818709)) (lf 3547567) (lf 125351036813340))) (node (node (node (lf 73735) (lf 109956800512044) (lf 73735) (lf 73735)) (node (lf 1499315) (lf 8191327221019652587528) (lf 1499315) (lf 1499315)) (lf 140202699612367) (lf 3318163)) (node (node (lf 14026940553) (lf 1116992771199762486) (lf 14026940553) (lf 14026940553)) (node (lf 11953868501719538221060) (lf 7453376399873705295892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500738633) (lf 5637373963)) (node (node (lf 119309428072601) (lf 126450683084884) (lf 119309428072601) (lf 119309428072601)) (node (lf 13960298636) (lf 999900283486847014) (lf 13960298636) (lf 13960298636)) (lf 8523800663) (lf 1026904284635299864)) (node (node (lf 55528894341157) (lf 7231799291609604079624) (lf 55528894341157) (lf 55528894341157)) (lf 122609976533143) (lf 3195157) (lf 139646432870428))) (node (node (node (lf 13490135177) (lf 1026920777309929524) (lf 13490135177) (lf 13490135177)) (node (lf 101717107957911) (lf 720652913172807692) (lf 101717107957911) (lf 101717107957911)) (lf 1859683) (lf 3441003)) (node (node (lf 14161207443) (lf 6443139136) (lf 14161207443) (lf 14161207443)) (node (lf 127007083520195) (lf 8191075027137100775446) (lf 127007083520195) (lf 127007083520195)) (lf 69826438324303) (lf 9060483124)) (node (node (lf 1946378261) (lf 8855419057754612645974) (lf 1946378261) (lf 1946378261)) (node (lf 16040714439) (lf 101166881767472) (lf 16040714439) (lf 16040714439)) (lf 66528440295513) (lf 83568521379864)) (node (node (lf 127005875298467) (lf 7231844327605877866504) (lf 127005875298467) (lf 127005875298467)) (lf 48934106505241) (lf 3277089) (lf 6442975260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495596060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 7969786148149640167432) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1117012018962432152) (lf 3359031)) (node (node (lf 1302673) (lf 1026938369496236084) (lf 1302673) (lf 1302673)) (node (lf 1400987) (lf 828744804740546580) (lf 1400987) (lf 1400987)) (lf 125909316706469) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 1117002666804412488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729796874309) (lf 101165405372442) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913457) (lf 1144024265575612488)) (node (node (lf 14966579351) (lf 6124949611188743929864) (lf 14966579351) (lf 14966579351)) (node (lf 102157552558725185994768402) (lf 122058139566174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1148553160883421374) (lf 1080947480969609240))) (node (node (node (lf 4630683653) (lf 1144039658134208540) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 8781532959386884407304) (lf 16040583343) (lf 16040583343)) (lf 696349) (lf 3342663)) (node (node (lf 3288473613) (lf 1144046255204073524) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 720657311219318804) (lf 4765294659) (lf 4765294659)) (lf 1108016365720846534) (lf 900803497418096664)) (node (node (lf 13745439023113) (lf 9372026963314640552008) (lf 13745439023113) (lf 13745439023113)) (node (lf 972891882211803272) (lf 882793494874718240) (lf 972891882211803272) (lf 972891882211803272)) (lf 2023635) (lf 126450683084811)) (node (node (lf 88521290481808) (lf 7231790284410349322248) (lf 88521290481808) (lf 88521290481808)) (node (lf 52232775721031) (lf 972886378143219782) (lf 52232775721031) (lf 52232775721031)) (lf 3227913) (lf 139646432804892))) (node (node (node (lf 1122439) (lf 119852807913516) (lf 1122439) (lf 1122439)) (node (lf 1466515) (lf 1071931485487693832) (lf 1466515) (lf 1466515)) (lf 1144036915530088654) (lf 3514795)) (node (node (lf 1543675923) (lf 1116992771199860790) (lf 1543675923) (lf 1543675923)) (node (lf 15369576645) (lf 891794097059708948) (lf 15369576645) (lf 15369576645)) (lf 1630361895557480490) (lf 125351036682251)) (node (node (lf 7969822186296669536392) (lf 139646433230932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5302214727) (lf 7674728331454972461094) (lf 5302214727) (lf 5302214727)) (lf 7986667575) (lf 1116976278524887064)) (node (node (lf 1368103) (lf 7969669054559328321544) (lf 1368103) (lf 1368103)) (lf 9076770979996205891734) (lf 3211543) (lf 981884780365135900))) (node (node (node (lf 352267) (lf 963880277192015924) (lf 352267) (lf 352267)) (node (lf 135802102669463) (lf 7305676342096147333132) (lf 135802102669463) (lf 135802102669463)) (lf 7181492323) (lf 3482023)) (node (node (lf 29139004497941) (lf 136347495596096) (lf 29139004497941) (lf 29139004497941)) (node (lf 127008023044291) (lf 999900282413105174) (lf 127008023044291) (lf 127008023044291)) (lf 140203907735783) (lf 136348502523956)) (node (node (lf 1946329101) (lf 8855473100950141190230) (lf 1946329101) (lf 1946329101)) (node (lf 62128917192777) (lf 936845486496284720) (lf 62128917192777) (lf 62128917192777)) (lf 206716307046488) (lf 7896107267041817853976)) (node (node (lf 12416589991) (lf 7969714090555602108424) (lf 12416589991) (lf 12416589991)) (lf 53332287332377) (lf 3309863) (lf 109956800512028)))) (node (node (node (node (lf 1335431) (lf 1053959967663112220) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 909828288926007304) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6107586635) (lf 3350935)) (node (node (lf 1433739) (lf 1144034160575987764) (lf 1433739) (lf 1433739)) (node (lf 35738356211743) (lf 7674521155976508391444) (lf 35738356211743) (lf 35738356211743)) (lf 15369535652) (lf 3441023)) (node (node (lf 100615582834835) (lf 9150548940839411433544) (lf 100615582834835) (lf 100615582834835)) (node (lf 48933703852041) (lf 747685506053357600) (lf 48933703852041) (lf 48933703852041)) (lf 132507191877809) (lf 126452897726548)) (node (node (lf 53328528777241) (lf 7305541231908302716936) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698569923) (lf 7969885260326791331908) (lf 14698569923) (lf 14698569923)) (lf 3227907) (lf 9371981900930087698456))) (node (node (node (lf 13221568645) (lf 1144040757645852700) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 8191246156226359771144) (lf 62126769446957) (lf 62126769446957)) (lf 53332690001999) (lf 3375445)) (node (node (lf 5435957257) (lf 9150485880549023481910) (lf 5435957257) (lf 5435957257)) (node (lf 13356277955) (lf 7305703368091958116372) (lf 13356277955) (lf 13356277955)) (lf 1108016365720617126) (lf 83571944194072)) (node (node (lf 48929945346057) (lf 1035945568885194836) (lf 48929945346057) (lf 48929945346057)) (node (lf 14698537163) (lf 936836690403262496) (lf 14698537163) (lf 14698537163)) (lf 1728691) (lf 1117019160485757030)) (node (node (lf 3422871587) (lf 7969660047360073564168) (lf 3422871587) (lf 3422871587)) (node (lf 52232641372183) (lf 936859780147445834) (lf 52232641372183) (lf 52232641372183)) (lf 3195149) (lf 5637570588))) (node (node (node (lf 40133852209157) (lf 131948912214060) (lf 40133852209157) (lf 40133852209157)) (node (lf 169328347742228) (lf 666609717644263436) (lf 169328347742228) (lf 169328347742228)) (lf 1144036915261587614) (lf 3424613)) (node (node (lf 3422740499) (lf 109956800512064) (lf 3422740499) (lf 3422740499)) (node (lf 1630279) (lf 972858890352525332) (lf 1630279) (lf 1630279)) (lf 129207784521898) (lf 139647305891868)) (node (node (lf 85232590831888008332066826) (lf 1144039658134208596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7449731143) (lf 7674755353052736733222) (lf 7449731143) (lf 7449731143)) (lf 16712130743) (lf 900803493190074392)) (node (node (lf 10847144907794593103878) (lf 828747002958528520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332287348821) (lf 3326231) (lf 1053942375476805660))) (node (node (node (lf 1400971) (lf 1117002666804314164) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 7305793435686459179020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789603) (lf 3506547)) (node (node (lf 83417800140907063963435012) (lf 1026940568519524416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8486466154191170060422) (lf 882787997316579350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735727) (lf 963870384875814966)) (node (node (lf 6375612447) (lf 9371981937213971415130) (lf 6375612447) (lf 6375612447)) (node (lf 132505178595529) (lf 972881985465417790) (lf 132505178595529) (lf 132505178595529)) (lf 136905708208312) (lf 1026904284635758616)) (node (node (lf 11879620745) (lf 7969732104954111623176) (lf 11879620745) (lf 11879620745)) (lf 66526963769417) (lf 3309867) (lf 1035937872303685660))))) (node (node (node (node (node (lf 286725) (lf 117653516222492) (lf 286725) (lf 286725)) (node (lf 101166211170440) (lf 7674593206973476683784) (lf 101166211170440) (lf 101166211170440)) (lf 119311441666201) (lf 3178801)) (node (node (lf 79174300680324) (lf 126450682986548) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711622839) (lf 8191291194421656813580) (lf 16711622839) (lf 16711622839)) (lf 15772442787) (lf 3424633)) (node (node (lf 83572884127876) (lf 1144040757645852736) (lf 83572884127876) (lf 83572884127876)) (node (lf 40136939708425) (lf 936831192845123606) (lf 40136939708425) (lf 40136939708425)) (lf 9372026984762366017742) (lf 117656804573248)) (node (node (lf 10805829787) (lf 1144040757645852768) (lf 10805829787) (lf 10805829787)) (node (lf 1080978823360086160) (lf 972886383511928902) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1720444884563640382) (lf 1143997876692221976))) (node (node (node (lf 872488965) (lf 126450683084828) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 8191210127429340741640) (lf 7449468971) (lf 7449468971)) (lf 122060489179290) (lf 3547567)) (node (node (lf 1433759) (lf 136347495694388) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 7969687075554907602964) (lf 140200551833775) (lf 140200551833775)) (lf 56631493189671) (lf 126452897726475)) (node (node (lf 118209782145171) (lf 1117002666804510792) (lf 118209782145171) (lf 118209782145171)) (node (lf 114912455614601) (lf 891813892027105312) (lf 114912455614601) (lf 114912455614601)) (lf 974947) (lf 117656804655190)) (node (node (lf 87045020344130017658339344) (lf 630578721601978376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973385285) (lf 8781623064364780814404) (lf 5973385285) (lf 5973385285)) (lf 3449251) (lf 117653515894812))) (node (node (node (lf 13221666949) (lf 100061195714604) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 909801898499457032) (lf 1466419) (lf 1466419)) (lf 122610245099727) (lf 3424599)) (node (node (lf 11879456909) (lf 1035927976699134006) (lf 11879456909) (lf 11879456909)) (node (lf 15235342531) (lf 7305766418486741418004) (lf 15235342531) (lf 15235342531)) (lf 62129454243913) (lf 9060122652)) (node (node (lf 10330573015638421438472) (lf 1080983764853276756) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624713357) (lf 891802893152731172) (lf 13624713357) (lf 13624713357)) (lf 8121147479) (lf 83568521084952)) (node (node (lf 1351717) (lf 6124994647185017716744) (lf 1351717) (lf 1351717)) (lf 122610110881991) (lf 3244303) (lf 126450682724380))) (node (node (node (lf 13490004101) (lf 131948912312364) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578662) (lf 6493974566855176880140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510288929) (lf 3457383)) (node (node (lf 14161191059) (lf 1117002666804314176) (lf 14161191059) (lf 14161191059)) (node (lf 98531217785703672605851654) (lf 7010483406417541988374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929839) (lf 9060384820)) (node (node (lf 18143888236565) (lf 1117021358502264916) (lf 18143888236565) (lf 18143888236565)) (node (lf 14966972619) (lf 972878685991010346) (lf 14966972619) (lf 14966972619)) (lf 16577781943) (lf 819738700702728216)) (node (node (lf 12282355879) (lf 6493974564656153624584) (lf 12282355879) (lf 12282355879)) (lf 66526963769431) (lf 3178785) (lf 5637668892)))) (node (node (node (node (lf 548875) (lf 126450682986524) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 828755799051681800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 119311374549144) (lf 3424565)) (node (node (lf 81605370723245044590002182) (lf 139646433132596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564843) (lf 5682272796012252938260) (lf 1564843) (lf 1564843)) (lf 1603338648727339076) (lf 3539321)) (node (node (lf 30238247673875) (lf 1035937872303784008) (lf 30238247673875) (lf 30238247673875)) (node (lf 57730333745223) (lf 7305631313796454940698) (lf 57730333745223) (lf 57730333745223)) (lf 9372026984762097385646) (lf 109960223162440)) (node (node (lf 10671579287) (lf 5534653800828964536328) (lf 10671579287) (lf 10671579287)) (node (lf 6107619411) (lf 114361558171728) (lf 6107619411) (lf 6107619411)) (lf 140204243271870) (lf 8855419023669752184856))) (node (node (node (lf 1409392645) (lf 139646433230876) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 7674728314962298044424) (lf 16040468655) (lf 16040468655)) (lf 745501) (lf 3227975)) (node (node (lf 1187857) (lf 1144039658134208564) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 7305631310497920057364) (lf 175926223028272) (lf 175926223028272)) (lf 108203214782563297027211302) (lf 83572212269080)) (node (node (lf 7896026205551422750854) (lf 9371981927318366765128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 936859236700815496) (lf 855771897110446112) (lf 936859236700815496) (lf 936859236700815496)) (lf 679987) (lf 125353386082400)) (node (node (lf 88521290481808) (lf 6124985639985762959368) (lf 88521290481808) (lf 88521290481808)) (node (lf 12544182333624451366932) (lf 7969930297422576746566) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3383707) (lf 126450682658844))) (node (node (node (lf 188423) (lf 109957605818412) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 972852293282758664) (lf 12282388643) (lf 12282388643)) (lf 140202699612319) (lf 3375457)) (node (node (lf 11879587985) (lf 9371909859828724056118) (lf 11879587985) (lf 11879587985)) (node (lf 13490495683) (lf 7674737328758622568468) (lf 13490495683) (lf 13490495683)) (lf 66528037642313) (lf 9328820252)) (node (node (lf 6789122479188201341064) (lf 128649974775892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13557596300) (lf 101166210678822) (lf 13557596300) (lf 13557596300)) (lf 8523800631) (lf 1035911484024258584)) (node (node (lf 15369281699) (lf 7305586267904576503816) (lf 15369281699) (lf 15369281699)) (lf 9076798002144061571270) (lf 3227925) (lf 900819985864507420))) (node (node (node (lf 7379382255801213173892) (lf 5637668916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015777091751) (lf 7674584201973245181964) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 3457387)) (node (node (lf 7748434236364146507923) (lf 125351037141056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 118211393167559) (lf 720658410730946582) (lf 118211393167559) (lf 118211393167559)) (lf 69826438324271) (lf 125351036878855)) (node (node (lf 18143888187405) (lf 1026938369496318038) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040845519) (lf 7969849220534656024624) (lf 16040845519) (lf 16040845519)) (lf 1693419988264484952) (lf 963853888912883736)) (node (node (lf 11879637157) (lf 7305631303900850290696) (lf 11879637157) (lf 11879637157)) (lf 66526426882073) (lf 3162407) (lf 125351036977180)))) (node (node (node (node (lf 1106053) (lf 139646433132572) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 855785093397463048) (lf 26941055131661) (lf 26941055131661)) (lf 136354006106264) (lf 3408183)) (node (node (lf 1433745) (lf 1144031961552699444) (lf 1433745) (lf 1433745)) (node (lf 12819194011) (lf 7231799298206673846292) (lf 12819194011) (lf 12819194011)) (lf 15369781444) (lf 3359103)) (node (node (lf 84023517438318590189256710) (lf 1144024264971288648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 48933166948361) (lf 7305649331493499338784) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792662138960) (lf 117656804573268)) (node (node (lf 14966841503) (lf 6493884492663606050824) (lf 14966841503) (lf 14966841503)) (node (lf 14698602707) (lf 130854232637544) (lf 14698602707) (lf 14698602707)) (lf 3162371) (lf 1116976278525444120))) (node (node (node (lf 4630814725) (lf 1053968763756265500) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 7453376393276635529224) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3162443)) (node (node (lf 5435957261) (lf 900819986669961270) (lf 5435957261) (lf 5435957261)) (node (lf 5570601027) (lf 7305658332095684329492) (lf 5570601027) (lf 5570601027)) (lf 1108016365720846502) (lf 83571944095768)) (node (node (lf 48929945346069) (lf 9372062992111659581512) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 136348502524000)) (node (node (lf 10805772432) (lf 7305577260705321746440) (lf 10805772432) (lf 10805772432)) (node (lf 52232775720983) (lf 8781623065464292442182) (lf 52232775720983) (lf 52232775720983)) (lf 3260681) (lf 100059182432284))) (node (node (node (lf 1237127) (lf 6443139116) (lf 1237127) (lf 1237127)) (node (lf 169328347856932) (lf 5534689831825006821388) (lf 169328347856932) (lf 169328347856932)) (lf 1004422578034032798) (lf 3539297)) (node (node (lf 1812111379) (lf 8855464076158700388406) (lf 1812111379) (lf 1812111379)) (node (lf 125907571875973) (lf 8781541973183208931348) (lf 125907571875973) (lf 125907571875973)) (lf 130857656139978) (lf 126452897726492)) (node (node (lf 7969822190145161576584) (lf 1035953265466703956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6375989323) (lf 882796793409601574) (lf 6375989323) (lf 6375989323)) (lf 17114800375) (lf 1143997876691763224)) (node (node (lf 30239724199971) (lf 8191029983444245594120) (lf 30239724199971) (lf 30239724199971)) (lf 9076798002144061472918) (lf 3227927) (lf 100062001020956))) (node (node (node (lf 614411) (lf 109957605818420) (lf 614411) (lf 614411)) (node (lf 105015642742935) (lf 972878683977744396) (lf 105015642742935) (lf 105015642742935)) (lf 15504023779) (lf 3359091)) (node (node (lf 46731190542357) (lf 139646433132608) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023109831) (lf 101165136936982) (lf 127008023109831) (lf 127008023109831)) (lf 132507192058063) (lf 100064618348598)) (node (node (lf 2214846491) (lf 9372026971011221946454) (lf 2214846491) (lf 2214846491)) (node (lf 53331750363153) (lf 8191327243009885143088) (lf 53331750363153) (lf 53331750363153)) (lf 136905775325369) (lf 900803494800850968)) (node (node (lf 11879637129) (lf 8191075019440519381000) (lf 11879637129) (lf 11879637129)) (lf 66526426865737) (lf 3162411) (lf 963880277192015900)))) (node (node (node (node (lf 1597575) (lf 119853210615836) (lf 1597575) (lf 1597575)) (node (lf 1351106279510409228) (lf 936849886690279432) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232909840411) (lf 3375425)) (node (node (lf 1695883) (lf 125351037239348) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 7969669061156398088212) (lf 69823350956087) (lf 69823350956087)) (lf 1892455) (lf 3506559)) (node (node (lf 118207768879251) (lf 8486484168583169130568) (lf 118207768879251) (lf 118207768879251)) (node (lf 57729796874249) (lf 7305676353091263610912) (lf 57729796874249) (lf 57729796874249)) (lf 16175186128) (lf 126450682986507)) (node (node (lf 53330676293661) (lf 7453115184498247565320) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698569875) (lf 891820485338775620) (lf 14698569875) (lf 14698569875)) (lf 3260675) (lf 9372026936926361485336))) (node (node (node (lf 10000375941) (lf 1117021358502264860) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 891787499989942280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69825498701911) (lf 3391829)) (node (node (lf 3288604689) (lf 9371846809433940754486) (lf 3288604689) (lf 3288604689)) (node (lf 14161584323) (lf 792714905257377812) (lf 14161584323) (lf 14161584323)) (lf 62129454243941) (lf 1026904286984699928)) (node (node (lf 18143619751945) (lf 1053959967663112276) (lf 18143619751945) (lf 18143619751945)) (node (lf 14698504387) (lf 8191327234213792120864) (lf 14698504387) (lf 14698504387)) (lf 135255098540210) (lf 1144040758250029158)) (node (node (lf 11208532131) (lf 8191020976244990836744) (lf 11208532131) (lf 11208532131)) (node (lf 103367511432038939215151174) (lf 972888577166475338) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301) (lf 117653515960348))) (node (node (node (lf 9739988966106397196292) (lf 136347495596076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 7305586270103599759372) (lf 1499191) (lf 1499191)) (lf 6510338137) (lf 3457381)) (node (node (lf 5570224147) (lf 963880277192015936) (lf 5570224147) (lf 5570224147)) (node (lf 47833655337027) (lf 999880488116797460) (lf 47833655337027) (lf 47833655337027)) (lf 1957999) (lf 136348502523948)) (node (node (lf 120407194820755) (lf 1053968763756265556) (lf 120407194820755) (lf 120407194820755)) (node (lf 7449862223) (lf 8191291208715307974694) (lf 7449862223) (lf 7449862223)) (lf 17114783975) (lf 1026904284635496472)) (node (node (lf 10847144912192639614982) (lf 7305604282303086018568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 48934106603593) (lf 3424537) (lf 1080963973643681820))) (node (node (node (lf 1663115) (lf 1144024264971190324) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 7453376395475658784780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15772475619) (lf 3539315)) (node (node (lf 83418980732527781374738436) (lf 125351037239360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8486466157489704943750) (lf 7674737329858134196246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773485287) (lf 100064618610742)) (node (node (lf 2080595991) (lf 9372026973210245202010) (lf 2080595991) (lf 2080595991)) (node (lf 16174948553) (lf 999903583229689918) (lf 16174948553) (lf 16174948553)) (lf 136905708208312) (lf 1035911484024717336)) (node (node (lf 12416491657) (lf 738665112659066888) (lf 12416491657) (lf 12416491657)) (lf 53332287234073) (lf 3375405) (lf 1053952271081603100))))) (node (node (node (node (node (lf 548869) (lf 119852807913500) (lf 548869) (lf 548869)) (node (lf 101166882275464) (lf 7969741112153366380552) (lf 101166882275464) (lf 101166882275464)) (lf 136903762043033) (lf 3309873)) (node (node (lf 647185) (lf 128649974677556) (lf 647185) (lf 647185)) (node (lf 136901614297241) (lf 936825695286984716) (lf 136901614297241) (lf 136901614297241)) (lf 1876069) (lf 3449251)) (node (node (lf 10000416900) (lf 963880277192114248) (lf 10000416900) (lf 10000416900)) (node (lf 48933703852103) (lf 8191327228716233981974) (lf 48933703852103) (lf 48933703852103)) (lf 9372026984762366017710) (lf 9060483136)) (node (node (lf 10805829783) (lf 1144046255204073568) (lf 10805829783) (lf 10805829783)) (node (lf 1728595) (lf 999907981276201030) (lf 1728595) (lf 1728595)) (lf 1720444884563509310) (lf 963853889584152600))) (node (node (node (lf 1409359877) (lf 128649974775836) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 855758702970912776) (lf 4228243495) (lf 4228243495)) (lf 120410617757850) (lf 3342661)) (node (node (lf 1695903) (lf 139646433230900) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 6125039689778361270292) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 83571943637016)) (node (node (lf 118209782210711) (lf 1144024264971386952) (lf 118209782210711) (lf 118209782210711)) (node (lf 119310502125705) (lf 972878685319921696) (lf 119310502125705) (lf 119310502125705)) (lf 974899) (lf 1035945571099918422)) (node (node (lf 87046200935750735069642768) (lf 5534689829625983565832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973385237) (lf 1071964470836527172) (lf 5973385237) (lf 5973385237)) (lf 3482023) (lf 119852807585820))) (node (node (node (lf 13221798021) (lf 100062001020972) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 7969930263337716285448) (lf 3691421747) (lf 3691421747)) (lf 140202699612375) (lf 3490135)) (node (node (lf 14026940557) (lf 1053942375477051446) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 7305793440084505690132) (lf 1613893) (lf 1613893)) (lf 66527500755017) (lf 9328558108)) (node (node (lf 101715631349909) (lf 1144034160575987796) (lf 101715631349909) (lf 101715631349909)) (node (lf 14027366541) (lf 936838889426518052) (lf 14027366541) (lf 14027366541)) (lf 8121147447) (lf 963853888912588824)) (node (node (lf 29140078338083) (lf 828744803935240200) (lf 29140078338083) (lf 29140078338083)) (lf 135804653084887) (lf 3260687) (lf 128649974415388))) (node (node (node (lf 10268844169) (lf 1080990361923141676) (lf 10268844169) (lf 10268844169)) (node (lf 11437512784544503578646) (lf 7305631306099873546252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510223393) (lf 3359083)) (node (node (lf 10403111059) (lf 1144024264971190336) (lf 10403111059) (lf 10403111059)) (node (lf 98531217821735768159698950) (lf 7305631311597431685142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574823) (lf 9328820276)) (node (node (lf 18143888236557) (lf 1144046255204073556) (lf 18143888236557) (lf 18143888236557)) (node (lf 16040714443) (lf 101166479114282) (lf 16040714443) (lf 16040714443)) (lf 16577650871) (lf 819738701508034584)) (node (node (lf 15503581351) (lf 828750301493461000) (lf 15503581351) (lf 15503581351)) (lf 53332287348761) (lf 3211553) (lf 117653516058652)))) (node (node (node (node (lf 286739) (lf 128649974677532) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 7305676339897124077576) (lf 15772016811) (lf 15772016811)) (lf 136354006220952) (lf 3473717)) (node (node (lf 1187979) (lf 981902372551442484) (lf 1187979) (lf 1187979)) (node (lf 1564827) (lf 5903633724897170210836) (lf 1564827) (lf 1564827)) (lf 1603338648727339044) (lf 3187075)) (node (node (lf 30238650343447) (lf 1053952271081701448) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166964745) (lf 7969714100451206758426) (lf 48933166964745) (lf 48933166964745)) (lf 9372022478413690945710) (lf 963880280480464968)) (node (node (lf 12819095707) (lf 5682227753418909384712) (lf 12819095707) (lf 12819095707)) (node (lf 5839151171) (lf 999917876880851032) (lf 5839151171) (lf 5839151171)) (lf 140204243140798) (lf 1026904284635856920))) (node (node (node (lf 4630618117) (lf 1035953265466703900) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 7969876220142187741192) (lf 11745452199) (lf 11745452199)) (lf 794709) (lf 3260743)) (node (node (lf 1140957193) (lf 1080990361923141684) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 7969714097152671875092) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526599) (lf 819738704125280280)) (node (node (lf 1253401) (lf 8855491107652069310536) (lf 1253401) (lf 1253401)) (node (lf 972888033719779464) (lf 7305793446681575456800) (lf 972888033719779464) (lf 972888033719779464)) (lf 1666396739890462770) (lf 125351037239307)) (node (node (lf 10805821592) (lf 828743704423596040) (lf 10805821592) (lf 10805821592)) (node (lf 1761367) (lf 936857581124190278) (lf 1761367) (lf 1761367)) (lf 3178761) (lf 128649974349852))) (node (node (node (lf 319495) (lf 1144024264971190316) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 8781623031379431981064) (lf 12282388627) (lf 12282388627)) (lf 140202699579599) (lf 3408225)) (node (node (lf 14027071633) (lf 8855419040162426601526) (lf 14027071633) (lf 14027071633)) (node (lf 125907571876035) (lf 7969885233938512265236) (lf 125907571876035) (lf 125907571876035)) (lf 1925227) (lf 9060483100)) (node (node (lf 7969714099905612644488) (lf 131948912312404) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13960249484) (lf 7969849215037097885734) (lf 13960249484) (lf 13960249484)) (lf 7986798679) (lf 1053925882802176024)) (node (node (lf 15369281669) (lf 7453160220494521352200) (lf 15369281669) (lf 15369281669)) (lf 8191327264458147414166) (lf 3277077) (lf 100061195714588))) (node (node (node (lf 106507) (lf 125351036977204) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 7305658327697637818380) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 3285391)) (node (node (lf 1220629) (lf 128649974677568) (lf 1220629) (lf 1220629)) (node (lf 127007486189767) (lf 8781370837496880168982) (lf 127007486189767) (lf 127007486189767)) (lf 132507192090855) (lf 125351036878859)) (node (node (lf 2214830101) (lf 1080981565830070358) (lf 2214830101) (lf 2214830101)) (node (lf 1712209) (lf 882802290967740464) (lf 1712209) (lf 1712209)) (lf 206716307161192) (lf 1143997876692058136)) (node (node (lf 12416508069) (lf 7453205256490795139080) (lf 12416508069) (lf 12416508069)) (lf 53332287332425) (lf 3227943) (lf 131948912050204)))) (node (node (node (node (lf 1204357) (lf 117654187327516) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 882806691161735176) (lf 24741897609229) (lf 24741897609229)) (lf 1794139) (lf 3522871)) (node (node (lf 1695889) (lf 119853210615860) (lf 1695889) (lf 1695889)) (node (lf 104465551409306) (lf 7305586274501646270484) (lf 104465551409306) (lf 104465551409306)) (lf 15369781412) (lf 3383707)) (node (node (lf 84023517546408279848181766) (lf 963880277863219272) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 57729259970569) (lf 738678306798600224) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662138928) (lf 9060483156)) (node (node (lf 1318945) (lf 828739306377019400) (lf 1318945) (lf 1318945)) (node (lf 14430134467) (lf 7969876249829001691198) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 1143997876692320280))) (node (node (node (lf 9463472261) (lf 1080990361923141660) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 7674737322161552801800) (lf 35737416622125) (lf 35737416622125)) (lf 53332690034775) (lf 3195211)) (node (node (lf 2214731785) (lf 900819987475267638) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 747678908983590932) (lf 5033746499) (lf 5033746499)) (lf 1071983720075411622) (lf 83572212531224)) (node (node (lf 18143619768329) (lf 117654187327572) (lf 18143619768329) (lf 18143619768329)) (node (lf 12175256455500754599946) (lf 7969885240535582031904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859795) (lf 1035953267681312868)) (node (node (lf 2617548835) (lf 7453151213295266594824) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 999907975907491910) (lf 48934106488855) (lf 48934106488855)) (lf 3293449) (lf 4295393308))) (node (node (node (lf 1368199) (lf 125351037141036) (lf 1368199) (lf 1368199)) (node (lf 169328347856916) (lf 7305577262904345001996) (lf 169328347856916) (lf 169328347856916)) (lf 1144036915530088606) (lf 3375461)) (node (node (lf 5570207763) (lf 8855473083357955145782) (lf 5570207763) (lf 5570207763)) (node (lf 15369543813) (lf 909808495569223700) (lf 15369543813) (lf 15369543813)) (lf 130857656139946) (lf 128651921014812)) (node (node (lf 7969822190145161560200) (lf 1080989262411497556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7449731147) (lf 7969885243834116915238) (lf 7449731147) (lf 7449731147)) (lf 16712130791) (lf 83566373732376)) (node (node (lf 56628540137507) (lf 675614717875765256) (lf 56628540137507) (lf 56628540137507)) (lf 9076798001593970114710) (lf 3277079) (lf 1026920777309929500))) (node (node (node (lf 1155211) (lf 1035937872303685684) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 101164465848332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772459235) (lf 3391859)) (node (node (lf 46732801155093) (lf 1026938369496236096) (lf 46732801155093) (lf 46732801155093)) (node (lf 7896134315035445444742) (lf 8191210135125922136086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507192058031) (lf 900819990092513334)) (node (node (lf 2214846487) (lf 1035947767908532314) (lf 2214846487) (lf 2214846487)) (node (lf 14027448521) (lf 972874283515314224) (lf 14027448521) (lf 14027448521)) (lf 16712122584) (lf 963853888913047576)) (node (node (lf 12416508041) (lf 720650714149552136) (lf 12416508041) (lf 12416508041)) (lf 48933972287513) (lf 3195179) (lf 981894675969933340)))) (node (node (node (node (lf 1597587) (lf 1080983764853276700) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 972878683709308936) (lf 3288719399) (lf 3288719399)) (lf 122610245001371) (lf 3408193)) (node (node (lf 1302663) (lf 126450683084852) (lf 1302663) (lf 1302663)) (node (lf 11732696719070564040734) (lf 8191029990041315360788) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 61029942616135) (lf 3539327)) (node (node (lf 100615985504407) (lf 8855419050058031251528) (lf 100615985504407) (lf 100615985504407)) (node (lf 57730333745161) (lf 765699904562872352) (lf 57730333745161) (lf 57730333745161)) (lf 16175186096) (lf 128651921014868)) (node (node (lf 35736342700049) (lf 7674476113383164837896) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933972369477) (lf 936856481612562500) (lf 48933972369477) (lf 48933972369477)) (lf 3293443) (lf 3490021404))) (node (node (node (lf 11074117765) (lf 1144046255204073500) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 8781541966586139164680) (lf 16174686383) (lf 16174686383)) (lf 69825364451415) (lf 3473749)) (node (node (lf 5436088337) (lf 981884780365381686) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 891813891221798932) (lf 15235326147) (lf 15235326147)) (lf 66527500755045) (lf 1035911486239457304)) (node (node (lf 48930482233353) (lf 1080981565829988436) (lf 48930482233353) (lf 48930482233353)) (node (lf 15772377291) (lf 999887085186564128) (lf 15772377291) (lf 15772377291)) (lf 2023543) (lf 83565836730392)) (node (node (lf 12013838499) (lf 666607518621007880) (lf 12013838499) (lf 12013838499)) (node (lf 103367511432038939215151126) (lf 972891875701358672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326221) (lf 119852807651356))) (node (node (node (lf 9740205138888510980100) (lf 139646433132588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307680295) (lf 675616916899020812) (lf 34638307680295) (lf 34638307680295)) (lf 6510338081) (lf 3539301)) (node (node (lf 10134659219) (lf 981894675969933376) (lf 10134659219) (lf 10134659219)) (node (lf 56629748359235) (lf 1071938082557460500) (lf 56629748359235) (lf 56629748359235)) (lf 62129856929895) (lf 100064618266676)) (node (node (lf 14698143899) (lf 1080990361923141716) (lf 14698143899) (lf 14698143899)) (node (lf 14027448519) (lf 936839988938145830) (lf 14027448519) (lf 14027448519)) (lf 17114783959) (lf 1035911484024455192)) (node (node (lf 10847144912193109417990) (lf 693629116385280008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 66526426882133) (lf 3490073) (lf 1116992771199516700))) (node (node (node (lf 1155085) (lf 117653516222516) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 7674737324360576057356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007363) (lf 3252619)) (node (node (lf 83572884127876) (lf 136347495694400) (lf 83572884127876) (lf 83572884127876)) (node (lf 1646665) (lf 7969885235038023893014) (lf 1646665) (lf 1646665)) (lf 131407411994831) (lf 1035927978913873974)) (node (node (lf 4228112411) (lf 1080989262411497568) (lf 4228112411) (lf 4228112411)) (node (lf 14027399313) (lf 891820490707484740) (lf 14027399313) (lf 14027399313)) (lf 2089087) (lf 1053925882802634776)) (node (node (lf 12416589961) (lf 828753600028393480) (lf 12416589961) (lf 12416589961)) (lf 66526963769369) (lf 3391789) (lf 1080973869248479260))))) (node (node (node (node (node (lf 155659) (lf 6443139100) (lf 155659) (lf 155659)) (node (lf 101166882259080) (lf 8191102041038283653128) (lf 101166882259080) (lf 101166882259080)) (lf 136903761928345) (lf 3375413)) (node (node (lf 385055) (lf 131948912214068) (lf 385055) (lf 385055)) (node (lf 16711622809) (lf 8781587004781436207116) (lf 16711622809) (lf 16711622809)) (lf 57731139264549) (lf 3473785)) (node (node (lf 10201768068) (lf 981894675970031688) (lf 10201768068) (lf 10201768068)) (node (lf 57729796874311) (lf 972859989864153110) (lf 57729796874311) (lf 57729796874311)) (lf 8855513644349823500462) (lf 126452897726528)) (node (node (lf 12819112095) (lf 1144050653250650208) (lf 12819112095) (lf 12819112095)) (node (lf 5839167571) (lf 108864000032838) (lf 5839167571) (lf 5839167571)) (lf 140203773386943) (lf 8855401009271242670104))) (node (node (node (lf 2483101701) (lf 131948912312348) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 7305793433487435923464) (lf 7449468967) (lf 7449468967)) (lf 794715) (lf 3162439)) (node (node (lf 1695919) (lf 1035953265466703924) (lf 1695919) (lf 1695919)) (node (lf 1144019320927797406) (lf 828750302298767380) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 65427854647335) (lf 83572212072472)) (node (node (lf 6715326495144419672198) (lf 9371972920119112007752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 119311039013061) (lf 101165808025632) (lf 119311039013061) (lf 119311039013061)) (lf 811091) (lf 1117010364392734806)) (node (node (lf 87046201075363972919787536) (lf 5682263782215928414216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933972254741) (lf 7969903275824812474438) (lf 48933972254741) (lf 48933972254741)) (lf 3514795) (lf 6442811420))) (node (node (node (lf 1105927) (lf 5637668908) (lf 1105927) (lf 1105927)) (node (lf 3557187603) (lf 936823496263729160) (lf 3557187603) (lf 3557187603)) (lf 122610245099679) (lf 3277151)) (node (node (lf 11879456905) (lf 1080963973643927606) (lf 11879456905) (lf 11879456905)) (node (lf 55531042054213) (lf 882786897804951572) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642341) (lf 9060384796)) (node (node (lf 119309428007061) (lf 125351037239380) (lf 119309428007061) (lf 119309428007061)) (node (lf 13960298692) (lf 972878685722574886) (lf 13960298692) (lf 13960298692)) (lf 8523800679) (lf 83569326391320)) (node (node (lf 55528894275619) (lf 7010438362724686807048) (lf 55528894275619) (lf 55528894275619)) (lf 118211661586583) (lf 3293455) (lf 131948911951900))) (node (node (node (lf 13490069641) (lf 100062001020980) (lf 13490069641) (lf 13490069641)) (node (lf 11437512780695877238806) (lf 7969714092754625363980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12986944728738332016672) (lf 3391851)) (node (node (lf 12013723795) (lf 117653516222528) (lf 12013723795) (lf 12013723795)) (node (lf 118210990497987) (lf 7969714098252183502870) (lf 118210990497987) (lf 118210990497987)) (lf 69826438324327) (lf 117656804573236)) (node (node (lf 15944730714125) (lf 1144050653250650196) (lf 15944730714125) (lf 15944730714125)) (node (lf 14966972615) (lf 972878686393663536) (lf 14966972615) (lf 14966972615)) (lf 2039929) (lf 8412535036313332006936)) (node (node (lf 15503646887) (lf 7010483398720960593928) (lf 15503646887) (lf 15503646887)) (lf 66526426882121) (lf 3244321) (lf 119852807749660)))) (node (node (node (node (lf 548899) (lf 131948912214044) (lf 548899) (lf 548899)) (node (lf 15771984035) (lf 7231916385199915925512) (lf 15771984035) (lf 15771984035)) (lf 1117012018962432152) (lf 3522869)) (node (node (lf 1187975) (lf 117654187327540) (lf 1187975) (lf 1187975)) (node (lf 1466523) (lf 6124994653782087483412) (lf 1466523) (lf 1466523)) (lf 1603336999258325028) (lf 3219847)) (node (node (lf 47832447000599) (lf 1080973869248577608) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259986953) (lf 720660609754202138) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 109960223260744)) (node (node (lf 14966579355) (lf 5903588682303826657288) (lf 14966579355) (lf 14966579355)) (node (lf 5839151123) (lf 118759604682840) (lf 5839151123) (lf 5839151123)) (lf 140203706269886) (lf 1035911484024815640))) (node (node (node (lf 2483200005) (lf 1053967664244621340) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 882780300735184904) (lf 12819226791) (lf 12819226791)) (lf 794653) (lf 3293511)) (node (node (lf 2214731789) (lf 1144040757645852724) (lf 2214731789) (lf 2214731789)) (node (lf 175926222913568) (lf 8191075026037589147668) (lf 175926222913568) (lf 175926222913568)) (lf 135805726941383) (lf 83571943931928)) (node (node (lf 18143619768341) (lf 9371999941716876279880) (lf 18143619768341) (lf 18143619768341)) (node (lf 972891882211819656) (lf 7674728328156437577760) (lf 972891882211819656) (lf 972891882211819656)) (lf 2023651) (lf 126452897726560)) (node (node (lf 10805821584) (lf 7010429355525432049672) (lf 10805821584) (lf 10805821584)) (node (lf 52232775721043) (lf 8191327255104513048646) (lf 52232775721043) (lf 52232775721043)) (lf 3211529) (lf 131948911886364))) (node (node (node (lf 581639) (lf 117653516222508) (lf 581639) (lf 581639)) (node (lf 1466531) (lf 999873891047030792) (lf 1466531) (lf 1466531)) (lf 140202699579551) (lf 3440993)) (node (node (lf 14027202705) (lf 1026920777310273590) (lf 14027202705) (lf 14027202705)) (node (lf 15369543875) (lf 8191246162823429537812) (lf 15369543875) (lf 15369543875)) (lf 1630363545429098570) (lf 9328918556)) (node (node (lf 7969822190145161576596) (lf 136347495694420) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436465223) (lf 8191210143922015158310) (lf 5436465223) (lf 5436465223)) (lf 7986798647) (lf 1080947480969052184)) (node (node (lf 125355399856260) (lf 7674521149379438624776) (lf 125355399856260) (lf 125355399856260)) (lf 9076798002144061571222) (lf 3162391) (lf 963870381587218460))) (node (node (node (lf 221195) (lf 109956800512052) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 7674593209172499939340) (lf 101717107859607) (lf 101717107859607)) (lf 6778806307) (lf 3457393)) (node (node (lf 29139004465171) (lf 131948912214080) (lf 29139004465171) (lf 29139004465171)) (node (lf 127008023060679) (lf 8191102048734865047574) (lf 127008023060679) (lf 127008023060679)) (lf 140203907735787) (lf 126452897726516)) (node (node (lf 2214830093) (lf 1117010363385905238) (lf 2214830093) (lf 2214830093)) (node (lf 53331750412361) (lf 7969885249331675054128) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161176) (lf 900803493995544600)) (node (node (lf 11208532105) (lf 7674566185375712411656) (lf 11208532105) (lf 11208532105)) (lf 66526963769429) (lf 3260711) (lf 139646432968732)))) (node (node (node (node (lf 1204359) (lf 1026938369496236060) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 891813890416492552) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6376087635) (lf 3309887)) (node (node (lf 1302667) (lf 1080983764853276724) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 7453160227091591118868) (lf 1564735) (lf 1564735)) (lf 125909249589412) (lf 3408255)) (node (node (lf 84023517546408279781031942) (lf 8855401035659521736776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57730333810761) (lf 7305658338692754096160) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792259289136) (lf 9328918612)) (node (node (lf 35736342732825) (lf 7231754255613330292744) (lf 35736342732825) (lf 35736342732825)) (node (lf 14430134419) (lf 8191327250706466537534) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 8855473066865280729112))) (node (node (node (lf 11074084997) (lf 1117019159478976540) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605713) (lf 7969885227341442498568) (lf 35737416605713) (lf 35737416605713)) (lf 69825498701915) (lf 3277139)) (node (node (lf 3288473609) (lf 8486403093894271664182) (lf 3288473609) (lf 3288473609)) (node (lf 6644392003) (lf 765693307493105684) (lf 6644392003) (lf 6644392003)) (lf 1108012517094375590) (lf 963853892201398296)) (node (node (lf 48930482233367) (lf 1026938369496236116) (lf 48930482233367) (lf 48930482233367)) (node (lf 12175328513094792527882) (lf 891800694129475616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1859763) (lf 1117018060974129252)) (node (node (lf 2886000675) (lf 7674512142180183867400) (lf 2886000675) (lf 2886000675)) (node (lf 52232641470487) (lf 1071965570348154950) (lf 52232641470487) (lf 52232641470487)) (lf 3178765) (lf 109955995041820))) (node (node (node (lf 1630343) (lf 126450682986540) (lf 1630343) (lf 1630343)) (node (lf 1387137825643986964) (lf 7969660049559096819724) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1144036915530023070) (lf 3391845)) (node (node (lf 1812127763) (lf 9372026953419035902006) (lf 1812127763) (lf 1812127763)) (node (lf 1026930679425286276) (lf 936830093333495828) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130857655943338) (lf 131948911755275)) (node (node (lf 10404098780955983101962) (lf 1117018059967332436) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6375989319) (lf 891803992664358950) (lf 6375989319) (lf 6375989319)) (lf 16712130775) (lf 83568521216024)) (node (node (lf 10846928735012479320070) (lf 5903651732698609958920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1777753) (lf 3293463) (lf 1035927976698888220))) (node (node (node (lf 1269899) (lf 1080973869248479284) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 7674701295563557027852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789635) (lf 3424627)) (node (node (lf 46732801187861) (lf 119853210615872) (lf 46732801187861) (lf 46732801187861)) (node (lf 8486430125394151096454) (lf 7305793441184017317910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735759) (lf 100064618512438)) (node (node (lf 4228128799) (lf 8855473103149164445786) (lf 4228128799) (lf 4228128799)) (node (lf 16174948559) (lf 8781623053369664536624) (lf 16174948559) (lf 16174948559)) (lf 16712122552) (lf 83569326850072)) (node (node (lf 12416589989) (lf 7231862342004387381256) (lf 12416589989) (lf 12416589989)) (lf 66526426865689) (lf 3244331) (lf 109957605818396)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144034160575987740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 101164197412872) (lf 7449485359) (lf 7449485359)) (lf 122060489244874) (lf 3440961)) (node (node (lf 1433735) (lf 128649974775860) (lf 1433735) (lf 1433735)) (node (lf 17114325175) (lf 675621314945531924) (lf 17114325175) (lf 17114325175)) (lf 61029942616103) (lf 83571943604235)) (node (node (lf 118209782161559) (lf 1035937872303882312) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 7305703374689027883040) (lf 114912455614661) (lf 114912455614661)) (lf 132507124760752) (lf 131950455947348)) (node (node (lf 53330676293657) (lf 7969624018563054534664) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704933445) (lf 8191327254005001420868) (lf 5704933445) (lf 5704933445)) (lf 3318163) (lf 100059182366748))) (node (node (node (lf 13221601413) (lf 5637570604) (lf 13221601413) (lf 13221601413)) (node (lf 16174686353) (lf 7674755336560062316552) (lf 16174686353) (lf 16174686353)) (lf 69825364418591) (lf 3539285)) (node (node (lf 9731940489) (lf 100062001266742) (lf 9731940489) (lf 9731940489)) (node (lf 13624729795) (lf 972878684514615316) (lf 13624729795) (lf 13624729795)) (lf 57731273498697) (lf 1116976279532273688)) (node (node (lf 10330573015638421454868) (lf 1117010363385823316) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14027415749) (lf 1071944679627227168) (lf 14027415749) (lf 14027415749)) (lf 8523817079) (lf 83567178907672)) (node (node (lf 15235063971) (lf 5682272789415183171592) (lf 15235063971) (lf 15235063971)) (node (lf 103367511405016791359471638) (lf 999917871512141912) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383) (lf 6442876956))) (node (node (node (lf 9731907717) (lf 1080983764853276716) (lf 9731907717) (lf 9731907717)) (node (lf 30239992635415) (lf 7305604284502109274124) (lf 30239992635415) (lf 30239992635415)) (lf 53332690018337) (lf 3408231)) (node (node (lf 10403094675) (lf 109957605818432) (lf 10403094675) (lf 10403094675)) (node (lf 47834058006599) (lf 6125039690877872898070) (lf 47834058006599) (lf 47834058006599)) (lf 69826572574827) (lf 9060220980)) (node (node (lf 14698111123) (lf 1144040757645852756) (lf 14698111123) (lf 14698111123)) (node (lf 14966989007) (lf 8191327237512327004198) (lf 14966989007) (lf 14966989007)) (lf 17114783927) (lf 1080947480969248792)) (node (node (lf 88859811120685952352403462) (lf 6125039683181291503624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48934106603545) (lf 3162395) (lf 1144014369366392860))) (node (node (node (lf 9887580933094851559428) (lf 6443139124) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 7969885229540465754124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504007331) (lf 3375481)) (node (node (lf 83572884127876) (lf 139646433230912) (lf 83572884127876) (lf 83572884127876)) (node (lf 44535120453701) (lf 8191246163922941165590) (lf 44535120453701) (lf 44535120453701)) (lf 140203773452495) (lf 109960223064128)) (node (node (lf 4228112407) (lf 1144039658134208608) (lf 4228112407) (lf 4228112407)) (node (lf 16174948497) (lf 107764488405060) (lf 16174948497) (lf 16174948497)) (lf 69826438225983) (lf 1080947480969510936)) (node (node (lf 101166882275492) (lf 7231871349203642138632) (lf 101166882275492) (lf 101166882275492)) (lf 66526426767385) (lf 3457325) (lf 1117002666804314140))))))
set_option maxRecDepth 524288 in
private def p17708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e423b801e8e6314942b7471b8e361cc261ac4f9015130ce3be82ac842f08e410b4c31831a1632617c07300e2134238dc42d0e35305634186688c5f1a0c2b744d188da1342313c04d0c5e18ac5fc80098b8600240ec40c180ea0304054432185720c8417a435f856a0c3c171c2e30c4e0122066c189019a0d7a606c47b09a5110e22184af8726107a256c53b037a007c23b81ce890705fc13081108903120c24042c3895a12bc29d42c185860b0429d435d86ba0bda605c4f70b1130161b382fa980311d42494bfb89de135a338c0230ce1033e1148193019d11560c984548bcb069403f85b90bc9142e1b5850a88ab08c422a4bf588ea13622e5c5cb0b751a5660a81a48a17161c28546718ce2016a301c2530c1218741554511843a127c288860303b1178e2df85e28a1708c428543a7874e03ea0acc1130bc20562348c0fb0b9b17342cd468f8b42181a346c35d05f51a161bd85208cfb161c11882a68cf7191431b46798b62016a2fbc5f700b50af65fd805a85770af415d853a8cef184430346738082040a338c5af0b7201fa13ec5bb00fd09d613a853304f919b60268bf4809f01346024005809e0012335c175180105f6112817c8cc30d4c60645c582ea171218bc1751815017618c83168093012402e405b8092016a0abc06f02ad075e02681d682b301bc0ac42e3809e0b8a19bc073066d0b9602782e483b701340ed41df809a077a0eec04d03b9044e0258112822b012c08a41118096044219ac073066901fe036807e841701c410546598d0a19da328c6850cc1190e34286428bb71a142ed46338d0a19622fec6910bf9166633e85988b9719f42e545bf8d1a16fa2c9c68d0b25188e34686328c43188c310460f8c46183a300c6230c01191632886448ccb19c433546638ce2198a32dc6710cb5168634a85a08c4b1a5433246198c3218921c8c66d0721191e33686468bd319b42f445978d1e165a296c67b0a5918de33c852c8b4319cc29643918c6e0e42008c5a1002116762ce80108b37166c00845998b3200422cbc5970021164e2c98010985705cc615422d80f208b2108c07904210bde02b82f6824f014c093412b80a604aa035c05100d5020e03a80828253014c094416180ee058217cc05705f10bd602b82f4985b15542ba4bd1857e2f42615c06f01a6058c0ab44818902007a2ffc6710bfd304605b8c10983b10042ab857485f7015c17d464988ae11641c984248c2f192430b45df8d1a177a2f8c011183a17c22e2c0d1025e0442194c0390651076602681d88117171404540cf819e0d7e1af80a8985308f405445cd8cda1732313c6270b59309e1408276980b30140454c258c5218d63478634980f022c603811282fb05f40378c2497fb09845fe4c2581ae098408b45f78b6217da611c37f0151302e0248135022516fe2df808a97eb2fd40ec46758d2219d429640278092009c02d4bfd8092302c32485f103ae00340018bfc981701242da85d71815301660281dc8bc3174c2f045ef8022022c2f785968bf319242fc4c2184561432318c6190c6117062e0808a983f08ac28d420980e20822607c0750186303a3bec6830c3d1d363a680f101ea20323a6c77d01ee1d3260ec6490b39306e29f856c9833136c25946838d0a1a0a2e3c5c70115305e32286510d3518ee348863a97db2fb41294bf18a9210ec2c2403b818200ea349c6950d262fc22cac0bf0b2917ce34685f28bdb19f42f64c158bce16c633e85b09823013460841178096022c603811698272fb42b64c11804a016a2dcc68f0b71303e01e80828beb1a3c2fa4c05980a17b22f5c04d181d167e045807f0b7e1a342db459580ea00d404140058bd617c42ca859f0b5a18bc00245c38b86022a002c00500b918ae33e862a981f06dc0ec4c0d856a0ee41724c0b80b600040884c09980e022a601cc030115174e33e85d2980f174c602c67d0b85300e2e281bf022118162cf8604800b0014171403b80ea00ea2e7c68d0b9d30060258027016a04d4337c05b011619bc2d6422f845e09ea5ffc68d0bd5189e34686268bdf1a3c2e045e38bc606922eac5d50cda17ba5fec11100b62fee2e7868d0b59172634785c897f3167c2f84bf78d2e199e348866697eb17c4045859f0b8d19be34685be807700ec04145a58b4a19ba30ac4f10b1516a62d486148b5716ac3494bf3823e09ea5f8c53f0b092fbe2b7825517db1a04304c6910c11168e34185a30c3e0aaa2d5c5ab0cfe15ba5f5c23305552fa62a682e107752f9e29f856e97cb06f400f4be38a9616125f0c19f0559186e30d86118d2a1842305c60b055a168c30f4bdf8d261a543034bdd848a095233bc6770a5917762a9858a8b4f169c2ee46418d2a19025edc6850c152f662a883e5021e0ef2116c22d04212f5e19e834697ab152c14d826297a72f4c5228307146d2f4e18b8a47061628d2301c23b0bd61a343014317862e0c1451d41bf8cda17520dec1bd037e14ea5e8c05706c20bd222ac36b01510f4e2978535079d06ce047809d035d06b60d98091035909060658240879b0f4c29883cc863f0d7402b831f05720bda228c455014a1142194c05101920ca40354bcf8ada12345e6c6810caf1a4432b4bcb8b062f2633f8bc78d2a1a4a4b6cbc7129a0f744b64bc787c60fbc49e4bc58a8a15ba5e1c56f0a4a094a28bc2390a2d) (ReplayFast.packedGroup 6 0x14400d80130d8626a44de89ab1366128459e830113620b5c6508707033e1cba4d7c0170026040a07fc7130de604b400b801314a62a2c07f89ae951704b400b80131526040c5454a9380ae014c5848aff15d20c3c59e4a8b826204d455749af80a601444e989af13e5294e0968a23813a023c0d849af825e26ea39dc05300a2274c1308a228e2700a404e80a1080211643798051025a023c029801700261c4c4e981b115d204ec07f8a9c8e2700a404e80a1080211643798713013a028422c812d011e014400b8013036227cc097810313751c4e096809d011e005c0098131026a06c40818aae8de732a4143869d194600a4379869d013a02842028459080e027c35482a716f61c4c39d82e10dbd1cee388829b0dfd1c4e383829b0e751bce2aa85768dd31cbc373c42d0e311b7e391842d0e251aa602b8b848d3b01540298559049209ea329c29b17c61936155835f8c421a72014cca519520d7c0148be90506154c65283d700ae015402880170026192c329819f0dd21b7c0818cad0d52193407a8cb71376161c25c46df80aa014c02880170026270c09781031355194e1af8029194a0154028801700261b7c3298707020632b465786a980ae014400b8013020632b407a89b3094226f2329cbe90aa61b7c141835f0c9600a4652805700aa014400b80130972040c65680f5137626ac2c3864d80a6014400b8013020632b407a89a504c226ba325c6fb033e1bca1afc029013a3294047855317d206c414183d70142015c02a805113be27d44f789eb13e6128432586530dfa32c41c18c1d06be1932329c553194a2fa4141809d011e06c4014805113e6015c4f589f500aa277c250805313820f5c13089e70b0e12e465b464b80a2015c4f589f500aa277c250805313821ab435e82610972161c4f3402997d20a0c65283d700aa014401486530d721abc356864b0d51194e1eb8be90aa60a0c014864d165e32941af84010e1e1bd465a86e08c9b015402886e30e2a1bdc380864b88ce091432686530c12188412982af038608cc100435f802e004c081809d011e06c402b805506be03d45558ab1154a128465b832709710d7e37386e90dba0e1c233864b17b10c9e02a8053155e2a3455285871552098421686fa80532cbc00b8ca50026040c04e808f0362028402b8053016a32b459e8c1d192e2cfc09a813b15322a5454e8a9f064e114c549802906be012454b85af083a0d042dc8a53151601fa64bcb3f151f015c02a8053026a04ec5478a9509422a7a59ec70f0d62067c37f4b2f802e32940098be902060274047855303620a0c1eb805305fa102c5978cb7167a32b41e18b3f885a1ae21e1c13502762a7c18783c2967b005c009810300ae01540298c9715d62cdc59e8b19156212940988b3f0d5a161c1308b2a992f005c009810300ae014c1878ae5155604c464b4b2f85fa028404780530036004c6508cb105ae0e0c6548b2f153304d409d8a98965f2cbc18a8b38996f1cbc35e87070dde1bf438c819f196b091407a846704aa2f6c3274cb38e46067c3814cb180ae015427884b8995f03d44d54cad8d661c540cf870099571c2c216870e99531ae4653c42d0d6532962a982870aed328e37d842d0ded328602b8055193f11cc25b4be98aa615da33dc54d0cf62fa2325c6410c95327610e86269937087433640bf836a089c0ec4035806a02fc0354c9986d20bda3e0c4fd08f612c2221c55f0b15087e10f80b10b85056619c844281af05ec06b8163025e05623a4c7c119321d2407a8808993303c407b87788f831d6c3e080f31101325e35286b301ee1aa2361cc970d8603d43634c9781e603c4371468d8d02195c245463f89e2156c2c4463d8aca14ea293c32d0d1a0cc212bc2c704ae0eac293852b091e1b1412a42578c7a18fc32d860f04ad3256236848a9927047c2b28c7f19230e4c20f8c0907a9323e29f856a991b0cf41a54c8b88e6124a644c5650795321e32a8625099d0b4e26e8471099d0b3616682d3003d321614d82ac990711b42468c5198a2197231cc6390c820ef230ac55b0c29320603d8077084531fe20183ce8dcb136c2c546c58cb6183235ac24501e20952355c46d09191a9e35386c50d5603dc35a46c581e603c437246a78d4e1b1407a86ca95172a2c529816515190d7e1a8835e97f701ec03c8bfa8b531514132856f0b521a2a63ec383069131ee2ab857894cf059c5334593809a06d42c94c7986aa0ad425282e498ef01cc1a985be98eb02c405d898e98e7151c2c14c718196061c0544bc38c3a187c3048683178531be01b806a8d271a4c33f4c6d898a2f045b084a5176131ae5e6856c98cf014c6334c6988da123a619cc331789319e02b83cc98cb19e42dd43a780620e9a631c187035d3186128801e98bf165c2d74c078096301a2f0c0d102ce05ec0ab85e10225317610981b70411316e022801e98ab158c29d4c0986c231521e1ca9b153a0f0c54a411582ea302408a4c5988d6123262bc5590aed041e1c984208203041c00a810098ab0afc17b4c538c6619a212bc2570a52123a628c60f04a5085e0368071042d313e1fc856e989b047c625c56507a931262b28278988f091414d8264988b072c00f45fb8c4a17ea621c33d084931062b2811f04f130fe19e841e987b11e400f4c3b80d20cc261cc6810add1cc63988254986f)) (q (ReplayFast.packedGroup 6 0x107618d831900ae2ec21fac52b0a4a0eea0d5c06f06320bf400181ab025a0fd451184010e190fd60d5812d00de0c640be82fd0006015c02983f50262104c57e43f582fa01bc0d58319025a0bf4001805708262b321b9c05700a62b940988aaa835701bc0be83730356329c1d6831b0632015c0298b0117622b440a4802501a22cdc15e831686e31584650436f8a7e1602182c33d09a506ae037831b063205f40d58ca6822b098411281148357015c0a38bb080df000c03780d787f20fb4390406f82fa014402b8a3900de0dbc1b982fd000628dc0d5812d028e05244d989eb01ae06c61d6840881af014402b8053139605d406880551402028404e8c07044e08841128a3d141a28842c38457082a0a4c06b89da80df014402b807300de28cc4ed841d02c106ae02b817d00a202740478465035627aa0bec37102fa10b438f417d86120c1c182836f06e60db417e80030142027402a80510af2287c525869d14120fd41d68413025a06c422b851b02c2161c4ee817d144906c6183830900a2000c17e8305149610044de869d0af206c41e1857b8292288a200c147082506c60ba841501a2035c08989dd0ba2107431a81b114850fd6028830706120c14525832785fa1022171c55b19610a9e25286e684bb309419a41b1856a0cd20b0c09d002e058209cc6db0de2072439b41038c12094a07dc0fb131e059c4eb40fb82d6058c4c6400580fe172c07d400387ea00a41538003080232ac04e808f025a06c400b80130bde0f0c34e812f0206001205cc05700a2285c1838a1e800b015c02889bd060e26ca001c003054e1b7c087809d011e04b40d880170026001421686af0ded0016096801700261abc37d400382721ab404e808f054e04b40d883f507ae00a41b6805700a209740018b3d02760cac65682c5196615441c386390755000e05c80a1013a015c02a805315d22bac5728adf08b20d3c250800500060c9c0ec4003801e000c171425d805204e405c86ad013a023c153812d0362028402b805500a609745748aeb15ca2b7c22c834f094200140ee8327844e0894576858715c5097604e808f0c9504e604e808f054e04b40d883f507ae014c028832713a6270409c8cb30aee32b41c386a900a601444ea8057139601544e184a1013a02844e984590aa21ba41de84b70972191423485870c6e09744e34327813a023c153812d0362015c02a8051064e096c08787030e4632cc54589f513be27ac09c84a104c21ba42bd89e6864f027404782a7025a06c4050805700aa014400b80130d6227cc4fa89df13d604e422c84a10aee0a0c36e86fd09721bdc08180f5064d1ac604e808f054e192e09681b1002e004c32586af82060a0c08646ad813a023c153812d036200a42bc81390aee17bc1e18cb30d3a043c354c2830c951a7602b805300a2275418389ca8bdf015c029831b06122c0409a8b368787015c02889f5060e27aa153c5ef0d520fd4050809f013a17bc5f4869d054e1ab438883c30dfe1ac414d840508b22dea356c09d013e0a9c1fa80a10802101c35784590d821ab414d8b7a8bdf0a1c65443c38d5a101c37a410d80a601441e1410b821a042c2f7457980ae01442bc8bb5063628e2354c02900a215dc09c86a90af30c241838a4e87eb0fd401485790e1e015c0288a4906122eba387c1390ae91c3602b805306122bf409a8b348af300a41b6873b0af20fd404e808f00a6014400b80130d6206c459e8ae713e204c40818aac8af30fd4143857917190fd6014836d07ea015c02982870e7615e41e6870f0e1a1c4c18c870a8e1b1c3418286a887eb0fd439dc05700a20cba394c2450c051c3e38783d907da1c32387c70f07b61c8a37cc68f04a51bce6288c588dc3015c0288a4d094a28da014c02902721bca1fac3f50d721ac41f686b28af719f425c43fb852e09fa1f4c57b07d21c8c1fd870c87d30f941f4870e8af71ae435883e10d6d0fd62bd83f507e21c3a2bdc71507f61c2a09cc0a1013a155c37040298052015409c8b5f00a62c1437c87130af6027c04e808f0e5206c459d813505061ab41308b97054e04f62a98574827300a437c857b02720a1c3898053013a023c0d88ae9027a1cea09cc6f900521c4c09c87290e771ae41ec86b28e530a1c2bd471380ae014c0288a4913a60ed451c46f980a600a402b83cd0af6027c04e87230e26294c394870315161adc14282a70e761be2545c09d011e0144096819f036227ca394c0530052015c1e687130e521c8c2bd809f013a1c0c5458a910d6e0a1415386f905362bd2548c09d011e014c096819f03622ba2545c0530052015c1e687030af61c8c04e808f050e06c435b819f02722cea529c05300ae0f34394809f013a01540288b5f140e2bbc09c86b7050a1c0c15386f905362d3a389c5530de700a42ba457b805215e40298057079a01545c68b8515e22d241da857b0aaa1c942508b908af3028404e857918f61b862a98458878703fc1e189ad00a60144361c12f13890f0e02980ff00a2279207fc0ff026a04ec54840ff954e04c457040298de604b4014871301fe288c050809d08b20f1402b80530d860f0c09d813115ca2bac187870b01ea1b821e1c0290de61c4c04e80a101fe11641e2812d144626bc36183d700ae0f0c5558ab1061e32aa1e1c12d00a60f0c59e46c3825a26bc511805700aa) (ReplayFast.packedGroup 6 0x1e02a8b4b00a62bcc19f8b89008e14645c989af044e31e40968006828b01440a281ab0bb6286a0d5c145061202e20a2c05100ae285c0d58b808163017406b84b9016205140eb4001816e08742df8c070b5a000402d41458866319c0a2805500a6011c00b801307620c3c0a18ad916ea2d84583833f068a02dc10e818117760c6454443b18866319c0a2805700aa014c023801700262b345b78afd16aa0c4c05b8181043a0cfc1a28ba714fe0c6663b80230b5a016c09680fc828b0bf402b831d061a0fa418c872308be2b440a28b3686330f841f382870e65075e31c80b180ae014418c81d70972035c2198c6705fa02c41f481450762015c02980510d6102c602b805500a601440238a11146e274450283570302292c18084a1145a0cfc1a28a41133e19840588c9c83af015c02881d68973015c02884b90bde075e4d981d7137117be25c85ef061e0c3456c45ef80ae2b3418e8ad08973035c02e80570cfa17bc2198c6705fa0284047805700aa014c0fb84b90706146425a866b061e0c345b08b0717820ee425287248cd7015c02a805306260cfc357831d16822cd457e8b55176619ac5d346af80ae01540298bb716862d5c5808b37175219ae1ad82270cd519f62198c6705fa0284047805700a6014433e84b9070614643578a370d63272c4f583b308be1c8a357c05500ae12d42198c6700a601441d889d1140a1b841dc8724876301441d8830b0e46117c4fa467d80ae014418cca17143a0c2c50f431386262e6418e8b9a86270c4c18c414386060c3c1868ba080bb015c028867d00ba1abc0a18a348d5f0c2c1868a468cfb1abc33e81428d5f015c0288bd3149519f6184830f177919be0db866c8287015c0a1464f894a1af224ec49d146d18de0478013010518b60a389ae8bb70c3c5c545cb8e2a10c436645c78af62cc229eca1f0602285224eca2d0602292a200c30f06062e8218cc3151761035e0be80d68287050c18c831b1761050e5d5831d1759035e0a1805700a226cc06b8acb054f0c6c568425d80ae2a8455582a714a9035e06b814300ae2b3c17e80a1013a023c56880030e660e0c26284c90e5e1cac171837108b1050e06b82fd0142023c02a805302860c24181830f061a2b6456b8ac715822ad454f8adb0d420e0c19f834515aa29641a8825d004602b439784a5078b2b7428c8abb043a19ba153c1650d49050e001814300a201544d580d70e6626f425084c90e5e0dc439541d7861626f20a1c05105fa050c00183e9082226e20dfc5a10cfd050e0288053134a26b406b8143135205244dc83b50e45050e0288053032a172c0a640d785fa014415380030c6e035c4dc840900a226e402a89ab1376015c4d982fd0036004c1e289bd060212844d882d719421b9a003c62d0c5606fc2e180070225035e31b8003054e0bf402b805101ae285c2008a3681af000c06b81428343136c02b8055093a12d435e819f0e0d050e153814303420bf4001841303ad128e1808a2a88cf29441808a3083af014400b867313f10686153805103ae068450f41d7854e01bc17e80a1011e01540288147148a292450281d707060c042508a2d067e290412e86e683af0a9c0288a4a83430bf402882a7143a01544fe80030036004c18084a1142a102416b83710dcd050e153806f05fa000c02a80510386068406b84670c9e1a0c2ed814303ae080c25185c709421afc35e84c90ade1aec29e8ca083af0a9c00181a101ae075a2e3c147028a27c20ebc05113ea287c2bd8a4a8343070c15382fd0142023c02a805103ae0e0c0d085190401129e2398494894701540288a05080227f20d0c1c300aa014410182fd000610040d04359898a132439a41a180aa015c25a805300a2128c1fc8c6d149a274450286a30e0e0d641138175036a068433644a38386015c029873902720b8424a8727092f14d429783d083af01bc001805103ae035c52241d780a201bc33e8a1a821711cc24b40d9843a011c2e085c71936165c5fc84a70946036406d81d70b42042c33f856b0d7d19ae039866a8d5b08945fe46a985fa02840478303061a2e845de8bbf07060cfc12e8bba8cfb0bf433e42a782fa0a9a33ec003080112e60a28a22854f1aa403782fd0142023c02a84b906060c3c1868ad7156a2b6c5638383067e0d1456a8a5900e60d4401180ad04ba19f41538adc8cfb2b640298a9f00aa2ad400185191576087433e866f8cde15ec558466f808e2a3c0ba866e8cfb01540288739040215c40e186810dde167e304825884bb0ad41a880a1013a126c171845908ae0eb420a825d05c912e6354806f05fa000c050809d011e015c00d801315962b3c5688383063a0c545668ac5067e0d145648a55004602b41aa8ad30a322ae425c86e705c611641b882d689730bf404e8057098a104c0a4828115561c2433e82a915850d56039805715a2014c54a80551566011c26d8227093e0d5425a857b0e0e2aac0cd81750b3d12d625c852f09691aa602b817d157a192e1878ac08c73015c2f746378006035a2f7c5ef063a0c345c345ef97060c3c5c745cb85fa15e6001840889a7134c18a8303170d134e5be830f16fd10761a28a7482fb005c009810480df015c028817d00de285c0d5c31b170d00160b5800480df01bc0d582fd000605f4204841c88cb1194585816714c911960b5816314bd))) (q (q (ReplayFast.packedGroup 6 0x3b4029814d13e2291403786b880530144000812d025e288c4f840198032000409680ed1446043200cc051036e006405c8a1a803301440db80070a7a00040288053036e2714068805513fa001c1a2899500560cfc50c8351056a00642e884830052284c0bd828d13b1006602a805113fa027c02380190c6a068419b8a0b099a0842014c1b700a2000402989c505fa001c1b680d102260eb41da83b900522872088c02b00da03440ba80fd015e16ec2db85d30b3216fc0e98110836f001c02b8309061e06dc05684d3083a2e2a0dbc001004a016c003830f06120004012809f00ae01540298047003216b42d7862309a62d2c5798b8b01a20cfc5c48351056a0cdc0d084cd04222d92014c0290811045e1dc86b6802f06041dc8112800f06cc003400b84720aba003c0070002015c0058b23002e2c7c08b8057004a299405681b704fa015c53280ad01da0dcc0eb41b780ae2994056805315ca015458b80ed06e6009423281b7165205fc35641b780ae0a4c58d81b7042a07dc58941b780aa015c58b81b7044202b42fb8208802f000402b805300162b940688055162e03b40038373182208742d685f30b9e120c594801703be2994232829318ba2c6a0efc0070016045e02b8b3706360c5459983451659005e02b80ed06e6015458b8c110b5e16e405b8025002e2ccc08b8b2d062a2cda08bc057068a01fc532401780ae0c6c59b400b801601bc003831b03be000405a8025022e015c0298b008017005c003800100ae2e04029805715f6034409d80b5004a0bf402e805b0b5a173c18b83ad0016102a0d2c17501a204ec05a80470b5a16cc2e785bf0bd20c5c0d283ad087215e20efc0170002023c02b801302d6077c0418a7c83bf0004003831b02d6015c31b8a80822f05d408b4017802e05d4003800100a6015c09d80b5004a2c0418a8af700b60d142d78a5b0b7203f20ebc0250cf1005e31b8007000204ec05a802500ae005c18a81d51501005e31b8007000204ec05a802500ae015400b8a6d03ab319407e40178c6e001c000813b016a009402b805b0b5a16bc2ef85b901fa075453c833f002d075602b82911856297a00bc13b016a009402b8053008e016c2d685af0b9e2ffc2dc80fd14b62a0453d8a7101a20c5c2e2831d044206842f5825f18ee0e3415b867a800f014402b80531396000450b8007002e27ac0ba80d1025e044c2e985e70ba2075c51a80bd00de06940b581d480df118403741d780a2015c4f581d7005600c44cc8345144d075e2dc805100ae03f40eac637133103f60b580fc834301c40db8596828f00ac07ec0af00fd005e02b8051002e15ec51b40d78aca09fa00bc05100ae014c4e5813300a2015c02989cb01a2015450080a1013e005c08985d10bae17d430b8bf901ae276c1468291144228341128261053a06dc10581df0afa139c266849b0a1a28f206bc05100ae014c4e58013011e1784041899881631c541fc8720802f014402b8053139605fc0bd8a21051a276a007c16b0bc9002e1438408800f014402b8a17000e0a1c028805700a6272c0058a37075a0c9a005c3b307c20f9c0018732800f0bf41d6805700a20fa42058a368003015c02880d70162001c00081d703aa002c31689b280170bf4050808f0706015c02a805300a20d5c00b89b113fe272451781470af606041dc84a113d2002c5078519096a119c0d0872e8017128410e80bb0c4e0b94005800f1935005e028801700260c044de814701f90756000800700ae01440ea41d7800e00040a2c05700a205140eb8a26828b051451782ff148d075e51a83111475075629e8a168357015c02a8561096d051618384a281b30c044ea400181b20c5400080070162015c26980570c5a2b4208bc1350d2a016a06cc057000e00045be80b10c5a2b12000c001061e0c0c00380b100a603642e3813515f1036602b84d28003001c02b84d30162001c181830f0002051c563400181ae001c1818309061e008c1dc818106ae03645ce869f00ae01540238b5300022db428c84b50c9e2e9206cc00706060c2418780a1011e0bf41c18b9c8047014c57c4007800e02c4316802280b318ec1d5402380a2051406b805300460ee44d2830f153d008e0d580d7028a001c17e80b103ae0c3c011400d843a02dc18780470002170c09680590c560364172800d03aa045a011c1d706ae0284047805500a62b5c55a8a9f067e0d141c1818115aa296403982b5004602b412e82e518f20f1212ec0ad00e6015455a809f008e0064314862b0c6a170c19b8221099a084455b41d780a20d5c02a8053008e26dc4d289ab067e26d415a89bd094219843148635066a105420d8161134d06ae0a2805106120c1c4de414580ae01440a281ab15960a9c4d941ab800e18b4058417d80ae014c29a852f07a9051617e8057000e02c406b843300a60cfc3168a95159206041a9805100ae18b44d9834514aa0cfc5648053152a006c00982d7028a15cc65082870816288c6488aab02c204d412e414580a2015c4d980ad004601b40298a9500aa2acc050808f0706011c2098409025a0eb41b88001157214645688ad3093e0d54397400780ae001c0be8abc800f0144003817d1359001e06b8357028a0bf41a2833f0142023c02a8053008e0c3c3258b8915e62d2c53a807303020ee40568383000e2da4000812d135d) (ReplayFast.packedGroup 6 0xbf4050808f00aa011c00b8383075a104c0018b3116a606041ab80b50012301c5b682270a322e9200dc013001a000400c8007003604bc028857b00b60c044f4401b80260014006800705fa005c2098003003610cc0be401b80a206ac35986bd09261aec16384bf145d005e018841080270bf4002800d0032001c0008017004e04c400d801305ae01742398ca1035615cc207405d80aa014402d805d094215ec4ef405d8e3203d4377405b80a215ec4fa4031822e000a013c0051951005e002800d05fa104c00b845d0005005e000812f000a1ae2007c5ab0b01001600380010032003400b802700620014183805500a2282400380010032003400b802700620014183834f029204b41eb80d1008e003c1d68405078605d405e806f02261a8439985d3022a301c2f3821d034e168c2b8400f801e003401380190292005c000800700620f0c002400f8002001c00c800d002e009c018800505fa01bc05b8722800b0524096805500a2011c02e8005140601cc4f7400580ba0524096805700aa0144023800f00b6146425a800500e627d425086e8800b015401580d100a20012007c02b01a201540288085000b277c0ba80af001e10b40024085805601f406882fd00a2011c03989e313da31d410e8351056a02140c0817b02fe275c4f3800308120eb4043862905ca12844fa408780a2011c0d0829313c102160238073005601f403680d100a2300c04382610b7206844f3807f13c20a4c07d4073805601b40688175015e022407e405d829204b406880a1013a0154028804700ba0d144cd898f132201cc1a882b502ea02144c980bb043a03e404383ad077218d44d08335082a114a042c05100aa0d144c88149131e015c02d89a30a32128425a872f0e0e066c369405d85fa052409680d100aa014451f8a0313de0d4415a81750172044c2ec863105ca12845234031801a009c19f801700320524096800101a2001c02a8051008e0d0c02e8031010a280c4f7817502d602bc0a380898b7616e42e980870226022416d8110810b00040158017001a00640a4812d01660f0c0ba806f001d00c600b800700a200c202ec05100da00c64ce83071345009e00b800d00320524096800101a2001c02a8051008e017405680b1021a009c0ba8341006227fc5078997043a02ec0b581470b72021a018c2fd068205d40688051008e0ac40188301026610cc001809f0112021404385b901fa268a04fc34102ea015402881391322264c10e80bb013d04e602a8051008e0444504413380620ac402a8051008e04cc1dc82df13420444503413382ea034402a8051022617442dc80fd1322264c4d0821d06ae03e2086c637069503e60ba80bb180d02e61d680b7877215e2058c0b100e601441a08a290602290a058c06d00a2265c18089a2810f174404385c0815b005c0a2409f81a206c4603408785be044a02ec0170032001c000814500a2016c28c846700aa015c25a828700a2034402a804703ee126402e8a09145e27ec25282b1006206d435185f1017d0176028830106b204e44fb405b85fa02840478382804f01444f4830113e9005e00680190292001c181830f004e005c02d83451661016e00b8007061e003400c814900aa2c6400b800700020094006801901a2016c1878149025a011c53480ad00ba07dc58a405b802e009c00680190292001c000805b015a02dc531405b85fa052409680a1011e021c02d850f0705021e1878b2080b70c3c608821d0b6a181411d8a6901a230442d685cf090616bc2dc830f004a01fc1098167161e2cac1498b1c802f001c000812d001a02d401282bd05fa034400b8317000606c2013c007000200940068019029204b404380b5004e027c02d8309060601545a880d1014202742d685cf0c46005c18b8b5b075a0b6c16f834308a62d6420a8334813f027c05a830f06120c0c01280d1008e2e745a2805b036a16b42d785cf06860c5c5dc82db00e6165a04fc04700120c2418781f716e100260ba80b501a2304410e85ad0b62173c5ff831705c20b7c004402786120c3c0138a85061e0c2402a8b5d038602d401282fd013d009e05a830f061200940688055008e009c5ae805d1689009e05a83090142027402a8a6f14d6009c2d685cf17fe005c18b848315060eb41708a7708b202fc2c38a86813f016c0b5806d02ea02d401280d1008e16b42d785b3034a173c2e485e9043a08942e280f90346097c301405d80da0172043c309061e2ce202ec1b500ba009c16d8c5e80bb06d403680ad004e16b42e78bff0b26044c16e808703b100a60b5816314c1003600080290262001c00c800d00ba10cc1dc8c6701721ada02ec00d0052000409880ed00a6014400186bf03660532006c007013e02c4028800101da014c01481310d7205340ca82fd0142023c02e830d08020cfc35083830ace0c3c184805700aa2d845dd8351056a1aa439782e118da150428c856b16ea1a2c00686210e0a05fc15640b188660ee46338722813f01740038029061a0004098830f02860d1454480ad085e19c2014c001005204cc00383b50032027c058872307f202e614387268163015c02983cd0866000c05883ed07e61cca04fc05700a61adc1e684330d72000c1fc86be805300a4028800101da014c0d9814d13e2001c04f8a4b060228b41a2899f02d61a9204fc0510002)) (q (ReplayFast.packedGroup 6 0x5fc40341b18d8e0ce419d807b054e087c141821f0a3614840ea8c0f0a1a0d34239855505aa007c0dd81bd096e0e4c190417f8d8e01ec199853f07f215bc34086090cce06844058473094e124c0e182d5034a094c00f87cd0a5206ec14e41278286045c19c807b06661ee40df88130f42203440481c903620dec1bf817f0d8e05f4083855702ba15d40548405036608f4093851d09ea32420bfc7f1066611b4403880317a210ec1f0817f0cd22f6c319864304a61234634830107e905fe0d084cf1016136c2aa817e837f045c0a1880d022e050c3dc87a1100e204c4048811039211b429f8bcf097a132440587f106f6095c340856f07ae0f8c0df880284af0724199865703b1050e0a1811704ad0a1e217894e84af01ec0be805700020cec10f825705070cfc24985350a6e14bc0e684ac84af000410f8521181e0a0c1a6421f8932125416a8c3c829310bc4294143822e0ccc0f48149043e0874217894b128e214c0e4846d03620dec4848257091a12fc4a48555036615dc45f8287028603c43bb42578caa197431286210c02133c26d851d0466086c0b782ae836311b40ec81b10a350526199811703d2052410fc42f11d1052610e821f07ae10bc4a58947129e214c0e4846d0a7e2f3c15a837b051e052463482c504ad052632a865d0c4a18840a484ce857b136c0d5428f885e0ad44a381c902da0a3c15bc6c504b10ad64a382b189922422147c19703361ddc4a381c918d20b1461d421f885e252c4a3894f10a60724236853f0ade2f3c340868b09921824333862112120964267837b02da052626d81490a3d0876217887e837f0e4c0df41e9885e25420eacc1f0a41045e218821d03e2075403d817d00ae10c419c833b066607a414282a7085a1b34412821f0726155c0838405051e02bc29d847908e6007c08b8822843f0ccc10f88150fa60e1c2a4824505360ac419f851b0a42136c119864d028d0ac66458493104611a405881a0854f30b42ba852f09260cfc28d8c210a4107a60f881d500f605f402b843106760ccc142842d0d9a1fdc414882507e614fc2b786810c12199c0d0882308e6129c24981c305aa0694129801f0fa614a40f4829d8ac630642674285885a20aa08bc2d50342126433481c3022d050e2a5829b17ba050c30484db0c3a2fac28e421f98ae1564142840b0ae902ce0e68c4480af0b441bd834d0926165429b80b300ae087a141c2d51889095e1a68595066108b61c98c88843f0b441a68493093214d4297803d0959085605181a883ab10c40ea822c80fb0dec342834d046601f410d41d583aa10c410a833303ae087c0e4842d105220ac14187d30ab2095c1eb8574850711b4122854b034a1834303865b0b420e7c6344257839215642bb8285015e096412b860d0fee196c1bd81d884fb03d43a04261885a20a212ec4eb09d2034407c41d588620754116423b8392059e0b38bc4845b10b441242298862087210fc42d0f4d087621687e883ab07c4218821508da08741eb83dd07ee0fbc40a874710561e9c1c981d50fa614fc0e48245034a1834303865b0b420e74634421d885a20ac3d3853f039208662b786810cae182463483a904b108562168820841710b444f41f18862075a0efc42d113507662368c69058a0d3428d852100fa136c11984cf0bf6086a0ebc42d0f7d07562b2811f079d074e1f98bc4838308fc61441bf8ac20bbc1e541b786f6146a0d9c559050615da0d8c4db190d05ee2a0817a835708cc28f41a783920696122825283470f741f7896a834311c427384ce82ff12d42bb81f10a39011e2b1804682fb0e6c0af842082f712f42b64173853e157c2c6416b8ac212c20b3c24517d90416082856e82c714fc3174161853630ca0abc37d015105361ca801e829308cc15741478a960a6c2c141458d361602001c4710a82000a020c54100820b4a0a1c29b17ba2f7c2c1413985a2322a099cbed0ae1045e5ed8258822b137c273895c822303dc07a8752821b0f8c1fc8904820b167c34040fd803e094407dc3970a7503661cb81231895034e07b80f50e7d02e6349856e816f0b8425440b386f60b4419540b18cb219a2057c0f501ee1d1a000c0010e1502b62a9858c8143037c082409f87da0fbc1ec8918813b0f8c3ba408f830606ba044c8ad09ce22c2043c3ed07de21e2042c4bb0de5001625e800480e70e4c649406d80da087a037c0cb035d01760a1831280b708a4638405585362f8a029c1c90431011e1248276808330542b7403f8a6e12da018c475092900ae29c827a80530dac0c9858708ad009e2ae8393088a0f2a012c445020d008e0208104803700a45338b0c8033006449584dd125d006627284df1251005e23f801e80270704116400d8a06029c2824009807e020a003c3df07ca0fac4a740058a8211ac346856c800706fc2b6400180a6001c0018001000a0c341878b06800b014c02889d106162752000c003000e014c028800106060362000c0190af6014c0288003000e000400289c1139200244e78345067e262c4e6802b02d60d4415a80fd0b6e177c3118335082a05844df80d302e6055a004c0030d3900160298309061e2c0c18780530af6008c5758053068a0c3c01280b50276075452e4003800e006c1818309061e004c5ce800d003215ec0028001003604c434f8007061e0c0c009800d01a2) (ReplayFast.packedGroup 6 0x326428f43c5834a19dc62342b5916622d41f788b8855f0ad415743c384f60ec6074853a81f7159407d424b84960ec21dfc11b02950ef604980950a190ec6126801e874b0e943b783fd12110e961fb83ef0ee50c6629f8318801f14fc00742db8aca0e5c126853a81af0ec41d282da805300a422b84510322035a1dcc56517e50ed62098c4d08110b5e16b88c8858f0b1c47188f107da23f2163c2c707e60fbc46f43b19266259c1f68986874b0fcc1f789248747049462540e181c2038c29d439d849a09da1cac56109650e2e29f854312e50df629f854511ad0de625e84c711590dd623684ce86b315241ac428383920a0a05ac29b0555012605a8048816f137405b43738392152c0d38337048a183c20b852c86e30f8c49b435f886e02e2105c20b0919005e23e801683c311fc0f041a1839206821acc641178e0e2c21e83bd0b0a04241fd42bd85560dec15e4357982e0ef205cc53f0171058e5f881630d310d566288c6886870724122834285d3158c0f3847d05d212da183c565060d0866278863f0a3a033c28d407d8a8a01f20d0c21907460e940d04353847e0e0428f43518ad62f34355434f87ee0f743c2408b8116191c2204345848a1be21a1c5510d1e06921a0c24501ea095219bc05517be069219ac245064f0724641431d885a22120abc37502ad0c6e04a845886332f2c2b74317872a14ea189c2cd09250c4626f8146861f08e428a430d87260a72185c47306050c2627b83790a3507860f084b6860f0a045f9430385de05aa180c56305de12da17fc03904010b962398c5485bf073424c42dd87de0fcc1fb877285b725441fc891285af23441f688b8858f0b1c4744087810e21e445183ed1111021e16b808707f221ba16bc87307e621fa163c3f911b1043645f83f31169023603a807b011a026c63e409f85ae027c08682c685af0b7416d82d685bb24d44a783e712110b6e1ee83f312290b5e49183db12dd0b1e49f83e112210ade15b8899086a224a15bc43b086e223215ac3fd07c60fe43b842af855e0fac1ff8914855f1dcc1f38784849f093c63042a7849e11e429d42a18ac6079c23984b2853b12dc259836905e90a3e147842d085e2032147c94b08622092141c53f05050a3611c81c90e510a0e60d8103979e1a0429481028417149462841f79132109c45241d983b21efc215889483b3109c21787bc83af09145f741d581da04120e9c7e7084e1fa20dfcbcd0ad506f623c81cb092906c6140804683430adc634417f853605ec231845b055a0d7c5f1417b85362f140b0867f08ba2f1c5f1414389ce06845fb8c728167168c2b6400181660004095c143025505ce0e48852828710ac213880682670a6c394412b928210bc402411798d63252056c1a117ee02b2058c431016102ce2188001016310a4216881a815b139c2a3858080fb091433a8c38808f079c023406f81e61d8202bc43b0b01000603d833b067205f408b863f02e605fc26d84f900fa02cc0ae806f00ae06f4000871d11da256c462890d127602a42a7824506fe02c40568962816313141f38133021d000631f817301620004093c127101502b6056821f0a420a5c0e182330e51049e21789488003000403d833308e2133c3348bdb03ad043e17084c507ce06fa058c07b0dee049a037c11702ba02cc03e817f09f2136c19c807b066601bc47588ed108e1c040bd406f822e0574059807d02fe13e419c807b00de1c74093406f82ba05fc27c84db02e618fc0be833900f60ccc0a180ad051a06f4210812b070a074c12281d500de0004054837f0362254c23880b080df154c1bd86850aea06c42038809128e24dc03781010ef21d240cd810f1519075642a885708da02c62a780b083a701ec199884311821bdc0bdcc230361050e03d8333028605ec1bd837f000202a20bdc1b102f620220aec15d05421084298858c82f706c44a9817b12ad06c623681c9099e314c0ec417b88e2133c334868302f610bc4a3414390aa216c42b846d02f6305426740b380fa045c0bf84f909b618fc0be8339067601ec19986e3110a220c23884cf0cd21a0c0a188810166087a0a1c63f11061b8c0bd8889028602b203ec11702fe13e426d81730c7e05f419c833b00f601f402b81bd0362082c21888190daa20cc3ec87fb05c20f6c0e981d51075074e12284c503a604ce0998469038612520eac0ad17d2087c15080a906fe07da0d8c1d5037a05fc26d81730c7e0ccc21881b1015a2fa414684210a6a1254249833f03ef07dc2904257885a1f4a0d8c257048a0a0c41b84710a9e06c2141c2450a8a06c4238825f885a208a12bc7dd0f9e1f5c3e5854107e6131423882e1037f06fc2b741d7834a070c10f41d5837a05fc26d81730c7e0ccc21887c30f661edc3dd84710a9e0e1c17083db099e19a432186510cb20efc12f84aa83a7153c0e984c5037f1a1c33184a8837b15740ddc025051a163203ec11702e618fc21881bb0f8a1eb441788330fb2072423581a50c1a196c2ff848d091e12fc162807d0ff506ee0bf84db02e60ccc0eb863f037611b4267866917b610b43d381c9034a1f4a0ddc82d0faa11c42a782450363133c3348bdb0cb20e8412a40b18162133a0bfc58f0b1214c4146842082870a84093c0a906fe08fc290411782fa0cec03d81170286049c02b87f1102620343dc81b11022)))) (q (q (q (ReplayFast.packedGroup 6 0x46c2a84287850e0a4c6214287867a0a1c26b847b0a15108e61f8535067a0a1c149842283631dcc48f81b1116915ce3b7890b036222ca073c0e7025102de23880b68ae3137418744bb860a14d461f448b88d612ec245454f87d62f9a2a1c1c30949125e15380fc889f0a9422743d19036205421e882a856f0adc2a7889487872474214890e862f15941e884970a72027207dc5430785027618b80fa800f001c04e45598a760e661cd8399003d038e07180228aaf10c44b2455591c21ff40cd89208aa3057c1cd80ea87a70f4c1ca454f914a10f4447454b978a2f240a3422f845e0f4a083c15b088e041a2a3c393079d0f361d2874f01ee1d7a165c2cb079914ce2998537096500261a48009068d14f619e8c0c8a1f143c15645318856225a296c42f113914a6411842b12e913ee27d8c0c8a070ab43be8c1a89ab1354296881e89ab10c4294406f80de140c40980f111150bde46e84c911f108be17b8496813302641258565045e1352296c429102514a621589448a4b0ab430e861f0c121a0c39845238fde10bc47f421d843a1ee20f4c1e9050a204a0f4c43103d11336218877a895310c4254426184520982261c42d13090c4e29b824d0625113625789588787151429f88ca80af152402b42e38a6a0b8a10cc2190c290bc62b082f080a31574226403780a200da186c24d078500a61b5802885c70e64186421985c608621a7c3ef069d0576225815c80031334000402b8a6200aa246c52f0a6e123218ec31d113d105626182e1176d05162a48387077619140a2417782f205dc20a441f8896108c20f818d0a62164228cc281020114560e88bd48a1f186c13144d3885e1e8215fc44500e501fe22284d2805b00b416482bf00fd120624084d8894b0b4424c421581260852088c111094a03cc07b875c894b1dec0788882829b038c0a643b985020ee2246c2c105f1120e10581ad16490ee60f383b888f313bc2c54435847a11e2166c435037a30dc16682de886f06945ef814687e30bbc1ecc1e709690ece21887f4874b0e9407980f50f8d0e9640780f1110d001e00383a507ee0ff449a43b1890612321d2c00712de001c1f8893e8443260421b8988813b02743c9878107b21e2204ec09d069e1dda04ec3ef013901c6110807084cb09941d98be283572f9c14d868b0632188426d81ab05550a1e19e84d8848f091c218828684e714dc297827681cb093407282730027004c14a42fb86d20bea09bc5670825039e07383b081f304dc07c42bb8576316a038c0710cdd0b761d282dd07fe1292284c7430e8e0fbc3a8450581060d32281c06f0f0513561258c4889a70e4c61f44b9824a12de2b283ce8323064425b87a101ea1e7225bc0f101e620fa0c8c7570e7a03dc3aa418f8322063c075445b89da116a088c74b101603d43e1406f822201bc3e444b190ce21140e488ce895f10b44bf4345921610a448d42058a8a0d120b2c1e70409006e00d81648137026c365842d0d9d026e218842f0e2d023604682d100e900fe299803e812f026c04b44ad83ce12dc29b827684c323a421787e2837f06fc64a424784c220420e9c42f085a202203dc1d3085e10ac47b407980f201ec5fa40ef848e03bc12a437986f2229c26088a885d70bac1e841b9836a06e412944ab8a8a304c0d244a9885e1dda252c3f90eed128e21788028943040c429449f8002107a226c44d181512761f984c907f2251a246c94907fa1dea241c3ef07ee1e3a23fc3ef07ee1e4223cc4f90a39105e140841688cf08f40f1820488cb158c13f428b8ab611ec27d84d50516162a081c1c9020505ae17784fb02d503ee07d801e889f1574227858c816f130c05b4463886e0dba1abc3870a922fc421d83d906ad118606f80e3084108962768c0c83bb08940ee445f8ac20784178801e801b0034283836b0b19059652b8aa302ca2ab2118c2310a110afe30c85bc84cf20043fb84370fe904c60728130833f0d8415f82fa833310ec0cc819f03361d120ccc76b03321f92105c20b11fe1db40cc87ee8417082c41581970f29082e0cf819b0ea5012e025804d04cd040e08185230415040e081856c839f01140e7416387c6058a22ec069065d0bc623e82f1096d116e23d84b288a7111425743c58a960f12228c1c304051106220827e887310e42e54441852e02e221cc42d085e1b1a095c0f717b902c6058812a806f00dc5f2432f85de100c1974435892606f4166441d81e22fba20dc4f718690ce619c841e882f01a408f840302a110563498c8e8823024c04a85088697028c052850880eb01d403d834a80ef01dc03d842480bb017424e440f82460f4417b83ce880f021c16380d7066e04320f6c27903da09fa07dc24b01f5025e03b807b012e19246404405823209ea200c2d505bd0fee2b181e705390fd613a81eb092a0fb629b852f04f10b5e2b184b6821b043416b43b984920ee218bc565062d03fe07f89e50d8626b21f4c8af098a21ea1f0c3e11729084e5b18b67042629ca1f2c3bd0a3d0f865cf857f17450c36298830c856b12d41ca8bd083170e4c31e4135876a3222098c18b0251044e0988aad137204d454d40d181a2044a098c13113a204ec5734131825e04c44f8410d821a0fe415a43df8c16094a1edc2310a190bde1b382f687ab152c62343cd86760d1a1e5cb3b172e0aa45b9435d86ba) (ReplayFast.packedGroup 6 0xde01480af0ac6079c0108587005200fc29984b5006e0e54023845b084e0bdc29a849e807f00a4023858700420ee45f3867f178e14fc2b384db0b06003c231829708660bdc209839303ce0bc42b1809b079e04941258269007d005e01080290ac6079c0338533096a018c00b803788660f2422040178b0e00841dc85670826079c25a82f3072a14d4178856301360f3c25c81230382005c14b826d009200dc0ff40178b0e026c01081e7096a0bcc1ca85350772159c20984b90382158c1e78123002e017c0848be70d16188434485a70d0218242fe853f0936096c1f0816301e204d45a68b6b01720c645f082ad009a089c0dc81db01760d6c0bc85110bda01c4027806d00a61cb209acbe70d12169c09a813f028203d418a87f082c7058c2168779099215ca0b1c1b109921e3209ac19505520f2c2bf8b768253147c194820080cf008401481e70ace136c0318319001e0a5c0338465026a10cc09441358a6a0f1c16b4129858604d2092c393058608b206cc37f0a41019e2c38021077200a426d800f08660c6414b81e705e2159c04d8539049600fc1348413096d018e01481dd085a055202fc04505fd00fe27a84f303ce026c13a81250152070402f81648053161c010856303ce0bbc1f8816303c200fc27884f500c6019c223802880cf161c04d80a90382019c1c08201039e0caa031c3f109ea0c0429a81e702c60bbc04d80d90746117c05481c100c60e041008045065500862c381290041058e27982ed096904a60f38563013613c431f8615054a0a8c25984b508fa0d9c17a83530151047643984c91135015e43784c91101008e43d84c9115500860108057004621fa02bc02100ae10bc3dd405780ae0472023c8fb0992237a010c0210046239c0238021004623a402bc1e707c6015a023c021004623ca010c047004600840c28129126e13244824129855e008c0f380570562008c4a3405797ce19fc3208bc70a7e058c02b843b052e04a20eec97f099224920c2c0210046055648984c912b100860238567000e00840238587023a2f9c345862102aa0a5c15e831882ab2f9c34485a70a7e008c0f381ad02aa128c40a878501e303c420e8197027e090c2c0415597ce19fc3208bc70a7e008c2b38155081a201c28c877701e2065c556415583ce015c21d812989b60f6429982d908ca04241e0411d8046254402cc42f1025008602385670b0e01640038be70d021a2c304862100420a5c02483190556136c11983d90646147a010c1e70ac6026c25682770042090c192845104a501660238567000e011c2b3840d0905011e0238058815f2394264890080b3161c08e82970046148c4748163085e1f92023c5870ace011c04f804702520472023c11d052e0a040f3806902ca080c0248233047e070c1eb82ab0c3a182412c80ed02a9008e2c3809b04320ecc011804703e2159c206834f035a146421680af00b22ab429f820a808f008c1a78567081a07c40808abf085a02ba011c587013608640118567013e161c08e828103ce011c26481850252237c46d827311c90616439887b04e621c208ec28103ce158c04d8c27095a09d42998369023a13d405481c100ca0592023c0230502079c2c885930ace027c140804702530a040f38563080a026c14b804900c2005c1fd82d704920b02011c0230b0d01260f38165040608cc0e1857c8043079c5a382e905fa158c24d825b16f209dc1ce827503ba092c0948bff0042018c0c285ad143a0124592402383ce158c1408069080a119c0b28203047e070c2bd8297004608a41eb815598c60552114c23303e215f4114457b8502079c2b1809b095a09d4176857a8b2722ac44d82731121164647d88f504e624021ddc4bd098e0eea2c3c4fd098e161c2c7c94d085e203a2c3c4c70a5710b42188826891310b43c840598ade04145f78681091214ac02c436f86de26021ddc981098e12f41b7c42d12b90d5e218888684e70e1c21d83e30ac60dbc29b827304f60a5c084835686df14fc2b182d709660b6426d83bb182e0dba2c2c8870a0310b4450432d80d20a0404d840504060aec00f82c106591016126840489ff140427f80a88b030424232457d97860aaa180c1e7060115ee08e80a88af310ec1f1800e89fb074c21cc8210862251a1d9c1d3086220821b0c4d9121d06760bc835b09d60674214808a85230a441d9427f88721fc213ec4fd0f820d846064013802609fa0d4c4270fed0036006858a818f025405281a88073080c0ff8039018e01aa079c0f304f910e63ff83dd0fe50c5e21c83168ab310e42ac439988720e6204ec4390139125e21c8496813310e404c431388720c4a0e0c4390381053621c814c802f10e400b42bb88720aea2bac439186d03f621c80fc88bf10e422f441b8872106a166c4390599092e21c824a82af10e40ab424f8872093a10fc439043d016e21c805a818310e406040cd8872033222ac43908a902a621c80a8803f10e400f450b8cce197a240c50b090115460cd800a81e703dc079875889031204484450b886210b43fb44d9885a2482240c42f0fe10ece3f8842b120d0a4621483b2819f10e42af8443019e1622107c43908ea0cf426c820f05220e6416a8c0085230cf423a84d90522310a040c4391886057c61f833d0526120426b845506fe02041a44251917608ec426411b84a2)) (q (ReplayFast.packedGroup 6 0x11d40188c01037a070c0e6805b00da259449e83eb0a9e19fc12480650ac6079c2ac8359128501b607a83f70209016e00b802b1802003c01d805b00cb257426282d1121d016e00b802b180200ec03284c5001e0b4426c403b802e300401881cd037a11d400c800f0136158c0f382a104fa327c26d82d906420ae412583fb0ab20cb43c587870efe1e6c21e83dd028900ae01d800f0056006402d403b805601b400c800f0716005c07a83f7007601cc2a1810480770fdc07a838b131225c42a78387020a00ec340402b80da04b400c800f002e158c23981e70542327c1b4802a80e7131400784d880db0184007801900da016e4a6896512c2045402d406d801e130c244800f003225b4030806500da01a4140800f0716005c04d84a505a206f418982cd0386124c08c85350a5e07b413d81e300e2055c0c681d501d501c6195819f068d01b6262800f1242245c49684e70af10196007836e80c3006400780170136158c23981e70542327c208834b06d202a411580610057092401540618ac6079c64f847301360a0420281ff011e0ae4249405b8af224f2023c4cb098221d201dc1c30c760eac16284988033005c00780710032161426080488033005c03081cb0386011c01d801900e2159404d805b09820ec4027853f06260b3409181ed052e0504082831901ea137c4ad405b801e005c01d801900b601840e1807106de150403283a5020901963c8842d0efd018602384a5002d016e23f894d07fa1dfa01dc565013600c4600803b037a00e612482ba8033047c1408565002e026c00c81cd0396011c03484170806054c0a6831718fe00e417381890496026422b818b019a12441984043808613042658344808f003c00b807100b61304265804680b70dbc26283608033047c140800f003201a4201806d0406054c0f1824080870f0c262836e80330a0408f8017092a0fb414b800f00e204741eb8477037a026c021801f00b6006403084c5124224c41af891c80c326244bb82210171016e00b84950a6e0c1c0f18281023e0fb414b800f00e204741eb809b02b2041c03980a90866019405c820707d2032c1df80a501da013c29284c509821552021c4990136018402182070296025402d40198982132c00c83191255036604d84a7011f06f40e6801e810709c409080e68057158c1a5823101ce1192009c0dd01be004a007c00f0056005a036c0690502081a01dc47505b500e620182ea806b046413d81ef01c20542015c2d106f604e42528c0108020d34014c083181e0f9200dc565081d003e03680170076023c06c82af037a10040d6813b003a093417c800f0a3204fc014811302620484074826d04de09c429d847500560804248805d0036147c1de850480370dfc1bb808308b2006c24f87e104ce0f2a015c23d04220a52014c1fb00d607d40fe849900620ef4094400f80da036400b81bd080204ec01d808f035a0abc04d802b0262037401c813f024a00d463781f900360dfc28f84db077a120c592800f005206641e84039802e06f4200813b093200c407280388057005c0de84010276093401d806d011e06b406c82af026e040409f80ff006a07e40f78275005603ac1498abf0426064209fc13f098a0506266874a827f1d04218876e8277026c0784137802e125401d85370a6a02bc08080eb026b057c0584125943a2afc09d8b2481b3023c0368017013606f420080d9024603c600f857501c70b3c24940d9880206f404d811d062e124c15c80f0815f026c050c499059e087a047c1370077159c00b809b01b2102405782cf05aa092c0de8281003e046409f803b02a2053c03281ef011e00ac075403b802e04fc05782d5059e026c0de801f02320a0407180a1007601940fc81ef04ea049428f8455084202c201dc567002e02bc16a809b059e036420481bd003e0464140806d08ce054c01d8125026a147c1a483650a1a00a40584135826a0fd2092c017027e02bc16a80a101c6049209fc017015e0b54167809b037a007c08c82810ace036420484950a5e0fb4202813f00ca07cc0a08c63029d050624a853505aa026c05081250a3e115423080b0827f081c0a98135847e318a092c33f084a02c2057c56701b2005c204809b0932124c29b852f05be0a042ba84050232078c0f7815304f2054401d8187015e0d3206cc01700da047c04d80d9023a124c16782d5037a03c418b411d88ee08ba06cc01700da15942b3809b01b20b3c16a824b037a0c1c140801f03c631041cb80f1076a064c057811d06d60f6c23a8496823b026c28f823f03820d8c00440f198120c7c1ae823f0011036608f856500da005c2b3809b0932124c60085350a6e11dc18381ed03c607ac1ae83b5032602bc28f836b07b502be1bf83770151029648184c511c901b6048806d002d025604a80a5035d024600b80719916129c022809b059e092c02284730136072c04e406d991611cc16783fa80cf10c43e14063886a026c227805100a7070406c80a880530e6461f833d0052002200bc0170872005c0e9404f930610b44af4049913a10b44414017897a005c024804d904610c44a44049897a005c217842d1015011e48f842d121500de3a481c9032100a6048831a80430dc44a340178052005c08e842d00ad005e00b802900420ee416e40178b0e026c10c8017006d00fe46c84c911d5) (ReplayFast.packedGroup 6 0x15141228019034a059c30383d70c2213f4130894b10a6254419b846d00360f542d083b712690066217817309f9005e007809b04320dec218842d00321efc00780070062005c0b3401986f6159c1fb8018802f09142a284310936075c2b783a1006e1a0433f868b0cea01a41978bc70c2218842438016806310c43ea87d90fbe1e7c29f81a08033006422e850880330f741f78814801f120400784c500320fcc1fc8948803313140078049098a003c0038127003215140eb80f704bd00ae461801988621f5a00bc0311061003e2408019002e132c4438007118e151400784a703860694307868b189e253200bc00f0056159c003801708e6026c218829104fe124c07182d5072600d200bc017086200e43e5402b8032003c00384cb005500e601c8166805714041f9802b0073070c25340358ac2125a015c16708621f6a00cc0190ace027c00c800f094e070c04d8219000e15841eb8567021a101c16380d7010e0f1421981090a8e02c200cc00f094e00640e180070046059c10e4023917e10bc3e640198032026c0078219094e070c003802301f615bc340860903e206940094023837a008a013c4310509008e04d84a7191601142398561003b038c07e401987e61202009c43104ad003e24084c90996009c01580130ace027c00c80130936001c07d800f0ade1a04304801d02aa008c0958830803b00742b7868b0c4219fc3088bc70d0218240b381d7006204ac01f816d02c100c612288170f521b443f581c50a96058402a80b517aa0d6c05d843f1935004e24084cb0992004c013c02712a9004e009802b81360862013c42d12f9004e00981550046009c2b483f3124e24bc0d0884c804f008c25780070992094200ec1df00ad006626484808027004c240401788621eda009c019075a126c00384c9004e2f9c33f8bc70026015c3ad831d10d21bb4375886d0a96058402a817b0339004e003853f003a09145f78013002e058414d812f0b51009e1ff83f30ef1007629f8767118203d421684b10209006600c849d0901006e12281c9034e10dc19b83c50c0e136c21981090c2214541e94019890204b41d6849b000e13245f3867f0d162f1c310800f002e015c18e86ed0dd621b40b0814700aa02d40bc817b085213a427580bb0115005e5f3867f0c222f1c3408609075a09140b382550026051c02a83d517aa060406885d5017d004e5f386810c1223ac09587ea801f230421887d4801b11dc0714007801e157c00b809b000e11d40188c01037a00e4126853b01d200ea003c00f053e004c00381fb0036159c01a840d00c2005c04d800d05a20b3400e8526801b003c2af8013002e073400c81ed006a009c00d800d0126028c053838301ce1244282400d801e01842af800c8033026c29b8046800f005c00981cb0036159c01a840d00c2003c2af809b000e0c4c16882cd04ee00740f78526800f003c2af8035002600ac01380610036159c003840d0031011e071824a804f005c0078027002500ae33980e101ba0fb2013c04709ee00ac0e581cd0abe017409d82a5049a04840f64013801e0a7c0098017093200d4030800f0abe00342c5809303c608ac100805f094a01aa00cc01900b62afa009c00f0136011c27b8013054a106c0e085210192009a009c00f0abe163400b804709ee125429b8535037a00ac200813b0026063c02ec09b00a5004e00b8401037a04ec00784950abe14dc0094035802e00d4168800f00ba09342af8281023209e4152840503c6018401a80690036018a033c32b05f630142c44063813601b202ec01700c6073404d805c806b0a04007855f002e026c03181cd006a101402ec57500cd00d600b80610ace006c204809f03de00d4248848d00ba120201ac017001e159c00d84090502157c04d803500cf038c0474063802e003c24a8281015e046414f83ec806b093401a4061801e005c2af81e70036018c09c806080c7322c00b406188e6327c15c829c808f026c28d80cf0a39010e0f8821c8037006c00b82d1008d009e103826b0401006e02380170122003c2b3809b00c2018c209801b039a072c248809d04960ae4013401b8ace104c00d8016804f009c021401b859e02bc1cb801a80c70184048800f057e010a030c063001d016e08884c5098203cc4874047802e1264249853708ee026c047800f0abe048c01dc29f03d900ae15184f9088500660238877098a22b2007c00f003200ac01d812d00c2016c443888b10fa13041f580671105016e00b8061180200ac02d807305a2011a039c05b099600ec1fb801700c204b4015801900ce04e443d4067802e00c40e68c0108ea026c2b181e70542019c64f84db05720c6406c824b052e020c232403b80c2025401d84cb0982005c0308c0100560b4443a4067980211d42b181e7193e0c3415c80d88077005c0308c01001e00ac01d88ad098a0b4443b40618056003c0308067110e130444140678056018402d84c100cd016e015800f0a0100ae02d802b0996130400c80170132300403982d1121501ce23a80731801026602d802b098201844af895b09be006426089390af22522036c15700e1016e015806d012a005c60082d100b5025600b847518020064039c56303ce327c15c813907f501b601580610982019621684311045016e26084cb08621fe2015c019001e005c04d838b0056))) (q (q (ReplayFast.packedGroup 6 0x9c00087b503b21f1c19e84fb0f3a012c28b8033000901060008027016200fe5fd84ef060a14d4297804108f1009e0288055004e00fa028c05904c2004c028817f0f4d01661418042807b131c25e8058801f003c24284c90902016c263807f067a25b427d803c80b713bc0db405992ee10ac41a40558f6210c442e4051886210bc2508042809f218c21787ae808f011c0ec404d978e184402d404b8f8622b44208551113900f625e84c706f200f411d8864808f040c00f404580f2083a020c081050e108a01fc103111500ee42c812b0f5d00de10680a8806b00e426e828e80670b141b68bd6803f007c218842b10a100be01a87da803f1e8421487a4803313b423d8302802f056c21040118856217a000c013051e005c00c80110002098400f801700020984007812d006210b421887a700661efa00fc545001e15b433f8bc70d02199c30480310622010c058808d09562f740e180ed0236007c01b8950803f02c41c9855d08a60a9c199833b05a6007c01c82d50215000e21887a6800300441308019002e00bc0078001085a000c021403782fe0162017c545001e15b434586210d0218241d6812d000200dc021842f17ba25440b68c84800302c422984450001000e2a2856d0d021824255812b0006070c1f984a50fed000e2a2856d0d0218242558bdd0256070c07684a7005e1b64001402f895609142a2856d0d16188433f8611178e0a6c05a8503028e2f5401f8177017613ac27481b50e3619b2001c1c3094e15142b686810c1204ac122883900060e24017881e806f15142b6868b0c4219fc3088bc70d02182436487b910262f7414d80b50a06051c12e83d4805f046c0504011802e003c096804309fa0044017402188e6011200cc019006e003c25581c3003200842b384a5013d00ce2a2856d0cfe1844122804b0d16188434385a50d0217f410b800b061e08e428b80bd09c6138401d80b28033010c00c80210a8a0984007856d0d0e12ac0e180310b4a12942538481007201a4218805c8033008400b8019008600342b384090a8a003c2b686810c1212ac5ee81c3094e125417c8469176201f4240803907420b84031880310160b843f84021802e003c0198021006f00dc43e83e310fd00860968011004100ce021800f002e04b427e802f805e0cd40268148805f15141a881bf006615b43408667185e11b433f86110c1209145ee81c700fa0134025806b071a0e3c348401d8a621f1a00cc37b02720b4400c4017803a005c00e8567005e00740078041008e15142b6868b0c420fdc1fe885305ba201c0cb8c8500162544028894c808f0fdc1fe83eb126900be2548508802315142b686810c122f74255802f0cfe1844122804b0cce11b46178117038e011c218867501de10ac159859b00220e4430c83e70591011e017856d0d02199c2368c2f022e071c33a80d5056617341d34041803a0ff41fb88e880770a642f1401d8026003c2a2801d0ad61a04304831d0e9a2f7200ec0550a8a017c0078567051215ac34385a500e6007401d8b8f02022b040418191061e136c18584128077003c2a2856b0cfe2f1c34385a50d021824020803b008e0184027843100e215c43ce4041806200e4058806d0081007600785670512015402f81bd00de11cc2b084a7039a040456086a7003901be03985670512017c00781011582044401f806f001e2e3c2b380510825020e1e683a50efd01ce00785450ad61a0430480730ed221ac35a87e280e710c43da80d317b901c61228bdd06820e84001879880c321742b8895e8077003c01d8bdd00e20d041d0806080e3259401f895c807700ec0a388b080ab01c41d98071001e15142b382890ad61a0432b8c9500aa01365e2867f0a8a091402640518aba026c02880b10d0a11140128c31038101c62a2805f001e15ac340860900e222043a48bdc80e3003c2a2856b0cfe184434086670c12195c1d68c950d560874035c1a700d501b6199845280d700cc617846d0a8a09145ee81c700fa012c15980d50b3a166c2fc839108320dd42688223041101a6238857109ba2124087884e80cb200c031c42f126901863cb875f048a000a02fc567081a003c2b38289171d01762d2866309ba015c18787a280b7152413240578a9a02da02ac10115820ea43dc816d02e205a45938a75162208540638183018101362368117073e1682024c049086210a43e84049917a10ac3e6404789be152a022c55b0ab100fe273854a8077022418e403588562332014c7ed086223ba011c4310051005e01183ef07fa1d8a007c017001e00ec0188139006900f600388d3097a235201dc031098200e60328126806f0fbc1ee888e806b131c27e40318a56163a014c007118e131c46040218346008200bc017001e026c0588685061205740e040238eca0fdc45f4019987601a42018070802f008c00b800f003200a401884bd12b20fbc4bf403192be0fbc4c14029801e005c00c8007002609840bf802909f9008e00b800f0046006402784bd089900a625e804c8047003c1bd8007004500661bd84a505a200641a64023802606ac1304019807a00a2009c0130045005e0078139002e0874003809b0432005c00c86c90f9a204c404880d0f421f8c122829b08da072411d833707be1ca41028437078a08d41d784e901b603e200cc0070136086400b842f117e) (ReplayFast.packedGroup 5 0xc42c68015852e0a34001400d888a06ea002c011011a02c4004839b0162010c008808d001204d4012800f001a00c46218425000a0a3c199801503860064306866505a600e42ad84730272079414e4015894a129c240803900ae142c169400581620014008808d001200540de800d008600c40128c43084a0a3c199801703860064306866505a600e412780208033001c0d28012802f003c0068031094a129c24082f9007200d42838414802302c404d801109fa002421a839b000a014c22580168023010c00181c9000e004c122809b0002091c10c80390aa602c401f828f064e0d5425f82c50aee12043428c1d06f60b2c0fe8066800f010c0038002801f019421684311029001e00381b3048d001e00780390162001c2a0856d02061a0427e8667013600241cd817d02be10942198c4306660a3c056847103d2133c2af829f0dc9003e00180b103ce06cc02182470492001c08184fd02720b8c1724009837a100407840038012000c4294009885a134a002c4490671000600c801f0002001400484c90902004400784c7007a11ec0b5804f12da08ea00cc0050012004400784c7003900460028009098e0df400c8023005200ac263803d0022009c41e4011897a131c0178011053609140d3823b0c0e0f5c215804d003625a2017c29b048a1b5c40e87af034e07241b9860702660f1421b833707be11bc308823702ea0d6c64d82628057008c00284c700120072014c023000a0024263802e804700640028009098e000419e801f0b0a008c2ab883c8047131c1dd8c0d09b6051c21b86970392182401d401f800a121400484c700461f6a00cc0050012131c0144009800a1324000800900b61202004c001001213b423d8225060a00ac1bd80190a3e08cc0198049006e135409981c9003d00de15b865303ed00ce000800909da11ec182807a8057000423d8305000a132415a81d100f601242a281d900561354122829b17aa143c309819b0c12069c425402b83521fd2004c005097a00041308033001200ac01b8983084e25e201bc17f097a14a2004c37b067a0d2400480c30a4100ce0028261097a132449588b702fe247a013c42b12f500160008041004e004c00280370a8a15b4081804b008e1a1c2d286810cae0cf401984fb058a122c21788608097001400985450ada1a043048103008200ea01bc5450ada040c34086870cae16943d78047067a00cc27d82c509161eaa002c0130a8a01042b68027000200140ec86870b4a1a0432b833d09f60d5c01982c5091614b2019c33d17ae323403a836d018a144c26d84bb083e135c2248036800b004c2a280410ada1a2c31086870b4a)) (q (ReplayFast.packedGroup 3 0x22006c00b09b600040f480b109ca137c01c853d051d002e130800103d2001c009814700061a5c304800509fa001c0098009834e010a002c261008600040f4800700260a6c058809700120e6c022817d02be0a3c2198425066e0ccc0e18143094e00e2000c0070026010c1228011006202c400284fd0002091c2a98ca5027a0984006800f08160bf400b844b002a177400c801b070a0e1c1c68077000607240d38239010a183430480390cb617fc30e84ff091e086c00580ab02de00b200dc00700260d0c001401988da11ac147828b0071005602180070026098400880150061005e13080070002091c2a980130022) (ReplayFast.packedGroup 1 0x3000e001427e800d0062002c26d800103d2004c130829b0a3a08cc155861d0c12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17708 : (runProg 6 (evenMask 217) (s17708,get4 s17708 0) p17708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h94 h102 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s17708 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5001 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6811,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2276,Z3534⟩,⟨⟨(R u102 Z286 102),(R (R Z5376 u90 90) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1428 84),(R Z7020 u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2550 121),Z3859⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5642 u96 96),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1821,(R Z7276 u116 116),Z1821,Z1821⟩,Z2869,(R (R Z4430 u96 96) u106 106)⟩,⟨⟨(R u7 Z723 7),(R Z5844 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2075,(R Z7749 u28 28),Z2075,Z2075⟩,(R (R Z3232 u61 61) u64 64),(R Z4866 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5036 u78 78) u112 112),Z35,Z35⟩,⟨(R u7 Z1141 7),Z6849,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2344 u110 110) u125 125),Z3619⟩,⟨⟨(R u71 Z329 71),(R (R Z5400 u90 90) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1595 93),Z7061,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2623,(R Z3947 u112 112)⟩,⟨⟨Z531,(R Z5690 u112 112),Z531,Z531⟩,⟨Z1846,(R Z7442 u116 116),Z1846,Z1846⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4582 u106 106)⟩,⟨⟨Z778,Z6728,Z778,Z778⟩,⟨(R u46 Z2143 46),(R Z7813 u116 116),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3327,(R (R (R Z4927 u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5203 u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6870,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2423,Z3716⟩,⟨⟨(R u71 Z362 71),(R Z5467 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1700 65),(R (R Z7135 u28 28) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2671,Z4046⟩,⟨⟨(R Z571 u28 28),(R (R Z5761 u106 106) u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u102 Z1954 102),Z7548,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3020 57),(R Z4739 u78 78)⟩,⟨⟨(R u65 Z849 65),Z6749,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2214,(R Z7851 u116 116),Z2214,Z2214⟩,Z3384,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5293 u86 86) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1358,Z6928,Z1358,Z1358⟩,Z2463,Z3787⟩,⟨⟨(R u65 Z421 65),(R Z5595 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1773,(R Z7192 u28 28),Z1773,Z1773⟩,Z2828,(R Z4266 u90 90)⟩,⟨⟨(R Z647 u78 78),(R Z5783 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u71 Z2016 71),(R Z7628 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121),(R Z4798 u90 90)⟩,⟨⟨(R u84 Z947 84),Z6781,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2247,Z3445,(R (R Z4979 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5015 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u29 29),(R Z6816 u116 116),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z2289 u106 106) u112 112),Z3564⟩,⟨⟨(R u7 Z316 7),(R (R Z5380 u90 90) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z7032 u116 116),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2576,Z3863⟩,⟨⟨Z493,(R (R Z5665 u106 106) u112 112),Z493,Z493⟩,⟨Z1825,(R Z7290 u116 116),Z1825,Z1825⟩,Z2875,(R Z4462 u96 96)⟩,⟨⟨(R u71 Z740 71),Z5867,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z2089 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3258 u125 125) u128 128),Z4874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5040 u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z6857,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u46 Z2354 46) 62),Z3644⟩,⟨⟨(R u71 Z333 71),(R Z5405 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1614,Z7073,Z1614,Z1614⟩,Z2634,(R Z3986 u90 90)⟩,⟨⟨Z541,Z5698,Z541,Z541⟩,⟨Z1857,Z7454,Z1857,Z1857⟩,(R u57 Z2946 57),Z4618⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6733,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u46 Z2154 46),(R Z7821 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3339,(R (R Z4931 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5248 u86 86) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6878,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2441,Z3756⟩,⟨⟨(R u71 Z367 71),(R Z5471 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1734 u38 38),Z7152,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2680,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z591,(R (R Z5769 u106 106) u112 112),Z591,Z591⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z7594 u28 28),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u57 Z3030 57),(R Z4745 u78 78)⟩,⟨⟨Z882,Z6756,Z882,Z882⟩,Z2233,Z3413,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5321 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1370,(R Z6944 u116 116),Z1370,Z1370⟩,Z2507,Z3805⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5610 u96 96) u106 106) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1794,Z7199,Z1794,Z1794⟩,Z2839,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u46 Z659 46),Z5793,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u71 Z2022 71),(R (R Z7695 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3079,(R (R Z4828 u96 96) u106 106)⟩,⟨⟨Z958,Z6785,Z958,Z958⟩,Z2251,Z3472,(R (R (R Z4984 u78 78) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5019 u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),Z6835,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2293 u112 112),Z3572⟩,⟨⟨(R u71 Z320 71),(R Z5384 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z7043 u28 28),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,Z2596,Z3875⟩,⟨⟨Z514,(R Z5670 u106 106),Z514,Z514⟩,⟨Z1830,(R (R Z7360 u28 28) u116 116),Z1830,Z1830⟩,Z2885,Z4510⟩,⟨⟨(R u71 Z749 71),Z6718,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2105,(R (R Z7766 u28 28) u116 116),Z2105,Z2105⟩,(R Z3263 u125 125),(R Z4886 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5046 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z6862,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 (R u46 Z2367 46) 62),Z3651⟩,⟨⟨(R u7 Z337 7),(R Z5416 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),(R Z7080 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2660 u116 116),Z4002⟩,⟨⟨Z548,Z5706,Z548,Z548⟩,⟨(R Z1870 u116 116),(R Z7466 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2956 121),(R Z4655 u112 112)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6740,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z2194,(R Z7828 u116 116),Z2194,Z2194⟩,Z3353,(R (R Z4936 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5269 u86 86) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6883 u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2448 u112 112),Z3763⟩,⟨⟨(R u1 Z389 1),(R Z5492 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1750 102),(R Z7156 u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2744 u54 54) u61 61),(R Z4099 u78 78)⟩,⟨⟨Z596,(R (R Z5773 u106 106) u112 112),Z596,Z596⟩,⟨(R u7 Z1990 7),Z7607,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57),(R Z4749 u78 78)⟩,⟨⟨Z917,Z6760,Z917,Z917⟩,Z2239,Z3424,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5354 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1377,Z6975,Z1377,Z1377⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨Z452,(R (R Z5615 u96 96) u106 106),Z452,Z452⟩,⟨Z1805,(R Z7254 u28 28),Z1805,Z1805⟩,Z2856,(R Z4306 u90 90)⟩,⟨⟨(R u46 Z670 46),Z5808,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z2047,(R Z7725 u116 116),Z2047,Z2047⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4840⟩,⟨⟨(R u84 Z1001 84),Z6789,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2255,Z3505,(R (R Z4992 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5025 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6842 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u46 Z2300 46),Z3613⟩,⟨⟨(R u71 Z325 71),(R Z5396 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1559,Z7048,Z1559,Z1559⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3883⟩,⟨⟨Z522,Z5678,Z522,Z522⟩,⟨Z1836,(R Z7421 u116 116),Z1836,Z1836⟩,Z2914,(R Z4570 u106 106)⟩,⟨⟨Z771,Z6724,Z771,Z771⟩,⟨(R u121 Z2126 121),Z7799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321,Z4897⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5050 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z6866,Z1197,Z1197⟩,Z2406,Z3707⟩,⟨⟨(R u7 Z341 7),Z5452,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1689 65),Z7121,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2664 u116 116),(R Z4022 u112 112)⟩,⟨⟨Z555,(R Z5756 u106 106),Z555,Z555⟩,⟨(R u102 Z1899 102),(R Z7481 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2963 121),Z4702⟩,⟨⟨(R u1 Z825 1),Z6744,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2207,(R Z7835 u116 116),Z2207,Z2207⟩,Z3373,(R (R (R Z4942 u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R Z5274 u86 86) u106 106),Z156,Z156⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6899 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2452 u112 112),Z3778⟩,⟨⟨(R u1 Z401 1),(R (R Z5588 u96 96) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1765,(R Z7168 u116 116),Z1765,Z1765⟩,(R (R Z2770 u118 118) u125 125),(R Z4120 u78 78)⟩,⟨⟨Z621,(R Z5778 u106 106),Z621,Z621⟩,⟨(R u7 Z1996 7),Z7618,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121),(R Z4787 u90 90)⟩,⟨⟨(R Z940 u20 20),(R Z6769 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2243,Z3430,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5361 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1390,Z7009,Z1390,Z1390⟩,(R u121 Z2542 121),Z3840⟩,⟨⟨Z461,(R Z5626 u96 96),Z461,Z461⟩,⟨Z1815,(R Z7270 u116 116),Z1815,Z1815⟩,Z2860,Z4334⟩,⟨⟨(R u7 Z714 7),Z5831,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2062,(R Z7737 u28 28),Z2062,Z2062⟩,(R (R Z3120 u122 122) u128 128),(R Z4862 u106 106)⟩,⟨⟨(R u84 Z1008 84),Z6802,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2259,Z3524,(R Z4997 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5012 u78 78) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6813,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2277,Z3545⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5377 u90 90) u106 106),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u84 Z1429 84),Z7028,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2551 121),Z3860⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5646 u96 96),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1822,(R Z7285 u116 116),Z1822,Z1822⟩,Z2872,(R Z4434 u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5846 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2081 u112 112),(R Z7750 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R (R Z3233 u61 61) u64 64),(R Z4867 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5037 u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z6853,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2345 u110 110) u125 125),Z3620⟩,⟨⟨(R u71 Z330 71),(R (R Z5401 u90 90) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,Z7064,Z1597,Z1597⟩,Z2629,Z3955⟩,⟨⟨Z535,(R Z5691 u112 112),Z535,Z535⟩,⟨Z1851,(R Z7446 u28 28),Z1851,Z1851⟩,(R u57 Z2939 57),(R Z4594 u112 112)⟩,⟨⟨Z779,(R Z6729 u116 116),Z779,Z779⟩,⟨(R u46 Z2147 46),Z7814,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3333,(R (R Z4928 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5212 u86 86) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z6872 u116 116),Z1235,Z1235⟩,Z2438,Z3719⟩,⟨⟨(R u71 Z363 71),(R Z5468 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1701 65),Z7138,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2672,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R Z572 u28 28),(R Z5765 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u102 Z1957 102),(R Z7550 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3021 57),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z864,Z6751,Z864,Z864⟩,Z2220,Z3385,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5295 u86 86) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1363 u28 28),Z6935,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u46 Z2467 46),Z3789⟩,⟨⟨(R u65 Z422 65),(R Z5596 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1788,Z7193,Z1788,Z1788⟩,Z2829,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z653,(R Z5784 u106 106),Z653,Z653⟩,⟨(R u71 Z2018 71),(R Z7648 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121),(R Z4803 u106 106)⟩,⟨⟨(R u84 Z948 84),Z6782,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2248,Z3469,(R (R (R Z4981 u78 78) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5016 u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),(R Z6819 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R (R Z2290 u106 106) u112 112),Z3566⟩,⟨⟨(R u7 Z317 7),(R (R Z5381 u90 90) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u93 Z1475 93) 94),Z7037,(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,(R (R Z2581 u54 54) u58 58),Z3864⟩,⟨⟨Z496,(R Z5667 u106 106),Z496,Z496⟩,⟨Z1826,Z7300,Z1826,Z1826⟩,Z2876,(R Z4474 u106 106)⟩,⟨⟨(R u71 Z742 71),Z6714,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2095 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3259 u125 125) u128 128),Z4880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5041 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z6858,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u46 Z2358 46) 62),Z3645⟩,⟨⟨Z334,(R Z5407 u90 90),Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7075,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2639,(R Z3988 u90 90)⟩,⟨⟨Z545,Z5701,Z545,Z545⟩,⟨(R Z1867 u116 116),(R Z7459 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2947 57),(R Z4650 u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6735,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z2160 u58 58),Z7823,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3341,(R (R Z4932 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5251 u86 86) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6879 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2443,Z3758⟩,⟨⟨(R u71 Z368 71),Z5480,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u102 Z1739 102),Z7153,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2683,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z593,(R (R Z5770 u106 106) u112 112),Z593,Z593⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7595 u28 28) u116 116),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u57 Z3031 57),(R Z4746 u78 78)⟩,⟨⟨(R u84 Z894 84),Z6757,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2236,Z3415,(R Z4954 u78 78)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5342 u90 90) u96 96) u106 106),Z189,Z189⟩,⟨Z1372,Z6954,Z1372,Z1372⟩,(R u57 Z2509 57),Z3806⟩,⟨⟨Z436,(R (R Z5611 u96 96) u106 106),Z436,Z436⟩,⟨Z1796,(R Z7200 u116 116),Z1796,Z1796⟩,Z2840,(R Z4289 u90 90)⟩,⟨⟨Z663,(R Z5796 u112 112),Z663,Z663⟩,⟨(R u71 Z2023 71),Z7701,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u58 58) u64 64),(R Z4829 u96 96)⟩,⟨⟨(R u84 Z997 84),Z6786,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2252,Z3498,(R (R Z4985 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5020 u78 78) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R Z6839 u28 28),Z1079,Z1079⟩,(R (R Z2294 u106 106) u112 112),Z3574⟩,⟨⟨(R u71 Z321 71),(R Z5389 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1487 93),Z7045,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3880⟩,⟨⟨Z515,(R Z5671 u106 106),Z515,Z515⟩,⟨Z1833,Z7404,Z1833,Z1833⟩,(R (R Z2899 u54 54) u64 64),(R Z4554 u106 106)⟩,⟨⟨(R u71 Z751 71),Z6720,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z2121 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317,(R Z4887 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5047 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6863,Z1182,Z1182⟩,Z2401,Z3661⟩,⟨⟨(R u7 Z338 7),(R Z5444 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1668 1),Z7100,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2661 u116 116),(R Z4010 u106 106)⟩,⟨⟨Z550,Z5707,Z550,Z550⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,(R u121 Z2957 121),(R Z4666 u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6741,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z2196,Z7829,Z2196,Z2196⟩,Z3355,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5270 u86 86) u106 106) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6884,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2449 u112 112),Z3764⟩,⟨⟨(R u1 Z392 1),Z5496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1754,Z7157,Z1754,Z1754⟩,(R (R Z2766 u118 118) u125 125),(R Z4102 u78 78)⟩,⟨⟨Z597,(R Z5774 u106 106),Z597,Z597⟩,⟨(R u7 Z1992 7),(R Z7610 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121),(R Z4750 u78 78)⟩,⟨⟨Z928,Z6761,Z928,Z928⟩,Z2240,Z3425,(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5356 u90 90) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1384,(R Z6997 u28 28),Z1384,Z1384⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨Z453,(R (R Z5616 u96 96) u106 106),Z453,Z453⟩,⟨Z1808,(R (R Z7255 u28 28) u116 116),Z1808,Z1808⟩,Z2857,(R Z4318 u96 96)⟩,⟨⟨(R u7 Z707 7),Z5815,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2048,Z7727,Z2048,Z2048⟩,Z3107,(R Z4842 u112 112)⟩,⟨⟨(R u84 Z1002 84),Z6790,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2256,Z3517,(R Z4993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5029 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6843 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2310,Z3614⟩,⟨⟨(R u71 Z326 71),(R (R Z5397 u90 90) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,Z7049,Z1560,Z1560⟩,Z2613,Z3885⟩,⟨⟨Z523,Z5682,Z523,Z523⟩,⟨Z1837,Z7427,Z1837,Z1837⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4571 u106 106)⟩,⟨⟨Z774,Z6725,Z774,Z774⟩,⟨(R u121 Z2128 121),(R Z7801 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323,Z4902⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5052 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u20 20),(R Z6867 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2407,Z3708⟩,⟨⟨(R u7 Z342 7),Z5453,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1694 65),(R Z7126 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2667,Z4026⟩,⟨⟨Z557,(R Z5757 u106 106),Z557,Z557⟩,⟨(R u102 Z1902 102),Z7483,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4706⟩,⟨⟨(R u65 Z840 65),Z6745,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2210,(R Z7838 u116 116),Z2210,Z2210⟩,Z3375,(R (R Z4943 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5275 u86 86) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,Z6910,Z1341,Z1341⟩,(R u46 Z2455 46),Z3780⟩,⟨⟨(R u1 Z402 1),(R Z5589 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1767,(R Z7170 u116 116),Z1767,Z1767⟩,Z2825,(R Z4246 u86 86)⟩,⟨⟨Z638,(R Z5779 u106 106),Z638,Z638⟩,⟨(R u7 Z1997 7),Z7624,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3055 121),(R Z4793 u90 90)⟩,⟨⟨(R Z941 u20 20),Z6772,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2244,Z3434,(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5362 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1391,Z7016,Z1391,Z1391⟩,(R u121 Z2544 121),Z3841⟩,⟨⟨Z462,(R (R Z5632 u96 96) u112 112),Z462,Z462⟩,⟨Z1817,Z7273,Z1817,Z1817⟩,Z2862,(R Z4342 u112 112)⟩,⟨⟨(R u7 Z716 7),Z5836,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z2068 102),(R Z7738 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R Z3121 u116 116) u122 122),(R Z4863 u106 106)⟩,⟨⟨(R u84 Z1010 84),(R Z6804 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2260,Z3527,(R Z4998 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5013 u78 78) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6814,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2278,Z3550⟩,⟨⟨(R u7 Z306 7),(R (R Z5378 u90 90) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1430,(R Z7029 u116 116),Z1430,Z1430⟩,Z2560,Z3861⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5663 u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1823,Z7287,Z1823,Z1823⟩,Z2873,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u71 Z736 71),(R Z5851 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2083,(R Z7751 u28 28),Z2083,Z2083⟩,(R (R Z3234 u61 61) u64 64),(R Z4869 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5038 u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z6854 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2346 u110 110) u125 125),Z3641⟩,⟨⟨(R u71 Z331 71),(R (R Z5402 u90 90) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,Z7069,Z1598,Z1598⟩,Z2632,(R Z3974 u78 78)⟩,⟨⟨Z538,(R Z5692 u112 112),Z538,Z538⟩,⟨Z1853,(R Z7449 u28 28),Z1853,Z1853⟩,(R u57 Z2941 57),Z4602⟩,⟨⟨Z780,Z6731,Z780,Z780⟩,⟨(R u46 Z2149 46),(R Z7817 u116 116),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3335,(R (R Z4929 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5215 u86 86) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z6874,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2439,Z3722⟩,⟨⟨(R u71 Z364 71),(R Z5469 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,Z7145,Z1712,Z1712⟩,Z2674,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z584,(R Z5767 u106 106),Z584,Z584⟩,⟨(R u102 Z1963 102),(R Z7559 u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3022 57),(R Z4742 u78 78)⟩,⟨⟨Z869,(R Z6754 u28 28),Z869,Z869⟩,Z2221,Z3386,(R (R Z4948 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5304 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1364 u28 28),Z6939,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u46 Z2469 46),Z3801⟩,⟨⟨(R u65 Z424 65),(R Z5597 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1791,Z7195,Z1791,Z1791⟩,Z2830,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z654,(R Z5787 u106 106),Z654,Z654⟩,⟨(R u71 Z2019 71),(R (R Z7650 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121),(R Z4806 u112 112)⟩,⟨⟨(R u84 Z950 84),(R Z6783 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2249,Z3470,(R (R Z4982 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5017 u78 78) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1064 93),Z6822,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R (R Z2291 u106 106) u112 112),Z3568⟩,⟨⟨(R u71 Z318 71),(R Z5382 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),Z7038,(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,(R (R Z2582 u54 54) u58 58),Z3866⟩,⟨⟨Z499,(R Z5668 u106 106),Z499,Z499⟩,⟨Z1827,Z7303,Z1827,Z1827⟩,Z2877,Z4478⟩,⟨⟨(R u71 Z745 71),Z6715,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2097 57),(R Z7763 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3260 u125 125) u128 128),(R Z4883 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5042 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z6859,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u46 Z2360 46) 62),Z3647⟩,⟨⟨(R u7 Z335 7),(R Z5409 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7078,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2651,Z3990⟩,⟨⟨Z546,Z5702,Z546,Z546⟩,⟨(R Z1868 u116 116),Z7461,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4651 u112 112)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z6738 u28 28),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z2189,(R Z7825 u116 116),Z2189,Z2189⟩,Z3351,(R (R Z4933 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5257 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z6880,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2444,Z3759⟩,⟨⟨(R u71 Z369 71),Z5485,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1741,Z7154,Z1741,Z1741⟩,Z2719,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨Z594,(R (R Z5771 u106 106) u112 112),Z594,Z594⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7601,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u57 Z3032 57),(R Z4747 u78 78)⟩,⟨⟨(R u84 Z906 84),Z6758,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2237,Z3417,(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5346 u90 90) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z6964,Z1373,Z1373⟩,(R u57 Z2512 57),Z3823⟩,⟨⟨Z440,(R (R Z5613 u96 96) u106 106),Z440,Z440⟩,⟨Z1797,Z7201,Z1797,Z1797⟩,Z2852,(R Z4291 u90 90)⟩,⟨⟨(R u46 Z665 46),(R Z5799 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z2030,(R Z7710 u116 116),Z2030,Z2030⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4837 u96 96)⟩,⟨⟨(R u84 Z998 84),Z6787,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2253,Z3501,(R (R Z4988 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5022 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z6840 u28 28),Z1082,Z1082⟩,Z2295,Z3579⟩,⟨⟨(R u71 Z322 71),(R (R Z5390 u90 90) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7046,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3881⟩,⟨⟨Z518,(R Z5673 u112 112),Z518,Z518⟩,⟨Z1834,(R Z7409 u116 116),Z1834,Z1834⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z758,(R Z6721 u28 28),Z758,Z758⟩,⟨(R u121 Z2123 121),Z7772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,(R Z4888 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5048 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z6864,Z1184,Z1184⟩,Z2402,Z3663⟩,⟨⟨(R u7 Z339 7),(R Z5447 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),(R Z7105 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2662 u116 116),(R Z4012 u106 106)⟩,⟨⟨Z551,(R (R Z5754 u106 106) u112 112),Z551,Z551⟩,⟨(R Z1893 u38 38),Z7470,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2961 121),Z4674⟩,⟨⟨(R u1 Z814 1),Z6742,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,(R Z7830 u116 116),Z2198,Z2198⟩,Z3357,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5271 u86 86) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6894,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2450 u112 112),Z3775⟩,⟨⟨(R u1 Z396 1),Z5500,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u102 Z1757 102),(R Z7161 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2767 u118 118) u125 125),(R Z4106 u78 78)⟩,⟨⟨Z598,(R Z5776 u106 106),Z598,Z598⟩,⟨(R u7 Z1993 7),Z7614,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨Z932,(R Z6762 u116 116),Z932,Z932⟩,Z2241,Z3427,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5358 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,(R (R Z6999 u28 28) u116 116),Z1388,Z1388⟩,(R u121 Z2538 121),Z3835⟩,⟨⟨Z456,(R Z5619 u96 96),Z456,Z456⟩,⟨Z1813,Z7262,Z1813,Z1813⟩,Z2858,Z4322⟩,⟨⟨(R u7 Z710 7),(R Z5818 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z2057 102),(R Z7728 u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4859 u106 106)⟩,⟨⟨(R u84 Z1004 84),(R Z6791 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2257,Z3519,(R Z4994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5033 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z6844 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2336,Z3615⟩,⟨⟨(R u71 Z327 71),(R (R Z5398 u90 90) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1579 u29 29),Z7050,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2619,Z3886⟩,⟨⟨Z525,Z5684,Z525,Z525⟩,⟨Z1838,(R Z7432 u116 116),Z1838,Z1838⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4574 u106 106)⟩,⟨⟨Z775,Z6726,Z775,Z775⟩,⟨Z2138,(R Z7810 u116 116),Z2138,Z2138⟩,Z3325,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5055 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1215 84),Z6868,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2413,Z3712⟩,⟨⟨(R u7 Z343 7),(R Z5465 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),(R Z7130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2668,Z4030⟩,⟨⟨Z564,(R Z5758 u106 106),Z564,Z564⟩,⟨(R u102 Z1905 102),(R Z7486 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3018,(R (R Z4734 u78 78) u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z6746 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2212,(R Z7844 u116 116),Z2212,Z2212⟩,Z3380,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5276 u86 86) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1352,(R Z6915 u116 116),Z1352,Z1352⟩,(R u46 Z2458 46),Z3783⟩,⟨⟨(R u65 Z415 65),(R Z5590 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1768,(R Z7172 u116 116),Z1768,Z1768⟩,Z2826,(R Z4254 u90 90)⟩,⟨⟨(R u93 Z641 93),(R Z5780 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u71 Z2010 71),(R Z7625 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3056 121),(R Z4794 u90 90)⟩,⟨⟨(R Z942 u20 20),(R Z6777 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2245,Z3437,(R Z4964 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5373 u90 90) u106 106),Z247,Z247⟩,⟨Z1392,Z7017,Z1392,Z1392⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5636 u96 96) u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1818,Z7274,Z1818,Z1818⟩,Z2863,Z4350⟩,⟨⟨(R u7 Z719 7),(R Z5840 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z2069 102),(R Z7741 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3211,(R Z4864 u106 106)⟩,⟨⟨(R u84 Z1013 84),(R Z6808 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2261,Z3528,(R Z4999 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6815,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2288,Z3563⟩,⟨⟨(R u7 Z314 7),(R (R Z5379 u90 90) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1440 84),Z7030,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2564,Z3862⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5664 u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1824,(R Z7288 u116 116),Z1824,Z1824⟩,Z2874,(R Z4450 u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5852 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u57 Z2086 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3257,Z4873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5039 u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z6856,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u46 Z2351 46) 62),Z3642⟩,⟨⟨(R u71 Z332 71),(R Z5403 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1604 u96 96),(R Z7072 u28 28),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2633,(R Z3976 u78 78)⟩,⟨⟨Z540,Z5697,Z540,Z540⟩,⟨Z1855,(R (R Z7451 u28 28) u116 116),Z1855,Z1855⟩,(R u57 Z2945 57),Z4614⟩,⟨⟨Z783,Z6732,Z783,Z783⟩,⟨Z2151,Z7819,Z2151,Z2151⟩,Z3337,(R (R (R Z4930 u78 78) u86 86) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5237 u86 86) u96 96) u106 106),Z88,Z88⟩,⟨(R u57 Z1245 57),(R Z6876 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2440,Z3754⟩,⟨⟨(R u71 Z366 71),(R Z5470 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1726,(R Z7150 u116 116),Z1726,Z1726⟩,Z2677,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z588,(R (R Z5768 u106 106) u112 112),Z588,Z588⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z7593 u28 28),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u57 Z3029 57),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨Z873,Z6755,Z873,Z873⟩,Z2230,Z3388,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5320 u90 90) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1365 u28 28),Z6942,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2479 u64 64),Z3803⟩,⟨⟨(R u65 Z427 65),(R (R Z5608 u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1793,Z7198,Z1793,Z1793⟩,Z2836,(R Z4278 u90 90)⟩,⟨⟨Z657,(R Z5788 u106 106),Z657,Z657⟩,⟨(R u71 Z2021 71),(R Z7693 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3071,Z4807⟩,⟨⟨(R u84 Z952 84),Z6784,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2250,Z3471,(R (R Z4983 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5018 u78 78) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1067 93),Z6831,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2292 u106 106),Z3570⟩,⟨⟨(R u71 Z319 71),(R (R Z5383 u90 90) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u93 Z1479 93) 94),Z7040,(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,(R (R Z2585 u54 54) u58 58),Z3868⟩,⟨⟨Z503,(R Z5669 u106 106),Z503,Z503⟩,⟨Z1828,(R Z7305 u116 116),Z1828,Z1828⟩,Z2878,(R Z4486 u112 112)⟩,⟨⟨(R u71 Z746 71),Z6716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2099 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3261 u125 125) u128 128),(R Z4884 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5043 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z6861 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 (R u46 Z2364 46) 62),Z3649⟩,⟨⟨(R u7 Z336 7),(R Z5411 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7079,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2656,(R Z3998 u96 96)⟩,⟨⟨Z547,Z5704,Z547,Z547⟩,⟨(R Z1869 u116 116),Z7463,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z2955 121),(R Z4654 u112 112)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6739,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z2190,Z7827,Z2190,Z2190⟩,Z3352,(R (R Z4934 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5268 u86 86) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6881 u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2446,Z3760⟩,⟨⟨(R u71 Z370 71),(R Z5488 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u102 Z1744 102),Z7155,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨Z595,(R (R Z5772 u106 106) u112 112),Z595,Z595⟩,⟨(R u7 Z1984 7),Z7602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57),(R Z4748 u78 78)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6759,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2238,Z3422,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5353 u90 90) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z6966,Z1375,Z1375⟩,(R u57 Z2516 57),Z3829⟩,⟨⟨Z446,(R (R Z5614 u96 96) u106 106),Z446,Z446⟩,⟨Z1799,Z7224,Z1799,Z1799⟩,Z2853,(R Z4294 u90 90)⟩,⟨⟨(R u46 Z667 46),(R Z5800 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z2035,Z7714,Z2035,Z2035⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4839 u106 106)⟩,⟨⟨(R u84 Z999 84),Z6788,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2254,Z3503,(R (R Z4990 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5023 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6841 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u46 Z2296 46),Z3611⟩,⟨⟨(R u71 Z324 71),(R Z5394 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z7047,Z1553,Z1553⟩,(R (R Z2611 u118 118) u122 122),Z3882⟩,⟨⟨Z519,Z5677,Z519,Z519⟩,⟨Z1835,Z7416,Z1835,Z1835⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z770,Z6723,Z770,Z770⟩,⟨(R u121 Z2125 121),Z7791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319,Z4895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5049 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,Z6865,Z1196,Z1196⟩,Z2404,Z3703⟩,⟨⟨(R u7 Z340 7),Z5449,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1678 1),(R Z7116 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2663 u116 116),Z4014⟩,⟨⟨Z553,(R Z5755 u106 106),Z553,Z553⟩,⟨(R Z1894 u38 38),(R Z7472 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2962 121),Z4686⟩,⟨⟨(R u1 Z823 1),Z6743,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2202,(R Z7832 u116 116),Z2202,Z2202⟩,Z3372,(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5272 u86 86) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6897,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2451 u112 112),Z3776⟩,⟨⟨(R u1 Z398 1),Z5507,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u106 106),(R Z7165 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2769 u118 118) u125 125),(R Z4111 u78 78)⟩,⟨⟨(R Z620 u29 29),(R Z5777 u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u7 Z1995 7),(R Z7616 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3047 121),(R (R Z4774 u86 86) u106 106)⟩,⟨⟨(R Z938 u20 20),Z6764,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2242,Z3428,(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5360 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,Z7004,Z1389,Z1389⟩,(R u121 Z2541 121),Z3837⟩,⟨⟨Z459,(R (R Z5625 u96 96) u112 112),Z459,Z459⟩,⟨Z1814,Z7265,Z1814,Z1814⟩,Z2859,(R Z4330 u106 106)⟩,⟨⟨(R u7 Z713 7),Z5829,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z2059 102),Z7729,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4861 u106 106) u112 112)⟩,⟨⟨(R u84 Z1007 84),Z6798,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2258,Z3521,(R (R Z4995 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5035 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2342 u110 110) u125 125),Z3616⟩,⟨⟨(R u71 Z328 71),(R (R Z5399 u90 90) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1592 93),(R Z7051 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2620,Z3895⟩,⟨⟨Z529,(R Z5688 u112 112),Z529,Z529⟩,⟨Z1845,Z7437,Z1845,Z1845⟩,(R (R Z2927 u116 116) u118 118),(R Z4578 u106 106)⟩,⟨⟨Z777,Z6727,Z777,Z777⟩,⟨(R u46 Z2141 46),Z7812,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3326,(R (R Z4922 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5198 u86 86) u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1227 84),Z6869,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2420,Z3715⟩,⟨⟨(R u71 Z361 71),(R (R Z5466 u106 106) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1698 65),(R Z7133 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2669,Z4042⟩,⟨⟨(R Z569 u28 28),(R Z5759 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1951 102),(R Z7488 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3019 57),(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u65 Z847 65),Z6748,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2213,(R Z7849 u116 116),Z2213,Z2213⟩,Z3382,(R (R (R Z4945 u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5289 u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1355,Z6925,Z1355,Z1355⟩,Z2461,Z3786⟩,⟨⟨(R u65 Z418 65),(R (R Z5591 u96 96) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1770,Z7189,Z1770,Z1770⟩,Z2827,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u93 Z644 93),(R Z5782 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u71 Z2012 71),Z7627,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3057 121),(R Z4796 u90 90)⟩,⟨⟨Z943,Z6780,Z943,Z943⟩,Z2246,Z3441,(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,Z7018,Z1393,Z1393⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5637 u96 96) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1819,Z7275,Z1819,Z1819⟩,Z2868,(R Z4422 u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5842 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z2072 102),(R (R Z7746 u28 28) u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3231,(R Z4865 u106 106)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6810,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2262,Z3531,(R Z5000 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17708 ok17708)
