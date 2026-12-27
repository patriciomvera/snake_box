import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053941275965161483) (lf 8781587015776552484896) (lf 90117)) (node (lf 10920940896786177097736) (lf 864790091213045812) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 114912724033677) (lf 1117019159478976584) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211025) (lf 5534689831825006821388) (lf 7584211025) (lf 7584211025))) (node (node (lf 385031) (lf 1053968763756265483) (lf 7674737338654227218470) (lf 385031)) (node (lf 12282405043) (lf 7822284278442500816950) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1117010363385905238) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139))) (node (node (lf 10805764245) (lf 9150503880653881835548) (lf 1071984262045827128) (lf 10805764245)) (node (lf 104466155389082) (lf 9150449853951027707962) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 1103478676869480486) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 693636809745448982) (lf 3473717) (lf 3473717))) (node (node (lf 1297089473536073756) (lf 864785692898099244) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 98531217821735768226848774) (lf 963875880085143616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 7305631303900850290696) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 747682204297248794) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106663500726404) (lf 1080966172666970123) (lf 8191120070829955956772) (lf 106663500726404)) (node (lf 24741897609229) (lf 918833286741590068) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367650955440) (lf 8781316788803793485836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 8191264189316566958122) (lf 1543675923)) (node (lf 1387139475112755220) (lf 1053942375476953142) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631495) (lf 1080983764853358682) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 7969930265536739541004) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 981870487385358364) (lf 8560262135479863541828) (lf 1269787)) (node (lf 35738356228145) (lf 8855392020763685584954) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332689952801) (lf 1103509465611436106) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 7010555464011580047382) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 8486421102795223040044) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1035933474257403968) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 747672308692598792) (lf 8121032777) (lf 8121032777)) (node (lf 3539307) (lf 7969876230037792391194) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221601413) (lf 126450682888203) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 1062946280693907620) (lf 8634040095779488186420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 963886875201421396) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7305604284502109274124) (lf 2040053) (lf 2040053))) (node (node (lf 10182836931262867980292) (lf 8486322014807327686684) (lf 8560181059691454447664) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1117024657037197408) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 6493974571253223391252) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 8781587038866296668234) (lf 18143888236557)) (node (lf 14161584323) (lf 8855491099955487916090) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 5682263782215928414216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440973) (lf 8560145016600784257046) (lf 3440973) (lf 3440973))) (node (node (lf 98967590576260) (lf 1116987273641721900) (lf 98967590576260) (lf 98967590576260)) (node (lf 1663051) (lf 1117004865827602504) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7674638242969750470664) (lf 131407546245291) (lf 131407546245291)) (node (lf 3449251) (lf 7453250305681208459296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 117654187327499) (lf 7969786164642314584102) (lf 1155085)) (node (lf 7583703087) (lf 1080962874132430900) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 1117009263874310228) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905574121688) (lf 6125057699778824273932) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117108525670533) (lf 9150449837458353291292) (lf 1044942872669356088) (lf 117108525670533)) (node (lf 8120705081) (lf 1116992771199860790) (lf 8120705081) (lf 8120705081)) (node (lf 122610379350227) (lf 1103496267042521096) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260711) (lf 7969786154746709934100) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 7822239236948668891180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021381) (lf 918839883542921280) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 7674521149379438624776) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 8781587010278994346006) (lf 3408215) (lf 3408215))) (node (node (lf 3288653833) (lf 8486322028001467220020) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 119853479051336) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7674728314962298044424) (lf 15906480301) (lf 15906480301)) (node (lf 918828887084204043) (lf 7305766425083811184672) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 155659) (lf 981884780365135883) (lf 747687701855387684) (lf 155659)) (node (lf 102815948431523) (lf 9150449850652492824628) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 8043735291414593568844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 6124985642184786214924) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1155209) (lf 1117021358502264843) (lf 792726996664057898) (lf 1155209)) (node (lf 12550856883) (lf 864791190724673590) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 1117010363385938006) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 891789696731381772) (lf 3326211) (lf 3326211))) (node (node (lf 14563942551) (lf 8486457122796149047324) (lf 8781623061066245931070) (lf 14563942551)) (node (lf 35738356244535) (lf 981886979388538938) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 1103496269726875696) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 7231844335302459260950) (lf 3408183) (lf 3408183))) (node (node (lf 1581217) (lf 8855301941074556616748) (lf 1581217) (lf 1581217)) (node (lf 15436669122) (lf 9150548936441364922432) (lf 15436669122) (lf 15436669122)) (node (lf 7584161895) (lf 8560009900915381501960) (lf 7584161895) (lf 7584161895)) (node (lf 3506533) (lf 765696602806763546) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 981890277923356683) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 9150503893848021368884) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1053954470105055308) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7231799293808627335180) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 810733701276532764) (lf 936845484885475376) (lf 10403094675)) (node (lf 1098977826827436180) (lf 918834385984782390) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917878962176198) (lf 8855491117547673960538) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162383) (lf 8781623033578455236620) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1053928081825988636) (lf 7674755370644922777670) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 9150548933142830039098) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510223393) (lf 1103512766159634536) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 7969786155846221561878) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 8634031084182186917932) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 8634112159970596012096) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108036326) (lf 7453232278088559411208) (lf 16108036326) (lf 16108036326)) (node (lf 3408241) (lf 8781541976481743814682) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 112156897542155) (lf 7674737337554715590692) (lf 73735)) (node (lf 3288719403) (lf 981883681524891700) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 981901273442500692) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 8781343810401557757964) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 837755299040804892) (lf 8560226095687728234544) (lf 10537312403)) (node (lf 100617260679318) (lf 8486466144289054965814) (lf 100617260679318) (lf 100617260679318)) (node (lf 12691792317210438565960) (lf 1117021358502264932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635340) (lf 7822230229749414133804) (lf 8781623070961850581072) (lf 1279039888305635340)) (node (lf 15235342531) (lf 954868679756546112) (lf 15235342531) (lf 15235342531)) (node (lf 13134550210374361710628) (lf 666607515399782408) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178833) (lf 7674728322658879438870) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 9150620983040286703660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 116554944118856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 855758700152291336) (lf 131407411765419) (lf 131407411765419)) (node (lf 3219847) (lf 7231916398394055458848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887797121270128132100) (lf 1035947767908483083) (lf 891803990382542886) (lf 9887797121270128132100)) (node (lf 7583834161) (lf 8855491096656953032756) (lf 7583834161) (lf 7583834161)) (node (lf 1531270608053633044) (lf 8855491114249139077204) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16376496348) (lf 7453223273088327909388) (lf 16376496348) (lf 16376496348))) (node (node (lf 1237015) (lf 85768350007324) (lf 972886377069330488) (lf 1237015)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 1103478675124649996) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522857) (lf 936830091722686484) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 8633895976193365557292) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 8855355995265201438784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 6125012661583527231496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 6272613645666841002010) (lf 3277145) (lf 3277145))) (node (node (lf 7046750217) (lf 7084387492795500675124) (lf 7046750217) (lf 7046750217)) (node (lf 1495239061920104460) (lf 1117012562409111624) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929839) (lf 8781532959386884407304) (lf 62129856929839) (lf 62129856929839)) (node (lf 1080958476085461003) (lf 7674728328156437577760) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 548883) (lf 864793387331960843) (lf 7674593222366639472676) (lf 548883)) (node (lf 102266125508770) (lf 981883680853655604) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854107422429315212) (lf 8855392030659290234956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 7010429357724455305228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319049) (lf 7084324429206577840156) (lf 7969786166841337839658) (lf 1319049)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1044912086343680012) (lf 3383707) (lf 3383707))) (node (node (lf 14563844233) (lf 8043744272225569259548) (lf 8560181070686570725444) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 1053944574500208698) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 134704133701688) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 8781370837496880168982) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 981879282807144492) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 8634058116775067467840) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 7231862342004387381256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424615) (lf 7969759136447480545306) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 1035933474257109003) (lf 882795691481956388) (lf 4630618117)) (node (lf 97318390292645) (lf 8486457135990288580660) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 1080976068271964236) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 7969669056758351577100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 7305766433879904206896) (lf 12013723795)) (node (lf 34638441930791) (lf 9150503894947532996662) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917328870719638) (lf 128649974808672) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 6125012668180596998164) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 1053928081826021404) (lf 8191291226307494019142) (lf 120409073868947)) (node (lf 106115624206496) (lf 1035930175722487866) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806307) (lf 6124949611188743929864) (lf 6778806307) (lf 6778806307)) (node (lf 3408201) (lf 891795194289520662) (lf 3408201) (lf 3408201))) (node (node (lf 55528894341157) (lf 9150548925446248644652) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 9150666030031676768320) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227)) (node (lf 3391859) (lf 6125057710773940551712) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 1117004865827602443) (lf 8560289139485441769508) (lf 1122313)) (node (lf 3154468903) (lf 9150566944242804670516) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 116554944217172) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 720652909951582220) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 7527136358968959959068) (lf 882809985133166648) (lf 117110136283283)) (node (lf 3825655861) (lf 981884780768084022) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 9150666053121420951658) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 747678905762365460) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 810742497637990444) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 105559827742784) (lf 1613893) (lf 1613893)) (node (lf 65428391796839) (lf 8559955857719852957704) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342673) (lf 7453376400973216923670) (lf 3342673) (lf 3342673))) (node (node (lf 126456052375714) (lf 7084369478396991160372) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 1117009263874179144) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 936823494652919816) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 864776894657298443) (lf 8781442900588476366880) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13758603405) (lf 128649974775819) (lf 999890383050047526) (lf 13758603405)) (node (lf 16174686381) (lf 7527109351664846848054) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 981902373222563926) (lf 117112149942421) (lf 117112149942421)) (node (lf 1818814) (lf 6494019602851450667020) (lf 1818814) (lf 1818814))) (node (node (lf 10256777044238822162438) (lf 1080949679992668188) (lf 936859778536783928) (lf 10256777044238822162438)) (node (lf 1414164371814563866) (lf 864793387868880954) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 134700241190934) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 8781532965983954173972) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 837764095133827116) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366468) (lf 954868680561950784) (lf 116561924366468) (lf 116561924366468)) (node (lf 127008828350631) (lf 7453178234893030866952) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 7231844337501482516506) (lf 3473755) (lf 3473755))) (node (node (lf 3825508361) (lf 8633913994989921583156) (lf 3825508361) (lf 3825508361)) (node (lf 121510062301387) (lf 131948912312392) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 8560181037701221892104) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 864790088797028363) (lf 8781532972581023940640) (lf 864790088797028363) (lf 864790088797028363))))) (node (node (node (node (lf 1597573) (lf 981886979388424203) (lf 7231889378995314442276) (lf 1597573)) (node (lf 128655344099490) (lf 1053941275965325364) (lf 128655344099490) (lf 128655344099490)) (node (lf 6376005711) (lf 8486466156383682871372) (lf 6376005711) (lf 6376005711)) (node (lf 132506789224625) (lf 7674512144379207122956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1712289) (lf 774704904257503260) (lf 8560172049193664806954) (lf 1712289)) (node (lf 1387139475112869924) (lf 981884780365283382) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748119) (lf 1080983764853325914) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 7969885229540465754124) (lf 3260681) (lf 3260681))) (node (node (lf 118757994446996) (lf 8634040082585348653084) (lf 8191291225207982391364) (lf 118757994446996)) (node (lf 12953575607) (lf 8855355991966666555450) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 1103490773510832196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 7674593214670058078230) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1116987273641525292) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1035933474257371200) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 8191093033839028895752) (lf 8121032805) (lf 8121032805)) (node (lf 3391851) (lf 909811792090693658) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 116553870278663) (lf 972867685371543588) (lf 11074084997)) (node (lf 97318390243469) (lf 8043744285419708792884) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771784) (lf 8855491109851092566092) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 7822239228152575868956) (lf 7674728336952530599984) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 954863183272247350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1080990361923141728) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925))) (node (node (lf 981886983818403986) (lf 8855473069064303984668) (lf 8781623065464292442182) (lf 981886983818403986)) (node (lf 5033730115) (lf 1080966172667314234) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 1044917583901818902) (lf 3195211) (lf 3195211))) (node (node (lf 98967590576290) (lf 94564711661612) (lf 98967590576290) (lf 98967590576290)) (node (lf 99135754527527676485877828) (lf 112156897542216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545428901930) (lf 792708304966385672) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539315) (lf 8560027928508030550048) (lf 3539315) (lf 3539315)))) (node (node (node (lf 106507) (lf 1035944469373550603) (lf 792724797640802342) (lf 106507)) (node (lf 7449468967) (lf 1080962874132398132) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1117009263874277460) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 7674566187574735667212) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12147925125) (lf 864776897073512476) (lf 1044939574134423608) (lf 12147925125)) (node (lf 8120639543) (lf 100062269800502) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224275530) (lf 1103478674856214536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 792714902036152340) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682637) (lf 9150395803058917769260) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505183301) (lf 1116998268757803072) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 6272568599774962565128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 7674755344256643710998) (lf 3473749) (lf 3473749))) (node (node (lf 3825524773) (lf 7896026217641687826484) (lf 3825524773) (lf 3825524773)) (node (lf 128657491853515) (lf 1035945568885194824) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726093) (lf 1071931485487300616) (lf 15906726093) (lf 15906726093)) (node (lf 1116978477548142603) (lf 972865486348288032) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 112711552835717) (lf 126450683117579) (lf 8560145025396877279270) (lf 112711552835717)) (node (lf 3691421747) (lf 8855274924974350483510) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 117654455844950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 925793) (lf 792710503989641228) (lf 925793) (lf 925793))) (node (node (lf 14429642899) (lf 918820092333621276) (lf 1044949469739221048) (lf 14429642899)) (node (lf 105015911211163) (lf 8043645209526441345082) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 1103475378200330276) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 7527136367765052981292) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 8855392024062220468288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044962122311188646) (lf 6125039683181291503624) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3277151) (lf 6125057707475405668378) (lf 3277151) (lf 3277151))) (node (node (lf 7046897713) (lf 7822284277342989189172) (lf 7046897713) (lf 7046897713)) (node (lf 112713566560397) (lf 131948912345160) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943847) (lf 8560226073697495678984) (lf 16040943847) (lf 16040943847)) (node (lf 963869282075574283) (lf 8781541979780278698016) (lf 963869282075574283) (lf 963869282075574283)))))) (node (node (node (node (node (lf 155653) (lf 1080962874132037643) (lf 8781623044573571514400) (lf 155653)) (node (lf 10920940896786848186376) (lf 8486367063997741006900) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 121510062301325) (lf 1080992560946430024) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210993) (lf 5682263784414951669772) (lf 7584210993) (lf 7584210993))) (node (node (lf 385055) (lf 1080990361923141643) (lf 8560226090190170095654) (lf 385055)) (node (lf 12550840499) (lf 7896071254737473241142) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1035945568885309526) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 7969786150348663422988) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 7896161312436369653788) (lf 8560172060188781084734) (lf 10134659209)) (node (lf 102816283967642) (lf 918836583665827898) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 134701314932774) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 7674539171474529533974) (lf 3506485) (lf 3506485))) (node (node (lf 1319069) (lf 864785693166534700) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 8486466149786613104704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 7453205256490795139080) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 7453232287984164061210) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 1116994970222805003) (lf 8560054952304818077732) (lf 1089541)) (node (lf 26941055082509) (lf 8486421107193269551156) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 1085497268139327664) (lf 5903633720499123699724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111379) (lf 7084360458003596869660) (lf 8781623050071129653290) (lf 1812111379)) (node (lf 99517816152213) (lf 1080963973643829302) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 1117012562409193562) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 8191291194421656813580) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 8781623064364780814404) (lf 50031738724379)) (node (lf 35738356228129) (lf 9150539925943575281722) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338081) (lf 1103509466014089296) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 8855355984270085161004) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1053947873035321408) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 7010510420318724866056) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 8560172040397571784730) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 128649974579211) (lf 7453367401470543560740) (lf 11074183301)) (node (lf 1062946280693907596) (lf 8855401024664405458996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 8486466160781729382484) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7453178237092054122508) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 8633895967397272535068) (lf 8781541988576371720240) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 8043744286519220420662) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1080990361923141732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 720657307998093332) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 8781623067663315697738) (lf 15944730714125)) (node (lf 15235326147) (lf 9150639005135377612858) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 5903624711100845686792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 8781505945485701529622) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 1035922479141126188) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 963886874261880904) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900137643) (lf 7969786148149640167432) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473785) (lf 8781415878990712094752) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217805837) (lf 1117010363385823243) (lf 8560081975002093977638) (lf 42334217805837)) (node (lf 62126769446959) (lf 1116991671688265780) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 8634112170965712289876) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 117110136348821) (lf 954848888547246108) (lf 1071964470836232248) (lf 117110136348821)) (node (lf 11511308769138242404404) (lf 1035927976699265078) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122610379350219) (lf 1103509461182251016) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 8781442893991406600212) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489035404) (lf 7896026213243641315372) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 918839883811356736) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 8559964864919107715080) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 8781623039076013375510) (lf 3424599) (lf 3424599))) (node (node (lf 7046832167) (lf 8633895980591412068404) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 1035947767908483144) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218401956012) (lf 7969876220142187741192) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 94564442800139) (lf 7674701306558673305632) (lf 94564442800139) (lf 94564442800139))))) (node (node (node (node (lf 286731) (lf 100062001020939) (lf 7231871364596804927524) (lf 286731)) (node (lf 129204227498147) (lf 918833285130944564) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 954875277631717452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107241) (lf 6272559594774731063308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319053) (lf 1117024657037197319) (lf 7010555475006696325162) (lf 1319053)) (node (lf 12282388643) (lf 8486367065097252634678) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8855473100950141190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 909804095509299212) (lf 3350935) (lf 3350935))) (node (node (lf 14563860617) (lf 8634031075386093895708) (lf 7674737355146901635140) (lf 14563860617)) (node (lf 34638576148527) (lf 102261024423994) (lf 34638576148527) (lf 34638576148527)) (node (lf 995415378645057692) (lf 1103509463866605616) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522871) (lf 7305631311597431685142) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 126458200121538) (lf 981890278326222912) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500755017) (lf 6125057697579801018376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 7010528444612839030810) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 105559559241735) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 1351106279510458380) (lf 7896161325630509187124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750395977) (lf 1080976068271931468) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 7305586270103599759372) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 810733701544968220) (lf 972874282441310256) (lf 12013707411)) (node (lf 134152566636692) (lf 918834386253217846) (lf 134152566636692) (lf 134152566636692)) (node (lf 999917878962176150) (lf 9150639022727563657306) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 1080949679992864796) (lf 8191264204709729747014) (lf 102814874558611)) (node (lf 12953567408) (lf 981886979791339578) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 8560081966206000955414) (lf 3260743) (lf 3260743))) (node (node (lf 6778363941) (lf 8855392013067104190508) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 9150620994035402981440) (lf 57730333745221) (lf 57730333745221)) (node (lf 16644907238) (lf 7674593206973476683784) (lf 16644907238) (lf 16644907238)) (node (lf 3457393) (lf 7674755346455666966554) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 1035940071326973963) (lf 8560181053094384680996) (lf 188423)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 981901273710936148) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 6051252709085342334988) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925139) (lf 8486340029205837201436) (lf 8781587024572645507120) (lf 12147925139)) (node (lf 104465886920854) (lf 8634040096878999814198) (lf 104465886920854) (lf 104465886920854)) (node (lf 136903762043093) (lf 1117024657037197412) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7674566191972782178324) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 7896017206044386557996) (lf 8781650092559614853200) (lf 1279038238836817932)) (node (lf 14161633475) (lf 963875879145504832) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 7231790284410349322248) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 7969876227838769135638) (lf 3211601) (lf 3211601))) (node (node (lf 127005875298467) (lf 8855491092258906521644) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1035944469373550664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 882780298319167496) (lf 129207851638955) (lf 129207851638955)) (node (lf 3416479) (lf 7305703374689027883040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11610988677) (lf 1117012562409111563) (lf 909818389160460326) (lf 11610988677)) (node (lf 11216124835161333678124) (lf 9150639001836842729524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531272257522401300) (lf 9150639019429028773972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16040845503) (lf 747674507715854348) (lf 16040845503) (lf 16040845503))) (node (node (lf 47830836371475) (lf 85768618442780) (lf 999907975236206648) (lf 47830836371475)) (node (lf 32439015923739) (lf 8855491097756464660534) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 134699570102284) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375405) (lf 1044916484390191124) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 9150404810258172526636) (lf 6375612447) (lf 6375612447)) (node (lf 112163408068740) (lf 9150503900445091135552) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 6272586614173472079880) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 6493974574551758274586) (lf 3359067) (lf 3359067))) (node (node (lf 3825606693) (lf 837768491569725492) (lf 3825606693) (lf 3825606693)) (node (lf 1495237412451287052) (lf 6711672904) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 7674737322161552801800) (lf 61030076833871) (lf 61030076833871)) (node (lf 1116987273641295883) (lf 7969876233336327274528) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102259413696523) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 128654404575394) (lf 98962489540660) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707854109071898083468) (lf 9150539935839179931724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1450121) (lf 774704902646890524) (lf 936842186350592042) (lf 1450121)) (node (lf 6863008549520194945170) (lf 918834384642572342) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 119853479100506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761))) (node (node (lf 14563942537) (lf 963856088607408156) (lf 8781541999571487998020) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 1080966172667084858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 134704670638136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440955) (lf 738672806019235862) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 94564443029548) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8855419045659984740416) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 7305649318299359805448) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457383) (lf 8560054946807259938842) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 1080969471201902603) (lf 891802890870915108) (lf 4630683653)) (node (lf 130304007577771) (lf 8634031088580233429044) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292552) (lf 1117004865827799116) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007267) (lf 8781325796003048243212) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 7084369465202851627036) (lf 7674701315354766327856) (lf 14161207443)) (node (lf 34638441930775) (lf 7896161326730020814902) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 131948912345184) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 693635710233821204) (lf 3326223) (lf 3326223))) (node (node (lf 102265051635858) (lf 1080949679992897564) (lf 8560226107782356140102) (lf 102265051635858)) (node (lf 12953452704) (lf 1053944574500405306) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 936831191234314262) (lf 3457353) (lf 3457353))) (node (node (lf 99517413499043) (lf 981879283209945132) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 954875276826345544) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 7231889363602151653384) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 6272631663363885400096) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4899020805) (lf 963886874261880843) (lf 765703199876530214) (lf 4899020805)) (node (lf 4228243499) (lf 98962758172724) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 1035944469373648980) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 7822284264148849655836) (lf 891817184522125368) (lf 10537312389)) (node (lf 66524279136309) (lf 981884781036519478) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221012) (lf 1103458883646619656) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 8560036929110215540756) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 8486313016404165951532) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181763) (lf 1035933474257174592) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 5903633718300100444168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 7674737329858134196246) (lf 3375445) (lf 3375445))) (node (node (lf 15436529831) (lf 819754093060210740) (lf 15436529831) (lf 15436529831)) (node (lf 129207314768067) (lf 981902372551442504) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 972852292208754696) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 85768349646859) (lf 882793492458700832) (lf 85768349646859) (lf 85768349646859)))) (node (node (node (lf 13758734477) (lf 131948912312327) (lf 1044926379994841126) (lf 13758734477)) (node (lf 16174817457) (lf 7822257256844736544822) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 8486484176279750525014) (lf 119311307415701) (lf 119311307415701)) (node (lf 991345) (lf 765688906225369100) (lf 991345) (lf 991345))) (node (node (lf 10256777044239291965446) (lf 1116978477548503068) (lf 1044946171204288568) (lf 10256777044239291965446)) (node (lf 1414162721943142426) (lf 7527136375461634375738) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1103509462121775126) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506477) (lf 7674737328758622568468) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 8855274919476792344620) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 954868680830386240) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7674539163777948139528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7305631313796454940698) (lf 3490139) (lf 3490139))) (node (node (lf 7046897701) (lf 9150422829054728552500) (lf 7046897701) (lf 7046897701)) (node (lf 130306155323595) (lf 136347495694408) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192090855) (lf 7674755336560062316552) (lf 132507192090855) (lf 132507192090855)) (node (lf 98960878764043) (lf 7674737335355692335136) (lf 98960878764043) (lf 98960878764043))))) (node (node (node (node (lf 1335443) (lf 102261292744715) (lf 7305676355290286866468) (lf 1335443)) (node (lf 1417261) (lf 1080962874132201524) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8855401037858544992332) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587536) (lf 7969660049559096819724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1712305) (lf 774704904525938716) (lf 7674737340853250474026) (lf 1712305)) (node (lf 1387139475112869908) (lf 100062001168438) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881991) (lf 1117012562409160794) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 8781541968785162420236) (lf 3326217) (lf 3326217))) (node (node (lf 118757323341960) (lf 8855401011470265925660) (lf 8560226106682844512324) (lf 118757323341960)) (node (lf 12819325111) (lf 9150503897146556252218) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 1103500669115629636) (lf 6510338137) (lf 6510338137)) (node (lf 3162431) (lf 8560036930209727168534) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 7822338316140471222316) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1053947873035288640) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 8560027915313891016712) (lf 7047258185) (lf 7047258185)) (node (lf 3441003) (lf 936833390257569818) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 116553870278667) (lf 999889283538419748) (lf 13221568645)) (node (lf 130304007577765) (lf 963869282746941492) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 9150639015030982262860) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 693631312187310092) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 7896026204447548293148) (lf 7969876242132420296752) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8486457137089800208438) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 1117019159478976608) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 7674539170375017906196) (lf 3277077) (lf 3277077))) (node (node (lf 119859250946194) (lf 9150620974244193681436) (lf 8781650087062056714310) (lf 119859250946194)) (node (lf 5033746499) (lf 1116994970223149114) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7453115184498247565320) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 1071939182068695062) (lf 3293515) (lf 3293515))) (node (node (lf 94569074278532) (lf 1035922479141093420) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754491495030974873608) (lf 1035940071326974024) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1630361895557480490) (lf 7231916385199915925512) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 747685502832132128) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221195) (lf 1080980466318344203) (lf 7231916401692590342182) (lf 221195)) (node (lf 7449600047) (lf 1116991671688233012) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1035944469373681748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905574121688) (lf 7969714092754625363980) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14295408773) (lf 8486367050803601473564) (lf 891820483057057848) (lf 14295408773)) (node (lf 4362543157) (lf 1035927976699232310) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154224275482) (lf 134699301666824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 7010555462912068419604) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 7084369473998944649260) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 7822338327135587500096) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 6493929528659879837704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 8781559988681230073878) (lf 3490133) (lf 3490133))) (node (node (lf 2617548809) (lf 8043600170231632674868) (lf 2617548809) (lf 2617548809)) (node (lf 128657491845314) (lf 1080981565829988424) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726061) (lf 8560145008904202862600) (lf 15906726061) (lf 15906726061)) (node (lf 810742494416699403) (lf 999887084515164192) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 112711552966797) (lf 128649974808587) (lf 7305793449980110340134) (lf 112711552966797)) (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1035945568885276758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 925761) (lf 7010555458514021908492) (lf 925761) (lf 925761))) (node (node (lf 14429905047) (lf 918820092602056732) (lf 1044953867785797688) (lf 14429905047)) (node (lf 102816351084699) (lf 864793389479493690) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 1103478676735262756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375413) (lf 8781587009179482718228) (lf 3375413) (lf 3375413))) (node (node (lf 1297071879269629980) (lf 7822284272944942678060) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166769830) (lf 6493974564656153624584) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3318163) (lf 6272631660065350516762) (lf 3318163) (lf 3318163))) (node (node (lf 7046832137) (lf 7896071253637961613364) (lf 7046832137) (lf 7046832137)) (node (lf 121509793849485) (lf 136347495727176) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436268774) (lf 8781587002582412951560) (lf 131957436268774) (lf 131957436268774)) (node (lf 981883680853491723) (lf 7674755349754201849888) (lf 981883680853491723) (lf 981883680853491723)))))) (node (node (node (node (node (lf 286725) (lf 1116991671687872523) (lf 6272640672762163413028) (lf 286725)) (node (lf 1400875) (lf 8633941016587685855284) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1117021358502264904) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 5903624713299868942348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 1117019159478976523) (lf 8560262118987189125158) (lf 647215)) (node (lf 12148170915) (lf 8043645207327418089526) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1053959967663226966) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 8781442889593360089100) (lf 3285391) (lf 3285391))) (node (node (lf 14563860629) (lf 954848889352650780) (lf 7674737351848366751806) (lf 14563860629)) (node (lf 855786745484361882) (lf 954865381221662778) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 1103509463195516966) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 6125039690877872898070) (lf 3522869) (lf 3522869))) (node (node (lf 12953329821) (lf 8486367059599694495788) (lf 12953329821) (lf 12953329821)) (node (lf 127008023044291) (lf 8634040102376557953088) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 7674566185375712411656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 7674593216869081333786) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 954868679756480523) (lf 792723698129174564) (lf 872488965)) (node (lf 11068262641749675245580) (lf 8633995059783214399540) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 112156897706060) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 6493929530858903093260) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 810733699665920028) (lf 882802288551723056) (lf 1812127763)) (node (lf 134152566751396) (lf 1116992771199664182) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 8634112174264247173210) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 8781587004781436207116) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 85768618639388) (lf 8560289157077627813956) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 8043744288718243676218) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510288977) (lf 1103509466550960216) (lf 6510288977) (lf 6510288977)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 954857685445673004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1080969471202197568) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549880550) (lf 7231871349203642138632) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309935) (lf 7453376403172240179226) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 131948912115723) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9150548929844295155764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 8855401042256591503444) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 7674539165976971395084) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645083369476) (lf 8855256896282189807644) (lf 8191264192615101841456) (lf 10182981059645083369476)) (node (lf 104465887019174) (lf 963870382258569270) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526426865737) (lf 1117019159478976612) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 7084360466799689891884) (lf 8191327260602071187536) (lf 18143888187405)) (node (lf 13624729795) (lf 9150666026733141884986) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 6051198663690790535176) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490125) (lf 7305793441184017317910) (lf 3490125) (lf 3490125))) (node (node (lf 3691372583) (lf 1080958476085919788) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 981901273039798344) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8191147077034557440008) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539321) (lf 792721499105919008) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9887652997285959254020) (lf 119853210615819) (lf 855775192826708006) (lf 9887652997285959254020)) (node (lf 4362477613) (lf 8634112153373526245428) (lf 4362477613) (lf 4362477613)) (node (lf 1531272257522516036) (lf 8855473099850629562452) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 738667308461096972) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283269) (lf 963856087936204828) (lf 909835981346619448) (lf 117110136283269)) (node (lf 1531963) (lf 1080963973644058678) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1103463281961631756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408169) (lf 882786895388934164) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 819749696624312364) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 8486421113790339317824) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 5903651732698609958920) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473751) (lf 6051252716781923729434) (lf 3473751) (lf 3473751))) (node (node (lf 3825524745) (lf 8855256909476329340980) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 1053962166686400584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999)) (node (lf 94564711235595) (lf 7969849211738563002400) (lf 94564711235595) (lf 94564711235595))))) (node (node (node (node (lf 548875) (lf 100062269456395) (lf 7305658340891777351716) (lf 548875)) (node (lf 129205167038635) (lf 954862082686779444) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 8486457149184428113996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107217) (lf 6493920523659648335884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1450125) (lf 1117024657037197323) (lf 7305703380186586021930) (lf 1450125)) (node (lf 12282388627) (lf 8633941017687197483062) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9150621006130030886998) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 936825693676175372) (lf 3482023) (lf 3482023))) (node (node (lf 10805747849) (lf 8855392004271011168284) (lf 7969885260326791331908) (lf 10805747849)) (node (lf 34638576148511) (lf 102261292859450) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 134703328297016) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 7674566193072293806102) (lf 3178809) (lf 3178809))) (node (node (lf 2617548835) (lf 918828887084433452) (lf 2617548835) (lf 2617548835)) (node (lf 15436792007) (lf 981890278594658368) (lf 15436792007) (lf 15436792007)) (node (lf 8121032807) (lf 6493992579054663139336) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 7231889373497756303386) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 105559559241739) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 1351104630041640972) (lf 954862083492184116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 1117004865827766348) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 8486313007608072929308) (lf 1044931877552980016) (lf 14161191059)) (node (lf 1499191) (lf 8633995060882726027318) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 9150666044325327929434) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 8781325800401094754324) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 1116978477548699676) (lf 8781560015069509140550) (lf 120407060603027)) (node (lf 12953567392) (lf 9150566947541339553850) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8781442895090918227990) (lf 3293511) (lf 3293511))) (node (node (lf 3557072901) (lf 9150539918246993887276) (lf 3557072901) (lf 3557072901)) (node (lf 48933166948361) (lf 8855491103254022799424) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549880550) (lf 7969741112153366380552) (lf 136355549880550) (lf 136355549880550)) (node (lf 3482023) (lf 7969930273233320935450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1053954470104891403) (lf 8560226089090658467876) (lf 319495)) (node (lf 4228259887) (lf 8634058110177997701172) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8855419056655101018196) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 6125039685380314759180) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 9150422815860589019164) (lf 8560262124484747264048) (lf 14295408787)) (node (lf 855784546461073558) (lf 8855401025763917086774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 9150639029324633423974) (lf 14564384981) (lf 14564384981)) (node (lf 3326235) (lf 6493992585651732906004) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 8043591158634331406380) (lf 8560289168072744091736) (lf 88521223397525)) (node (lf 15235375299) (lf 981890277923422272) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 7305577260705321746440) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244369) (lf 8560172038198548529174) (lf 3244369) (lf 3244369))) (node (node (lf 12215181474) (lf 9150638997438796218412) (lf 12215181474) (lf 12215181474)) (node (lf 120410282221763) (lf 1053958868151468104) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690250) (lf 891787497708126216) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3383707) (lf 7674638256163890004000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13758472325) (lf 6711672843) (lf 936839987327336486) (lf 13758472325)) (node (lf 12953460909) (lf 9150666023434607001652) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 9150666041026793046100) (lf 119311307530437) (lf 119311307530437)) (node (lf 1949918) (lf 7453232280287582666764) (lf 1949918) (lf 1949918))) (node (node (lf 10256632915856606773254) (lf 1035913683047874588) (lf 1044943972181000248) (lf 10256632915856606773254)) (node (lf 1414164371814629418) (lf 9150639002936354357302) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 134700106973204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 7305793440084505690132) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 7084387488397454164012) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 7896161332227578953792) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526599) (lf 6493947543058389352456) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 720660606532976666) (lf 3391835) (lf 3391835))) (node (node (lf 3288637449) (lf 7896044232040197341236) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920055308) (lf 126450683084872) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 7969885227341442498568) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 819754091852234763) (lf 8191237162221244547104) (lf 819754091852234763) (lf 819754091852234763))))) (node (node (node (node (lf 1204357) (lf 954865381221548043) (lf 8781397866791225835556) (lf 1204357)) (node (lf 128655344107691) (lf 98962757976116) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436465227) (lf 8043744298613848326220) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 7305577262904345001996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1712265) (lf 7527046286976412385308) (lf 1044928579018096682) (lf 1712265)) (node (lf 1482805) (lf 954863182198407222) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1035947767908532314) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 8560172032700990390284) (lf 3211529) (lf 3211529))) (node (node (lf 87970997764232) (lf 963856088875843612) (lf 8560199085085080240196) (lf 87970997764232)) (node (lf 106115691405495) (lf 1116994970222919738) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070935) (lf 134705073340472) (lf 14967070935) (lf 14967070935)) (node (lf 3473723) (lf 7231862349700968775702) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1053936877918814252) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 9150566950839874437184) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 7453223270889304653832) (lf 7584161893) (lf 7584161893)) (node (lf 3539303) (lf 7453277323980437848090) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9463472261) (lf 1116998268757737483) (lf 909817289648832548) (lf 9463472261)) (node (lf 95119232770189) (lf 8855392017465150701620) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220488) (lf 8855473095452583051340) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 819740898920677404) (lf 7969849220534656024624) (lf 12013756563)) (node (lf 31339772698647) (lf 8043735279319965663286) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 136347495727200) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 119857237680274) (lf 1116978477548732444) (lf 8781587036667273412678) (lf 119857237680274)) (node (lf 1597507) (lf 1080966172667281466) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 630578718380752904) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 972859988790149142) (lf 3490121) (lf 3490121))) (node (node (lf 99517413499013) (lf 8486484153190006341676) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 981896874993221704) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 7453250292487068925960) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473779) (lf 738678303577374752) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1188989884648439812) (lf 981901273039798283) (lf 7231889380094826070054) (lf 1188989884648439812)) (node (lf 7449468971) (lf 1035926877187604532) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1053958868151566420) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 7231844329804901122060) (lf 8121032793) (lf 8121032793))) (node (node (lf 12147990677) (lf 7896071240443822080028) (lf 936853181466918968) (lf 12147990677)) (node (lf 4362543159) (lf 8855419040162426601526) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 6494019607249497178132) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 8633886968994110799916) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505150531) (lf 1053947873035092032) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 6051207670890045292552) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 7969885235038023893014) (lf 3391829) (lf 3391829))) (node (node (lf 126456052375714) (lf 7527091336166825705524) (lf 126456052375714) (lf 126456052375714)) (node (lf 119860459299010) (lf 117654187327560) (lf 119860459299010) (lf 119860459299010)) (node (lf 1071985919098699946) (lf 999873890375630856) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1035913683047514123) (lf 891800691847659552) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 95118293049477) (lf 131948912312331) (lf 1071947978161717286) (lf 95118293049477)) (node (lf 131954281685164) (lf 837769592691966006) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510330671253) (lf 8855419057754612645974) (lf 121510330671253) (lf 121510330671253)) (node (lf 991329) (lf 7453250294686092181516) (lf 991329) (lf 991329))) (node (node (lf 84023517546408279781031942) (lf 7822338307344378200092) (lf 972891874627551288) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 1103509462390210586) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 8486457142587358347328) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071984270166999238) (lf 8559982879317617229832) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539291) (lf 7674566195271317061658) (lf 3539291) (lf 3539291))) (node (node (lf 7046733833) (lf 864790089333997620) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 126450683117640) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194347) (lf 7969930263337716285448) (lf 16175194347) (lf 16175194347)) (node (lf 918833285130780683) (lf 7969885240535582031904) (lf 918833285130780683) (lf 918833285130780683))))) (node (node (node (node (lf 1597587) (lf 1035930175722176523) (lf 7453250307880231714852) (lf 1597587)) (node (lf 26941055131685) (lf 1116991671688036404) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9150548943038434689100) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587504) (lf 8191020978444014092300) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 936845490254872712) (lf 8486276978811053899804) (lf 8781541985277836836906) (lf 936845490254872712)) (node (lf 11363446580124630417428) (lf 100062269603894) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 1035947767908565082) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 118757994446984) (lf 9150548916650155622428) (lf 8781587035567761784900) (lf 118757994446984)) (node (lf 105565935583414) (lf 954865382027067450) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690018337) (lf 1103509465208782916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 6494019608349008805910) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 918828888426643500) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1080969471202164800) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098345) (lf 6272640657369000624136) (lf 8121098345) (lf 8121098345)) (node (lf 3457387) (lf 999883785980280858) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 119852807815179) (lf 1044925280483213348) (lf 10000375941)) (node (lf 130303739076749) (lf 963869283015376948) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839692) (lf 9150666036628746534988) (lf 16107839692) (lf 16107839692)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 819740900531290140) (lf 7674737344151785357360) (lf 29139004465171)) (node (lf 105015642841255) (lf 8634031089679745056822) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1080992560946430048) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 6051252713483388846100) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8855491083462813499420) (lf 7969930299621600002122) (lf 1286173)) (node (lf 13356277955) (lf 8855473085556978401338) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7674476113383164837896) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 7674701301061115166742) (lf 3342667) (lf 3342667))) (node (node (lf 98967120789636) (lf 1053936877919010860) (lf 98967120789636) (lf 98967120789636)) (node (lf 99135754527523827993837576) (lf 1053954470104891464) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13355938164155175485482) (lf 7305703361494888349704) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 8560036935707285307424) (lf 3375481) (lf 3375481)))) (node (node (node (lf 352267) (lf 1117009263874179083) (lf 7305703377987562766374) (lf 352267)) (node (lf 1450033) (lf 1035926877187637300) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1053958868151599188) (lf 1744981) (lf 1744981)) (node (lf 16712106216) (lf 8191075021639542636556) (lf 16712106216) (lf 16712106216))) (node (node (lf 14295670933) (lf 8633941003393546321948) (lf 909834881834975288) (lf 14295670933)) (node (lf 66524816023605) (lf 1053942375477149750) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224209946) (lf 1103489669972656136) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 7305703368091958116372) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489084564) (lf 819749695013699628) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 7896125303430559924288) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 7231799291609604079624) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539285) (lf 7969930271034297679894) (lf 3539285) (lf 3539285))) (node (node (lf 7046750245) (lf 819754094670823476) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 1117010363385823304) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7305793433487435923464) (lf 16175177933) (lf 16175177933)) (node (lf 837764092583575563) (lf 1044923081459957792) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 918828892453707908) (lf 131948912345099) (lf 7453367402570055188518) (lf 918828892453707908)) (node (lf 3557187603) (lf 864791188845625398) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1053959967663194198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 794689) (lf 7305703363693911605260) (lf 794689) (lf 794689))) (node (node (lf 118209782145171) (lf 8486421093999130017820) (lf 1071975465952673848) (lf 118209782145171)) (node (lf 104466155454634) (lf 864793389747929146) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 134701180715044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 8781623037976501747732) (lf 3391797) (lf 3391797))) (node (node (lf 1297089471455674396) (lf 7896071249239915102252) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 98531217785703672605851654) (lf 8043744292016778559552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 720650710928326664) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342687) (lf 738675005042491418) (lf 3342687) (lf 3342687))) (node (node (lf 7046897673) (lf 8043645206227906461748) (lf 7046897673) (lf 7046897673)) (node (lf 121510062301381) (lf 1053968763756265544) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385)) (node (lf 98962489376779) (lf 7969930276531855818784) (lf 98962489376779) (lf 98962489376779)))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 6494001601647080685604) (lf 548869)) (node (lf 58827831877675) (lf 8855301945472603127860) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1117024657037197384) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593105864873558022) (lf 1080992560946429963) (lf 8560289140584953397286) (lf 9961593105864873558022)) (node (lf 12148170899) (lf 864791190456238134) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1080981565830103126) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 882782497342423052) (lf 3318163) (lf 3318163))) (node (node (lf 10805764233) (lf 954848889621086236) (lf 7969885257028256448574) (lf 10805764233)) (node (lf 1564735) (lf 963872580610621498) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1103489672657010736) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 8633941012189639344172) (lf 12953329821) (lf 12953329821)) (node (lf 14362927298) (lf 8855401031261475225664) (lf 14362927298) (lf 14362927298)) (node (lf 7047274597) (lf 8191075019440519381000) (lf 7047274597) (lf 7047274597)) (node (lf 3457381) (lf 6494019610548032061466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 963875879145439243) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 1351106279510458404) (lf 8855355988668131672116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1035940071327137868) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 675616913677795340) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 7822230220953321111580) (lf 891809487940681776) (lf 10134659219)) (node (lf 134152566751380) (lf 7822338321638029361206) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976533143) (lf 9150621008329054142554) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 8560262104693537964044) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1035913683048071196) (lf 8781695121958818873412) (lf 85232590831888008332066826)) (node (lf 35737953509409) (lf 963872581281824826) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332287299617) (lf 1103509466953613406) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 7674638250666331865110) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 954857685714108460) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1116998268758032448) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355549880550) (lf 7305658325498614562824) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342703) (lf 7674737332057157451802) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 112156629106699) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 1062946280693858444) (lf 981883681256456244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 9150548947436481200212) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 7969687071156861091852) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645553156100) (lf 9150404801462079504412) (lf 7969930285327948841008) (lf 10182981059645553156100)) (node (lf 104465887019158) (lf 963870382527004726) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526963769417) (lf 1080992560946430052) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7231844334202947633172) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 7527082324569524437036) (lf 8560262142076933308496) (lf 1279039888305635348)) (node (lf 14161600707) (lf 918839882200711232) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 6493920521460625080328) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539277) (lf 7453367393773962166294) (lf 3539277) (lf 3539277))) (node (node (lf 6912663591) (lf 1116987273641754668) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 116554675683400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 8560081958509419560968) (lf 131407411962027) (lf 131407411962027)) (node (lf 3187075) (lf 7010555469509138186272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887797112474035109892) (lf 119853479051275) (lf 882796790993584166) (lf 9887797112474035109892)) (node (lf 7583703085) (lf 9150620987438333214772) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522515988) (lf 9150621005030519259220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 7305649320498383061004) (lf 1941725) (lf 1941725))) (node (node (lf 7822230220957683957892) (lf 981870486714122268) (lf 936857579513495608) (lf 7822230220957683957892)) (node (lf 34638576115739) (lf 1116992771199893558) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 1103472078054785036) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457321) (lf 891794094777892884) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 819749696892747820) (lf 2214846487) (lf 2214846487)) (node (lf 116561924366530) (lf 8633995066380284166208) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407277777095) (lf 6051225685288554807304) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490135) (lf 6125039693076896153626) (lf 3490135) (lf 3490135))) (node (node (lf 7046897703) (lf 9150404814656219037748) (lf 7046897703) (lf 7046897703)) (node (lf 1495239061920104516) (lf 1080983764853276744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929871) (lf 8560172030501967134728) (lf 62129856929871) (lf 62129856929871)) (node (lf 1053936877918584843) (lf 7305793446681575456800) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 286739) (lf 1116992771199516683) (lf 7453232293481722200100) (lf 286739)) (node (lf 129205167022243) (lf 963869282075738164) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 8634031101774372962380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 666609714423037964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1712269) (lf 6641602571436743295004) (lf 7453277332776530870314) (lf 1712269)) (node (lf 12550824099) (lf 8855301946572114755638) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8855491115348650704982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 999876089398886412) (lf 3547567) (lf 3547567))) (node (node (lf 14563942549) (lf 9150539909450900865052) (lf 8191246189211708604484) (lf 14563942549)) (node (lf 96111964126363120197550110) (lf 1035930175722291258) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 134703462531128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 7969714098252183502870) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 954857684640268332) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 8486484164185122619456) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274569) (lf 738665109437841416) (lf 7047274569) (lf 7047274569)) (node (lf 3408231) (lf 7453250302382673575962) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 105559827677195) (lf 855774093315080228) (lf 2483134469)) (node (lf 1351106279510409228) (lf 954862083760619572) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 1035940071327170636) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 8633886960198017777692) (lf 7231979457584931782704) (lf 10403111059)) (node (lf 31339772796951) (lf 8855355989767643299894) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917878962077846) (lf 126450683117664) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260687) (lf 6051225691885624573972) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 1035913683048103964) (lf 7969930297422576746566) (lf 120409073885339)) (node (lf 106115624206496) (lf 102261293056058) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 5903588682303826657288) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 882787994900561942) (lf 3342663) (lf 3342663))) (node (node (lf 6778429477) (lf 963864884700430380) (lf 6778429477) (lf 6778429477)) (node (lf 57729259970569) (lf 9150639008433912496192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644964585) (lf 8191102041038283653128) (lf 16644964585) (lf 16644964585)) (node (lf 3359091) (lf 8560226083593100328986) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1080976068271767563) (lf 8560262117887677497380) (lf 581639)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 6493974566855176880140) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 864776895194464284) (lf 8781623053369664536624) (lf 117108525670547)) (node (lf 35737953558581) (lf 9150548930943806783542) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 9150666050922397696102) (lf 16711885015) (lf 16711885015)) (node (lf 3375389) (lf 738671706507608084) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 810742497369554988) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 105559559307328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 8781532967083465801750) (lf 3293521) (lf 3293521))) (node (node (lf 15436406946) (lf 9150666019036560490540) (lf 15436406946) (lf 15436406946)) (node (lf 129206375243971) (lf 1080980466318344264) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 909801896486043656) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 810733698323546123) (lf 7969786161343779700768) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11611119757) (lf 126450683084811) (lf 972868784883171366) (lf 11611119757)) (node (lf 132504104607917) (lf 837769591081353270) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330785989) (lf 981902372954128470) (lf 121510330785989) (lf 121510330785989)) (node (lf 1949886) (lf 8560036924712169029644) (lf 1949886) (lf 1949886))) (node (node (lf 10256777031044682629126) (lf 1053928081825792028) (lf 1071965570347876408) (lf 10256777031044682629126)) (node (lf 1414164371814629402) (lf 9150666024534118629430) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 1103509461987557396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 7674728321559367811092) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 837764093523214380) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 8043735284817523802176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 693629113164054536) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 7010483408616565243930) (lf 3440987) (lf 3440987))) (node (node (lf 7046832165) (lf 837768493180338228) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082885) (lf 128649974775880) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 8191246156226359771144) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 837768490630152203) (lf 8560172043696106668064) (lf 837768490630152203) (lf 837768490630152203))))) (node (node (node (node (lf 1335429) (lf 963872580610506763) (lf 765702100364902436) (lf 1335429)) (node (lf 1053944578930204834) (lf 1035926877187407924) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465223) (lf 963882476886474828) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 7453151215494289850380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1450145) (lf 7822194192156302082076) (lf 7674728333653995716650) (lf 1450145)) (node (lf 31339638579221) (lf 963870381587365942) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1053962166686449754) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 7674737324360576057356) (lf 3227913) (lf 3227913))) (node (node (lf 972865490509791368) (lf 8486466129995403804700) (lf 7969930296323065118788) (lf 972865490509791368)) (node (lf 12953575611) (lf 918836585008037946) (lf 12953575611) (lf 12953575611)) (node (lf 14967062742) (lf 134705744511032) (lf 14967062742) (lf 14967062742)) (node (lf 3506491) (lf 747680005273993238) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1080958476085690412) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 105559827939392) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7674584199774221926408) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359083) (lf 891797393312776218) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 112155286896647) (lf 936838887815708708) (lf 10000343173)) (node (lf 130303739125925) (lf 9150539922645040398388) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771788) (lf 9150621000632472748108) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 7527091322972686172188) (lf 7305793455477668479024) (lf 14161240211)) (node (lf 34638307581975) (lf 954863183003811894) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1053968763756265568) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157))) (node (node (lf 119859250954395) (lf 8634112140179386712092) (lf 8560262136579375169606) (lf 119859250954395)) (node (lf 4765294659) (lf 1116994970223116346) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7231754255613330292744) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 999881586957025302) (lf 3162443) (lf 3162443))) (node (node (lf 810742502000967812) (lf 9150566939844758159404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 112156629106760) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098538) (lf 7674611221371986198536) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 7305649331493499338784) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122437) (lf 116554675683339) (lf 7674611237864660615206) (lf 1122437)) (node (lf 4228243495) (lf 1053941275965521972) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1080980466318442580) (lf 14698569923) (lf 14698569923)) (node (lf 8120901689) (lf 7305631306099873546252) (lf 8120901689) (lf 8120901689))) (node (node (lf 14295474325) (lf 864776896805077020) (lf 972881979022753848) (lf 14295474325)) (node (lf 66524816023607) (lf 9150566945342316298294) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 1103473177297993736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8781415872393642328084) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230797) (lf 8855247897879028072492) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 1080969471201968192) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 8781541974282720559126) (lf 3424597) (lf 3424597))) (node (node (lf 3288653861) (lf 7822239241346715402292) (lf 3288653861) (lf 3288653861)) (node (lf 128656552321218) (lf 117654455763016) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175177963) (lf 1044909887320424456) (lf 16175177963) (lf 16175177963)) (node (lf 1080949679992307723) (lf 936836688792453152) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 112710479093893) (lf 136347495694347) (lf 7674701309857208188966) (lf 112710479093893)) (node (lf 1466419) (lf 837769592960401462) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 9150566962934502342742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991297) (lf 8781415867995595816972) (lf 991297) (lf 991297))) (node (node (lf 12282159251) (lf 7896125283639350624284) (lf 999913472794427448) (lf 12282159251)) (node (lf 105015911276699) (lf 7896071256936496496698) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 134700912279584) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178801) (lf 8781541973183208931348) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 864785691287486508) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8634031095177303195712) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166999206) (lf 6051252706886319079432) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162463) (lf 7969714100451206758426) (lf 3162463) (lf 3162463))) (node (node (lf 3825606665) (lf 7527136372163099492404) (lf 3825606665) (lf 3825606665)) (node (lf 130305886871749) (lf 128649974808648) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 8191291192222633558024) (lf 16175194343) (lf 16175194343)) (node (lf 954862082686615563) (lf 8560181050895361425440) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 1597603) (lf 1053944574500093963) (lf 7674611236765148987428) (lf 1597603)) (node (lf 26941055131661) (lf 918833286473154612) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 981896875395989580) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 8559955859918876213260) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 8633850931400998748188) (lf 7674755355251759988778) (lf 1204243)) (node (lf 1387137825643986964) (lf 1035927976699035702) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 1053962166686482522) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 8560199054298754662412) (lf 3195149) (lf 3195149))) (node (node (lf 118757994430600) (lf 981870487116922908) (lf 8191327254005001420868) (lf 118757994430600)) (node (lf 1581121) (lf 954865382295502906) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 1103509465343000646) (lf 6510338129) (lf 6510338129)) (node (lf 3309887) (lf 8781415873493153955862) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 918828888695078956) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1116998268757999680) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 6494001586253917896712) (lf 7584161865) (lf 7584161865)) (node (lf 3506539) (lf 1044919782925074458) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074117765) (lf 6443040779) (lf 1071946878650089508) (lf 11074117765)) (node (lf 792728653582860428) (lf 8486466143189543338036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 963886874932985940) (lf 1728595) (lf 1728595)) (node (lf 134155586912434) (lf 7231817308207136849932) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 46732801187861) (lf 819740900799725596) (lf 7969885249331675054128) (lf 46732801187861)) (node (lf 105015642841239) (lf 8855392018564662329398) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 1117021358502264928) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 9150638988642703196188) (lf 8191291228506517274698) (lf 18143888236565)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 1053968771877191842) (lf 8559919828922833928200) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375437) (lf 7969849206241004863510) (lf 3375437) (lf 3375437))) (node (node (lf 810742502000967812) (lf 1080958476085887020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 1080976068271767624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407546245323) (lf 7453277314084833198088) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408249) (lf 6494019613846566944800) (lf 3408249) (lf 3408249)))) (node (node (node (lf 614411) (lf 981902372551442443) (lf 7453277330577507614758) (lf 614411)) (node (lf 4362477615) (lf 1053941275965554740) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 1080980466318475348) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712106200) (lf 8781370831999322030092) (lf 16712106200) (lf 16712106200))) (node (node (lf 99516339626117) (lf 8855301932278463594524) (lf 936856480001851448) (lf 99516339626117)) (node (lf 8120639541) (lf 1080963973644025910) (lf 8120639541) (lf 8120639541)) (node (lf 1558295504352788506) (lf 1103490769484300296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 7674638249566820237332) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084556) (lf 7527091331768779194412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150469) (lf 8043699256020504772672) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118569510) (lf 7305586267904576503816) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359063) (lf 8191291199919214952470) (lf 3359063) (lf 3359063))) (node (node (lf 3825606695) (lf 819754094939258932) (lf 3825606695) (lf 3825606695)) (node (lf 44535388921925) (lf 119853210615880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 7453367386077380771848) (lf 16175177901) (lf 16175177901)) (node (lf 864785690750451723) (lf 7231979448788838760480) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 385035) (lf 136347495727115) (lf 7674728331454972461094) (lf 385035)) (node (lf 3959873587) (lf 7527136373262611120182) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1080981565830070358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 7453277316283856453644) (lf 3162371) (lf 3162371))) (node (node (lf 117659959222418) (lf 8633995046589074866204) (lf 1044957166320730168) (lf 117659959222418)) (node (lf 104466155454618) (lf 8486367067296275890234) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853205) (lf 1103509463061299236) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 6125012669280108625942) (lf 3424565) (lf 3424565))) (node (node (lf 1297089473536073758) (lf 8043645201829859950636) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 98531217821732469624815622) (lf 963875879816708160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7231844327605877866504) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 7453223280784909303834) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786848202788) (lf 864790090944610356) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 130306155323589) (lf 1080990361923141704) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 8560289124092278980616) (lf 62129856913489) (lf 62129856913489)) (node (lf 98962757812235) (lf 8191291205416773091360) (lf 98962757812235) (lf 98962757812235)))))))
set_option maxRecDepth 524288 in
private def p39190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1e38386fa8f83016492e47bb883a48723dcc0d922e91ede20f92148f6715fc8c740ed82ce03b23d6c16724951e9e20b92528f4b016492a47a38766462a02ac04900a9049602d812480d30164034412780b6049a094c05b02510dfe027837e86fb013c1be406580b201921e4c05f07910dee027837a8707013c1c14381809e0e020e4c04d039103d602580f481df012c07740f1809603c2079c04b01e50f1e02f83c680cf016403343cb80be0f2a3c8c7c10f651e163e087908ec71f043b1477f8f821e12376c7cb0dd91ae63dd86b88e6f1f1c924467f8f8e19fa391c7c70e6d1c6639187188e0b1c8c38246f58e461bd2374c7230dd11b5639186d48ee71dfc3b947678efe1d9a3adc77f0eb51d163bf87448e6b1dfc39a46d38efe1b4a3cec7ad0f391e4e3d687928e871eb43a147338f5a1cca3c3c7ad0f0d1a263e686888f2f1f343cb478d8f9a1e32390c7210f4d1df6390877c8ea31c843a8477b8ef61e923bcc7a30ef11da63d187688dbb1e8c36e46818f921a02318c7b90c611ed63db86308f5f1ed431846898f5e18c2009c68900251a0e34180128d031a04009467f8cfe004a937c2e902de094c187520b814a012c90551d78a0e475a154c645055111e6321847888ff190c23f447b8c8611ea23bc64308ed11f6321847c854f191415342ab8c8a0aaa152c64505491976320865ca30319148c0526d868a0e1a935c53b004149a62ec8668a4cf08b4932c7010de31eb4378523f82de013415b923e8e3f1dec38f526383be07946df473d8e421cf2930c059044600bc03240ed814203b292fc0a900411abe0c981ba810f1abc043525da43e01a235dc7a30d75496e046809702c549663928692a43b012402f921d24a11b263648726a4af156491dc7b10f1d483691d817e8e731f2439c47298092495a356c087241a03ba354c0870d521ab43e387bb0d261ca492bc055000e0dea92ac02500d1494620a804906764942929c04924a30e741be524f8e9210d2926c08f048d1ace3598086a497012407752498d52021a3d8c7cb0f6218c2923c67d02f91c763d1871ca3ef021c8fb817e8d971b0436552078026021c9038680a48b06f4921c19504851cbe390872ea3cf479c916521fa43e021a355c6ab010d490634b86a0a47f0294076523d888a143c26d47118f961c4291dc6c10db548e63a887210d4d1a2e3458750a46f1c04373c7ad0dcd48d62588109095148ce080832c8edb1f2c3b646b18d62021a3aac7cb0ea948c613d829aa45f09ec177522d84f60a6235bc6b70f921a52915c123244b09ec91246df8f761b7a914c6db0d2f1eec34b52278096021c90680f4a44b0a648e982ee8e1f1f34387469f8f921a7a911c5470f3318c43cc8780a443021c033921f8d521f1c34e521d8e5e1a2e043868b0d65486e3568086a433021c1be86ad242f1eec39452158676122c1c1468580961a1237cc6f9010d484e0528684a423012c076520fa41a021a342c685010d1b063dd86c0a41b1b043dd86ac8d0b1a1435746f98d621a1e13586870df11af63e386bc8d87061419946858d0a1b0c076520b82da03b2364c7c90d9148260ca82188e4b1f1c39252078f921aaa902c6d702f9480e02e8249064e48060bd808723ef47dc36b46e18d861e8c37051ff8d7a1f1c34951fd82f6030436c91fb8f921ada3ccc7cd0f5d1b8e34386e283831f2c3cc41b98372005c0e051f9815e04ea8fbc7c70d5147d60c981cc8f57064c0e7468d8d1a1eaa8f9c019003e06da8f8c5f70cdd1c2e07d828b058d1a3e347870aa3a7474c387465f8c86132c32f51ef833a067c31f51a78a12469a8f6c0fb059147ae0388412a3d3048c0a351e78f7e1bf63e586fca3c719148f151e58c9a0de424751e385020a9a8f0d17f0041477e13489c4a3bb00fc0dd51db81aa4762383c7cd0e0d47663208283054d475e0c180d702b947563218449099a141c06b8478a3a71f3437d51d18c860a0c06e82a6a39f110c23351cd8a0219a28e5c279038e0ae23d9c7b30c61472621d861ea38f1b443abc7c10ead1dae3b587cd0d9d1a46348876b09b1471626d82ef23871dcc3bf8716a3831d4c8dfc7cd0ed5196e32085a30cb546f626d91bb8c621dbc3e087b2a373123c8dbc7530ebf1f343af51b585fe0c041478212a36746ac31f51b18da21bfe3e086fea35f09cc19751ad8c1619a28d5c01b003a14fa8d4c1a30425469e0c3807102bd46963199168a347176428083d10811468625b919f888211928cec015003a0da28cdc197032a0c0a8ccc303232f06541095195862e0bfa8c9c34507a946461a283daa31f463c6fa839b1bd9463e8c58df9073e37aa8c6c4ad0a2d1c6e3e3871aa3170ec41cc8df0a3131cac8c3c7a30d8546161c491838ac618fa8c0c283054945fe0cb81990c7d45f6056845aa2f7105421b47778f8e1dda8bcc5e10cd119863208660a2ef190432f5175819606cc0105171867e45c28b9c33d071145c61f783d4a2df17848b5516d8946125408c516b8c6a45a62848668a2cf170410a5165833608428b1c7bf0f071f2c3c15161878a137a8afc0b7026945768ae8c57097231fa8aec4bd098631128adc44d089e00828acc19b03a9455e287844509b1453e25d842b229d45568aa84bd097e2d3a8aacb4b098e2dfa8a9c1c705aa07fa8a8c42d086230b28a7c3790771) (ReplayFast.packedGroup 6 0x14bc98885b4a7d314bc3c087970b694f9e2f0807b04854f960d58265045d4f8e020807ca7c3438c6ec839721dd4f7e6d09067072e41a29eec5a90cb94f6e2978547261b4c343c553d989a245da9ebd0951d22087c85653d58ebe12429e9c5350bf217529e8c3070cdd4f3e3bf8712a79b41fc7a482b521bd3c568188f15056a402a9e5c1ab0a994f26281815ea78f184432e4e29a78e38bc1ef8e28a78f0f841f18f48a78b0d749e1c7b527831d6c23253bf8a12103a759cec31d6605047075387a70e1c0a9dec6430cd14eee2f2866ea773151c9dbc7870e014ed613c829aa76710849d8c5ef0ef61ac29d7cebd0282381a9d6c6fd24594eae0d593a98a5e151a9d3c5950a8d4e9629782070b6d4e8e1e284d8a74314bc103939f878a16ea9cec46727370a6c9ccc7050eb94e5e26d850d0ce14e5628684daa727158431f53918bbe090a9c7c20705e616dc9c6c79d0e294e0e3c385449ca706ac9934e3d9c7a4e0c76281431ca53dbe38887089c7b38f47b7538b8c8a19a29c4c18f0cfd4e1e3ad8466a70b06141964e45828a04fc7224eb58bea187a71eceb5028a38f29c1c13f028238429c0c1431cb54dfe2679176a6fb114428a84fca6f7066c0e751ffa3fe48429bcc6250c56123a9bbc0fb089211dc9bad17309594dce38782eca6e306840d1863ea6df18fc0d18302a6db155c1c0536b814a1ab29b4c3d707b6140498d536780be107c39b536583f64d6c83945198a32144a88fd11f0a32149c7f6511fa23e14847f5536385f204ca9b0c23126bf0654108535ba6b6371c0f29062a6bb3a440168eeaa6b707e40ef81f71b614d662288884a6af14bc2a55355808e4a2a9a9c3e107be384a9a8cb950ce62e4a92cd25906f54d3e2ea85d907a94d3604c808b1c314d2e24d83490cda15b41c45349873a0e029a3c4d7078d4d162b981d4a68717642e746b7875a118c35b8054a68302d417b851502754cfe05080a51c051ade35b80c2a67b02d409d46ad80961ab299dc04700414ce629b863ea66f09b42f0933580e6090a999c0af01fd4cc624d838ca41f059c90780f2a65f0be418e532d862a0a2417e532b8a1201ec0b153298b2a298a993c52d0a8d4c9622084b508cd4c8e3c68780a6431e0c2a352238a5a488a98fc0d5054d4c7606e82a6a637114427b5319815204ca98bc44b08ed4c562eb8668a6270d141c453118a8a4ba63bf879a86e34ba41f5436786ce00641b8530f84f24c363828298a61713fc2258478a61318b42a253078eaa1e0c2a2862b08c94c16225847ca607112423d5301889211e297fc28105514bf63cb86eaa5f7474c91852f981f60b1a97bc20d06054bae28083d109e94ba63cb873e910b04bc27b4883889613d2437c0d708f10bc6178886e910302fc0a548798dea08b2434c26f065d216638786ce908308342e74831841a0bf240ec7430ee116e6137861e85e3210402d805f00b2017433c867d110620c42dc88810bea19b4337850d060e0c5c40e82f10e2a1c5c975877309ba21a427284e304e6390c425c08f0c3d16e633a88850c8221042dc86688fab09ec17945b990f21e7c3b9805b00be16e442c92e310d2140c28087d525d2212a43cd2f310f116e633e88310cf2220c02d805f00ba13fc282850710d2212c3ea92e90b7216ec336866f0c5618b42868307062e471440e52e980b6017c02c87a10f3e1b543a281490a520fa2420c05f00b219e444192e90bba1e7c425874507d210ac42052f580be016497852f380be017497352f1885e0fa2977c05b00b24bb60bc8148a5d74bac32088850cea21ba2dcc05f00ba16e2975c79d0cd24ba602f805d0bae21e444092e78a5e16ea2dcc5e50b7217d444052e58bbe19a2971c44309bd4b8628084faa5bf0cf41c3523ba476156a947c17b251e019296ec2e9062539ee127825b1cf54b6e016804b25ae03b496cc6bd0d394b5e0a28064a5ab19140de52d38a6a1732968c24d064a1ac438f830ea59f0f8c0188068a59b0f8c01887c0a59700ac1cb837d24b3496402a52c988a213d2963c0af02654b16277915ea5870acc90852c180ca4a3c0be52bf816a0a0c09952bd82e60adc90852bb81fe127408f414d8152053409952b9837206ec14282a6a56f0cf495ac4a7070d4ace01883e500d14ac60998137016e13d2935c4810a2544fe29e926aa25744ac20c8423225144ae89f841722554abe2b6863ea55b14fc31f52ab8a0e19a2954c349068e18fa953d24905d94a963c8876f09b14a8e14a80c0a5430a04152529f88321cda920c02507520f9402a924100cd4a762ec85d2a40b1af4902529b8bae17d42e8412585d205bc09252998bba45a294bc5dd0cd14a5605380fea527011c1b4529182fa019c947c69f0db14a36239928b86860db2944c2b524154a1e15f863ea50b019406086b90d414a0e2eb85d2a503129c1c6527f867a126c1c3527d84f60bb293dc67d02f549e62828478a4ef491c0bd52758a4e05f2370c0ef0dc20722939c6150cd149c619e8368a4bb007c1b55255a2fe06ea929c6410cd103d624580f4a49f1cdc902524b8e6e493a924c7190c61049e07786cb024d1a0e35d8682a43b14143345215a2fe06fa8c7c6890df5462e19b837c8ecf1d9c3da5175867a0daa3e6c68f0c611f2e19e836c8f93176c121415982b219a21a1c343068218fa11ec23d0cd1)) (q (ReplayFast.packedGroup 6 0xf6400f801909e206fc1098e391ef602340448f8703da35aa43cc5570afa0bc243ac22b109a0f742f1484f8cea21d2426c05f00b2177c424c87d25e61e7c422c74507d60d6442247e7910e177c3f3480185f20cba377c2290dde19e440047dd80b2017440d87dd108f06c411648018456017c02c805d10e2176c3f1886d036208b4379874507d60d6441f46ef90024bcc377480184561e7c3a292f50f361dfc43687e18a5e150a115c22b1092177443e86ef8cf221b2115c05900ba08ac37787e10bba176444387e90f434bcc0d888790f411f86377805900ba213c3f085d70362213411692fd25e51bbe2ef85e1109d08ae11588010bb61784377884c90031f842ec87e70ddf4bcc297879b0efe150a375c2890589150e0d793a68457016402e81b1045a1bac3cb92f30cf2211c2ec8870845308a411588030a861fcc02f80590bb617843ff88010fea0d641b892f28a87099c3ed422b8bae20043ff92f30f3e1d1402f80590bba1fd41f585df0fb601743d086f50456150c116422b8bbe1f6c3ff85d710024bcc3cd877f275508a602c805d0452200c2ef85d70fb620043ff822b25e508a611488010bb61764a8087db0ffe1fd437781ab0b2a1dfca82854c8453540c3d086f52a061e6c3bf82290fb617843ff87f50a5e16542a2950586b21fca114c05900ba08a2a81d2f30ffd540602c805d0bb61f6c114c7ff035608a2a7fc5e529fb0c64337422b8f421bd41154e538b0e394aa7dc7830dc953e600d801503791aa63548001001a49629a7d34f0b9d53de31e82c8a9eb0a0c17f437f866e0dfaa79d295023d53c62e485faa83f063ca0f54ef88a2145425454ed8a2a4c6a9c0c04301cd3dde1ae93569c8f391c9c08f76a8f70e74a5647b3a8f61ecaa75c303046246623d1d47b1bf21e8c6fe548f942a2f2405f88eaa8f7523ca3d54e98b3e16745fd54e798ce0d7461b5429816e50a244dc89511360d7444b54e58462538e0ca81baa9c3112c27b54df8c7e0d0ca6ec5390041536e19c83df078d53660418141044200bc94754d78ace0e22a6ac19b0425534e02381bb046e19a41fe843ca9a3176429d83cf0b99533ea67888f035e226aa67c1a9035622aaa66c2c123de18fc1a68020a997532c5b884b9173d532e25a84bd16f553260c981d4a98f083412054c58c6618e4a61d1ef039d53062848162a97f141423e54bd872237daa5dc44308c952e626a8516a96f13c409a54b582ce1ab2a59c5f50cd952c60a2928e9cdb016402f8e6c9c8f051409f8e46a95f05d424580eea95b52b41d483af226552b688583b5222134661d78d18a957140420754a9828a019a6c2cd7f1b0a0e446c054a780b2092c35954a587223582a3bc39b28ed528e7cb81411d11528611180688d171a2c21b549f8eba1c141504ee79a923b9c1ce8ee8a93b502432c5463814a518aa4dc1e1215552661cf83ab1bb9525e1ce90f4a92b0ecc8735493a92644341db9110a9270eb41d79136a9230e5c1d183a12241523e1d0839d0746451aa46c1b10542522e9db854ca91337c41c98de6a90f059c0bf54858bf219baa41cdf307c634f2a40cfd7073a3f52a3fcfe7073a3fa2a3ec6fd276951eea3d83b3076a44daa3dd12f076e44caa31c14128c551e63959217230e486c00480eea8ef0e546f054758ef617baa39c47306d951c631c84ac9b8f371c6d8546f8c8a45a2a36c505260151ae0b38f66a8d30e5c86f546783b640daa32c00d0705518e02c802500ce1a8434e86c10e6e07149085461a8c23dcc0a18e56a8c3051409f8e40a8bf071439b545d87a217329b5c5e100f6104a6a1c16d26d5350607381149a5f06bc9164d2d9a5a350c69581411a8134b66968d2f02863592696c145027e34b2a2dc1b10a995166a278dcca36f0d6c22091b723c9515e2968544a8ab11048f2545384de0ccaa28c5f90af9513e1ce83a921b53bb6280938a9a9b0e741d48eec9a9735341c88d4aa89b1d6c8cf52cb866e4b2aa25d18f053151269869326a88f09e40d7852d264e511632787989b8f075c6e354438a0604bc0ae5441862e0cbaa1fc5030cd150f69cc9230a36f46dc232543b83c2076c812543985020b22a1bc37906b6436aa1acdcd03c2429a8e6c61523991d9e326876723c950ce27583d48e531a64395839d0e5150c631c863d0349502ea058218a85f15ac3d5542d867e0f52900c16906464802a15c24f243550a6277813aa84f47bc0e6412989ae04a2a12c45328470d3431f542189e2464aa0fc25103915076022836aa83702cc25280fe824f05b4052813f024d5066a0a863ea82f02a409d54158b8a504e1a683d6a8231e742da540f8f3a1dc2a06c7970df5502632386490c96189c31286750ce619dca04879f0ee632e456f8c7f173a4fd418c850d0a2a19bc64c85f909b6136465e8121078a30ac8d3892b02462cd4a05c28905fd502665c8adf18fe2e749fa83190a2a19bc64c85e50bf232f42da85b7078a08146159337137e081c9968b34a80f09fc09191bca80b14bc2998c2ea8071dac0a454018bee19b29ffc4490c7d4ff62d48660853b0d6c23587590eba1e1c382854b0c5a0a729fdc35b27f314bc2a253f781f64fca9cec6270c524e729fac3190ce14fce22884f5262612c29f8c3590b2e15129f7c5850a5a15149f6c3e727d71d143c453098dfe1dfc984829aa623) (q (ReplayFast.packedGroup 6 0x55cc1e086712afa54dc18395550f8e561eac3959f8cea19dc46b47c7a80202fcacd959d15222eac13c864f038e0b4415c87c72769567605f867d19762b8429982cf2b2e4ed2acdc0bf0cea19dc5438b992952566629995978e021e74acac5b52b27179433655918f121e2c382875b053e18bc234558f8bca10a42bf861aab1b1d6c23554199eee4fac1f553098fba4c24a0c958baa6e5572984c7dd28324c22ac4d5372ab5561637f82d127694c2610287dd2ae60f04a00957d2a6e4c24aadd55b28ef19d4a3b5309aaaa4c24ac19585017e561e496867d11c15616ac28b9f15c232d413c82cf25ce503414d55858cfa2e9c973835d0f361e7c3ab874508d614941f3558396d619f461653098cee19d4aaa8b9711ae2a1c5cc8b6125ce0d7405f82d30b064c243cd5581835e4c9aabfc42b211d5066320867124a619b417a84e7283155f618d8670aaf732d425a8c88aaf30d748cf557785124ce2abac34507ad55ce28194c7825e531aab7c8d906b6233a3eec7dd2add55c625c8c7caadf09c499a47fd8f9e1ff497787f090b3220442c8886aa3f547c97151c7a38e4c9292fc47708f20cfc92f556d803a0f6aa95c79b0efe4fe23eec7dd2a565502ab5d1c305e555a6ab195678cf255963398c58aac7315c33a8c6caabb4daca48552baaba54aca9b9561aac219ec33b867d19815586ab086750ce62e72ab0cbb10cf22e7aaafc0bf2381557633883db05ea0d2c1a6833f0c7e1994039843b0825556e5d795598cfa32faaaad5552aaf19d433b89feaaab296c33e8a08aaa729ac33b8a04aaa300640de554f81760a6aaa6c6771759552e2298020aa930d442bf93f8aa8f02640af55458f321522aa1c75b0f11550610c801f07b554fe163953d815e04d2a9dc7bf0dfa1d5414d95398c5e119a8e0d15723824c92a9bc3170ce154d6a1283daa93f0b6ca4f8466aa670b6c1688a8eaa5719041ed834b069a54aaa98c4bd098e2f0a507ca0f096e28eaa97c02105221ece22a863e8f471ecc3d1552d88864b8c8e08464aa4f23645c68a89170202fc16893b52a4e455aa95c63f05ea19c2a93c6ff0edd547e3b588808fbb1f7403d951f2a4e4ddaa94c2db1749549e1e6850100f6547c10c809b002e0db420954f3a9e60472a92cb35110a2cc2a91c26d048d54863ea91d32459547e280812f22de13daa8ec67d18a5546e4fc867d1459546662a867d16ed545e3c8879b0b7554563268798aa2702fc992551186b64682a87d50d0cf619f452c550d93fe281e33c8a06aa1728eca6dc67d13f51f763ee94daaa130e1c2be55078852187aa82c4b322ed540ea81867d0cf632f2a81cb9b0cf22eb2a80c67d0cee32fa953c27b0c9a14b495354e5940a19f452b54db8a02531e27b86350cd1531616793b4a9530b4c9da54a7928202fc63654a18f221e6aa49c047048d524662c867716e151ee2c58caea8ef19dc5cd520f8096483aa1dc673197950ae26084c311e54ffe26084c317f54fbe26084c318094e9e1ad9356a6ef4824123536da93e11aa9b5c67d0cea2dea96bc67914691f763ee92d6a6cb130425a8b4a941f130425a8a0e9d8b066c10c4ec19d820c8476253598cf24b7633e8a06a5af086400d813297bb130426184b517b94b0e33e89f8a35313042618a1ca1431604a24509b80a24d9284bc0592855423e1ac93ee8a33106428c505f899a4dda815c25325b9408631d82fea03f10a4a3d501d8bb6531a7e0c02f29413ece0f2943a9f1b0134a534e9f874651da73fd491292504a60b881289cdb190c9ff4e69884a4db2731c02d25ad39060b992c28f6f013c3db48578a06215a6dfc04729c936de20a94da9b6b00b4a544d6b8a124daa442c581264d2126281935881db012c076484585060bf23f3c56529891e8606a91e28e8f171c8d446efa136425c1cb8db684571d1c2eb86ef10fa08a4115805900be01742ed87e9036208b442286f28e8f1bbc11487e70e8e1e823eec2f90ce11e8602c805f109208aa3a3c7470f42016402f85df04521f740dc8e688fbb177c3ee487587b20f5c225833f08f91e8611486ef1b6a1d1c11583dd00b2017443a83d7003e00643d04879910e206a426c8791c81210e1ec83d7003e0d2c44282168f4306fc3ee8e628e8f08a437788430e8e023c045808d0fce213402f805900ba35ac850909f1f8214843f187a110d935aea6a8213032a35aa42bc12f09f11d1e11486ef10861f9c11583dd0cce023c1ec83d7003e006419f834b09ee213443a807d02a611f4114822b07ba01f40df87468fcb04bc27b863d06051d1e115805b00ba1d1c3ee8f7b2042407c0a78fb30a4221b41ae88568fbb06bc0d487e48e8f016c02f805900ba0fac7c6873f0e8e04bc38786f5110e1f726dac7e7109b213411547e78456017c02c805d0fcd221e02d805d0fa921d6109801f07ad210e37782290456017c02c805d10ea1f9e3f3887b036208b4379874507d60d64421487584521bbc115884d110e21d40dc805f00ba016473a808d00ba017c80e80591cea423c04481ed1b6921d644382290dde21d4115884d00be0164a6a8213032a35ac30b808d1d3e39b40ee8e689ad7017c02c8dbf011235aa6dfce691cda075c73f4d6b80be35ac6df8d9503c240aa6dfc1d703b636fa6b5d00f20be07b46d4488784521bbc115884d07ba016c02c805d07ae) (ReplayFast.packedGroup 6 0x9dca72893111562e6c5c88b852abe2372455c8ab0cfa1c0465b89ad137924c664f8cb1190a557c49855cd8cfa2812a25c279289556264539588ab83110cace55b7a7824fe2ad0c4412b3b0d6c9fd93c1a7821e22a93c35d118531de2208c76aa171f74ae648a7aafa50041f49191078257342ee87dd2a6e229c32091690cda0f6c2f2834b069a18fc13b95972a16549c29785b50f361dfc0d785472b3715fc32e48ab8cfa566ca6788aaab3702fc16d829aaa4f566c33e9526ab372b646578c9318f2194429984432b41542e33685e52802542aacbc34b2b81542e1e095b72a1627fc5008a0313a227f422091570a5e193c8dd48a787d25734a9b85dd2afa50041e095970cda0f6c2f2833f087647acacd95cf0a5e16d43cd877f2b3a2eac4538b58ab9f32d433e8ba6ab37566cacf559d8cfa567449651eb8a1247aa3eec5dd0fb957361f483d8ab9719d433b84b916fd572633a8677172d1f963a1879d1eee1f941f555c78ef61cb2ae2c18502c5570e0e6857cab83133c25455bf888656f6260835b08c956ce023836cab1b0d74983556f8036084aaa9c6330ae9531e33b897b16e62dd454081b10b0609e41699448a80b28dc33b89f8a73719dc33a898087d30fa433386630bba4e1e338866d07ae50541a584f705ee18fa62ec20525cd26a69cd846a9293110434448c3817e56449ab489fab1a1e22447c289265a0c54a6a82c48f8f06a498643e987d2140444f9537111e19b42f287c70782230c5b98b77129225ea461c3e9113e223cabe94010f8e230c4d48c5d18c62af40d8930d181f1c044d6c7871ca5230e280866d0bca494c461494988762522461c3c1118610ec4a4867718c1252629781b10b6a4ba460748c38cee26b244fc88f0cda1794a0087c7078225245198a310a6616d43cd877f145e50047298a30913b11049c3488f87d21404a6395372afa50043e39405111e22bc44f893111ba24dc46181b10a5a4c3438087870a8e1614477488f8a0219b42f294c72a6e55f4a0083c1111e56cc29785b50f361bfc3bf889d112206c4ab79356913b19f4aa9889d114e224aad9d4c711b219dc9298934aaa706c4455d30d1179223ea0083c11156223cad988aca80b0fa4a9b87c70782554ca02850124a6556aadcc4b30cc156d63278279231e5312a02c5010cda1794abe925328095686a5085b4a95309e43278688a80b02fca0095b9280a14bc2da879b0dfe56d44c595a1152150165d38ba1151214cca0294a8ab73500433b959caaa71404a9b95b924a6554aaddc1ab0b0e071c80955b9aa6e50041e0866d0bca56dc50089452b66280aadbc67d078256dc5298a552b6714bc2da95a58f3656663bf8e52ab2f54dcaaa558f84f20a62a9cd3b70541546e26284c311d15046267866089e713cc31f52fd95c2258c4e04c0f8a5e4d5c2a383510afe104c30d862300c2179412e85b525fa08ba4e1c0710306057a4cdd4d50dd5242e37f875711a354e414f48a78b0a4fea44ac5a30cb9210e2cb93fa8fcb088497343e98f8e0f04a00957d2a6e1f9442183e9112e242c48488b911a6241c45381b10a66270a1f4c7c72a6e210cabe94010782225446889a9181e318c55e8c5d16ee06c4031852d261a1c043c386f10e86151c11783e90afe5692468d5372afa0f044688b7312f62d6c54081b100c609e44cd870111ff0b4414c48d1aafa0f0446888ff0cfa26940d8806313361c0455b930d84f20b3c14c499b8a5e1e1c3a1879d0a8e563c1f4496384f20b3c0d8829891ff14bc4cd9411154d234633e8c50912b54dca8d88438f8e1f94a9b957d2802258c421889511fe227c49b88c3126223741ae81b10a5a09e4167930d0a9522563f295370782225446c889111a214bcacc4895878255f43f2867d2b2e14bc44a88992b3306c47bb95bb0f01565e3f28924912b14bc44a88b7282306c44e1c279059e565c14c48438fca54dc451867d11511f9628188430fc9258ea9b94010f8e0f04ad9896313862d9c4c38ba317520d740d880630a5a0fac9f5854a93870f04abe80bf0cfa32c4614835d137a018c1f5874115ba1bfca6249638f8e56cc05f95372afa55d41e095b51386258ca08835d2b321c043ac846b08d212cc317844129de0a7c0d8897ca82314bc53f897904f206c4336829f0bca5016a08870092c755f4aba83c1280a0d74acc87010eb211ac23484b30c5e1104a77829b053e0b3c0d88962ab3314bc3c387430f3a4fe41f3958fab1e16d2a02c67d0a5e54dc1e0899d0362560c32083d70cda0d2c1a685e50c7e16d413b879b0dfe0a7a4e1c3c1280255f4a9b87c72b6602fca0289c300c604f41eb801f003a00640df807d01ce06a470349c393865664ade5405a80a565cadc55bd92ce53144c155b9955653145b155b5a802566aad9d53728020f04ad98a2512aa297c532835d00c614b41f587410efe15142c28a18ab670f04ad9852f2b6a0d74adc806307d61cfcaddc7972b2956e64a295b78cfa253aadac9f70cfa287aad9ca010cfa294aad8c03f00f91f9628187e4ab5f110423354238696508aa0cc1b106ba5062ad6c65d0b462fd2ad5c4b9098631e2ad4c06307d5569e0d880630459569612e84290c45568e382829eab4306c4ac5c279053d4c26144831505fd1f1e3ee93090f8e494c2758303051e0f5c00c8271037a09023e3d58b2b12)))) (q (q (ReplayFast.packedGroup 6 0x5a54330835123ae10fc2bf860b024219b428684db0ede1dfc9fc966b0a99207640e83e697231944222969c96bf141c5af8a8516fa25fc5c889fd169a19440d8852f04f20d642a587810d1210fcb4a4b6791fe2a3e283844b2d29261e47f85070cfa19e4b499503133614bc54791db23aa543c5c382790ca2270c5c984450f5e1e1caa448ffa3b6506447f96c313364dfc4c346918d221e024c3c3d90cfa59444c38b67140a2e445c281b1096a59c4b3256518cfa14bcb63844306ce4d94b629651037206bcb51835d078a410ab63c67d16be2a145be89fd06ba09e425a86512c9d5a8e2cd8b46a83323fcb61867d025e140c424899b23b65aac32e936500c215fc045815d017650645468a0516aa59acb5154198cfa4d94b62843f088213ec4fd8b5d12fa0f04a0c56c58cfa59b4b308b4691ff5b0c33e8b7716b625ec4cd8a8123b627e40d8827911fe1c043c3935706b22d22b61c67d0cf21424b498b7923b65b0c9bf8b86ad8719e428496930cfa266c547950f04f2270c5c984432a0614bc25a865127860d6c5ab56c1973626f452b81b113362b7498687030eb630a44248c7d18aa0d748d08beead070f14b4156bfa6ae0d645e34963943e2d844b18aa8ad5b5ab45164779810e1de428856bd983e0d645ef56bb95be326452c8c7f036209e42228651231e4c32b5cc52f150e2e2c5bf8b9d13fe2d3c2228651036209e42c996b78d121e049d456b58a2e19c2b59cc49145a30fc55b96ad088a5ac63288279231d5abe5c58c5d16c101de03b94c0ad5b26945b88963156d5aae0b0815f021e45dab54ca4713ba28ec5168a13088a194425b96a786b64f0ab0ccab716e25864b4555b98afe56e2b52c2790ca21e42b51c2d105395a8639a8788ad3f132c980569da376455ab4dc5092d255a6605d81a705515a5e1a8854aad2b035c2688478ad27177492956918a5e16dab47c22d2d1a4ea29b7d36f2ba55a3637a878a938704bc4e1554faa9e1ec2b45d30d276e4ea2b44c1b127b55a1e2db852f0a662e82af1c1c70ab5270e28489c28923578c2485685a8460f6ab41d2e32d03503c2da567f803e116ab3ec4692a864fe2b1fd63f2c4959ee2c29326aa931344aef95490cc159e60d8958eacef132c32d567596c62d44b148ba2ace72d8c2158b50ace3166c5aa552d8356599262ec3c506ba52eca96875902421e7462e8302acdf0d0c1b5566d89825672b35cba3035e2812b34d1bf0f01599e954838eaccb0d74a5d9663aa861532b30c35d2b6d597e05d84b308cd1cfe299873eacbb0a0c98f565bab06596633b8b60acaf099c3045655885a0f9ab29cb4f0cf62fc2b28c9f52c5227dab27c441278559363288490ac970a0c09791992c9303541545647862e084c42256318bca58c2b22c5e527a1590e229863eac8346fc26d563f8ede1d5ca5d563b84f258eab1ec4b509824dfc5ed563b835223fab1cc50d2c0d5656286959493370c6c4cd563784ce09a44c05635860e4e12b19c35723411a0e34180c0abab03ecaea56318a1a19b28d7c185235d58beaad962d862e4e1239fc6890f221bec39f879b053258ae1f582210b7558a622183c509820d5c215846507ce589e3a18758ac4b110c26d5623985a585c64d9161197d58860ae808b02c10b3607d82cc9093145442449d185b20b844e8561f93fe0b5c4ee561d84ce089ab0dcae109822a92b08d61116e158660d489a4ac2f326c2218c58ac2711a462c51a9a352287452d84c1146d46a6b0991a9098e2832b09ca13098a28b2b08c4c71691581655b84c51535580616f95ed85a25812a98d5ed2c012f76b098bdd2a625842b0ad60b05f9584eb0b96152c25585e61f8c59097e2f1ab0ac4b9098a2f52b09cbf3096e3202a4dd06f2936374ab08cc4709762f42b07c42f0862282ab06c5172a6d582e14782910041582618b832cac0f0c1c338560585b62a42b01c08f0821580657082cf173d57fe56f95fd8cf62a1aafdc317236957e6324864b15895756144831b2baa0b32afbc2fd0e8e18faaefc5072bbd484e0259212abeb10bc2158c02abe7061c19755c581ae5712aa7c43f0c5e553c23e55f183520a62af7c12122c157b616982dd150d266e144899b05f9577e26895deabd70a2418d82feabd30814af3c28906360bf2af2c48f2bc71d8c3b755e18cea295a88cd11922620e5c6fb55df81ae11faaeed3b7264d4e1e16d8bae87d30fa49c3955f07b14e1e1f4864309fe4a5c9c352fda5fa2e7aaedc62d053d4876321921cabb3326c33e8b94abaf14e431f55d5a9aa0bf2ac4c6392b11574e1098302aba3141c06b847cab2f0a247365589839615f2aafc505277b17749de551d87620eac1cf910aaa3318ec17e550b897e31e28b1d1630cb153ee33e892ca9cb54e49ab54c7a7720a82a02c4ff2779229e05d930a8fbb13fc2258047008611f21f4c8a707d254dca8c43e9aa6e0fa23cfd4fb03fd0fa6a8587dd114e0fa4a0083db23220f0433685e52b2e1e7ca8e8b748f3f14cc2da879b0f3e1dfc3b98c9f0cfa2dbc8ab8b6c993f314472989a491571904144863e8fbb54dc3ee45b98bbe16e23eec8a71156327c5bd88a72afa50041f483d90fba531a64fc8a7190b19dc498c67d18b10c16144830491575014453c8a72a6e55f4a0083e923220f04ac4864107b60f64acb834b069a17743ee91690c7e) (q (ReplayFast.packedGroup 6 0x26ccafd8121025e324c62e888f15b1317622183170c9609e43398cb323e232bc29987910ede4e5a4d9c51b2b9219523f2c6750cab146cb16873f2b9d146e4d988490a361f9462e86552bf60c5ca9b81210a1a410caea91bd235e50ea8dec52f235e19cc64c940914b22b7c2218279237919563f2851b25fa146c32a8c5d0fca26cc424873f2ab619dcaaa852f171606c422195d528972a1ca98864b28954bf633b89808cab31743f289b31092146c14186450e7e556cab086770a5e4a645c5965b2d5e110c1ae86552cfa151405d8781055246fcaf7919898bb1cfcaa48c5ca0870c5c3379537235e1cfc32282832c8e2114afb81a329aa1284b154c5d8a361cfca4847e59366212428d873f18b2326cb0b87e5270a1cfc65f852f18ba296c33786710bca14348da812109b61dbc3b886ff0f3a4bf4af485b698bb1914a7a81212ac219bc94c85e52d06596a3f2c51b0e7e32fc2978c5913662124b0b89c1062e0c6c5cf8ae10fca296c0d892fd04f25a2c38086fb0d1215fc3c3864f1eee558465d8c2d0bba592a3f2c3170a361cfc65f852f18b226cc4248c9b13821914ab092992cb60f141ae8c5d02424b8c3b787710efe1f9262ec2832c2e32fc1819199040a0aa42dd80bb0f361d5cb09451b8cea146c4d995f9208619f462e50438a364e1262ed04308861cfc4248baf2ac219e4337867123e2179428691b50242136c62e87710c6e1e7417e82052d0d410e39f88492bb221248d78bb18cf232b228dc73f062e149418b873f13662124afc851b0cf2576433e831b062e28245d78a91176206c413c96512752410c3c55651862e59442608b58aca359445b5835d1eee550ca5d56518afe1774b2585871755592e2fb96418c3a026c30d451b8e7e1914141851b062e54dc33788452bee1d1ca6a84a1235e58ae2fd96238b5e15e2b0cd1bf2c49146e33a851aabff1c8c34e4c5d8a5e2e545d892990cde2dac2f296828a4b19f44c5451b85061914424873f2ab6558433e95d92532110c5b58c5d078a0d7428d8525103a1362a95d52b2d2157e639f936b2a930c5c8d79568a9970d6c50949b3ac5a26ca4e1c5e50b6d26ce39f89b31386556ca4895550a5e5064a9894cb0cee57e44c08b7f150e06c4220944aa99732042208c1ea83357ac0978b66983f2b84b5892fc938726cc39f8c1f2ab619d433e95550a5e2e244c594cb088206c44e18b67152209e4328863120871c14af682989387110409789c32bd62dac548835d04f219449e14c1f8e7e4daa5b3c5172af926ce39f86450506592c4d9955b2ac24a64b2d949116ce19dc4e080d5055206ac8cc8f7702421e048df962296cf2e6c5bf94cb2d5d2a3e3c1875527525a6423349b3ac960a0c322873f2ac24dac33a867d25322e545c48baf16d6532c62e473fa6fe1cfa4d7d39908d1261eb2086fa8f6b194413c87b492c70d741ad8bbe91ff0f145c8473f8e7e1f1eafd812f2c191cfe39f91d511fe258c5cb867b19665a6c6128cb10e7e212464983c517d60f644dc8c5106ce0d5c8ed8a53037206a4821473f91fe258c5cb867b19665a6c612899b15b226e46588c790ca21f1c8ed8a53059e09e44c38c93078a111426895df0cb60d4439f8cae930f2a3c3e3c8ff12c631e45cb867b19665a6c612899b15b226e462891db14a62fac1ab91a10eba1c143e3496391fe19e433e8ba52d36261c42491d512c5261e47f899b0cfa2a248ed8a0104f219e45d2969b16c62e8c5c08b510976261c5c683c50a1e455c5c8876f0a5614cc3b18ba126f2168c2fb83730ae9261e33e88ff17022a3c33e88ff0cf22e94b4d8b73130e59d45c6498791fe19f45b98679174a5a6c5b1812f0a065aacb398b5100c20d5c8d0962707d9258e5c6967516e51246222849091ff261c42491db16ce23fc4cd83d923aa258c4de8b9b135e31524b1d1d512c6307c4a789b3134a0d9c0d79548983f47544b194192bfe06c41b38c1f2c321e2c38295492d5958667bb96be983f307c56855ffa3aa258c5238a2d06ce06acaa4c35d078a06e48214963933a258c6058a1f03621c045c9878726ad50664c08b6113fe2dc45c581b106ba3ddc8ebd1770f1212cc3ad94ba930f4f644c34c1f948e5af40d8930d16bf4edc9ab4987a3b62d9c47f899b130e26f45cd8c552d8226be6148a5715ba325c1ae81b1261a1c0438187870eb6516cadc94ba930f475c8ed88ff16ce266c1ec852f183e5acc0dc83672832261c4a789af12ca06bc5af4987972614bc4c384b30cc215fc9fc87810f121e5c3a29549078a58ac821554998de12dc5ef4987972614bc4c38c5d078a09dc82181b12d5150665548bb7143e06bc2cd968aa3af23fc8ed899b183e2d9c09785032d561974030857f0116057405d91d7172659f4a0c8441135d2e4e1ae8b92a8334fe49f2c78b0dea4f928ebd6191459307e4c089ff16fe2dc454381b116bd124624884da930f31bc60f844106ba261a5c9c35b176d2d9e47f85092d26540c4cd95ff23b6543c5b3867b137e06c498687010f0e4d5c5c991d518ae0d6cb294b938a125a4c8ed88ff16ce19ec4df899b2a0614bc4e196ba96cf45dc26785092d26476c47f89811336540c4e196b896bf09e429784410ca21ebc3c3959b2751261e0d584652a864d5a47fc64111fe141c33489870bc619f44cd91db23aa2d9c5af84d12bbe) (ReplayFast.packedGroup 6 0x5d061cb911aae7f114428a84b0ae7b18ec164573b9b42155c6e65739a6461572b9bc48b0e515cd613f830905715cce3c181c1264e5cc6b4881a7040a0902b97c5df04de1872422c20d10895466420820d2a3121062ed8840ae5b15cc0e75701a3c606f2815c16f205544ae286912aace7175cb8055418a0659caa3cc5c92a814c5e27f9316a8c70a3c17e53b38096518a968c05f276549660b492d0881b012ca3c440b881a199c20547ad82ce5bb2015c3a900560152394c729073a461c3d68011000649626a1c05b1a855cae01c91e0ae530c5c197826d2bf55c9e29b8386ae4b1e0c2a65723817e48c21b4c04506d15c8604b832aae3f173cb8ed1650af95b7673f8de32dba37f2b8bd6a30f655abeb57971713f95c6e07b82c8ae3318f4163571785a62a12b57c2dd05ae276a07cd60b00420324095845501f13f96b5790b5064e3f92b0fd5312c3d58460168169251d033eb0580ceac0b5814b0857158896113c09d40cf8a0e456c0678020ae2717cc10c571188a60d3a07cc0f901715c3e10c8244ae1b0b6c514570b85be27dab84c19323d95c1e1409338844f081c1135705840e5b34a06d40d0b6d5c0e38287c50cb106b60d6922cae0317cc2e75089a112405c1118e72adff0354b7ec18302c55bee228863eadf3081c17656f7832a085ab7ac283054d5bce19f8020ad9f5b3c58584c516395b3e26196ceade3071c62956ef81de002439b56ed814203bab75c26f048d44ae20f912aad935b244ac56db86960f52b02d605098e5b6ab35c63d0c7659aab74c2db14cd5b9e0e791ecadcb122c6a156e3850218fab70c26522a537066e090b9072e42f2b6fd4811af95b761ca8decad7703e408b4c7787ae13ea39fc73f18ee313a067d6bb019e04ac05c810902b95b6e54a8a9b09862a92b6cd6a30c7d596e19e96c09f673eccb2d56d7948a5b5616d8b88a70f4e1c53556d385c20b7c4fd56d1835207fab67c4c716095b360d4922cad9702cc31f56c993e6081c53556c787360ed46e656c58422174ab61c27b27855b06142828700415a8e14596a2ad571144b554fb3ad823ecab51c28d00415a76b51969cad8307b40eb8da0ad7f038c15556bd9bae42b40f09072ad77141c8ad8021019e11e2b5cc13b02c15ade088815aa77f01ec9df56b381f60b2ab58c0d50555586e31e82c4ac23586c56050d7a1562d645bd84c1173d42aeb0884c509862d3a7ecd0d721560c947ec56af86420c8c7e74fb3a0b23ecc6dc46a9809e1aa29add35b03fa07e40f38d9e815702ac056863ead5b176c3345699ad3241640f48db8ad57140c27a56a984f609e453a56a385b60b7c5cf569d94b60b844ff569983c607ec6d055ed93a257b2513ca270856286aaf6d5ed13ce0b54504569780de090ab4ac6532ac1274616f89d0ad0f19cc8ae568380de09b412143f387e619a2b3ad48b053135767a48d5d073a3d129f8c52f27e15536339954cace704bc27d5671939206c4533566b869e582a2dac52f0b69596e6c7900903c24092b29c7bf0cb15946221844118e9591e13c9688ac5b0c6c8f8562b863619ba5bec44308822df2b0bc6730cee2de2a25c35d2895584e4e781b114d9583632895e8abf35a3411755ef8f261d92af4c52f036209e4b5b544d86b6164cadb53e5a7ca394a442c7991109512e1ad8bc0a2c30d6c8b051dd86b245862cd93ca98830d746204c5da89a1c0a620c35b17691cfe2218445188d146e283847887f30fe428d873f196a19ccae495ef1965307ea0791608f8f06548ee451b8cea146a25ec4bd1881146e1fc873f2b9e19e4af78cca87f31cfc3e383f9197e19ccaad95ef19790fe628d83f92bd2307a5afcb5f0531307e60f867718ba0fe428d852f0f8e1cfca254c5d983e1f1c62e82830e7e19ccaaa8a592bdf0c5c8d74c1f8a360fe460f95e9a3aa583260fc7c70e7e0fe462e828314b6307c28d43f987f2146a3e3c6750f8e1cfcaad8317235e19e466855d58cea29aa9b7c27306651f1e33a87c6a08716d447fd40f09b91f1e28d91d50f8e146c2978c5d051218dc13b873f0cfa55845c48a912532560c1fc88ff2bb10fe662e863d0a0e04bc27d80d70a0e11f40b083f910e93176b16873f2ab6146c9b7904318ba1cfc29795d50cee512e4c081b123aa19dc5c58b6716fe1114a2555d58a364dbc8218c5d0e7e307e8ea8c9b0a5e32045b38445183d569631f94dd8a6e53729cbc75308cd4b9eaeb8020a37b04bc17f504398ba1cfc28d91bd14ae556c0719043055146f628d8643272e19cc62e873f237a253caaa8a59062e465494c82fd23e204bc50f820514aa291c1e295a525cd55261b1847ca72f317439f939714b5535600f81baa72f317439f851b01c60aa48cc812f193604840d38643197e410c8ea8c81088a4e5c3c091bf22c2558494c8c2ca72f4ea42cd8bf298bb19d428d91d518b94bf63bf86ff05420a6405d862d2d2e11f262ecc5d272e13545b3873f25fa4e5caad94d50a36190c39f852f2ac219f494c8b891522560c13c88fea9ab1cfcaaa5397a72e31768ca831705fa061462e5491972a0b3c56b543b85b62e529cbc51b0e7e57649b7c12f0c86112c9b752fd8a3646f607182a6a087591c18b819505f925264a4878098bb0be419649b38bba104a3f2c35d113e3dda32ac4532671146e28d86550fca32c4628965d14a6))) (q (ReplayFast.packedGroup 6 0x2004121501d841a4074c23c08d0489610617d863eb07f145433640bd84fa02f414d583da3025bd40219804b04f19d45bf58218cea19cc56f58118cea2a1ac07c089022950ae33e8ae09a47338ca158d22ad1b08bcb46854aadab19e452d55cb8cea2772a15c39d1a3d1da616f96d489930b6452244c3a85613243b484c2a5f30b7c16c89dc8ed302ec259876925f219043218645307e46a297cc63706324be23b4c6410c8a57b407d8768898750acc0895cb030a603c2619826ab97604432095cb308e3202c08c6410c8661029ffc4f10a2d1326264942b096602ec3b4c09102351326a1581892856041cc088d1727fe6084a15810719b6009c320864300aa1a643b4936b0991608666d86410c860e841d983ad0b5e343c6888d0d0c321f2cbb080471f654ffe32086430c8a118c9ff9821098a46a4c1e8cb4b09b19042d758218c82190c32291a9307a60829ffc6410c8619148d493ff307b06bcc1e584b94a606ac4a75849835e06a44dc58478cfa2e22c22c3ed27d61532c21c62d053150ae25980bb2856047a3cac68f0f2961066238675187d50ae05d942b0966046432086430c8a2f748d480fb307f0b44b02542bb07e02ec332808902c619043218645235202fca15892d098a60c2c1fccf73022345cc20983f0a4e069c05d86650c82198c32280890b5e058c6888ceb028a186412394ceb08333f43228039037a06540dc86630112024c121583f8c86191462881af145960f632186451a1a33f4c1dc047037a60e600f836cb06f09b4af958358a5a60ce3cc8544b0632f1c05f88e8b05f2f3c3398bd0b05b01cc123582b8a5a52a2c13c6410c8a609ac14c3e909e9609e52286410c86311c05f891cb04b24b405f8c58b04731849ff8cb4b03b1314c0e58218c82190cc0fcbeb27fe2f22c0ec4c718a1606e01d87cab03319e45f958178cfa32eac09cae10cfa2a42c08c4b3302660442cc859b302d496e332925ab02f02ec3208645143a02fc47981830cca058cc0ac089023d604ec088641302613142608cb4b02719045fd981109862faac08c6410c86604463085a11791604632086430b32166c5e8580f8c8619144898a3b017e30fa821c3c52085603613d980b840e0bcac04c5af0aed601e2ed85350b9d6016106820f0375600e2829776abc7193caf158018bae5ffe2fa9640affb41cc79c82b721b15fee91b96d0ae430c5cb9057f985f64b14afb5721ae425822bfbc5352feb17e42e757f380de091abf8d26d0af94aae32192aaafdf06bc168827927b55fb62be9427057a18fabf5d1f5039a067415257e9893649b2bf3c34b09da0f6abf2c0ab00415f8e18b832aafbf47bcbef57e18bf215d292ec01724b95f7e15e81ccafbb00f403e57db803e0732becc5f929f95f5e14282a4ae2f5c5c01057d58bf219b242bc3d110ad5f4e2fc8576a9bf5a8ca6f57d188a25b6a831c1c704fe0ae26e3d0631b8e366a831d06303c2076c8165063a02607b483157cf8092012c0278d5eaf9b0c64be5c18906615f2622480fb09595f1e3338242846708cc13a4691888614bc1ae8545078a1a42be2c04508ed46e68cf844123714e8e22293a2af8703ec08d57bb89e60c0ab39c5db041a0c0417e863b016a52dc2e94f6d8a6a59ca728d7bb1ca2050c7b657c18c2253c2bdfc50708f95ef62f992d2af77051472857b9828a04fc71b57b783260b0c0e657358c9e071cb9a57b5af6e5ee4bda90ad03ae41cabdcd7b903de077482c57b9a04a078c80457b7af6e07e40f981e7200d5edebda81d903d6418abdad02d2026077c81e4e5586b2151271fce3f028604fc72a4e3f9c7e05147b84eb99d723852758ceb11c113afe75b81411d8d3ae676481411d713ac675881411d7d3946728813f1c7516762ce97b4998706a40d58a629287250c4ef81a912cd250e0d781ab128516762c685990b3a330abdad7b51996162466257b58b0e165466757b38b36332abd8c02900a95ebe0128064af5b366c1d0904aaf570be495857a983365e9e2b481ceaf4b135409a57a3a6e20842bd0c6530b5d5e7e19d841d06f95e760128054af3702cc07f5795802a5e52bccc27f05dd25ce4ab923112e538e602e805b1c715e5e20d84251d2d5e5600e836aaf27007c00e8293068548360b3920d24215e4616a82d113fd5e3e0cd81ccaf1b0d141c7578b83721abcbc4c28100860a9abc3c5df04810b761e892e085af0b5c53f82dd13a90b5e16b82d313ed5e1605f93b4af0713fca765781808e06fabbfc4cb0cc15df6b60802101960a9ab84c537070a15e2b73c2812e125b9a919c28123c60c6491982c6a82718e4a0984faaef7140c92957798a2a0f52b83c6452e0d5dde2ec9252aeeb14d42bb5773840a49f2946c04525195dc604c832eae6314bc3c3879d2e62151a976c27f25da0c24367870f05dd5dbe02396f2aedb1454b55576ba386136abb4c5dd0bc209d2bb3c4a126e15d960a98134aec747bc0e857618ad645cabafc175090a5bb2baec41d06760deabadc2150422068c2e65759815e52da35bc0270d6d03d60ba80f4aeaf36d496c80ecaeab17d430e57538bea173aa70c4ff29c1157e0e3855eaea31d54398574dae9a48c2ba7d3b52e9b4e64992574b835e2d7aba4c1af21415d1e29a8840ae8b1cac8c380ee90df141c437523d824648f2ba1d2e507f148a60bd922900a9) (q (ReplayFast.packedGroup 6 0xe2ac6dc1730096000400380030052484470386c70d821eac397854f0f4e38542b98e213133106c12d921aaaef62ec7045281a8525fb277cd899318536de206837a906f07ac70345ff8bfe07e470f80950dc3024c70697a9012238141a28e1700be0cf47098347003a339470c840b1df210543708e1b0a4e0e9421988370e961d2439c87371b6e059c0b284d51c02380c94084a701fe55dc09d46e1a66215acc4d41f99c1e024c0fc8e0c8bff02447028389070e120424d84a71c3638043708e090ae615ac7108e1f2682623c20d85fea683093cc6145ff82ce012c29385ff07620c3c21c46e1870e129c70084a109020e242a78ce531be636c70f8567230a388412c8d430dc2380c9a08e10b1bf025470c841b1c42535cc6d8e1eb1bb19ac70858db83c6630ac6cc17f0646383ac6bd4d71c3d635615a8e0eb1a74dc410c58d18ad6073ac67c0291c0d6336363872f0701625e2128e20a3134624079589589160e02b77c00d1c160e0c2a7937aa69f38340fd8d2aa4a31ecc1c347bb855a0732075c19b1c1601740c98e071c025bbc2458e1d0316153c67298950f76385c0758e19013607b470647bb8336067429c801f2bae1a06276934f2fcd03ae19d804f005249443dd872701d61a02c4ac1931c0e625c240801f071e625470a56ef8336382c0c98e0704aa38841248e0d312e5bbac65c1fd1c1d62de12498b6b193026c70c58c78f566316c558e06b187024c70658bda5520e229d8c60527611b860b9804b056e002c90d92270dbe003c0e4400b8012002c370589d82ce05a470082c31c21625e2b48e1f312e34ac049989cb12f15a40fa8e1eb12b122cc40c66b1c395b2e16180ff01625b2abc6c09b1c32105420b84191c2e385470e92b5868a4ad2b77c0931a56026c70c81db1c125e34b7781ceaf1b024c69581db1c12620470a978d039d620604b8e05012634ac0b3805d0092026c70c839d0e52122cbd88e1d0d261a5c39b98c104aa6204708578d803e0e22b77cce5082a105c20c8e171c2a3874c3b978ca453339405a863f003615bc0e745718ae218fa187c74d0e921b04b77407f80b601fc0008e03061e48a4a78c2e526a704f4099451382d614842894023af6201540f28e07004638240c996f28d37014404b8115316603ec04d8e1926a64b7c70a9251073a1cbc34d97b100aa07947038023312e38229a9c09b1c32025c7028e1326a600ac1d486930d361c8c3a88db70866135429085171c3949be0b4824d0e6d13ce1618e111c1e0b04c5980f7055a3394c5e8e1b021238149378e0b03361724a789685281615bc279526f864605a402e8253010e480438e813d24de0c3c70182e5026553c60cd85c929e25a14a0598950425630602e8253243562f60288e0f0966047c04b81f71c1962cec598d2b01f6383cc608e19082e105420d8e151c2e3884bc685733179630670798b31a5603ec67298bf1c2a108c20e84251c3a385c71098bb0a2e382427682c10c7e50542e2856f087617eac5fcce5070e4aa416098bd83ca3822c59c10b316562ee0f28e0eb173092cc5bc09b1c1962d6211842531023872c59c107316a62cc70c58b581f6105c20a8e1524da385ac59c095023d62c60f08e08b15f52dc70158ab83e2383a37bc343267509ae027841500be62ac1c883991c26386c01d80931c1a5ea4c5787370dae1bdcc5184311c1e0c9c13581df03d6086c70486af1c0d62be0b3810b1c0162ae027841500be024c70697a931561d3490d816902d6059c7088e1d1c0262bcc36989eb15f1814c4058ad85863822c55c4150676485c1be98998a9e6264c54ce071c1e1eacc53c1df1c115ea6124824b049e382c70497a91c41629636b98a39c1e6286193817eb13f042c70d589d83de3832c4dd8911c1162660f58e0eb12f064cb80589589d64b92c49c1f71c1d62460ef8e0eb11f025470c588d89e246423a7c77b0e9d622e24080eeb11305dc0b381651c02380ca609758b10f383c0fb8d2ab10b4dec705588383da381ac40c66b1c4161fe97d922eb0fb01bc0b1587bb0f6378c1ce9116b0f70e441cb8df49d675724ae745258a4a2702728ce511d6561e624b863eb0ef12848f74fe596f6238405f8a089fb33f947ec4ec39ca23b0ac3ac323064a394476c4ef9b0ea3be41f18e18b0eb0f941ef8e16b0e719140c981bcb0e35cb42b9801f071d61be0b3848701e561b620b8527073210e2c35c03d01cd61a602280e6b0cf042c16457758be65dd2c32c6ad081a00441bd41dd83ba40f483981db1bad0776c3281e903ba363ac32d00903ea3682b5ec1d32f1e3db20f9c1f3202607f46c541f383e207cc6d85699a6b65a64b5e586389ca04daba2c0b50265371e6e398652e8a618c6e398652e8a3632c32cdc703de07d40ee8d9eb0c7078c6c5586182464712c2fc39d0722379ac2ec3a7225d50b61fa84e32859616e00b9838b0b305e48f45857840e405ac2ac4410972119ab40c3c52d021362a56c5e122d14ebe31d85749ed7018c1f64f658afe0e8ca564ebd9c9e050c7b54eafa75e3aba725ce4b1eca050c75e574583d207ec0fa9006a4cb5b349328226a8c319ac27c4e4d8286393275cd4611d711ede0b680a509165d143db58538e1e48ba364c7b70d9204a2bf0c5352fc1614622884fc8527007c00e8292b09f177c92952e1803a115c09992e09003) (ReplayFast.packedGroup 6 0x38343718e130d5a153c0f598a88dc7001401d96f3032620da356c4170722462a2e3c0911c0a09ac70b98c30db60244702810b1c02059c7078417009e001412783273146486c0bd852100b604f4c578e1c8b8b33942e2838f30ee073a2e2c01f039d0c4e0fe81f11c3e381c2b487aa860b4aec70e42338ace16920fcc33d29ad03d607a8e15039e153c1828e2131b64b2a07ace0f31a2387c04981fd1a5503c62ed82468167026c6958e0d03c26214704400ba3ea620a002cce5003a001470a80f11c0602d405b800b084a108c20e8e211c3a385c27885c507b5002e1198e0101ea382400581672451002e1198e0101ea3824c6a82331c0202cc04f800b1c420c4c342400b84663804059809f0d0a001470a80f51c12155c2f2800b1c3a03c4701801d00ba017c1788e0b1c2e13c41ed85cb0af903d607a8d2b01e2380c05b801d002a006c67281cd039e5b642b281d583f2387a07ac0f11c0602dc05a801b19ca18fc0e7856503a9002e00d800b1c121eec0058e0901ea08cc7008175000a385424580f11c0602dc05a80b3013e3394913805d00be382c70b82f91d8a172c31f40f59c22001470a809f046638042e380f50d8e1cbc360800b1c1205d4245804b0166489cc6096ee8b8f002c9a08e0880171ab40028e150b8e38842ab82331c0205d424580b3013e002c91346ad8466635470045c7846638040ba80051c2a122c059809f0d5a0c4e0788e03003a006c02e805f1c16385c2e4821902620f6a094c4232dc903c618986e31c4204a470482331c0205b402d80051c2a02cc04f809b1c32105cb72868501e23872189c2331c0204a470498d51c1a04a47048313000a385420b8e19012a171a371c2331c0204a470498d5000a1b8c70a412982521c7c00d925106251c7e0028e15084a105c7108e1901360254c428d2a8253001470a801b0252073415698b5062504a60948e1f0ad24d040028e151c421b8e21283138466380402d816d013e02cc34241299c22001470a8313082e04a2189c233000a04842bf86e30a9e38040b6805b1c2a012c05986b10d661c7c397934102520e6c1be833b1c2e40ac1898e0b05ca172476246e3a75e15d431c80b8800b001415682331c02006c0e68571b1aa3822078c2b731b900160028e1901e2025469540f181e2383400e838903c238242b581fb1c3d03c6c648005803a0e242a78387016615c470e849b1c3617fc695934f01e20ecc70686c5230e4d1437186991c12015400281c8a69f00741c380f1230e1a649a798b08ae300741c4854f070e115424082331c0202cc04f8ce502ea1064913805b0016380c70480b50ae14d3e01581fb1c265d8470f534580364d149a740f18466380404f848101e14d3e1198e010166027c00e8ce50136024c04b8e191a5638140b392110d0a461c02d80010d32380c02a80b5016e0ed48c28e1ea68b636ca05534180361eea928c2ad03a148a67028091317634aa1e5c1e303d20f2a366c3db07ae140427b45c783c234aa2e2c5c50c7d08ce1198e090a23383cc4881e507971b34706423381ee0f2a094ce19013602549a740b38466388405985f90252006c0e74233816604a400d85e504b609541278e111c16383428881cd039e4b4c2eb85db04660c5410845118252006c0e680b304aa382c2e5824f1c1a096c70885111c2a04a40428083013e006c67282ad051a0b0c31f8e0108b2073c2a785c70d9b024c69545c7a5964844709918722e236fc34c8e191c0e0e74bd84511816604a467285111c2e1b342e38e208d9b007400d93450ae6171414693408b8f04a400d81cd0a22385c05982551c16172c00e8ce5051a4942288c0b30252006c1e08511051a171c70882c30d9a48a471082551c1608442ed92d3039d48a600e8573071e115491480b88b8f0a340598129003a339412d82531c42382c2b985c726831ecc1c746cd8d9a34ac094801d268238842b983888d9b144409482c3051a00743668e19316e382c17c80b908aa0e1a366c0830a2204a41618e01055a027c90891870d325bd4146801b0d9a502eb968e208d9b02cc094801500360954705820d0fce06fcc67451182520f2e00d81cc816704a400d81cd025202cc71082551c163b1412d831b1c2102ce094801b0166086470582491c1a024c69581cf060b15a40ead8cb1c3d02ce094801d002a006c672960b0166073c2b7863e8167007400a960b05ca04a404f801b0166116405b8e0107b6380c70b81d50a9e15cc70a82ff0d9262020eac1d50636502c1824129803a00547048257049609447088e0d1c16024c69597372c160be409494eb03b6381a094ce0904ae384412c8e21310238241288e0b04b238842e48e170b62095c708973705f2380c172824b1c1a025c70298b91c320214041809f003a148426b81290d9a1cf43be83cb0a220cec24083871c295cde704824b1c1a024c69582571c22025c70298b91c32094470582591c42021400e801b19ca086410885c704da0c7414687b30cd6637c2fc8e1d01660e3c70097371c29637e2e3863eab130a2cac495d6b15b012c02698ad1c01636e20d98c8b10b38340fd8e1f0ad21eacc4147a782e6012cc6d87e70d261a5c39286bd01e6484424080090022626471098711c2a105c3d398c10a9e62123f3cce50056384c1a18055073a0ed41d98e151c3e386c3f3856b30f2))))) (q (q (q (ReplayFast.packedGroup 6 0x912695c5052d2514466c485211bfd037e06f851099cb0d74ba548378bea19ba40ec5df04de188a3f3d3210dc91eee1ae85448f4f0d94a5f4729af124a8238fc67717151c6e22493012f9211dc06d80cd070a537a371c20505d91b869db85488dbf010c01c811a8d530a048f6469ba1b242541748f9e8bff06bc9ed45c58bc2091a2b8c32b0aa7025c1964511836a003a279c677171d129e137832a893361ec1d48dec87970f1440e93a2862709ec0d8980d040e211c0a1829e861f13349804305817e50f423542b7897255e2135c1a726ad07262cb854c81eb176c10685d281d70f4494e40b3836a0394154407f8bc24efa014c0a92ec9008e78081411c4d003620585e12322002e2808412800b18dc3344001801a34acabb8001001a34ac0028e1104b638841898e0e800b0004042800d1a56002c00298c4800300a4706800d1a56078470480291c1a00040068d2b0046620a014c0010052385404d98db1c32388420a807f1c2e38241a283cb31ad01fe0148e150832106c70e8e210ae61712014c00d082e109470c80b31c41008e0c9800d1a56073c0118e0d03f6387ca178569312e3852011c09b31b6386471084170ae63852002c193001a34ac0028ce5057a383c37b81f71c2603d47064001801a34ac0028ce500021444704800b057a383c0fb81f11c1a381c0c9826b01ea384a005c00b1c02003469581cd03a647d470381ed03ea383470f809b012e15ac70c8e051c2a03ac394400f85060aa2000c00b1c02003469580491c2205cc0118e0d013638640008e09056e076c0078e068003008c70680011c22003469591f51c0e00a40058e01013638640b98049039a5e3c0ce8e0b31821a5c3f340238002003469581ed03c2008c70381931c11008e0068d2b03c2073470440019c22008c704807f0002384c002805d1c16066c02f8e172ede381c00698ab1a55000603f800900020ab40058e0102e60034695830f1c1a026c70c83a923fe015203fc2ad001638040b9800d1a56012439b921b0dae1b0403f800b1c0205cc0068d2b0092001470c934d01363814706920b064a496470194f102f501fe0068d2b039201fa135c1930ded07260068d2b0092002c700817324361b041568005012e381490587a71c1e380c14493532401008e156800b1c0238440b9800d1a5601240ed81e11c0e383404d8e19001f008c39b921b0d0a1a4c36f8003001e00ac02a81c91c260e742a791731c29008e04d8e19001638040068d2b00ba002470592111b7e461c70986990055002e01180fb00161264704400b8016025c7028023060a38542538e1d02d6026c70c8419093e386c293800d1a560ecc1358049153620fca2f430584d61c9400580971c0a026c70c8023090200346958005073a105c734975d0702388470b854f0aa6387cbe08e0b04a21aa40b58304893309ac392800b013638640118481001a34ac67298c70a9e509c2528e152f1a4d22135c02319ca1444704826b1c3612648f781cd0016026c70c80971c0a008c1358e1b093a387429085111c121b5c161989d31b23842135c00d1a56002c2888e090d26026c70c800519ca0eccbd8802b1c0e384c8fa819305821bda005c00d1a563834c58802301f63834006800b1a55008e0068d2b004601fec498e0c8047001407f800d1a56008c70882c32aed008e2b88e15000a03fcc5982ad0046382403f854f0aae154c7108e1f0c2216a203fc00d1a56076c70380971c0a05a402492cb1c2636fc1358e0a8047025c70281690ae238540068d2b013638641ce800501fe62cc1568049318e383c2a7832325961a6c7098e17004613cc34986971c421c6c03f98988ae3001470780ff001a62fc695440d89ca04d2187c00d310d09aec6086df283d0756bc591f4801b075404a8e19012238143718e0102ce012c0498e0d2f520c3c710800d1c2a159ca6b93130dc2385c70e93670a426292006c0951c320244702826b1c2e1b8c700800d0902122c70e840d00b620da206c0931c1a5ea43718e01009602447028167012a386420b921b0d8200342458e1d09020c3c710826b1c2e383c28b84f10cd64cfc7208e10801b024470286e31c02025470c80931c1a5ea420b8167081a0034a5a920f00220ab41c1854f03a615c2006c0931c1a5ea43718e01012a386420b80911c0a059c206800d1df20e0a2e3c41702ce0e64243871f001a6192187c0931c1a5ea404a8e19012238143718e0102ce012c20d86050bfe38542e38e1b30da121c18745c79c2a025470c85c731351c7e1cc871e8bff025470c841b01263834bd480911c0a1b8c70081670096383c19385ff1c3a1484c5086d70e6e017400481df1c16483470482ad2f1d1b8ec4787bb012238140028ce50dc605ac0b481651c3a384470184a71c2a09ac70b988909e20f5409d82f728491eee04a8e1901221eec70a8e0504d6385c3718e0502d6059470e8837a7fe380a3ddc0911c0a17fc70e816b311e1b8ec6187bb2f5209740488e05000a1b8c70a8e0f064e17fc0bf8e1d0dae106441b926d01fe385c9b398ad066220aa41bc0911c0a383c193817f0dae1ddc2ff926b1c391eee0488e050a4e627a371c10b1c1e629c0488e0504d61b8c70b471f82ce121c6db46e38122001467281eb1c0e064c01c8021069647d4a6681188b8f0244702826b1c2e383c2e392170126) (q (ReplayFast.packedGroup 6 0x127c07f40c787420eb4873965b21bd0316774821b313637440139899018e031409e80a101463cccc4ed2c71f35626610d989b1ba2009c35c86a131323a34032813d028604cc7cd58998436626c6e88239313242a2c4dc08901223a347eb8e63028a00b435086b9018d62660f091f520d9625e14091e30c7e11c49455237808e064c0de978f0502478c37b80d12515486e02e82492435080e91b82029b7f09940d58dbeb12b0d7444f87baabbb06bcc4385872bb95d4625b91a12ea20ee23ccce550a5a1e62c49c1af0b2a480272ac5850a5a3952c48d18b0af9623e2c38548b11312ec222850f0ecd621e16d8d2eac4b161c50251e9824647a42919624ac33048cbc497230a3a586437d4f6faeca3dbcb5741478e261c5c3ab86d30ee6473c0a3851d2c49474ea6291d32ec9621633e8b36b10719ec62b588196e261ee33c8b78b0ef19ec59a5865942619f44fa585f8cf62962c29c67d17bd610e33e8c92b01b19ec49557d38e261d5c8e757c98cee2beabe1c449061e1334add80cd067a11dabe0c5f925a510460308410af7b193c0e3852d0aba0e841004e0f878a383abd8d37f0b5503f600e801901cd02e607e80b8af5f16642d08b50af530e24a38578d867a56eabc4c12323635c8c8d88146af0f048c221976baed65e62a1ed43d239d5e068e9922eaeeb1d4c1839852aecb0c24bcc538d8c764e32bb0d745236604caba9c27b0bfd5d2e13d93daa733114428a94ed258e12aa16bc67d1741095e16b8a2916d60b3c558425384ae094c829446b88d64e649df5743a7320a7a98dd3f3093a4b1c98d57378bea60fab77c6372ddd5cd633a867318fd02c605880feaddf18f4c6956eb826613eab72c67918790f2e287842b0795033606680db0041517629a945c948345a452056e388466252b62c39b30bd4b861e692e0ad5f0b54b9a56a1899e5f0a84dc1e121355a0e2f08eecaceb0b0c18e47c7846a1f1ab0fc0390d5d57e62d19774aa931414aa455e18a6a5f4aaeac1992f0157361379786ab771334be455778bae5d4aa69c5df2dd5220e27f8882a98f175cbde4e3980b238e2a48c19529a5518e2eb96c4a8b3177cb87419b8336518a9d9c1672765426e12e909aa7071914b7151e1837206f40ca97c6a32b5abca488a50a29f010c8f046b1843e5eba206c04b02e61ac20aac0a902aa1032885c4f107b5126624c987b07420e641c98de08933126488583ad074a37aa885d10b0766377224cc4992219418ea2c90e68b07374c04a90f4897314b42c184b9270529ae06e830e94d349441234a658a2a13fca7795751105297eb50914e94af140cba14a4d8bbe4aaa520d4ad07f1157e2c7855e9467166c32883790a5a071c2ae48af94ae22bcae64a258c7a54dc2779194915f295c457867914d1278e3279062915f297c52b95d52e42225453288af0c9a57e2457c8af13c6286632e89f1a9fa255630897cc915f57e44f8827f14ca14b451988af14ae2554c278a190d121e443a9876f247a293428084ff298e289250cc4412aed2556532852d12aa071c2c38e530f021e342ae8379143128ce52b8a330a1a29ac520850f149a50049fa8a6513c6297caf085df12aa19b430581d3037256eaaf0ca572ef65752535ca5726fe5752519d5e114d628ccafcd37f1481576e2fb94fc946728ccaed5539a4125a0a519d1af2a720c6432e969b13c6168c512865114be299450c835906f24f648dc8a32abb7575452b55779466111470b8a4caa97177c13792512dd54e0e9c1919eaa7f1bc4117553994ae12ec50c455f8ca20de42af553184ee1ec2a78d3832a21537eaf58289063654faa66c52d2bc517b63bd85eca98f49645195383a7061d62a39c52d0b0a156224cc499225d4e1e22587dd24a9390605f846a828f02fc0a34a058a8e4edc9df46cba70e0b7c1708a04824b39043658124a8bf1ca4bbe545d8bf24b4c2ea85db22c9512604b8622a85f141423b541f808a51caa05c2932551069610781a4a7ef0c5ca4253bf84f60a7a9d7c12f2ba5150e0d795390a854e36a6182c8a6db1a3c90553678cf2264a9a9c9770cfa264a9a7c1232f314d3629687baa69306bcb325347863215c28b4c5d922d14d1632782b88dc719bc2e783070dc54d0613f87b0a67f145428093f6a6431454980c45125d54b9e1b984aca597478c95080d90d5d4a0e0d887830dfa576c2a3526b83621e0c37e98430a8d496625a9578a4a306e40de85df2485366e89f928283bb07746cd496392c62f3c1ac8c10a4530d74900522782ce05f2905c52d0c9a18c2900c27b2ce947fe2b481d2a3df160ca2451ed9bc20f846ef4f479c523d1a8c8c061043e42228c5d2a9070d282e50a8a0b06ba283284ac045251540ae05f936c9ff7104c28083db08153be62fa94fc9d3b0c743384e6988c6031a713c0a30d6d388620f93469c3f057c01e815c82c3010c01f8160815b02b4aa54795a0c61e54af14e1d8b6e4e341764e1b8bb6494a70cc2812e0e4b9a70bc5df280938567fd8fab02823a72709c0a9026938460d78599298d383e2cb83590a5e4fb472a4e0dac3e38320eec1dd03ce07ca706d53114b5366e0ee81f303ca07646cd4e0b8bb25172704c01f04211b860d786e10541381e1e8929a9c0b168cb254e039b7242a41d490a49c030be4a144ded803600540dd4dbfabf2151a6dbc5db041a) (ReplayFast.packedGroup 6 0x3c9c78382bd2fda0e6408c803731420cd41a08e2906f90b06127825b01060254049809101125edc0818e7b21663f1c76d8527005a051496040f78072064c0e6809301ee0cec79640f78072064c0e6821b010a020c0488089049a0b0407b833b82065c0207bc0f700721eac0c981cd241a15942a7809501220224c398f611c663d0c1cc82bd2fda046401b98a1066a0d047ad8e29250a4b3c7a742c1821604447888e331d5a3cec0168145064e4a3a07bcf632f6e4422040c21b010a020c04087ab03260734156809301220224c0397c7067639c41ed8f1f2f6e040c08582c101ee0bf477e987d21fa400c86790a30266391c9014e719cee09541278fbf1ce2424496d81111da939de7428249214639dc7e1811125b63b5a742d0cf1d0a3f4408892db1dc53c7e04983db1e3d0cee01c87ab0aca064c0e6854f012a024cc39833b07b63c7478fcf1f04923cb278ed7b70cdd0f6e049825b04aa093c78e97b721150cee0428083055a121c07986c70e5e0e0c1c0833506760e64b5192bd07b6450412a909ea13b4274861825521194276124824f213946260ba848b23125b8a7f1c16702e63f8a721c05900be390a909c05b2425628631f834b006d627e27696dab13b3fc4c4d85c722460f94754589ba2260f9474d4ff19fe20f9472f5143a2460f7c8a14f518b9a3d42c4cd2bd1c253f6e20d805b02da484a747cfdb1d1e05047ce588f8cea32ca3a7c4390e9e5c1e20d824f0c0a17ba1bfd13506fe4472a38c4ad28e218f4b83575da25e181485f5717987a16546195239882a0f84219923900d15c3619b9218ae0f590cb8b4ee19d063f3c96d8ee0a20b44147e8412980b604a2b2ad65505aa0b645c45655959e0b845415219809e109490c560b819a11eaa35c281058d50e62228b6ea71304f4a5b4f079e4e3c1c2938f28a5a338b4a2f4f519d8a090a1bed28508661d3490b837d1e8a38ac9678f50a57b18fc7acc45908ae00827a3c039037938b61a597069c5338a47a38e2d07ca3d62942c6a10d4e485c3a8837d08663d542938f0aa423059c9084edda5b63b72923c2db11c148feb868b6aa41b064c2ba81bd0a6e517a8fdc16725a144b620b841b082a44b2882c5c7218542f68828487064a42f28f3c425319a03ca882cf3d090e441221cc41b0c0a10e287ad86f090e633286ac3272419236e238917c91a706bcad1920a83b754140ed88db112a43d446f41dba6fe23549ec88d322ee233c326837911b2166c86a835b0a5a1d643c387330f2615241de81db0ab943d633c88d6a1ab234c26788cf2a222352849c3d32c153d061ac96549e0b45746608c91096a31b277fceff02ca05b47824effa8d63bfa760c5db0a7a082c2e747c9841a1f2275ed875060e0c8475e8ec09cd30bdcba24c0d977630341ad8c2e8d7f062419946bb8a5a06bcc4746b7a3ce196235ac31705f91a0e1f4888283ab0ad47a04037806e5f920cbc0950c3d063e064815a818f114425540c592c630c2060c0392571009e77480272dea03049638f9b01460a548f182ab054e065c14380c5215202349b091f51d1a424c836802d0286063c02680c71ba2075419a8021008e437c19b90e701fe127c35b90f483ab028c02d8682818f031404990a8818b0aac06096f523c6009c9638f9b1dd2031c8fa906d03aa3ba401680c51d19075610d829503aa3a340f080891ba1075605181d4818f0a9c060863d1dd2009cb7a92c71f36028c14a8d11018a5e8c7469093005a050c10f92848183031c04580c086a707b46e840c185563ba4746802d1e66028401396f5052a030410d82a7050e04cc7cd81d582864a12060cee91d1a00b40638f330142009cb7a829506a642a40ea906d08c6435495e86bf23f603040a18f9b257e0a9a231c32928720c721a9d6f526be3a3477480272dea0a54849835302863e6c6f6813286a7087c774802d1e66028494240c79dd23ccc7eb8295018e603c74640c782ce02840168145018247f435c86db248d009eb7a8027054e0a1c0a78089004e0a9c14396f5018e053e0ad81630a0604ea063d1e3055647d48368dd1018e078485440278122009a063c03f04724ae2062cd11011a02248548dd123c60a9c31e942703c241b2013cdd106a63ba401382a7050e0aac0cb91e3027a0a540629333029e04242408e8d21ea031cbce86930d2a1c948fd8e6921be5dbc023965b2eba43c21a9cee91ba2009c15591e3027a5bd414a8f3301420d4c0c280c11f361ad435e91f520da48fc18e90d486a73ba414a8027027a028406086bb0d321ae435086b500920a9c31e82ab23c65bd40a78e8d00b25e7403280670436118cc4d90a921be4d848fa835321264e2483640c59dd20a54013813d1f36028c06086bb0d32478c15382870556015406280c721ea626c86f83973132439ac4dc197008e06ea063c3ad018e011c86f575daeba439a231c0a1005a344406086b90d42019410f97a3212503168f182ab054e0a1c14a96f5036606d4062845d04363ba4c4d8dd1011202440858e8d1fae43d4016814508c6130486f92c12de60d9c0b2807f3139626e15382ab036a478cb7a96c1066a0a1c14a81b3018a11747748051004e031c87a989b21ce0e5c86f96f306ce43c41ee807f258e3e6cc4f81091fad627e77480a302ee04fc95d80c121ee1ad43918e20b137031c87a82873133))) (q (ReplayFast.packedGroup 6 0x247a382812552517a004c7ab001215a407980ec81ef0e54c2e40f38126024419940ed8cba17dcab04085a24244dc1c891468107390405f9742810338f475e98751d8500de01b8b570ce62d6201bc6770cf6301a004c193007207343d5854f012a024c048808930e648342b2808101e600dc2598f1d28e200240428399010603dc0b98f2301da3c220b9c3990d5a0b0490b8e251c461d34293843881ef38cc1608f4e8107105c1cc82ad0b8e121c8c48381242e1d34041843301ee3fc2041c4b301063974160911e81ef10e42198fc907ca393a042c54f055a02147868fe91cb2400424383370726016421291892432350c19d4085896651c42a782ad01ee0214b158173090e61bc363872f02fa1094a32920e82fb44741c9837e82e7153c7b08e2f1e9201641c9970d02d2059479e92811e050216042848308462f544308393241e3d2207bc2ad0a3a020c042cf5f22963a8c243842500b2483a041c4b30109002601c819330e6073401b84b30f56483478e94710aca03cc04a809100123fcc041851d2262021628b931722ee2f72041c039012a002489a87ab032607349068037096615940418421010a44a2041c0390f56064c0e6920d006e3c7404a80091ea602447f9816701123a5c02c804b01021594156809330e6483c39b868524261b5c0508fa702fa521c779813d217a0af4c4c400980721eac0c981cd241a00dc78e8089012615940798081055a025404880831c56395c74d8e7d1d26012c0b385272f2e0e9421c874d0e921b0439b80092421020e78e80831eae020c01c8193039a5c0401b80390326073404987ab241a1594079854f0122040c7a28f0b1e4a0e94076c5270e9d020e02c8037096600e40c981cd01261eac906856501e60204156809130e6012c07480831ff23f2c7f3841b0c0a0e941f28031086a492c7ed874b02e63dcc34f8fe100ce0af409e98990231020e0258059006e12cc01c80890326073404987ab241a15940798081055a0244c3981670a4e0df4041989d220a444c77b8031015643bc19390d5290e029436c86d71f521a7c39b929f00ce44b49c4913a8107020401b852702ce012c02c841b0e6e1a7436b94870072064c0e680930f5648342b280f32c3e086c95990b7064e436a01bc081012a024c04880890106012c01b80ed0706044474c90bf1fea43a489c805902ce0c9cbae841b01ee1be21c1c03903265c040e6437d82ce016405097570d0a106cc4d40ed806e020c0c981cd055a025404880891d2e44bc7f981111de603dc96d403780721eac0c981cd241a61cc0448091012602541568565010203cc04180ed006e5c0219dcfe31eea0f6c7ff40378096014408890c72292160c7fe8ea1006e02ac212832702ce016439b9213241e1b5c7d6848b02f6451409e94b7258a0d3a079d8730326625c0de40ed810602043d58193039a153c0498091011203cc1be833b07221ab4395872d242e461c3bd874d01da04447548e5b0a5210e2076c54f055a000407697071cbd0cee20b833a86fb064c0448039039a024404987ab0a9e020404180f3082e48342b282ad30e60164160837d02220e0c76380a10d0a05b40b981751ee23f7c7f683dbafda3804af394288707105c02581670d661a1439080a12e0e3bc21bec4170096448c7f5816727610cee041808100721eac0c981cd241a1594156809130e606f4b8082810f420444c4c8feb1f42059c90942c18d5a1c9c34f86af04364aca079c0392e0204448678fcf1d0642ec0b3805907225c32041c039032607340498f1d06fa00e43d58193039a483404080f306763c7402780390f5615940c981cd012a024404498731c623d8c7ae8f0f00b210943028119006e3cd419382c1057a020c1a1840b1c523d2c1c88b4726de2efa160d46b1e7e06dc0b4821b0df103ce04980f31e4a042c85f40f381e603de10d961e81e7020404a8091011203cc7aa8f571e1638ac7a981110c0a3aac7988e63064e1a1c35240f38126024404497b70206042c7ec8ef51d32441c7fa81452c2102060c981cd055a024c04880890102587c10d80f3058203dcbdb810b220e093485f42c18582093c74d91391ff24b6c0888ef6858342fc7e58e7d02223b7207bcf57049e3c92079c4b30126020484e80390f56064c0e6920d0aca587c11b80892c563d44042c66f0107064c01c81cd012261ccbdb82bd31420462040d61f010a00e43d58193039a48342a782ad012a024c04880890436020411b80f705820f6c126808301e60cec80140f38112024401c809503260734156821b01e61eac2b2809330e65c0408880ab21fa442419382bd31421bdc7a8840b2246450c18a8391168d03ce8a490011d4a044496d8efa8107021404182ad090e03cc363872f07060cd4a2f81bc87b7432c7e88e85073243d2160c0f700721eac0c981cd241a0204041854f055a02540499873049e0b0424391e707320e4c91b90b88583093c07b80390f56064c0e6920d010208dc10d8565055a024c048808930e60b0415e8e471dc262841ed4e478072064c19d81cc87b70c6c7a842c1849e096c73d8fc7216a4b6c0888eda81ef024c07b825b049e0b041ed97b7021642d21edc03903260734049837d9e520cee0889700858303dc127825b00721eac0c981cd241a086c04285650a9e02540498091011261cc25982c11e42) (q (ReplayFast.packedGroup 6 0x215c1ae8fa3006e03b46038bff05ce191c296910330660c6413f8aa284ab095433382eb119a14d4be0919312c523369ee82eb81da2334603425584aa464c17583d5069a258c9ee4be9836202fc50249638c8218fc2fc857d2fbe19ba175ceab04aa464c17585af2fc115565ef867517d111f65fd867517d50bae12a91931a4260bc23e85a50b3a0d9c22185551626301c5ff8bf912c6191c2968fa321320bacc194555888611f42d2859d06ce215c1ae8fa3222242642e082eb0aaa17c63398c008aab347429698330aaa19a42df912688fb170cc1785a50b3a0d9c75e885684ab11f412a85f1177f2efc33c8bb68be3386c2f88eaf97ce2f3e33c8bde8be34f4c1e185f1162b2f3c33c8bc68be30d742f8899717fe2c549fe4c418f7609fca224b15896652ec4d6c9ad0eb117c69fe84b329761d643c385810cf22fb21e1cbf905d319e45f5425588fa3aac9e983671a4216742d28857305e16c4221835d213231047d191150786170417482eb220619ac2ea91270a5614ec12a9833071244442aa85f12f3d170658a8675161511f623e8eaf0c8219bc2e086689d5f3aac23e948506ce16742d28857305e0d7475785c10cdd17c6ae385f085cf2c4c6038bff05ce191cc1a4ebd86ba3abe68e86689d5b2bc44fa8b53254e2d2a23ec47d0cc6176cbd14eab978219cc5df4d2197ce33d63398be89883449488a84d71f45215e5fd867317f111f692983670cd218cc2e6866b0bf216742d28d2119ea349c68e84d717c231045e2407d8c7619ac2e7403d80fa4f8c01e847c85bb215c17c82dc90af17641e8866b0ba103ae97588570c7203aa754c1b121413a9626794ee81d714041e880eb2f5613e2751cbd128962fea750d13f0c7d3a6e266930a9d3317e4ba34e978a0249a2749d5432af13a169ff85cc9d0714ec1ea4e7b8bae5d520c7c12b031d39de1b1942e9ce3072c2bb4e5f8a6a176cb8e85d49cbb47b469b4e5b872e41fa72cc27b23dd395e22093409c9f3ed481d8521206d392e98a83f89c8f09fc0e2830b057138f61cb8ff29c6b0d6c29694f09c6714b4b274e3180c608ba35ac2830d6938be05d82a69c57161ca234e298b0e515a712c4ff2609388e03d85c49be3038cbdf863d054d36360ef8d8c9aa7354c1cb8f0a96df40cc8048557207d2ad62ef938a94ef0acc1588f1a83ab075483c4a718a6a51422c0c52d0b021512505c12f14164bdc8499540941718f47ac88f3841e0c0a002c5db000a4bda189c7810f161c3c37a87050625233633a8bf090df1114c3047998f3233142cd8c008f33163c2c38bfa8e931d246fc974122651d3e09c84cd263a03748f182ab23a215c48fa86f981621ab635f84638126118c08a43cb84da1afa0e4c63b0c7a509c2bc413981ba0aac98e863d08f611e428291d110de0a1c985813903924f648f186ad07961be421e86750e9a1d3c2d78673193224ac56f812305b23e7a3a6c04725711c9ebd185d28df3011c0dd86b38312514a1e5c2ab050e5dbc023965b0272069c13b83cb008e069c0dd86b318462f044808c330246166c37c87270b5e30f42188fae8e4f1c9ca2946b386a21d345fd88f317d21be43a786b28e4f022c393474f8afe20740be474d88561d3449a8ca302461be47d68fa7073e3eac7d783c50b5e16aca638cc88e9b10ac1a8859b308a01843a686b30cf21be43938cac8e9b018437c87270cf22502359c1230a9a1e04387838105dd0f2e1a891e3125a2fcc5708cb51936048c2cd854d0f021c3cbcc8381860e15c20e4d31d0c7a03741c0847d09fe11ec26694bf03924f6415581a704ee478c8e886b30cea2cec53d8b1516362ca4596859b06b2194422283cb0a9a1e645a18781167e46fca6383c122ad1d2680f96c51be11ace8f1817d087a16bc359872d004e446c16c8a7114de0d6453b472d8e5a2c0c2178b128e5b10ac2188b188d672cec58a8b1b06b210ac88d43818392474406e931d27b20aac0d382870c7a1ab41a8804707020084aa486b316762c5458d859b0856611403086f90e4e1cae33c8b448e4f09bc2ef881d0b72090cb8985aa8df310f404c94528d6719d40e4438183920e049ec91d10cea2cea1c0c0dd0556011c1a881c923a24c749ec81a7050e18f4356867512ea5dbc0108b152a921acc58d88cd0856018cc2283ed0b0a0e043a08b3f0efe531c9ab8b428d6703748f1850723aa58840c281632666603a0e4c0dd05561ab40e4804703761ab40e4835101ba0aac0d391d1263a0a1c8f18047165e2c2c9ec8b370b2e15343c387c30f161ba43c0878d2cb65dbc53a864b0c760b643398659166a5ef413794530bbe2cc42fb857d01163d420e4d1d1263a18f406e828723c60aac53a93d9166e2c2c35980212a922c5c32581a708f612cc597859706b20b648b181c88d671e9c0da8047007e2c5c59789712f7e0d6416c88c900c63a1a356c28526391a9613f827b13b91a1e9bd86ea8b07161c8a944398c8602ac238914e886b0fe4219c31b106d0f6e6588207165d0e0ec24984a86fb0df4757413f827e050c0a08eca827f000409f8e5887032d142c98b1486ff282c517835714410df67258145027e38d219dcab5059e2dba160ce91028a3f7210ec6f5044d05f60be859929d216845fc417d82fa5ecc603417d8b2a53a20b9c21d1cc903b63399818801300e40c99873039a) (ReplayFast.packedGroup 6 0x2d2c5f2c52d2a2a4c9a5ebc67d179f09ec5f68bcf17a92f4633e8a9a979f621c382920a95e32bc433e8b0a979b2d6400984910bba10ec139861f17732ee4311435f86be1c4c1794bc38c760a141089576977b0c1c9174bbb84de20ea5dcc5f70b552ece1e094c691e309c471193e7032a0864472c271107717742fa91c88df3531c2d54491962a155417580130df22f9c5898bf9088620ec4cb917726fe2a842598bdb0cba2fc4551850f0ca215fc4728a1b2bd2300c4ca88f102465e1c05f8491056650f24cac5092eed23965898be70ae20c1cbc388e511e120ee32094ad11e22fc49bf8bdb0ae2143c18383192f0e2a8a37cc55505d6004c37c872f132a2a8441d8bce95434dfc477c3192d6920ee8bb84b305d22ee4477827f154220ec05f8679239e264c5d9875c9773110c32e857f26fe14249c2977706322a8447793670cf22f54b068bee976b1764bfa4bb38362568a550c6791425265600982eb0aaa1cbc9a382e911ca2f3c9bf8571060e110c477899510765e1c28697d527b9265613f867911d22f545f78651024614bc4c6c7910e265e62477c679153523962848185263e035499e815c8df3155417580130e5e1be45e78641295a45dc259883b024619e45099831239e5dd42b8483b8cf223a237cc01305d615543978641295a20e45e79177096620ec091937f246619e454d85710df209fc18380bb2fa60bba41dc44322ee12cc32e86410bc252b44749347116a09fc9bf88e50b52194437c80bb239e47043a983c10d125f0429788ee8df34d1c2b897eb0df20a9a41ccbe111d62fac22193470ae2048c54e83072ed6143c9bf8bd68e5f19e458546c7821e0cca313d26d2e3d17c610e93a88b6b300cbea8bfe8aab06345ab867d17e1063633c85f0806f45dcb2f91e2802700dc0c68839180a004c5de8bb516062ecc5dc85b50886155444a8bba8aab1b1c297858717a2193c2aa85e50cde0c1c3974013831a00dc41c8c0510762f145828bc9179a14bc4c6865d27ea53f42bf85a30a1a17945e596810c4e004a4c6ca95131a263e222937f178526361e28bd1131d20ee0c68037107230141ec836717ee286441d899517ca14bc1ae8641153222545f1898d0b0e071ca2b843f0f025d8c3c6907d2bc616ccc699054932b0d743308bfd154219748bb83190afe12cc2539665035626525fec443131a22545fe4bf797c22c345fb8443078a397c28695ad0a662f44b4094ff1539397ea0093f517ea2a745e8c53317a1301632085f50bae11f45fd8e1b0efa142a41cc8391809348672981ab04ca087610e878a980b2d1c33e8bb697f75d6cb6d97a2907320e44cc498f97963814a0085df0a1a263c26c940f27412f4613f864f0f224a943cd959493332d2433e8bc69073063401b878510722664588d85316992666330899916a92a4e046815e933319f45f7498d8a5a09fc32793c32b7260ca41dcb090cc22c4241cc35d0c8217d42eb8447300220dc2bf830708fa081418e883910761e043c4870f0eb60bb48bb862f0966119241dc35d0f76515c2a6852b035e17345fd8a1690732c2458791d728ad1e165a8867d17d511f694d8e832aed06360c6847c8e5f14bc3c887130aaa16cc17646c784fe16d69a38a928aab1e44344879b0f025a449d48205040e069cae6898c88fb2f0433a8bb6888f47c42fb85d70a6a531c8c996db07aa15f4b8f97ed003209c4c39924d0c3d063601b85c116b211f40c685f729fa0d542aa844717a115469048242888f500428685f708863abc60283c504aa13642bf87712e5e1e74690435f84fe192c3c843558a6a531c8c98e5f07a906362aa847d1d5615445e84013979a14bc1e288391076179467a85b507b20d541af879b0efe1e1499385590ab606343638445088e004c397827306f6108c821812311c6075c8d7866b21891b1e36396808aa3110c7578c05180214bc12a857f1d7a17942a894fd2e5e2a944cc827f29424e8275ec52f078a5a042da850d0f364fd4552827f0c9e1e42757c59904aa19d45f74eab9d562f465e88675178d3aae77c835d08863aac6008aa50a5a09fc327879930653aae77c859908863aac33a8bec9d570d742968647306619d413f8a9a9cbf007cae14d21a742266267ac3c526212d6667a8b590cea2d3a67ac67d0cee2fca5fdc28110af5b6c31f4037806e2efa3bec26d0d85146605d9396806f3abc1e18519006e198458a46c78f22143413f93f5152919861e2835d088609542bf8661096652ec3ac87530f3a46fc2da963109b100de01b8591980619e45f745199d5660bc01b88570a322f9c601817d04ab0f141ae82548a3333d401b88570a321644c0c451986ba14641e293f9262218049f645198ce6301212ac6912c624c4201bc03704aa4f7432097d50a6a50a499e863e84ab00dc12a85f90a6a19b4a14813b267a007431f83d50cc6173212aceab305e00dc2d2859d23f204841b3885706ba3d3428c835d17ce2ffc12a94568a3347e41ae85191e9917c633d8b4e8a3317c41ae81210b0233d412ac7890eb61e048df84432976136c234848502ea5d7c363877d0a3210f488d403784aa18d431c863d2db600dcbea85f92f8251749e98e5f0bb6084495497672a1100de9ee8036919b006cb3f4037806e0b9e2d780edafc257848c9945c806f3aacc1782550b3a16942e0843f06ce)))) (q (q (ReplayFast.packedGroup 6 0x23b4174889508d608744c7801309b60ba447683c30f0a10442808367112a11ac4c8821c88d7140433386410bea6004336857f09c2139427187af25361734bd1852b04e2187c04c808f131e12d433e8b47119e0d7471f989488230f0c17480130c061e1426d82e9002623b4235821d132622544c784b508821774320867d16aa2d4c29785872b6e0d442da8977040e06ac72987810f161e5c37a85bb045a0f0420849938026136c17488ed0f0a11ac10e8895131e264625a84410cfa2d1c5aa8b530e5f161cb30421d969e2fbc5ea8441043a17747028bed179e3484397421d97de2d3c5db89911c0a177c10e935293232fb42c387ae88b304cc22c976088d71e1426d83c305d2004c47685d7300225bc702857f0f5e11ac4c7c67d169511ae23593530cfa2d1c5a989ad24b111ae25a8ab50cfa2d1c46789f506ba02fc0d7846a8f5f2f545db8b9317da515c3c4875b22ee12ccabc43c385d20f0c425899887870ba442582e911da004c281984f09b61e144c783c313221774a3787af0a2a500499f8e9c8f5f17749a9867d16962d544fa8e05088214bc103827b16a63ab432683070f5e19bc3ce89c29323263c28186411322114428a983f2eda19c4a008e9d282a4a1c9f949918cfa2d1c5a58b5526ca1104acd96608787004c26d82e911da140c3c2898f309e175cb9b83c312ba381433e8b4713ea2d2c5a9936506ba09ec220864d0a5a4f0a4c7c503309e2d3c4c9898f17de348410e8bed176e1774702421d8356099410e8f76931f140c2eb9737078638145ea8a1308822f3a4c6c75b30a9180e28a94010c0525be2ee85f512ba258e13891c892bb17742fa83d12eb6381a476c2e911d72d64473c2730d7d224e047808d0c3d2216be085352fe1212e0c3936e90730c649c247bb8a0617d42eb93150c6619b42e684f104e6061c425815e8c074c6c9cc43c38c8a4c52174cb1500260f0c17584db0aaa0ba45fc8bf12c7a180c601852f0a0212444cb8c03040e4d1c2b88aa3060e09fc9bf82ed110a2f6a301c3d126421764be08bdb1dda20e45ff844114360d44296864d2d850ba600982eb078615543dd84db0cba15fc17486790c0520e62ec83d10a02580c8d146038a0212444c988e90c060f442ec97c11dda2fb4509852d17d11eee00982eb07861554280849109b6265441c8bf9132e300c32e85710afe0c649bf8aa317b609fc22086510f7657a450d488588821944924483985d6004c1e185010aaa12444ca84db05d219e4301c99317de14bc1038571060e0c6454d827f05da387438a86030de206ac11347bb8a5e110432886892d621e040d393a88b6b14048bc45818a5a193444243c3962a0bac00985b50a2a0f0c8bb865d096615fc5df850d06ba56343b0858117b61104abc96610eb2300c3c387bb28ae14ac9bc8bff06e617e42be883912c51606ac6876106ba1434320867911262f543ac84410f0e59843dd858117de14ac9bc8bed0bf20dcc337857d2fda20e6c4f945c8b6b0bac9bf83c305d645dc259865d0afe2efc2da883917b516d61ae84412af259843ac87870b6a160433c8bed2faa2fba452d2b109f116d6b3094570b69224eabc88398cf22f52397c9932d06284a2e0d58d2ca5136e00985c109b61cbc28096928e5f136c2e08af100262c14586836716060d7441c89eb035e566c585835d0a9a1e043c4878d0eb64964583851527ea1cbc5374839a2ee19749a385a314de09cc58781c726de5fac82d811320ce1f360fb8da48e5f19b4a0085e5299a2c3a26dc72f162512462f092528027004c24885dd179a136cb4d8a191c0a1f3441c8bc51792238c54a8bcb131e2f4241cc7cd002612445e684db143220e445288928f9b1f3458248d38c220caa452d69b0bba381445288e714222f8c0d780bf0a5a5892452d69b11a6110c4528bd1142e2fb416880bf2c3250f2469d69b0bba22d4702895d153d22964528e2b11d9224eb4d8be1142a23aca47865d11260b444f88a9c912750f4b0c8bea90731774a378839268e19742d18571060e224c54c8be304fe193c469844126fe2f4a469c52d0f5e1e1c72986b31321224e32e85a30bba51bc4498bed153e23b4bc3937f14f9224e221852d1126048c469895d95364dfc3598a9712ba48f4b348e52912714b42ee946f116a09fc32787af0f0e394c359889291a709fc327898c8f9b12445e684db002617745868b091c0a110c58787cd13d638ac50c8a6e8f9b17747028b0f0a5a110c9a3917714de12cc32786b312de394c3c087890d121d6c13b8e2f239d136e4cc8bcd002612442ee8bd709b62bc458884430f9a2d444fa88cf1c0a02fc13d8b5326fe234c5a547cd8f9a19f4702844314264dfc5e747cd91d628545f5812302f20b6c8d844db97ae2f3400984910bba2bc43e68b1108861e1426d8b4f119e4dfc5a5923d0ede1d5c01b4a7d8a1e2f6226dca7d0246110c32e857f006e478c95087590ea61d7405d81a70f0e46fc36a93a909b661645fb8bee94fb19f447447cd9c0a2c4422187850f9a2d4c53e88cf17a314b413f864f038e161ca03963124751f363e6867d17d91f36221852d0f9a048c5e8827f0c9e4924bb247cd916a09fc32787cd2d5d2fde28694b297cf048c7b74bd7979a190400984910bba51bca568af10f0a2c44c3293530362381413d84430cba4dfc2bf8bd716a6) (q (ReplayFast.packedGroup 6 0xd6c5534bf5a9ba2fd2791c35b18d13c86222934081cb0a1407287a72d813c7ea1c8b6c9e3b09fcc054f118e0a58ea787d19f12353c363398f0a97a719cc5e94f0b8cea2962783c6490c962b1a53cc27914f13c0e325864715c51b2605286c89dfb06d406c800e97230a0c5c896f4839318dc0e44eb18a664e3a726ceb12f7239347b34efb8a2a3a7225ed5ab09793b563238ed49def46041418a6e9deb39a4778d319054d3b8e06c96c09dc318ac2a54edd8cea22f276dc67730213b5e18b91f0953b09fc54e4ed58c92192c5644ecb8cea249a761c26f0f5d26a605f89a89d7b03740074eaf8116090a756c5e124393a7e0478242935b190c4d64ddd9eca3a7c6ee83a71bd53aaeb638dd10746439a73bc4cd0892141473b80cd061d3a9633e8ad89d2719d45cb4e5f824201840af498dae4602fc4c687028c0715fc30145a18b42004a72ec10f0659392e32486470cee2e0a720c03f0086058a717c515259138ae140931c9c3b1bc43ac4dbf8cea5a7269dc0991039307e21d8622980b14ccb404c038b2e51ea5ffc57f17fb177c5fdc2710c452fe600f801903752f3e5e7858c97ef5c64a61458d8b3216842c64bd1aeb617425e7cbcf2bb62f425fad15b0c7d2fbeb5592c730a12fb633a838297d701040b14be98c8618fa5f1c643089618fa5f0c109059112f625e8c5097bf198c3114bd18cee5eba23fcbd724bd03960728bd088f303640dd43638a0a11fc23c847706c6033223fc505089a456c066836508fd2f6e28094ab09ea01b47ac457b8af65c9c2bb4bd984822c541214bd7af8a11e23eec44b0fb92f5633a8cb897a719d44954987930e48c25e8c0d100412f3e329817c979b0c541964bc9851a5c6a3eec6430fba48525e2c673311d2efe22080bf2e86119a5dbc28123c62e463dc82a496ab114cad249af888626bc9184b538bba51ba5a6d78f0aed2a5613f820715292d2e2879406968f090c8bf8b15807e06f210bd371042d2c4e954918493e317d42eb89f09623184433642eb863a47c2009c01327b20baa587c5171d3923ae18e883685d723ac1754b03862e4fd458194fc961b09cc8e44b098a1e1114a034b078a5e1c4c38a877f0de21e742a5884707c616ea582c27f17212c0ebfc932c95e30c648d74aa38b560264a244a9f9cf6111c2d546278bae17d429a8627298d2a7610395169417048c2228a0a953309e48f74a9784e65f322c6c58d17e92a561e28445024655ac26f4a7d949a190c2838e4a94df1f948cc4a178a2e5002508d40309bd282e60f93a093eb145433849f197f611f2175c01327b20baa198c31901360cc24c3c123130d27ae2fd866e93871e043cb9690935b1124ad249978bf2265a4ccc8752dd5265ea6883872fc1264e13d968891db23b44c8c99107c20f7c7434991a1ba0f9474549779cba520c1ef83e51a7523b674690f107c6437a474d79306d52346b5182c8919f0a4c8c540378c7218f4c48401380265c8401b4857888216023f2c1351c2637b400747af862e57ca2aad2c5026a0a44afb4037806e26621e1c0631b7d00de2aa8013006e2d445ac86412a0a1ebc4fa83c3168e17745208e05119e2d4c05f81af0b0e4c9c3c4878b0eb61c1446843c386ba0f0c4678e410eb21e1c0d7854b0c5a020a3d7c555006e2d445ac950500260a0c71787af0bba5a4c702850116a62d342c391cf0eb21e1c99381a723011ebe01b8b5900260a0c2aa8b512a0a0f0c7178b470f5e25dc0d588570fca2d5242bcb4706ba1904c0088ed0afe2d2c74993ca8f5f00dc5a380130aaa2d445ac83c30bbe215c7028b4b0f0a2d4c220872f16a90f0e3208a410f5e0f0cbbd47af968e0d745a6866129762d543ac980110821e1c2bf93cb12ed00de5ac9505006d160e0d58e5304ca10463c586e90b0500de5ac86410aaa004c01b84110bba290433e8beb14263814c188bed132223a42968a1330622f7c3d784430eb256d43c38a9b063620dc5f781af0b0e4ea24c8cbd5088206bca4f48e98a2a1404b9b845130511ebe5098bdf3062473a208c03716b21554009867d17d6284c5db8b930f5e1044424851511d260c4abe8e4115361d7438294c488232edc5f5841117be6004420857f070659923d7cbd52af206bc3ac875d0f0e1c14714930d0f5d0f0e2eb8a56806f004c2aa8b590c820f0c2ee96931c0a14044c893530cfa2fac5f68bdf035609942c38e5308861e243c5875b0dd200dc8a98a9a932310ec2ee828304e201cc12387c92d0a06d4945840a931f17d4235c5170cd90f0e2aa8b590026190433e8beb176e2e4c4c783c310ae23b4474935317de018c0d5846a87872edc424841117be60041e1857f2a5a4d4a4c7cb9317aa467c3ac8787112a2e4c7148bec91db5cdc285931490af0a0c32085df309e09c4702850b0a2a5cdc228983f0ce218fca0a985105f209040d9853f25523a92208c411176d2106106847c8f5f2a6cb168bec8f0b17d4420820d0c764a6c18193ff0cd913ae275929a8c07177cb2544db8f1e578a235c2650a5e5a32163c28306360b1a22cc53b2c8510465f7866117bd0f0e06f82830c82176c10692f7141604ac89f88570ba50ba62f0938a843b44fc42040138026239c174401393320f0c174801311da19042088501043a114428a97372802116427e95751d49087600984110a020d9c3c284db0786) (ReplayFast.packedGroup 6 0x35cc6f587b71bed269e3c187552752119c4d34de998be19e46284ddf854e02c408a4ddd880a5f1a69ec1e51a7334e41d4839d20f534e672d90809a6f34dc69e83911a71355e6dd83911b7904a66ab8d691b4e04a46d747499bba1d226d9cdb31bd216cc6ef4f5387520e5c7a94f73808a011c1554f7182220aaa7b1ce7f29113bde77b8f63076a0e9c6e54f639bae0ea48704eab9d563d8a489d063122651a46e84f679ece37441cc8dcc9ecf0e84a4a4f658aca5fb27b1cdd721f20e748764b1f8f1a1d4a4d3cb1f040e269a44fc35b113e4fea7a7c93516762b9cbc38ca28047008c5ee8f4f17e631646408cc10882513465a4f4f8cf248ccb908bdd180e2bbc6488c6d168a1104328827f1e9e332a7a8c42b18793d3e29796a6804745dc91980229ddb2fc462b959d196532a604d8099066530e6322857d2fda47d431e82a484a309440944913a89e0e446e54023804604142b886ad81620a9a011d3dd0cba15fcb9084b30026008c3008679117a2414489892511921944220852f06b63d42300c9331236568448640238cba004c2bf84b30d5a008c63f8cb32b42315a011c6ad0026008c7a780132e4205dc196833318723bd4bf5866b0136032c06c8ca906ce0234776842d0c023094605835b21c532a66548e8fa9ba15f2654c38725c2145a011c65d00265c84338866d1dea159c0118ca91ec5008e336856702ee0ccc04d808d00463a3c776817502fe1b5c3bb85130916528a776cf9b02823a32356c0130d5a3bb47a7cf4f1ec7062461cc32d18720cca7a7c10f02220ccc6be809b29023f5c93f83a91fa53bb6b9081770a520cb41998ef501363e6c0a0808d1d191ab632e80130cda1ab42b3810f19520ccc2948523013643da356c6712fd65c843564ca9821e0444199809b2dbd2d065a088ae991f19acbf64b419682540a61cd6f51dea02347284b419e8e04e65a084d102712d0632e91770b2248cc2bf937f1dda476415382ab050e069c7a7802718fa32f449e8c8f198e31a45a095f506b6544461c87590ea61e1c8df93cb247a272cb418ca898fb10c463e8c5519623d7e1ad96632a213d3e04a80ff1de3026408a4eeda6fe043c72e8333060e3bb46478cc718d20d6ca8887590f0e4f2c13689ca9ddb3bb433c89289ddb3d3c9bf867918fa315456e8cb106b6544477887590ea63bb43c3870f192e15340d39181269e2cca7a7d37f0cce19e463e8c5519620d6ca888ef10eb212443c393cb13793d1e6688f1f8cf232fa77bd0f91ba20ebc86f4ef1887a0d9c86f8431085a30a274dc35706f25d42720d33929ba5b62547cb6106ba2dc2424c8491df501fe03f8eda88c318ac234407fa8ee19dc03f43eb8bba0d7e138982c80ff3904547846107d601fc48186450ca63a6cab085dd1e8e19d4acf95c913022bec297827f040e19a42808b8b0886048c1af4e9b8ca6558403f8e41151e0fac2ee86450cd2140477b4e418ca6558403f8b5307d533d695f8ef0951f11841f5807f05b2240c32585a10ca619d4aae95c92d062e2c22190d70cb21efc2979531151d240e2828a6a80ff01fcb4a4545899a1124a17407f920615141f5807f0c96194c67a89d10cea567caae95552b922e2c05f8279276a14bc221918e99eb15142d0846107d601fc2ee865313a2567caae95552b9260fc05f93b504e21794b9887008a8b557c1f5407f80f614242ee88f104e23d540c1843b27ce39040c7819500fd0fae33b8f4f0ca6435c2a28f5f0b4211847a784b30cea235c4c08b6100c629945c583c519ea0374981835107d61d043bf93f92b9133d62a289038b423c7a2a2c677120611847a790ab096603745358e9b2606199c1a885a10ca619d45b08b97171614bc2a28cf5078a55843c485e50e8a09c4a8383e69ec309c430f49038cee240a7afc6771e9e11848ea90aa9e9f19dc7a74f5584e25fca7a7c90308c2192c2d086530cea57245b08f4f1e9a55727a7c64b099a112406e847b06a24fe416c91629e9b0b642e04f1f8ca619d4ae4955513023834b2349038cea3d3a230c67708c1238e481890906f2238a749c0d71eb603325becb7d1e3d1ec6297983288c30b642d0864b22aa19643df87830ca61184ae4801310865572230c5a10c96455432c87bf0f06118406e86752b92004c3d893f927e210fc1a894bf16c11ec6297864b0f064d049d48afb034e3af2230c6530f62168432591550cb21efc32984610ca655542d0864b22aa3a4c28286590f7e1e0cae4852f27f20d447a64e938cb21efc3c186752b92004c9f88b608f630b4caaa44619eaa555432582791d261e0c329852f27f21ec4230955c9eab1d54a3e8f5513fd3d760d393da9eb70a3c1048f579c260c0a7aac9f9264a27ea7a8c27f3065117e22f93f89e9f16844ff97ef172d37c602194e29ad706bcac7474d8c8e1962314c2990c52196203fcd6b2de601fa071d6bf01c61d346f84f4d8dfa09e4aa74f4b835e06ac4a24f49a9de4c4c7174f478ca655727a2c43118492c3633a8a5281cb18f407247998bba2c322c6c58d0f31144e20c85129ce314e473848db8682236a721c05b1c853d0e17a96ee81630afc0584f3f889a552238dc6430e351e5632787949c230b7c7084e198c8a386279ec643270d049605281249e7709748c8468186961a0279ac5db20393cc61a183689e5b1914059966e9e53))) (q (ReplayFast.packedGroup 6 0x118eb7a8023093e126c23186708f47365c0ec8daa8adb1d3c473843d0b5e0d9c6f280430546379c009802311ce10f432287a330f2126c2b6866c9bcf16bc2f44de5854a077414281cc9bc32fe41c44ddf9bbe0a9c32288e71bc1378e6ac89129bc318f42d794272d31377e3a788e7087a03642d780130666043c3d14dd3820a12a26e1c397209112be25782a70c7a48d2257c101021e12ba6d9d6f508c536967b9965a9b3319d45544b938cea26f2051c0a323f9148e02385228f471e8c93883ab9b322e4c1db83ab07623782696d6dd1cfe52647b147b38a6a1eca5aaceb91a5a0e5c71f80011b4a050475b47b38f662d540104d4d9a9a3bbc1cb8ef29b5b108c20c8dea9a9f0ea41ce90b69a97352c6a74da59d8e0e5c7644d9d8b5610f42f44d99972636641d683a51bf136666f383b322352f062ee938b07fa188c0fc861e914b00741b64023914a008c04986c297272e4c5e083a7075237f25e0cdf5075e451a217cc07178210bc5f948a5914a008a6cac5070a120d9a452c18501aa2292011c74f00452d362f98b4d1ed93646aaf836a9acf2b8433c8aee8bab3d9c2ea4d3b9a76514a69ccd391b41357e15a8d5d9aba3d4ca528d5e9ac312640094d59818a077c69e8dbd1b820e446dd402381e6008a6aacf6d0b55008e47380228ddf43fc6ff81e5210d0d2ea718c8e80470d2c0118d5502fa1bba6aac0230b5d175687494971ba5008e32e85a906960a9432e82850c7646040118d5524da159c2e685d50bb608426aac34b054a0a1495081cd0c7651440114d39a0d20e74836434bae420d2a69bcde5297a37ba300cf2915550d2e0c4860106960942647d13f0b9d31f695785e8869706241a54c31838e39321a5c33326c2008c32288a50b52010c15185350c7e0d2c35785f9006d0d2e29a85db0f720d2c2e94b93a242445c1da8de2968301141b6497786ce1262452cddf06591646139832a8aa740cc1ce9036869f010c92a40238d7e09cc0114217a936085c0ef81e51b85085e6d681f720c104e685390a5072e36e2094d05b072e4172011c0f30045031669c80c4805719cc33a8cbc8047008c0c486008047008c01592a1054a0aac14280d9069e596c09c81290b2104e60e481d103b904a6269834f00560a9415580d90aa6596c14282872de6043c082802302720cb4199809b011a0a94734863d25421914a139181042e18ec18f85a90a9e323c094434f80461644269855300560aac08782a50c7a4a84011864502720cb419994271cd2026c046834e85c734f4171434f869e25dc33c8cc718d222944e5497798aa32c44de88a586b606ac6c8455380560aac08785528e1b1bc47184523a9aa0db2015c02b04a31974269402b80563dcc2d485af06ce0db400f81bb114a086499b402b89a6197438680230b2200ac2bf85a92e4232a4b7b85711dea25dc6f68b9301fe47d401182951682069c32282a30086043c0dd94dd003e54248c5866b04a231f46638c69197a34f41ad8d7f0a4637925c9d1e305025e2c08282c8805716a4654802b0ae225de0c48dde805706d40d986450546032c0878333011a08ec33494dd005522960da864523b20a0c065810f1722537431f833308ae457ca7547b7871a5b72015d2bd0a165a14205402381e61edc01580230b42194c377cbdd09a61bbc87d47b7af42008a3d2c64505064af2300d23329e500ae0c487b7023e010c01197a10b42194c5ee90fb1bfa00ac35781e5210900ae01185a12f42194c5ee8dfd21f6047c300821b00461684bd0865300860a8c322808d25162f747538dfd0056448434a869f25661e948a383dd08791ede011870d8ca6134a377d04f03e237f2011c189004518060fb90cc804703cc01145e98e92004a011c023246617a2015cbdd09a644846fe802b0136451a2f4c4d329e5179e4e786791381008e079865d004616a22d9c1f703e20794803434f83e207947d88e612022402c7bc814124810b8e06281d9044f364c6cb83911b2103163778daa8047153c18f8023044e0aac8bb84b3054a0a1431d863d23024a842bf864501b2043c0828e5d066639a47a19427018a17942b3809b0cd609b4046977d00260b8c19f8129869e16cc0ec81291ad2367469894d91af116ce6aa8d671b2636543db8d98869f07c40f2900d073a4042171c34f04a20f0417184310c0234f469b86ef03b2359c0a08d7685c734f461886ef03b2269a062c31f0046089c1559177021e0ccc152863d2542191472e94271e8639a408280d90c760a54bf6926d0f96026c046801308160b8c06281f103ca405480285b3201d0b8e2058e390cf20b8c4bb8db3184a2e4c60542e383e20b8c0f2901485c7179c2f482e303ca3bfa171c0490e6e139c38683a91e2a0b8a2a9c26d0665139e0f29010818b25dc0628db2844f1afc2a98013063e008c35f83291bbe036406585a922ee041415180bb011a0974259854f034e15fc322809b04da5374a7186af03760b2400f836d229e0e1ca84845b0bca19acb908ef509ce22941e08251134e30c421889c518be321c59c82271c3a4c92618cd3d0dde26e456c83db056a35624d3d3e927511bbe6d283911b4d09463778d3d1b5635846b98deb04a237da273c43f0a02139c4d38e151dda10ac3968c310be2268a70ac42d08623094ace8c0a934f1bbc4d387a90c12180470a8d3d1ac2) (q (ReplayFast.packedGroup 6 0x2e7c64d892d02463ca2347d885160112162428eda8c6319dc54344858cea0b6476a87bd2f9209fc38f86771732235c5bf852d038e111431894070d1e121415d47bd85b2166432c87bf0f7a1c4438397c9178632345cc8b7f0a5a3c82646d7652d5e048c4934bc397165abc64a4a0b801a3aca072c00d01c91f2e3e58acf0c9a2ba23e5c64f0ca232321e9ccb51912328c28787ca84ab161c12a40e587a6282c5e1807f1e124b840728f529e13282cab0955f1e11282e1e98bc300fe282c7a982870c7a13fcb7580dd10e9282e505956097870f4c5e1956087a700341e94f45aae23152753c2d930410f4e7bb931d2ac23de44a483d312ba3d121e9d31d054e3ddcab08f7912920f4c7a24949974e25245bd43d39ece3a9c1e983690bae17d406c834b0a4a3acc70e81ab20613de603f895d09713ddeab0931d1e12282a779cef3121d3c266548f089edf32d449a8179174d3d1603f8f450a493c2603f955d1d663c244a4c94913153d9e16a942a9ec712d45704f53aaba14947598f4512932a445d58b89160209fc327852d1292394a7a7c67d1e2b3c544e04f458cfa2cdc78acf15197d067e0e8978f033e55da753cea725353ca65708cbb1ede2cda60ec4b518392d2e2968b4a9e1301fc7844f159976348465a4ca98bba2a562d597fe941719144f8807f152a32a433e8a0a9e1353ecc42867d19362b845f38cba9dff12d448e4ef582f22282779cc4f1582319c5f38b22869737b41a54eef928219e44964eedadca30b2505c9c119022cdc64d8cbf125a282c6164ee395c232ec618892c9d9331641ae8c2c9b83315c44f8cbc9aaf19e45c34d4f9b82353c6ab4ec79c2653d242bccbb10ae3202498c93116f53afeaec95c12ab537fe6ff8ba69d6f328c6448eb70a1e32d2653c93b191a329c91e8cba9d6f2e9c6ff87ca9d4f23ac10a4ea3885a3d122acc3790ab13a566098ea29d07018cc224e7fab065764aad8bab173e10ac1e2908e9c6b19f4495410d8026304c08647b98f7230f26ffcb3b06122b9a086c59d0b4a3a5471a8fa302823fbc087810d1bfd397672e867b0cfa32ca6d5cdab199123e6218842d11f139765cb86791749396e6468c67096a32ea71ac93b123a243c71a8934995330cc59d893515ce32d465189c700c632a2726d7372ac138fe22a91b2800338fc75f80009c7b140c09783032826082495e4e1dab060d74aae4e158a964d5c2968ccc9c1314b422093c49bff0e346964a95931623845488b6b17122c045ca8a95175d2a3ec0b8baa8ba319f465a45cf8b9e3a0c2e844b98ca619d433b955d1d662dfc54784b9173137f66968012823b0b0c08e4c6586ae0d6c47d43cfa27e0f3c0104c3589c619b215bcc3519160adc6324df78a5a156a6fac31d0cdd37beb9b89f09bcf192c2e04de58cea2bea6f0c5d92439377e70995d29b0b3614a3f83a91c79365e9898389003e365a6e9cfe121620c9c8694dab9676081c4e34d7b9af63f2c1cb8fc8987335f461c8fd29aa7354c7844da5825e140c22b83d309f5156629685592646151a6cec53b079f38241e74d978a76518a1c9c441306903dec0f981d30450216042951d0726446c1cc9110810b021407b9117073644321c9c3a5072644ca6afc9131abe0312654c12325d931b6c2382409827304c630835706b630ca609c35906b6304a217d151085d30e61cb8fd49817007427f83d32dd52f062b485ce8b0319e46408b3715c232d464d8cbb04fe11142c047cb9e9e31821e7c3cf25391ee61ae8c6c8e9319e464d46c7847e091c2ed98d28af3421487d81df219903ce864908303be43e2006c0f3001915b695484ac895f14cc3ca44a598a20d5c6124463830e053a195ccb306b6315a142c35906b6302a0e4cab715b2227c56e402395ca2bac44f8abe801b008c9bf93470ada003414281c917820ccc19593130876022c205432b8ada0034142832b0af25002142c273001b07243a7856d001a0a149898ca908c60aac1538da5081600fc03992b888c716b425280430f96118c00944a58b5a0a946d280131952118e36383aa850b07240118285054e36942d7801319520eac24f818902290a1601181c90e9e0a1402187cb19520a8c02183850c8a1ee42d781bb0332004cc3c83aa850b008c1c28284801b072404d800d05560a9c8fa8da50b5e004c23183aa801b15b43a781c90136003498984a5011a010c3e5840a894b4c4c1528da5187100360e4874f0ada008c322838501360a140468043054612940d987b325160032252c2a3008619146f694dd2b4a61e4252809702390a1677182a4839315b401181c9050a0ccc19584af0af319ac3cc428584e607260e485ad0af20a14023801319521d22142c5791b2e1afc153828504da06ea6cbc74f0af20a8c0e485ad0c8a42546cb80130d8e34b26cbc09b0bd130e6046809b081515e66cb81c9804636ac0e482a7054a010c8fa8d9d0036066474785790c221afa0e4c189039218ec199832d0c2230e26d5c0231ba636ac15380431b3a06640c996229ba70a946d5c5af0391367632282a3015a1e8e06595a48adb48cc011937f0ad9139e3d181f109cd12c66e984b08adb377c473874f0ada36ac6ce82ab04da37826d5c56d11ce1d3c6cb82a31b3a1914c5e4d9d86ce36726cbc5ad1bc915b66ef88e70ada0aac15391f50b5e07242318097023d) (ReplayFast.packedGroup 6 0x47d41418645280a1edc0219561262a20dc498890f012e12e408684eb0605043617c810d1dc524c62fa88848f6f038c1418645300a44fc3db47e58bae55823dbd7bb0ba5037e8c080e28167038c1418645016659243db80df00fe558494c87e5156921266198ca3078a33223f2ca4d142e16346ca8bdd09a616ac74a912081bf06cc07180df0506191497b812b004244fca1180f48f6f038c059956107f2175cbff85d1942e16aa12ac09702b502ceab08a1704aa038c059956105063d5c2e8978f230208c42c6955f0af316ac5ee84d30af1174605980e32ac209541418f570f6e17443f247b781c617d410794d10e7f032c06c80208ba306548c0425584aa285cab0425581c6003c14186452ac209543c285d1060604d48af801d05d517462c680e3001e0954118820501665584aaf878500fe1cfc0d385d1175e2dec5cf8ba72cda004a2e8c7850bba10ec30f85e52ab2270c2e842558166038cab085dd001e1c7c0ca8a950fc9043633e825481a3004c1c584d301a2025404240d180262f7426987b68167038c086894910923d6c059893101c604344a48645050621247ad8f572f1e032c06c802129ba4aa4b1140b38506191405980d117e9270e4e193a892930434071828312923d5c6f880e305063d5cbc786451d7a032c06c94dd0c7e45f400f92a928a2377a4a4c10d01c6003c4a485f70e3e0d548cb494981c647d438f81950fca23862d795e08fcb0a0c3f295d2821b238442480dd021a24c62858ab4821b212447080e305063d5c106807f2f1e169c4a480dd05063d5c76382f9126204324a4c089011a1f1c6e3493181ba0d9a470c0e32ac2212406e850b23020a0c322931514dd2126b7a80e28e5f19d444c471f85061f94181425591c22eac6188a9081cb2dac5d783c51729038e07182552d06038c07280d50e5e061438f82aa8e5f03940718b532ac10bae8bf92ac81c7039412a8b091092039458482550a06038c55a956081c724c4071956105d601fc39740e381c60392397c72f12910956072825516134c7c06a8185050e0ccc046814e960b177c7aa4a9d8cf22afa3e5c9e32c8a533212ac0e52ac22d4c3e58a4d141601fc175825517562e545808a9116d62e9c5bd85870a5a110c620425584aa3accac1955d302e0d7471487810cfa1c1cb578ae084ab2c6c59f8b23165a2cec12a8b42941723acab047cbaac20bac0728a0b00fe55845a98b051d662a745d58b9516022a445b58b7b13162ebc29687ca960b0394ab08b53141601fc8ea8a9d17562e545808a9116d62e9c5cf8baf171214b41e28b04953b19f478a8b3694170394ab08b530c8a27c23e5c443078a193c54e472f9e9e1cba38fc07725710396072854111ce3bec2a082eb126201fc0728a0b12062c2438f87cb002616342608ebe941724c403f871f0f96004c03f867d1cfd24c647585409223175c75a490f8b5639ea42bc64f038e161cb9c8e528f7b17841368369a66e01cc9bb42a986d24a4c15447b98a6a17e4a2e98088d1f176c2fc82b72f8115060069560890b145cbea43d38cea6084ab48cb31e9a30aa15bcc350cd1039600680e505d65582072c00d056e039403f981281cb039415b848500fe1504b41871f07a61a3c13f87bc8a8301fc39787b9061237fc5bd8b6b173e2eac5c48541175d12d622084b52cc11cbe59f8b2916862cec59b8b231636150622084b50e5d121607283cb01ca150455a84ff09091f2e5e18b3a8a8303941e5956089b732ec33c8cce83a30744a6497d6890714bcb9984da856f282c24182b712de20dc183800d0a821a3cc0987b98f9609fc759893110ae243c1ae8e5b0a5a38a43c0870713c6161c3dc9832921f3074616485790ae161c54748578f9624c4ac18e1d2b1a1c24547827f0a5a278c9e187b9888259522a0c2b709060034505896f0971146633a8ab6872719d461342b781ca120c505859d056e1f2c28c87b910ae0e4c2a08ac087275a0c13f8f052ad219e47768cbb19020d741c94857aaf631823dcc519056e1f2c07284831416359cb41827f2ad21db442b8ccf19221ee471948578cf23bb465d8e0919011db665a85818cf2332a28cc72b056f282cb43982105b22f9c76a80e51416120c2ce95692d0619643df87550ce62f14ac682b7183614b472b4483941632342ce89110e560f4c487851909063bfc4964483921e150478287cb0e7e1db43c78ad50cf232ec640852d038e501c241855c8a833d8c56745198e56243c39f8eef1ace1f2c13f8541198232ec42b852d034e1a2428c82aa8a83150433c8c908a831f2c56a81230a1e501cb1f852d0a8216046674ad59762326a3b6c7cb0eda329c2969341159e2b5c91e8ae0921f1f2c39f8c6718b2243c5608c471696313a1e9ceb707020f4a395c72b166d24466468a0b2d0e282c646859d17ce2f147538ed50cb21efcab48ad51d9614b448893411db92446221844112212b5676a86590f7e1db4339965117aa4d0456f8ad5247a2b325eac52d17a932362d5980097cf19cc33a8b3496133bcc5bd4a0b81ca0f2c07285db280a121698e8277090a1f2c38f8a0b17861ef45678ad715d2231c222923d0a5a46ea3ded5d916121f2c3de4bc3994624d46628ae717ce2e9a505c67d16011c7e38f8b36890b12145054b0991c2247449d844526da5aba3dec67d17562e242968b088e3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5aa465e86fb23de176c3878cb90bf214d4371462b833e18aa3e2c131033e2f143298085062e120cc108f0d2fde00aa262c013095f13145914483ace619c20cfc13129a6120c18c819e890704c4ae68205090612bc0d788db0bca17d42fb89c30cea26f2257c13129a61b7c46d85e50bea17dc0c48869060e19d45978ad9195e12bc65844838ca60214098826f0bbe1f1433a89dd11b617942fa85f7115e120c52a48dba9a6023c2dc47cb8ca616aa3e2c653010a2c3236fc317033f022c4344131a68e067c098862b0ca606bc36f8307062e19cc33a8bd3304230ac59a89bf11b6480491284b306a20d740919569262e326236fc1af0ce619d4c1097ef04f200ac8f79485197118ae32980851e1904c60cf8e090dbe06bc33a96a927b647bc14c87010df61c143c386f10e1e1f142a3854d0a56189431583510cb212cc3e58a99280204c428a93170c4e3d12098d4010a1a47c41838447192e2ccc56e813112512a664de8c27124e55dc0318205108d1f2eb548971112617d42eb86e28dbf194c042819f1c121b7c0d5867513de287c45489dd00c61f2c52a94011532145431388af040e5a3a54cc8a913de111c5238137115e085409182071ef51f2e72987810e0e1e343e549bd95ba2a6465b489392ca5fbc4de43db83622a620cfd3471c322f143298085033e19d44dc8383184a24946b383db1bfd067e32980850bea175c449867513720e0c612892500c6067c6738def0c4d067e56c819f165232ba70ccbc51c130c5c2c84dff80c6499a6fec3d501e90c5618a84a69bbf1794a954dbf8cf229826b3c38314a6563c56c4d2d9e221e2a667c67506ba0e0c2a64ca9a76e516a653c359002532566c7839720652faebc98beb06d512960e981dc850b0a142524c8f8526508a646c2a5183931f6725865897d7034c5f54c4785be280a620c2e12e1530d633a965898631124266960a8d0f0c6c34395e6983b194c6df4bf5b13e17325f3d6db0b992f5631c938c97871c2cb5997192e5a12b2070c507002a0384b5c4bb18a0e57125a5c51527e9118e06b84629653071c7304b23817e4e74a9d86589637194c8d44a95ad760082537c67525f12526a9f8700920719d44b248db8c961e8eb81963a8e3f0b7c15282d92b951b7e33a894e8d6b0c5c41b46afac4e56a2354c5152a6d150633a86732e6a12fc5f844eb8112024c11f44958cee455223cc09102310aa610c8c6c854b194c042413182465daa06ec06f2a8d02b69c98c7c810b02b43d08084816732246518cc9274630ca042c0ad010a0c6caf591812dea537caf386eb0262064c06c84eb26f5021605682810c8a150404280b30caa2edc354940101f64a8406e86af0aca1b7c24a9382816702b404296e7254102160568281010a0aa48f180cb01b20a940d984eb01650aa62a080850bee02b432287a317f202cc79e80132b660e1c26995890376036401c811f0132126206ec5f7050239c423c82a68167150450b8085815a15041408645010a478c2ef80dd0196036415287ab0592599c082810301661ad4b4182a88d6b02b414087ab0592040c08286450e3e236c1a182ea85533cc438f40b38bea243c9b08c8e810b16343228085015a0a045fc82a905d610fc91980b31e7a2f74aae955b1d66567400942a98a8202149af864519520aa2042c0ad0c8a0a04b3389030d6a16ac0424903815a4bfc06e84d28167150405682810c8a1e8c6f68bf91206252422d863f22fe0bac65480b2929338ac05649038f4602b414087ab0f6f0b2408282a68f474a84056471f8b5637f235ac0ad0c8a0a0497f80dd212915e6696860f0931043629a8bb5021913ae7ac8e18810b37f404a8084869f140494b42a993e2038c98a42378c2213aa086c535021a18fa0dac64524a905862fb9890810b0214009410dafaa627c9e940e38bea30d494d40b38c8a2fe40dd92930a7e00e44f88578815b038c141931f001f02cc07182830c8a043400784510a2a5bd425892a91721003e08680b301c60a0c00783031eae54f40568ab50bbe09c412180730552133428540ad81c6003c35a9560801f043405980e305061914bc78209001e3bf406e80cb0e7e02b4ad294250686460411a8231046e19a4285840b087602542d39698801f038c086820d01660a0c322800f036a08d43d18ab52a6a0d3c1a1816106d90d3e3f2850b0876102a0b0c9031e5a1f92086c0b301c619140b08451021a0d3c8c0410d8c8a038c14180b302c2114428a97210f6e003c5fc810d05d5058607181610e3d1f9626693028f6f038c0b097210166393438f416182c2038a3d1c0e30af75c84ab045798b5a004c1c48d2c82c346046f896f481bf457ca9e84aa8167038cb9080b281a319cc61540b381c60a0c32280b301a2592409785030606466c0b092bd1eb255042e58a411c7a4eba068c0e301a2037c0da80b303663d6414186452dea1e8c2c680d12ac209c406f87b723ea15e2154c0890116045a068c64501a202cc28092972ac10436a00956081a3034408680df0f6e038c059828317f20aa46f6919923ea19143f295610bee15ea3f2d56128021394277801309a60e1c939972b0931034607180df0f6e2fe414182a90b5603423dbd1d101c513ae307809c821b02cc0718283021a4bdc2ed81311e6a06d43db410d8166191474b87e501c602cc06f8ded2b62) (ReplayFast.packedGroup 6 0xcba257c13b1c1619ac97543f784da4f9c9048e2282e3003c0c283f682db05b478081751f3905b60b681711e6d0fde199800f047a142432983f70cd2345c13985ae87ef0cb418b800f047a469c03894c1015204ec04d80930bba176425785152eda1144c1f83f7096217ec2b38ef7002512be007823d00e2530405d85dd0bb25a1ca4e87bf0ce61bf400783f91e1649ac4b944638ce2026c09d84f1081d0f6e1f5914e80ef034c03b423d801e04c401594f908be0f6c3218507047a118a1edc653001e04c4015845f034e0f6c78686730cea0344ab492291669117e18b983687d7007caa843db801e194c098802b04de1ebc1ed85df2a710f6e3dd8a9e805706e4098400f985629bc329800f114e00aa15bc2052fed00ae015807f056e378401580130ca65554acf84af2ab903ae2fa896f1c1618e407588368057229c329800f056e0f6c321850522f20f6c01582b70d12557c33986753042591c4df43db8056194c1ed83eb0a32131433a9569156e117c13c8f5c898b5fbc262451987d60f6c01595cb1e1a192c22f81a727521e1c3e18b1b0cb1117e36f94d287d700ac34483eb0a3209e433a968913490fae262845f07d5131629784c51db91a261ed8e091e19117e13c864b0a5e5e1459187010df61e1c22f8688898b02fc70843db87b60adc01585b10f790f6e01583db098a5fbc48144c5ad1219d4b5443eb9dba09e4b44872e87b700ac15b8f0d0cea253c4f782070f3217941b0c383138500ae15b83db0bc248741ed82b7098a0d843488317005619d48f889bd034e0faa348c3db098a0d843de82b686c31a4415b8bbb04360f7432986730cea60845e99569281221cc59a8b23017e5c8c8ae86fb0e064c848df87070da632642219789024626bc4c38e4702d6137c4408361083e1f02262c3db098a22ba348c317090513167868bbb056d0f6e1ed84c50056378415b44c5856e557c1edc4c50d220adc329802b0cea2f4cab485d916460f6cbfb978f11c11a4678684c5898a1a4435a8b93036219d476b89bc8d231ad445744c58d2224144e88675098a31524e8c8c9056d241615b88af119317d43cc46918d223b743258675120a226446481b12a361ada493c20d266d1c7e1029342856f194c04282b68727007409a42b7856e30d42d082b70726034633a80d087271c7c15b84b9034e249c13c82d323de0e4c4e8867527b630a24e8cf6d298e17cc0dc87c72a9600641ea983f192d249e15b8d9886270c4c9d4471f856e19d450f42b78cee0ada2e0c3510fc90ade2d082b713a20adc03f84b9034e194c2e0867503722a1cab082790bea47bc7608b99037a5004a638c9700325de22e0d557056f29bc15b84b9034e170433a867303721c7cc1082792b1e5fbc8f786fb005632e438785f91d32176c29a86e316691c7e0dc81a70cea249c70b8a790e3e2b6c8f8831706aa5aa49ed8adc94f347bc70496a8924f19d438f8653156e581459147e784f629e22e0c4b9034e19d44ee8f0d0372170470b8a470fce29542fb85b906aa004c2148e0f115d1f9e325852d264e071c3f387810f0e08043c687c30aba19641d080128b8327743258653145a46a42e042b7856e229e2cb8012856f1a445f386910972069c76e8279056e4f6c33a8928856f12e40d38691114e3b7413c91ef0c8619d45e989270bae17d4a6382b706a9229e4538be785a63b72453cedd0c9619d4482951b0b811c7e673958e8d2319d445444b989721c7cae441a5851e06922ccc63917cd12e6329808509721c7c60e446986ba11a225ccc410ca602142cc8bcf0e3e194c6b38289063612e432186770cea55f434895552ac2567c8f888a70a2e565c71f81352041229e32184ff08962f8c28a92e528262604090806324d606c43df92fd18fa1b4425988a702951a462cc831b0e3e20dcb4a44b99ace166418d8bcf0e3e194c33b86752afa1434b4a91f1106e5574aad84b90d2214545c54d678cee16645e7871f0ca63794aaa81af194e480265bc6430bae50144f845998b32310638f8c348b3319dc6208599196e06bc5818ce78e021e1c667cca70a9932de38f8653010a555264bc5d71eda5e3c4984c418e3e6042615c653001d1c7e9a3871e981716ac69d494b9296394c51f471f8e3e04c25f5c3592401195e321844931a50f6e32b8673304226fc1ed8cb897970d645e54bb585be0b644ef4b09acba2c2242bc52d10ad2ca62c394cc961b00ac7a341a58a7a0692583c44b18152c0e1688d6a95330b3c6b548db8a6a2ed2340c6390d01224e9ec80848f8b18f4c4c43558be60d5238dc4cd0e351ee618c82c48c572c0c98442dd83622c1a03ec2f500f903ae16e80ea894b310491f4147817e051a1e9c675050904c62d0813110720f4c2d0877d02610f4e44985a102620f4c2f192ab0b42194c04283f90c550f4e1e988930ca617e425243d39126168409883d30cde0c5c2f192ab0b42194c042862b9e1a1f145e243d38ca6224c1e9866f062e129429a87b930125f6c1ea44a583a6169c25280932f6912962d384a487a7168409888930ca619bc18b983f010a061431586530ce650248ae83d28c57140c31548938b42212c09847c5835e19d4b5488932be24f6c3808c2918aa1e1c667462b8c86112c5f595d0833f081c9b94131a68e067c0988bc50f8a18ac0d786730cea60846b597ef166a)) (q (ReplayFast.packedGroup 6 0x39f4110908c931f0b6c8bb84b326fe4f6432e80830372243c3b4898316e622540d4838d174219341bc898f2052025c30c80931f6e41246c98521075246e24c7c1df03ee40346c9937b0112406c10f8e6692a34d1c33c8083120524c650a82db16a1243ea948a609207294c16d8b9691a30cf425647bd85b625423b4ca3d05b62e0238fc53522ca2f0236fc03902162342365cadd03b207c46bc4687839e2334a61411b95b62c22041c083010a046a26cd7dd023d129674a843586ce411a08dc11b04ab166c009411b81064d1caaa825501064d1cb4e89030dbe047408d8a4d11e2129433e936b1c3a10d43b481af0a9a060cac884d901762d6486b987d0a063afa26cd73704e22a7a21ad36b1c3a49640d79662823b58b4343411b81064d1c4818255023a1b2c297969d086a19f407d80830dbe2c040d78a0501763f94266811a886b020c9a3890304aa0474365852f2d3a1b7c9238769086a50ec33e8b01035e281405d8fe51c4a1364bca87bc89b313fc9de44358cfa2c040d7923d2cd24ea208ec7af023a5cdc138883b153d047641b85f50f5e177c4c782711cf624444878197013224c421a84d3023910d6321844b160e0e1c7b28a7084ab020c9a3955512064d1c041969d141a10d404186df0cfa2d3c0d78b0116fa556c2eb85f5106e2f4433683070782143412a936b177a5cdcaec844309b21dbc3ba877f0e324f2c2a3927d1c3a14ac38f4bbd960209ec0d787690c4e11045f28baa84ab475406b825496fb4eac103878113862d5e38785e527a249f212ac5d70bea189c3368bd1121e4ffc0468254941b1b7c04193472d3a240c5069246969f0b6c4c54a0d835e19f45068a1b863620dc4cd4a0d93162c04189955b106e0c1c5068fe5277e281437d852b0e1e5dccabb4a0d9bc232da4decc67017e24ea4c2c1211779258eb6a8a6c9207020c9a39560858f06ac7af4083930a020c8f192a10a320b1c8bb91e32542146400681a7176e02ec9ec82810966133c08282c903b626f44b1867b17e2166c32e89031b8126f600693d9180d258e5a78b9d16fe16547af4519912a1462163c2c722ed240e2b4864a858f26140418bb7003e478c05d84b3020a19f495081db05020b2400693d9002619e45bc82c70b36227c968945d175914660ed810522ed076e140851881074f644de889522ee4dfc2598083268e31f40ed8a1305b62d3a0edc35b03b628ec4818a5483b70d6c16d8b9916fe1aecaa195108107004c4b19347137a4dfc4c293d90106536c8bb84b3112a266433e8a0281072254343835b22ee12cc9bf85df035e0b6c5068b8315ee1aec13d878901061d6c0ed95bd2ef62df2506c65d0afe3d7a4b1d347137a4dfc9ec8d45141a4b0c44a89850cba15fc2ef81af05b62dd44b9864d16b615642f28962937b4dfc9ec93471436323461581af1379286e5ab8c470cf2351c50d8ce725b9351e5c382db1485311e33c8c46941b283416d8b489a8b28ac16d8b6c99cf06bc7af4c8d973a0b6c52c4c7d945a0b6c5b84c47946a0b6c5bc4c4180e60272603cc5716ef19ec5b84985930a2ddc8bb4bcb86f21a425bbc28125961eda4c2d34717964f64620937f112a004c32e857f22ee12cc4c28c0705b6295451d89991459261633e934717964f64620889526fe004c32e857f22ee12cc0dc8641130a2ddc1ad8f5f279627ec5c187892b221d6c05f95bd03b610fca0c97a315ee5a6c1b38b5d203210acabf8207208a0f045c286150c1e2f425bbc65d0afe2dd45b6852d1ca625cc1bc864d0ab21e045ad85e50f1a19b4337855d0636077c57a85170be225745bb498592f626144cc897c988319749bf857f185619f4009987b1ebe355a615cb57180e0b6c5098c0d94763d7c5164c07969e2dc47af8b7e96af16542cd8a1b94360b6c5ab4bf7835e06ac4a644938c9a0de42494be7930a0de44be4bcba68e3d2c5e1c67d07052e4e2b494fc969b1594b9e4b1b8c822fdc1654b099d9a07dc6a24adb83d607c46a345b395b616ca56ecfb103ca35da2d9c5b31b1a362a56dc1eb03b207c46cf4a938e021bec378870f045e397c9174a7982462942537c123245d297e6a68d4a93a306c42ac49bd8cf627fa4d7c7832cf515662c2855893330d6c481497386b2297c72a496fa4f20dac23d431383620c4a482c441096e567203bc18500ed240e1bc864d0d23467c8dc87590a1a1e4c348866c91c314ecbd448a7a08241141ce822690e730341ae8bca885f10bc6608f51180d1f0e9b88c6c8f7b13fc22589988f5f0a2418d88308e5f10cc4f846eb81f653f418c8bc28dbf4d1c64641bf808606fa348c5e528e511560dc84b88173115405c4689811211e604a8412823711e408d40e185c2311a03ac07501c1192e2ed8e2d25a514663d582c8898b0d6c1ac8b5a825b0c6c37540c9825a0324b1044b18b1a14d45a64463896210ec23144b1880e003c03f84630a12244494c88370c66025cabb932f152512be01d836c88c7101cb4a445f81a60082203c00f161205721fbc18707ed0576453815c87ef1764284960924d20cb419991a522d6469c25780c924b50576537815c847b55b409d4171a2b63a820aec00f030a003c0b88643047a2904955850901ae2ec40ae84072e2a52fa0b8c00f047a05c422f83f700f7061428485e108be46948b7807b2656057c05484af08c6) (q (ReplayFast.packedGroup 6 0x93c2f280951b4201240478e6b00b21aac34f80951b42023c73580991f76026c82c909b191a011c1f7801d1d1e133c2d543ef86d6507c1ee8db51da1049e04d9059049e02540478e6b00b202647dd8d03067a4b7c240812724fe127c24b90711e2e109ca5a8c8d013e45fc99d4127a5be120419e809b20b2093c04a808f1cd6016404c8fbb1a062fc495b8f1716a2108483583ef22e229dc26a8f81024e50747684b5189020cf4a5a8c8d013e2d4499d4bf1812a368404c8fbb20de120404d9059049e01240478e6b00b241c428e842702d6493c3bc813d0282135406f8f80976b36848368d39075245cc833464b8bf23a64337864b06392cfe677866895d319045204a9f88a2453a547c43b2955299e0d88547276e48b20aec00b02ba2ed22f8c267035616542f84005825e00124e4c31b277526f625b94549277529c5364741888659b216ec63b106e0bd4abb422f951e136c60589bd09b608bcaaf8c36845f299c662829513920b7449d806309b632ecb38874108522a7c38087030de21b4cad3822f0a5209740a4891102423334afd8207167d1d0614a967119f21d0254fca9f13911d064e482dd1276018c26d83ed308a1d042bf877f300238524a4c2672c7606a44a449bd937a299e0428a66937b331416e89bd268e2ba413c829518ce59c45f8829f186e1c043c38c01199a232426d4c01a74e300267cc35918012fc61ee8c67137a539c14f95910e06152c230c75b08c12a7e9a3963b15d10b7666289c917e233341fc8b3f040e02145338a9f186e0b74b1a927c97e333e44e4808514ce2a7c9a38ae909b660042bf81a92c761c043c38bf1198933e6321850719f24c5426d4cf993922a7c61b808514ce33341fc8b3f19f20c1c8d784da99f34d1c5748279040e0bb416e8cc4953f0fdc28489c9199a0fe459f8207010a3314b388a9f042a06e467c4a9fa52e136a549c27b035257c41338a92910b086410a819510d2022ca6941a18c825fac32e85a9110a29c454f918b307a06841084da387de10f24bbc9770025366e1ad80129b33231c05f8ac09b2700940168d509b1b43e49ae90f324723a426c5c2df13b1132616884c894ef13c41ea433986720f8c71095ff00cd0756bfe8a7703a935fe577815d15c935e60a08e909aef1e641ea4cc39ade330c0d789589adf330c4e34a1d80160b7c50e4d6b838e0b3cb1d82652ff516262c48267038e5fecb1d4d67840e5034918492784ca35323e4c7bf034e4eb201fc5d7041a09bcae687c917b253e41f5803f2336366c49394329aaf099c6a648858bb6601cbc788849a9b06a4932464b8a6a19148f18ec10c964a8402197e49a8f07ac6a34d4b835e22ba5e1cbc3196d351e5d2826713052a960058a1d954a0b4450e4d45801657b20fec1e703fa368a69bcdc920ca07a486c4d35812a024c30f4cb79e9628040d48982992b47fc6fa4c8d8b663eca63ecba5126605e465949938b42264a603c04700825c3a4c9cc071856557c3d08a4d1856002c0dc83f9026230ac00586530cea19dc9cd95552ab6264c57d4c4787f20852615c40700fd301e53e8a4d23aa189a5f9cdcf1baa135c6b74bf1a64e539c2a64be589424612506ca0d072a0ebc6c040f5a5ee18ec07a4bc1810a279a5dec6370605233e467838697571124a1783510a0a51b465a8bf30b3602ec5358a5b035e15343c5870516060a840058ae0974f161c296855c96a312848bf4b4f8ace0e32584c0950112102a583c2f726790fce466917e87e30fc41f9497b960e09a4133897a960f26ac1328b7895bb08ec13a4adb8bf2221254fd3d324da29c2506cfe7074635fa452c01511492816a1183d492a304d4ae949319d1234d41cb8e86920735bc7cd839d1f2d1ef67448d35073a3a323b4c049009e373228ccc9520610dfe14691b285c341a4211907083d709948ef400b801602140058a0d0107478c28c92a08017002c041934705c24dfc4a8400b8016020c9a382e112a2225472e400b801607ac041934700260b84481876912a212ec50a93d90cba1ef42d485df2ef62a7c28789310c9a0de48dc835706fe0b6c5b1493195b62972399d6d32dad038607096e9175500060008eb9072204fe09f8f75027e391475d43bf8116091a0f8d1191a6e0e741d4910e83d7002c0418a0d268e0b844a8889527b24dfc8bb89310cba1da4259811d071a281413887bd0afe240c33e8ba111b2280457e8379017e09ec9928bbf0eb207ac0f887331f9614a41df4a058016047404182e112a24f643de937f0ed2110432e857f126245dc44a85df0212025c04580991222187c2f28a0505b62974457864d06f214cc92b827705924dec3d5823e940b2e845008afd174619341bc8a048f8745fc3e14adb85b62e8254fcb8d05b62922248c5010921285632094ac941b020c9a38e5c8d5f58cc1ab86ae81730a3405c4a0584f614cc92b44d98112022c26c495194c60b6c5d3400b801619d44a842e185c20b7c500400b80164d1cb4e498f8876103a4a8c00b0106298c16d9347174d243e2fc8a7126865f549e983852ef1002e00993470106002c48147bd945e0b6c5b9400b92a24d1c4c7917709664dfc9ec865d010606e4487876914021ef4517889504ca0e3452e864d06f2281430b86190c22023433685170a1a46e41a8800b06fd281681481f103b236f482e808926f6) (ReplayFast.packedGroup 6 0x19344e48558800b140c00243098a5a161c8c08b1d16e24a8455b82d506121e542f28df4876735145cf8cbf13822cdc4938a5a876316bc6718cff03da342a1bdcbed19850daeb908d448237046c7678ed903da352219cd4c31b8d0cd652d82d115c10b8617c821884bf13341b3424d8b920852063d26d049a52dc0638134849b4c4c936801b002a02dc05a84ab0f666232124c42b0025087e35186dd24f5085e0a083388333464c254417f9706161c5c040ef8dae097c0bf40118e4a1af41bd801101dd05ee267838c815306e464640678c323232032c3eb1919015624b8b12804b004c032802520da015483783b31b42024c82c839920d20ec483983a520ce07e483a824f08360cf41c3848101223eec29380891cd6016430292b71e2e012c0b3868b024e493c1f08ed1015241aa032c02520da015483783a520ce0e6483483b120e607e43364055804a41b4681805500ca41cc1da83a71b42419c049808901220cf496f927f20b239ac7dd83890902127c24b90710c0e14840b58f17009605ec126824f0492419483a9053255e0bd4033417b804a41b420c80590d161de41ee83e109aa464c83540678492414c2fc96ee80cb0154012906d00ce07e45a785670902126c5da931320e2022404889911cd63eec032869d0eee144a033d07500ce19b2093c145240a1eb2033c02520da106c02a927f2fd2419c83583a900be0f7c6d08113012602240858fbb20b239ac78b8065049e012c0b3921e80ab00948368d3920d2024c0448091009e105c1c8839b20b239ac7dd906720e60164033869f00aa41d4127812680ab024c82c804f004a41b420b80911f760224735805900ce1a74937906500aa0662093c6ab02ce042c78b4055811239ac01d802520da02447dd8067024e1a9c3a884170a4205ac21b85fd00a9049e012906d07ba0f84835833f06d5019e01d806507c241ac19f83ee80cb36d40888ed080ab00ec0448e6b00b202447dd809320b200948368417009e0154835833f0222042c7688f1701420fbc350869d0d8249bca57806680ab00948368417009e0224735802520da0f8402c80911f76024c82c8055201200bc7e082230d3a1a8c35387c124de1b743a890650cd641c4290917b04c605fa02ac111021616bc7688f1709a205140168db5014256cc35083eb0d724a8a012cd030136023c04c809520b239ac7dd8da100b20094024806520ea05ec0f680552012049c21c909b042e183c10f906927be2fc4a48869f20a6368c124906b083a1aaa10fc06520ea026c82c80951b42023c735817b2136183c01280550872085c5a78567099e16b20bdc06520ea02546d080991f76023c735809b20b21a4c34a86970e461a7c0098127087241bc0bd8ed1043e41c417084a320ce0ebc839860f0ace535c98985fb066a41ac2d883e3083e0f22251c473067a2d02170cda10092009402c93df05c211cc022926f2436419482984a320123f0493083dd027a05048ce93631f01128e1b383dd29c6086c034421f9b420094251906927be0e8c02290730c1e10f41ee8fc100d2402410d821f29c6414a251c43920de49fc24d9067169e0ebc8394439875a0edc1d0906720e607e483440a9827a05047c080a9296d0666335907082f71a6436e814524ed049e0b5816900cf41c4335906480cb02546d0808f1cd60094093806527be01540329069084a05ec838809b20b2093c04a8da10092023c735805901323eec34980670e6e05947c0406580ca41bc0bd9071024e419c04d9059049e023c735849b26620e1c28b926d0a9e0cd426a906b08420f8c1e3873b0e7a1dec35385ef04ce4b3a0bdc09b20b2093c04a8da10092023c735805901323eec213816b0d561cdc34f86d703323b440a28e6304ca05ea0ccc0991f7605ac0478e6b00b202546d0842701364164127806520de049c8338049212e1a5c0fd907303324f7c6468d030086041478b84a30902125ca5a917f013e00841a284392551128e6818387071a49b41a39183087341ac15192cd043647ca0ccd79d1b41019609390670136416412780951b4201240478e6b004a016404c8fbb075a0154349806520e2109c0b5873680cb026c04a808f1cd602647dd812720ce368401283ad00aa323434a869f20b2019c7c081410d6201947139053043637c476840678d2a1a7c349812720ce026c82c824f012a3684024808f1cd6009402c80991f760664937873720ca059c78b80af00ce0f8c83584f12eb247e409e86b105f2414a033c06900ce087c09e936320a5066604d8095011e39ac04c8fbb191a1a5434f8d03084a1084834906b068a5084c4684f107ba36d428b93131da21284af085630156453a093c09b20b2093c04a8da10092023c735802500b202647dd8d03024e41a42128a7720de0e8402a86930e4a49bc39b906502d605940b390711f023c5c64680950132047c05781990902128c1bd8335229d066605780b10dee0d0c0cc917f087213bc4664a77824e41a4212809b20b2093c04a8da10092023c735805901323eec53b8b510d561a7c6468bf1808e00941f78bf9043601a473183dd1da211cc1b34b5181323eec047809b012a340c0b5816902ca059c83890651f023c5c28b933309ca13bc943810506364b1cb7f987d2baa323253bc0991f7629dc0b5816720e2127478b4a77824e41a4212809b20b2)))) (q (q (ReplayFast.packedGroup 6 0xb446a646bda58a6102323d3a52c8a5be225fc00b05a22bba101c20324590c26af1964513c50ae65858b2f0df21af459b830905725b3c25f8505164e1c6c82f42b985722cbc4f786bd166e0c2458585970ce62cd439d86472f911cee4b886bd166e19cc59a873b2f91191e005926b0f7e576c32c864716611cee59786bd166e0f7c18446bd8d7a2bec39d889530ed1cee5858b2f16624dfc9ec9177164e0c5425989988df31be459b8b0b165e2c5c1ac82b913de166c0d7854d0f121d6c9bf93d9164e468418a472586b2166c0d7948b16051c8e9ec83148df32cbc15c8309001619cc33b8b3515f60f7c01542b9801a2bec391800d165e2c2c39e87250df20c5439d82b9112a2c9c58b869316611c960068725112a1be239ec00d15f6020cc3b473b801a2bec9bf87228e4b1c9435e86f88e4b2cbc15c8b17166229d45858e550f021e3432f8a33164d0c2620397c885732c2c39289ef08c62cdc0068afb057225c40d5889506110ae62cd82b916661c944f78463166e5a0c5958ead062a110ca82959c8e4b1c942cd8b0a8e4b29d4bf78b3305731cec4f78463166e1c9415c8b308e7700344754725ad7a57e2391c677166d1be6c3b8afa861329d4598852d0b1e1be43c195251caa152458b835b08c60c246958b368df31e3c5198677164e4dfc59b42b99616163c53a864f038e5aa416886e70e121e3c15c96451bed1b9e0d789ae8daf0b440e380248d7b4dfc59391771616134418a800d13de1974597857f19cd1ac66718d1f072e34722d2c0130b4a3aaa34ccff71fde0e5c6c4469785424efc0058a7a8d2b02144b14693aa221a2eaa18e5487db10ac1f693eb1ca918de9d288ae8c0f2ca499194568c0b166c9a44439801610e445745fba86a00922f7c1e10271049e245812684af24fc49183c51201039603f80e5232a095c1e288af059e2bb2058c671016218fa2d6cf9f1af23f722cfc0851a8910e61688aec879b14ccb824235801610e2109c7bd1206050c773406d846a1774280938b037217740368e07042614049c583e9079a442c5de86688ab3330c67e42138876084a27ac65d1a890bf6661903c842701b42ee8501081e023430f85f70426579c0e942138bba01b4280840f011a187c17e866b04250bf628084f528622f6a109c6690c6e0bf2036c06d07a214042ee8559271608d4b4986692bf635141098cfc8ab313c4334864507d101b62ee850100da19a2109ccc30cee32da036c5dd151e10ec11a85010c821774204808d00da188c37c86433072084a11ac5dd04e260b42ac85dd0b3e08d4547459f84e2177499a45598a02167c1388073087615622cfc5dd04e201cc123968329f115662ee8243048e26cc104976e8a27177c097850325ca18dc1389573237a19ac06e861e8957002c5e044a38bca270a24bc5dd2391124e33e8314869702fc4924199afa2066210ec5d7043a0d2a21cd177010a57b221bcd912b65076e8bb82810c8a478c84a80832542002c08884cf020a462c0ed82c90cba004c2b489130cda10f41f7d6830a2d0c5618a830907de28b40068b710106620a20fd73b1bb10fbe62883b5883e2f1c2cd81af0612002c18a8641076a269420c8b710cf6315c2d18c53086e31549ed93a92bba18bc3c08b1d237e4b94af5957d024213941f7443786120ed44d287af2bba2c7220cd34706130ed44d28ab7061210dcb788439145a0b44249826f0bbe1064120978f0049124e55b8439145a0b4413c843718a63144ba48c5688730034184443798a20c241da89a5001a28b421b8c550bb614d455b827916061bec9fb85f90e1e1b8c58e4437886e315c5e3859f061200345168ab72fde314220fc65d06290c261da89a516ee315c2ef83151c0a31445b88ab718a6107c38486fd15320c2220fcc5318a22ddc62b8b71156e10e4184ca2d083e0c2221cc3b5134a314cb578b1d0b0e0b5413c81af2d1610e462a830705ba20c221ccc532de24d1221bc315076a26942ef8e04883f2dc455b94c905aa5bc40124419a68e2adcb7894c9004a0b440068a2c862b557462c8315080e314218ac3152ab90fbe9ca8c48862b0fbc58e9569076a0c544d243ef876a2694172956518ae0f7e13785df06323be443488851d5d0ed61ef83b516e2107cb908b1d0016086c0068a2d04f657c438087872fb20fba1efc3df0832566cab44419956e107c1ef8c57083228b413382d12c7606a42c4870118a61b9c37885352da258740e1820514e2243c93693d2883f0ed45b89347156e10645168c5507be315cb1d87010f0e1f846284419876a00345b843df876a2dc41ef8ef9156e175c10d8c51080e3164702800d18a628b46968c9e87bf31541ef8c59010a168451681a905be106413d93db18a1106658e83b51c122dc21efcc55076a2dc410d800d145a06a432e857f18a25fbc55b888f16fa2c721dac31f2aba19ec62b865d04ca0ed455b82d5043615fc2d18c5118a65bc40d5879f193d0ed6c4183b518aa0f7c2198b1c87bf620c1da8c550016086c2eb8c8507be28b413d95f10e021e1c70283ef993e314a1efc265076a315400588950cba0a048bb8c5118a615fc25981ab1ca62f1c3c0878b0ebe1ba42fa81ff0cda070c28682c901d212742498c3e876b0c7caae9883076a22546288d2118a50ed6c418b1d063e557444a8c5326fe2f1c6288c3f0356) (q (ReplayFast.packedGroup 6 0x3c92094c1291b3d23ae04a83ef06ce229497080ff16820452470c1390d8b00940f08dca83a3021444a801322ee07444709331004e002c0e9865d099e23ac48186c501fe006c00a801d2ef91b1606285fd1aba34f46f18deb1ae618449448dfb0d8a109412c855728e9240e475808522ee133c44a801303a2238499880270016074c32e93331bc6184430b866f1b6605549c548eb810a45dc0e888e10226044404496f5054e0a1c44788eb02c604ca447c08522ee044426788952662199c1558d3500724ae42fa888e91d702148bb81110cba044c044815b027e004c0e8889511c24cc4013800b0216134426781d30afe2ad44d988eb086e4f32475c8bb116e22e474d88c0824b41dc82b8f19024a3e12013c8eb004d23860e88085112a19748bb801311c2002c1408027115223ae088891291c3021432e866d0c22074444a91770026074c44d82832dea22a40888de29153191402a838c9137003474e443798ca226c48388e31172215c48441d1810a45dc00681d107de3a74322800b05024a3401343ef8c8a0a0c8c08f73068610da0e8c085112a45cc8bb864507de439c0138473283e04441b39095067e37441ee85dd16a60a0495f90f1020a043c0e886691f3610747998fd7080a4ecc74643ef810a45dc26884cf06ce2d4c27388950016074c1f744e786ce044402b96f50a2e4b841b643ef86ce139c1f78522911f021455a85df1c0a191428b84e12986139432e801304e219ac30794f531a65f1c0448de281c308bc005840701c118c657084070c6122168bb8a9b09a2133c18a88319ebe2b123f0c967080e25aa3e2c67906111ef600d836311491ece0058d8b159d1e7e2968b03035e161c9dc41d183a20092370c0bf08c306bc15086e108c21c0a3cac00b05a22a023bdc67906291de60d797248eef1ad41fc475f896e266234cc2791d5118d65068698806f18d401b433b80160cea1b5c08506d51cf614a8a1c8a6b14d4470471b8b0a25ca068c0d11dd91be6036895c8dc730d4ac14693801654ca0aec15d1839196e00596008b773c34536456d8c6a1f122aac05923ed114e229856c8aa718cc5ea44b1817e110c09189872c7261fa0cfc19f0df511ae307846a882312c40be41fd9a6e07f46ed81e520f10fee268930a8613081c1b08a5a840f4dfc1fd8a59040e10442ef8e0514aa284c9a389dd14a6193c51d8553061234ac50f43fb8822081c2aa88af0bb60fec38a85bb14aa14d49a393f70bf20ae435286e28b7716ec2fe854f27b90fee2dd8a53040e1554457865b30060c5470d87870b2a532c10385db08221534a2b81a714aa5f041fd95228cb7081c2aa88af0e861e1c2ed8a1f14a6284c7a08e5507825f0452a4607a7b2142a2aac555268e10422ddc67314b515565298411080e296c2aa93d914760c54509859312091556208840726fe296a208c9ff30be555410385df0822381452a4553862a0d6c51d8a0f179510465099555082228ec5298723141e2662208d37f2aa90c263498722840f081c184425b8aa6363a103c36114b6081c5298383142615fc12d4207b002081a1f1c5a330010c261b08a5b1426294c52c85950706096e9bf93d91819081e12d89ff2e42253c1038a59115e0ae42f88a5284b7617c103c207001627741b08a5b129e225452a937f1476284c1bc885714a5081e529836114b6081c52a85a30cb6253c0d5941109a2284c51d83150b363d7a103ca5304b6287c10382b906120fe445488af0a66253c44789ff0b0e0f0a184c36114b60fe42a7864113ba0f8c18495fb062e54dc1c181b903a615542728587038e46b4809430993ba27fc184894e87c727744a7866f062e27fc184c2650821081e457894f040e14cc1c185871ca634844e1878113fe1794383878d061253f44ee425b86c2296cb4d836114b60f8c52388af129e22a412d82b9024616ec50c8d2113fd16ee4a789dd1e3a5664389425b84b616ec4ff83170c0d16ee12d89dd0b760974208c94f0706104472945bb8876177430f8a130bca16ea303c66f0bca10ec50985bb8b0a27742a7894f070606e40e988570c0e071c1c8901084b70d8452d8641063655f412d866e8b6f002c97c43618ca6294caaa84072e420ae45e794fd0bca16dc4a78f0d1df222bc10383608b6f0f7c78644218016101c70643e38cba284c529857f22ee124426784d10706303212dc31b051257dc96295ea82df002cbc88a8705b627720a1c1b10a5e09ec103922d2a422d7c38086fb00661bc43ce870f108e16dc2dd927d02860f8c12d842102de48822c4c207001648c46b38b570df5136e090987e85cf179c33c8ae10d2a0b442c484db0af61cac6ab8b0d05ce5f52177c29308b10b9eab0857b0bce1a54395871b15c21be4ab0857b0e561a5438d81891982179c042866f060e0bbc199825d066a35345498b0d0a12140c17342efaac219bc183857b0e561a5413d871b03122b842868085125a1cf4c1f8c9b02465e1c8e282ef2ad210fc38b8643099a5e8c3b98bab09ba3bb41e083c527a62c3239ec92d15c233042f3872b0d2a145c39e825d066a35344a48b0d00c614d47058c2c8e7b24b45708cc10bce1cac34a833504ce06a44a48fc50282489238dd5610bce1a5433c8aef0e361afa39dc6ff2c751c6e0428097013606a416881b91f6a14a481b46f98bf219ac58697cb04ba) (ReplayFast.packedGroup 6 0x6360c18081801a02040c68022810306ac00581db010a02048bb82ab021e003416b86ca8103076c040808522ee00340d5800b05ae008c32e84cf27b2020c32285a90a9e07ac08280d9021e032c15182e92b4a0cac3368b4f1b0a354c21e809b07e235ec2498e132d060b1a249c2e503ee35946c08d870d92360a195d2c5006e19ac17f42e9810a45dc00682d70046197426793d901060c743378b4f1b0a10f404d8b0f2d0635ec163cd470cf2185418a41eb8106021432e85a900160034b7a81eb0d5a3a720f5c085001a002c16b865d0d8a025c04c8d5883b702040429177001a06ac00582d70046133c32e81130112044408580932dea0aac04a831d1bea2c3c5a781a1018206cc10c968319ea000447c812503be3f32040c1ab001602148bb800d099e4f6404081112dea139c74e408183d602140ed9177001a06ac00582d7099e4f640418645058e026c13a808106ce4d54b418283161d0b1e042800d0356002c16b93d906ce16cc10ec08527b2191429193550342178417482832dde101412141eb810a45dc00681ab0016043cb7a8e9d010a45dc26793d90a2e0d9cb4185230555076e32e917703f249fc33641ab835602148bb800d099e4f64322821d06ce185c1a181d185064b8458741ab810a197404185a9010a45dc006865d03560744089810f01325bd4362891283a3021432e8fd303a20a0c0ed856718723f541c880951fad076e0068df483a302148bb84cf0c8a0a9c088918b187106ae042865d004645dc9ec8083050207447e981ab06b61dea0d5c00d058e09d46a38fc4804702148bb800d0cba4f6404180130046002c1408493043a06ac0e88fd303b60d6c16381eb17490b1e140800b0c8a478c5db8111255230e20f5c27503d63f120edc00b03b625ec13a8fc483a3002c0898be1013215ac48941ab810a008c3d09177001a133c0418c7d03a206ac63f8179123506ae042865d001a008c3d0808318fa07449ec821d0016004c2bf864b04ea0b1c13281ab214a3d7c19581791219192e042802327b2076a0e8c0850cba124c8bb8083002600342bf84cf27b22de45c381d1120a192c5d64493810a020c9ee42c79dea26fa011c023010a45dc0418013001a19742bf84cf09664f640e881a10f9a0b1c24947cd8cfa31fa163c4410f9a215c1638cc690af1104ace8e5c8f9b2714ace89ca8343020c042865d22ee16a426785f9034107465bc8b8713120b1c5d24023810a45dc0418013001a19742bf84cf09664f640118b79170e11042d48ba50c9656745d640818d965b7a011c08522ee003416b80830026133c32e93d90b52008c089810f012e0264b7a8b0f1bea5a0c2b383671bc5008e0e8808522ee0034041865d0b52192c16b80130afe12cc9ec864501020a0c8ec91811dfa2e449aa80bb0222041406581a70366537495480230f4a15f416a8d5f1eae179461c809b040a31f447089c31e4502060e88085001a020c32e85a90c961f3404040b1822a1ab431e863b01611f360429177001a133cb418b0e8103020c042865d22ee16a400682d7002615fc25993d9087a0d9c44d80810d5a02ec08280231abe1b162b38df48d5b0a9c08a828725750206041808522ee0034044809302220a9c1438133063a020471a41d1810a28540a7808522ee4f641b38083087a476cb58800d05ae004c26786451d3a145ca1f8add0cfa0a140e8414f810a4c7c14380d523b645dc0898089029d185ead9941f055518561ad88e085af0b5c042460b8cf22b922abc679159910dea338dd0877b09d46f142d78cba32548fa9180846309a413289be82ab24a433e88dc810702140068645002645dc32e8895096615fc041842902aa0144089808905ae0fbc36281a700721344267811104620e34b7a8df51d3a182c4478ab52dfe1a2492a989f087e4b1400086ad086e185423285570eb21cc43c383bd0c2e153416a899111f51b1604291771ee20552356c8b7085622f230bcbe722c223621f7c28130cd0b5e042917703a6002408892fe83a31f343628e0282ab021444a815505ae074c0e842d7a7b208720e8c0850cba05541f7800d03a2224c16b42e3808e495216bc155046232320aac085112a19748bb82d7050622a40aa42d7810610a4042865d0026003416b8913001607440418429010a004c44a89130016074c6f142d7810a22540bdc17b22ed08c60418429010a003432e83ef043a074448883670c8a148c9aa8ab52dde377210ec645050242549aa92fe83a318446fa4155810a225404184290026244c00581d30cba45dc00684cf1bc60b8c30886170cde19b40e8831d156a08c414196f502aa0c0a0e8c6451bda2fe428b80ff1b660c7406c82a3229e4e2c10e84e92331020e0e88083010907460429177099e19740e8860f0cde215c16b81050d59215e04a81d08c2b241c47189091172215c44b45578eaa4c1c8cf891485af021432e81d10c1e45dc26884cf0cda145c30a977b001a0264475889503a64cc430c80130bfa243c9c584e305ae155c470c7cd11c1155e3008ca706ae2ae216bc2d70aae1f363e68dbb03ca416a3e6c1df0f99155e16a8903098a077c0fb8ba117020de46d342d7af9e04e49f08c39004a093c2ab8285038e21cc16b4557a1b63cbc86e855723f5243e042865d03a2183c3369177099e145c32291cc920704a415a8d5b072e))) (q (ReplayFast.packedGroup 6 0x33410685db0906173c33580df033203d2066c65f015b0114056807f05460a1a056d1d5019a0a8c05682712ac102b614580ad02020a9c06d86670bbe05b418781030139036e14580cd01b60394011828c854f133406680db0516008c072844908ee199c146c1bd048d040614580cd01b603942668363089212b48ba8449099a12b406680db05160a8c32184772c16199cbe38453070a091c10282f5045e19bc2f281a700263acc2c289c32ab502b604b828b019a036c07284cd0132190c0488013029e008408086672f8e091c0568f430dee4aa424c4101899a1124187847702022342072c4cd089200645eb8c310cce524a056c66f0122133406680db06c6299415183d90132008c02284490c860a0c009814f015a008417f86e3051a0cf42ea969d01ca10ac894913d074237ca146c14f00420244266828d2cd50a8e13697e285170334046808b2882033406d82a3029e0a2a151c019008230c20a7c4cd003a053c618428b899a033406d808f00260224010828b067a0a361c285ab07550a2e26680cd01b602241b18a65011e0a2c0458013008a11242548499231a11d495d428b8c864b94ab040db899a112400b801b003e0a3c4b78e93135a13fc7a440cd899a1124321828b0f860114266865701b6008c224864301120334b05808f28163582066c4cd0112008c32197930082022c0668a9481b713341458023008a190c12280db0fca51b4146428b8bc20a2a06dc0db00461124321917f03790a1e224864331a60a1a146c04711d10a1e2668ead051609b4143428b8046011422486430cce2f5c4748476850f008c2248643036b2d1c12040ad826a0bec00e81b52f2a02b2141d61507260c02119c5df04e2091a105ca7913e504fe9218246822f101c5e240fb803e176c29e820b0545011607d80451c56045cadd83850892190c8bf94f90dee30c208bd5bb0c8662f207dc117099a03ec02284490c864c0c23b866718da114c9b880cc822f04fcadd84cd01f64974bca833d2f8603340108667008200ec1238097022d04fe26680fb0892151493c8365027d089eb1598d2827f01142248473095a0cf41c484490c86099c72040ed914e089c1d48dc280f30a2c1448281043209c45ec4045808a0a341458289050203b42248643099a1f9423b83db0cce0aa2022c04505160a34bc68020808b08cc146828b051203b403c8045008e0104603828328b2199c265816d02c612e4099842f027e3bba03cc4490bc201e43d380432e1d0a0e00c844917ae199c6038c3084670a2c119828901da5bbc04b8eae8467199cbe140ed85060a2c146828701da00841a295ba82bf025c0af40ed81da190c11984752d5908ce141828d1c5603b4224864307b6176c141863b050e0a2c146802126fe4754b8883850b9a39dc00584b90bea10f4119859d085e43e2143c0db01db176ca0295bb0bb60a0c31d8449050e1e9c8c985cd05120064a6b80ed07110a8e1ea85d2850f0a0c145828d00425e343f242839cda03ec266853484cf007400d80cd1149098691682b8843b429c86983251fa9085e28a8bef2e7d07ae33a830883b733b433441d183262c520e5cca92cf107260e3895e81d309e432787070f1a52a415d855d087e03a497341b5803600548d5952e8357091c0d0c03923c106365658969157a1c6c7568aac82db0ffc21e414f8f7a5e52094c4b72b5d04961d0903281b302fcb4d88c11176036445a8379096e0d6c34840d993be02fc45f40d58f0e1aea065cd550b5d03064898012816335c47d5839d1f49020e3298bdd010630ac01bc0370025020e04180d70016168433a86770a824554a7e8319094e5c8410a82b92632255434d4083892a12cc98588ee81032934ab04037898e542c0094027a4620ae2011c08522ee1974267800d004602040bb80b1006e0224088810b2dea020c16b80c10126086c15582a70026068404a8039029e06cc143813304320c74b608df51d3a145c9708b4f000223e4013812503be3c9c76f8e81056a4b6a060c08522ee00dc08882ab010a45dc01b81110181020e1f7800925fd00de0429177006e0a043db808522ee00dc041865d0b5202040bb800d099e19140e5856b0ad21594337866d2fda145c18d967508ae1cfc08a4037810a45dc00682d7004619742bf84cf09664f6404185a90026068406a80bb020a036409480cb02da10a421e809b2d0632340da843f006e17940c6416d817600342bf816d04ea5a0c33c8315050a07249e6842d1d46227c614416d8c8a378c64682a32315032e0429177019604e62678516825303540429177001a02c426793d90c8a42541b381d116810356065808102ee1ab2065c08522ee003416b80b10102008c32e84cf27b2020c322866d0bca2d3c06a80d90196226c14185a90026068494595a50ac210fc8c082830196036405d857f0966191409487a5036606ac1de4129820a5f3cb42813507e625447ab94eb04361f1c6f188e1087a0f7409482610272009449885fb02da078401887c10846375209cc1df03ee36a46988daf03b635a2094c8e1027204a40f292631a6635b46e281db8062085a0d5c429031b19e418a84670eb21a343048267046226020a7c08527b208741b340d5801a5bd474e40b1810205dc0429177099e19143d0931f01aa053c0584081810a02043d091db01aa053c0c686ad1135) (q (ReplayFast.packedGroup 6 0x1fc411592ab104a0566971873b0edd055e05b87df02920fe432081591052476c0ab41598512002c02d805f00b2140c0978f991c760c0c045820f0b96387c95e41578fe2016c02f805900ba08ac955882525c61dc43788847105d052605b814902ae0564338866d049a08da0acc157029202dc320805b00ba084411e866f02b208a415b415980ba016c7c58e390b7e20dc0ac808d02ee3da215bc023191e38e403883d682ef3e1c1928176847b055c05b8149042208de02d805d063a08a60058f888423190402d805922ca08542e585c92f46627c27680710a2e38dc72484a11099055e0a480b70c82055c10a85c90cda19bc70097a282af05240ab8641042213c499e823d22d22812108c67105ae0c720bbc8330cf220b20a4c0b70292016c02f805d02ee3e3c8b282111f0606540468f7f03ae3e520bbc0b70292055e01181518c82055c0bb41498c82017c02c805d1cea390c10a81490ce219bca1491670e8e1c9a0a4c05900be017473a8e43265e002c74540b78c82017c02c805d00de0a9c0a88149045239d472186710cda04ec583801b016e637c10c422982920a9c0378641045238e450a8671160e2812114c14902a20a9ca3c866c82930a9c0a885170cbe008c0a4415195d201bc02c805f0452017473a8209041a390c17082fb054e054432096b50cde27ac32f84cf282219542b3843d01f2015c4bb415180b2017c02e8e750412083472182e123b6613c0a896b50cde2c14a0881bd007208da114c229041a0a9c1ec4229854e01bc71c82b704520f6215bcb07056d0b5e02c805d001639ca15bc641140908a66db9519108a50541f58dfc82ef08ac334414980b6017c0a4886505720c5410392e32386221a0a4c177029219f4414414980b6017c0a492e282ef19f44124149829219f43f841498eea1c6444380df8cfa204203dc05b00be016403d8229056e21ac06f885d25c61dbc3ba86ff0daa05244118023268e201440788810fb20614a20963b04da1faa0a4c05f00b601ec11482b710d6037c42e92e30eea1c6444380231009037e03d8229056e21ac02d805f00b21d3c402822b25561f6406f81490d9e46fc38784dd110e1434a9b882281bf08a403d82b710d61d3c11592ab0c86016c02f805d02ee0b5c26f915709ba10fc431850d0a3a133406f9537026e5e8c7c842d780f608a415b874f0456201402f80590ede1dc43ba86ff0e861c644438823062e2f3490e880f10a24bc4b1d888d10d21faa15bc00d056d0b1e97d8886856f45dc9bf84d1056e1fec42f883d10aa1104b908819110e1c4c3ab95bd10cd0ade8bb84d126fe0aac3ba8719058e221cb9082b6858f0aac3b787570ff21fcc3fb84452b7a1ffa15bc2ab0ede1d5c40a8813088656f440d42ab80b6017c971915710a508a603d887710ca4dfc430844500b6017c00684df040e1dd438c88872e420ae2075c22b280901ee02d805900460aac07588050452208c44387170da601ec3ec88810456501442e407b804620141148823110e1c543ce87430de2016402e887f108e4bcc3f5888900f61eec42892f5111908a60118317144a1aa443182290fb204bcaa083010cde061c2e497288453201402d80590456501442e80bf238e2202075c0230c820adc114943f0f9e03ac3ed934709221fb43fa82c72e421fba163c05b00be016402e827f05e61c5438b87430da64bc40a4880302ee514a075c0230c8208a4a1f87cf00be4dfc9ec87f90cba1fdc3f9857f0d5e1fd433c880301d622bc48287fe856f008c1158641287e0adc47386790fad0ade9ec805b00b20b1c0a582b70da10b1e05f88e70cf2216a15bc75700b601640a586cf0e1e221c9bf97211026205409488168557008c02d805910ee081c15387d30456501418a937f017e2204430883f0da21d5c09442a980b6016418a80bf1102242c36842a78c820a8e011822b287d03ee33e8c268103053c203800f01020a3203ac639089e112c22680fb1bfa01d4010428d82da118c20386530cee19d4aae86e30026435c54385971bcd0206329808127350a2eb9b883710820c72143c14f273505b632980230cea10820a7c6750287050c203814f0046194c2108309179e06c493587bf020205b477c8083033312cc375416d90722f4a0a1c6532ac2008c18486530842050c23186312cf21b8c380878723ba004a0a1c023061206c43298421029e19dcacf8143106e175c2198307057248b413d86fb23de1c3c5cc82b705d9050e415882d00460c2410d83f917360ae429781430b11053e10d8653027a003c0058bcf0cee19d40118309070606e493584b90f7e0404259814f2ac205b45cd80830a5e384405d80bf28da0ed20b6c0230612002c41b84330df20c1c15c922b1715053e33a821b00460e0c1848673027a003c005814f02da5c84bec82b91cb232e20b6c673027a003c0a7867500460c2410d838300162f3c93587bf020232f4041852f0626120470882b9098618aa0a7c13d152e003a080cbcf001619643148625277103d60118308804f009c18440e592022dac0bc8c2c81b70cf4a0e40cd8cbe033402280db1416037e06685db1bc2501407d826d01be01ac07240df8c86011406680db01be008c17740df819a176c6f0940501f6053c01040db819a378406685db255613343218449019a3cd48bf80db09fe5e0c23f8e2e81b7) (ReplayFast.packedGroup 6 0x45ea003c7390d3e0f1c00380688007059c9609227000600c436d90e10d82622c96f404f80ae00440488fdd012602540448e9126ba3bac0ca82c11cc61a8435c86c1009e3ce408c80a10f5a030c240845d04a1013e7488eeb1cc61a8c36e90f9021643ec293927502d643fc95b92b521c20e946c64011a1da025487c841701223f7404990ad0112015c02790fb0a4e0e6409381031e72121c2e38167002203ba093cfdd0a4e42b47488eeb032a0b0473186a30d4e1b743a8818104d261b2027c02900ae025487c8417009e02447ee8093215a0224748810b02223ce47758167024e43fc0ca822d1cc60c9434e90d90e6e19ac1279100832b42b4748821b04464f5c81e8195036e5bd49af412782ce1484093422d81120444748935d29623baa115c8af035e3322114ccaf038e2b62113c22f0cea31ea112cc7315861b5c51c421180f6008c2b88d44841f0b444ac8a631ca6161c9118781055e4f520e0c00b15ae0b4452841bb91a619ba0a8d17700464f64267815080f719c48bb807b027106ce0058a7b05a227ca0c4c00b14520b445584179897e16ea0bbc00b0cf20cd2075c4c90f6501ee0bc89f5031205dc03d800b046a19bc08481130132025c8ff8b4f016e004c41b91f101d6060c6af836700da4b84ad98c8c831319740118d4502f3062403d417780f6008c9ec81891a8905c60dc81dc80f7008c03d832d13ea02dc009883723e2054607582d105aa27ec5008a0302971d7c4fc40eb8046351432e857f0016033c00582db0f2a2a0c54689051511033e01189d913be275c3af89e0816f008c0b7800b016e19e434989e4816f008c0b782d105aa281a03dc02327b20cb46a24015826e04d400a828280bf161cac0405d945222c4031895880b7022c046832e80b328dca5d8a50805300a433b802901d600a402d85a100b202dc33a887080b701ec067802902a205dc0b880cf00b201ec02d805d00461ffca9086b510350166014807b0296069c067805900f6016c02f805d254205dc0d787fb29fa4fd477c85e50a1a22bc47f969082ef033c02c807b00b6017c02e886729fa4fd477c95db0bca143443d82f10a6623fc2de40cf819e21f40118803035e033c014807b10fa101c01188030016016c02e95212e4220820b8c02905b2203202cc0590052033c427405980b200a403d814b880e052a02cc029179e002c02c807b1df2576c5a580830e9a0bc20a5c02901d719d4436405980f61efc3c186ed0e22033c02c87bf0046070438880292e4203ac979814b02a33be420340eb90f21ffa02cc0290ca65c8441088870b7600a443e84072542069c02c805d01d606cc0a840eb805221f420392a10e5203ac0dd415789c60fa20a8c22d0fd1052e4578887103d03ae0148bcf0016016c02f80590c8a1ca414092a123c606cc0d393270a8e0bc4295863f01d63e6474581530ad903ae32280ab1c5a0082067c673005102de9d492e925e501ee4168675005300a403d80b7004603aa05bd3d9016d01ee03d8029016e20b40ab86d10eae008c9ec87f126fe2094a8988268053033c014867d0fc5052633e8308819f19ec0678023029206a440141498046033c0d4814a819f008c0a4805900ba099411286f30da6033a0a5c05902960bc49f287fe8297225405b4149816e055c9ec9177096619f415440df8a1e455c222864d06f212ecaf24029816e4f6401180df005201ec02d805f00b205243fd87f10f9e0c240a8844302f228420a4c157016e037c03d814b00164dfc0958177017e052416388188297055c06f807b02e205dc0a4814b10520b3c404417790aa0c5441282ab0ed64bba0b8d37f016d052e02d80591102052436888090dfe5e120a4c05b00be0164a8f412ba6fe2d9a075c02900f6016c02c87d10fe2220441240df81be02dc03d80230fe219f410340df80f6016c02c829502ae037c09580eb104a220405f95850da104ae33e80b701be055c03d805b00b220b40a487030da6220418a812b0295052616794c52f0a04ac18a40df829202dc320802901be0ae440595eb2bce0c6c14487af2afa056427786bd044e4b94162856f13d5037e0a4807b01be0a5411580b70c8201ec33481590cfa201a0acd5eb09ca55f20abc0290fa600a403d867d0fa10526014814902ae19f43e94157829202dc0ab815900b6008c184812b058e474c005880a82b3055c02d805900460c2442c831482af19f40a4415180461fda0a4c0b7005201ec02d80590fa2008c3f888870e2e1b4c440814b104a04ae05d83fa819f00a403d87fc816f01ec05b402980f600a405bc8350cfa21da01ac8e5108100a603d8157054e00d4014817702ae02dc33e805b00be1f8c405820704564aac0ac8314806b19f44324029829202dc1fc821100520be401a85c90cdd00d6005805f00b23a2c014817702a100a6005805b00be3e64005805b00b238ec095864102920a24a1180cf054e02dc1fc82110b9622ac22d820f004200a401a96a08257052409595ea819f02dc0a483f90422083c14486410452033c00e8170845308a402095de845305242838211001602dc1fc805f00b23a2c2e1925280530a9c005822900b6017c02c8f9900523a2a114c0b702920fe4108820f0c820a24a1185cb0156117a108d5e7029105de8ed814882af19040ab82a31051055e0ab8807016e1f7c011805b00be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c168803f11ce2bba01fc21b001617f41734007825600fc8bb805905a2001c075844500ba0c24287812b05b20b444588211062e0c1c11281b280bb016401f9177000e0b64168818500ba28dc5d880d73029017610780eb061212ec11e867901c216ea003c03f22ee016416882d900ba22c48ea917723520c2451b820f0256298c003859b06b61d046929121115e0d9c6ca926880bb00fc8bb805905b20b44107805d02ee151453183510b36033406c89590e261dfc9e5417782560164168803f22ee0b6451b8443041e0c2453195bd0ea61c3c06cc211062e0c1c0d9820b2f31017609e803f22ee016416c82d1041e062402e8a3706ae084418b91a9026e082c1b38fa080bb1124321805905b200fc8bb8189027a0b440058211062e03341839427026e06cc105895900ba136471b979903be0764386871480b300fc8bb812b00b203ac06c822281bf19d411140d9a2ee002c0ae8aa501b219e46bf40d9a2ee002c06c884b118d03668bb84ab00162b9c0d7859b027a036405d8d99260651b41a88ab108566114031826281b312ac0058ae7035e0844704830714f61a5c091978080b300fc8bb800b02ba2a9402c84bb0669016601f917702ba002c5738aa50b3600fc8bb815d090204ac00583350a1e016428b914c80b300fc8bb8236807f04ac00584b300b215fc0bb937f09a2037c01f8ad9061206bc442403f8afe002c01f80130aae09a43058a9d035e19e41ad87412a2218145758759155e26543c388c50a9218b45df403f80162254141850f007e275c4f089d3236e277a01fc01300162254141850f088a036455d8ab90a5a1c6c8f281af31122a9c3b0827b052e17743c18a7325064ea49298961007e063206cc00b112a0a0c2878ce715c619341bc89bd23721d841ab86010eaa03648e7428380262b1c56489d9156606bc1ad852d08864f042a440df82ee134402c937f0afe12cc09582d106120a0c44a80df002628f451f8a2b06b61d04296864f088611949e188af0eb209fc2eb878713da252c01f925281bf2254168830900261944287844505a20a8c1528a5d038e0de406f91e523720f043b283570f2628842af855d0bba179429585330b9a22ba152c65105a256f41ad875923721e1c1bc91610d66254a151ca2f146228ccaf791e4850705dc168830909a24b5c0bb937f05a20c2400982810256111402c85a90afe19e4530966d090a22ba140c679148509a633c89e482ef05dc16882230e7a0b7c02c857f096604ac00585af0b562b9c50b84cd1582110cb36860515da232455842638d661f8211ec57f0b5e298ca298cc31ebd05de02c8177046f17442d7420f8016274c16c8aa482ef133402c8309000f15fc095800b02ba16bc2d58a63154a28dc3a088af019617cca63978f000e35da02cc4b302ba05dc69d865d154a08dc531895901c2133451b835b22c2550c02c40e18016057419a8a63095634ec661812b01d611142878651041e285c070423782ba19740bb8d3b00160b445528ae70b36330c0dc823d099a08dc252423d8016057419a8d3b198606e409580eb0a1e145c82841778cba05740bc815d02ed08de1398118844b082cbb542238016088a110c00b0442088e2db8ae084430b44184412b84420b440118a4904420b64095800d018e0702110c00b0256088456b82df054a276a110c00b04462b4a095c00b02562a1416d802313b504ae16a82d1004627f2063c023018e04ac0dc889517ee0884111809b0026089411b809304b6002c16882db150908de11080c7071a45dc32e849b16210896110825d0446004c0118a4b13fa026c2c293270f161ba48a989db0016024c9bf838d04b50886111812b004608844fe894d044a276c00581b917ee08da112c02302562fdc09580230442253411189fd002608f42c293270f161ba4b704221a6fe004c110838d04c6074c011812b17ee06e411e8223044a4f641bc90330ebe0cea131c12b004606e40058bf70026088411e8585264e1e2c382829904ee0934916903306f24dfc5b38b24849b1904c5e423d8442008c52582230256008c5c789b5036206e416d823784ca4092116c64d13a1088e111936f018d088e1108023025606e48bb8aa103a6044c04b8c8c84432254063412b818e04ac09cc023027209c421d8c4100e6171401c9250827309c42ef8023011610ec41d955f048e0facad98ffa825704ac09c41ab811206aa0dbd8d3119a08620cad37f0a2e19b4307865c8273031c8bb865d032a183c09c866c832b031c0ca8271122106568bb80c7112a004c0a883d927b2133c0098367018e22541c68913011223b460a8c09286e30820c0c37921b504ae35980c6824f59ec09383591841049e9ab967b194904662ee8c1e81df163c6b540c781de326433e80c681df19ec063d3d90026008c0638a4f189a166c0d7937f1ebe31d2063d3d9018e008c3e240c78026164c3bd81af06b615343c587051606031c542800b0256624c57c40c78cf24d1c56840c394922b4c36b8c9c80af19dc5c6404fa9f204d2025c67d057100c60e986d68023422479d82212049001e1a2834d0af9000e0448e91012a024c04890f9215a004402b804f0222040c001821b04464f5ca71903c800700a47ee8f3902ce012c87d85271d22345c001813d0b5a384c06384d521e610541f080070db21d2c355948704c6) (q (ReplayFast.packedGroup 6 0x17dc3cc40e98f96194caed85ae8107194c01180e9022e06ec70b8273010617dc3ee84b90b560462041c0830a2a53f42038037022e020c0dd85a10a2a53f42038f071c2e5c840118675070604aa0ddc117010606ec3358590837703a40dd84b90046069c2d080830a2a5c84a7e84071e0e12f433a812b82560c220ddc0e901061454b908023037653f4203867506122b6415c8419124a31e4169898c8377045c04182730cd606ec08c4117a68e045a074c839080e1b0c1398bc481074fd4203808329662f12041d3f5080e5c8401185a1010619d45e2830915b232c415c8e1728020b4c20c8caf0a6607cc4929785131a2c8c37d8c79096608a407441f38bbe54e45824083a7ea5c8404181f30242101c0118675178a5004ac981fc83e7140c27b84f908ae469c1eb40838046020c22a412b95b204ac15c40838a02020cac981f28107008c9fa84070b425384a7680830cea0d844928ad908320b4c59141f383e650049fa9721080e008c090867503fb32bc4dc8cb105721a9475841f3a7ea045a0f5d76d26fa085cba2934b2df5079e18a81e58cfa05aa0efcdd3043a0c841918fca83bb3a7c311402d805a19f4a5841d982ea037a0eac9f52df60bdc9be41c5897647920dfc261061106ce30c860f092d06760e389e683330114b7d850a831b131c2608c4e831306245c1867d18f50626113818927b2310a0c4cc7b0026320c0118a3f06b619e432e8c8b0afe2a5c56480070dc2245c392969b1831050e5bd81432c2d05aec40814396e6008c4fc81af000e05ac5ba858702862a040b58b750a5a151c011878b261e27e20a1d55d02d6050c5ba41778f7e03ca0b5c02313f247c45b9816b00160c6c57a889516f603cc3df86fd1a5d05ae5b98081112a2dea0a5c52d0b1e193c37387090f1e0504b2295e282870c5401189f916e606bc003854f16924dfc8bb8b6d071a0de438d903316b61eac1f595b30dbe10ec4894141800e472a095c2d30d6d047e1848cbf1382499415c410da7361492083c02303d504064be87af15ed03ce5e7800b0cee19d4079810700460c240868b97028626040668315023e040459181a7160a567a08fc6750cee2e5c0a18981019a42aa086c675179e002c079867716fe19248aa8658820f5a54079cbcf00162a5ca4e81990a8103ae005802a81cf190c8bf82e3037e11ea00ad5fb062e1aa41fc81352ade0052014c02908190386014920681bf00a434240d9805219fa043c029010d029e01486aa81471cb415c405da1da375c1d090fa80ab01541c34059ac1e289a01fc2b90cea1caa00dc5db287e18cc742866c800f028c01f82d905aa0164005802303a6073400d801f033a0174aeb800701b208d450484cf014e116a06cc0a701b1001e051800b039a06740e9853900464f645f180071a89017601180590016028cbc781d3039a067406f88af007e017416c86411a8a16ec1b581b314c617c41e5895881bf037cbfb40a780b2008c184805d007e0b5407080a7140d038602e8059007e0b6432e8694814f002c0518211039a074c1e5831700260674bc7857f23fe60fc053871f01bf198c08640a780b2008c051800b03a607340ce853917c60c2402e88af050219e451a890514c1028e02e803f05b2016405193d90d29028e01f805900ba0b64051937f0d29028e02c8023061219e406f80a704220c5c02c80230146017400585bb0c82233c53885a881bf01640118309014615fc02e88af01be28d45218441002659b453040df804601643e240d98046001a053c02300b2017401f82d52a19028e06f80e11bda028c06c81e726b6025407981df007e0ad47958d0b01c2071c16c800b01fe042c32e8013219a08bc1cc97092182506cb9540a380ba03640f3803f01be038415a81c703ca0b640058275012e024c046809b19c6358c69f80a3014e041494a9177045e5c240068a9f000d028e06c81e503ce362401f82d500b235446c9814501ce35d40b280a281cf03640f381e51bf2362401f82b51ac6071402682d500164ccc05792bb023e1bbc288849f02d636b42aa40df81be0386bda809303b9037e06f8023007e036415a81e503be079c0708f2b0126358a070c0e126b6041c19940e18cba03840058329047208ec01f805901b2071c0f281e705b208bc0498ce31a7e3624073943f000d039e4588141028a35d46a88e69266602bc02189ad01cd038601f80d90562079c0ea81fd020e0cb206cc0d900a25a6406f81f3004609b40dc40df804613d206cc02301b236c401f82d500b2022473780df22ee042c08981111e363ef476981670142051401691fc81bf017402c85bb002603646d883090862025484140d980ba00fc16c80590cba008c99485ba80bb008c02e40cf94662c7ca88405d807e0b6416a805911ce2804504889526fe004c9ec8a03029627ea01fc023007e016400589d280b30b7c02c403f8016017401f865300b2008c4f2889522ee4f6426780ce807f167c01f84ab001a037a02ec05d01b2003433c8222807f0b7c01f40d980ba17f4ab0405d8ca60164005867906120034afe4059807e0b4416d800b00b22a2456c800b11ce182a02cc0130cba15fc8bb82d105b6002c0d7805909a2133c3ca8f5f1505016647381af002619742bf82d100164dfc9ec88850cf22b347af8abe807f002c168865b007e0f2c4b5403f8cb6) (ReplayFast.packedGroup 6 0x1d0c3c38279193606fc6118359085639545af83e7045e2ecc65541db804607020e8c043253106fe3a48cad00864a64094415d885a004a094c1293086031c0ae412982ba04a40b9c0c7171905760948155171619d45ca41558cfa19dc64d4129a68e0554011812902e6000c4918ad71946313c13c8c9b002606341ad815c82eb0d74770846882e7000c0aa812915ae328c0ba8cab1bc205ca0bac2552fdd05ce0098725184505760e089a882ab008c094800314a104a60118129018e2922094c129018e05549bf8c7115a6248405f80072e9d05569ec8c4a82534f649bf80130046081c48f8ad1062a31bc13c80bf02521d74382800705350126011807f00920c6c338866f2abe12e40aa85172b2e03343a395e682ab010c27f92e50fb904fe06687848093003cae44043800e010c0b9801300920e641d28d0f02aa3432024c641009204fc0ba817d1a4904fe09f815d0086198c0cb404982ea012409f9553027e0574331861d008619043228113066616746a28d1682eb04fc021815d0cc6065cc264049809219b409fc007008619943218663002605d468b80951a2206fc68781f90ace04fc5a78d0d2626344c24d840902263454142852119ed06fe6888013037e0e4468641bf80861994321866300760d9c1b6833f0112103a0bac6410026010c33286430cc605d4687839f072a0e6c6898d0d1a220444269811302160d9c0ed848119ee33c41ee820b03271eb496c8db482eb004c02181551a1a0e9c0b9c0951a2105560218643303504fe0fc8d0d074a004a021c043027d012632086430936134a021c0130c82190c02181550c860d9c0ae8d0703ee3432021c0490876010a0aac3d3182504fe0038cda8093010c0ae86630c3e17dc0ae804302e62f7a023cc5f017e24ca021c0430c8204fc024864103f60784023413f82ba010c3208d0102ea16bc685404999ae05d409f40478b5e3412021c15d0c82190c33186450086169c2ce937b008e33fc1208154808f0574331864503260122021c043008e15ac0038d168087011c02181bf0ad2348c00941bf8c6619042d7857483770e7400940478086057433286630c8a06fc68481e30326011c0e881b91a0e104c67481bb17b1078e0ae81bf19b207d467d4047808e61ca0dfc1fb008633840ae86650cc619140f78cd5032661cc0e881b9008e104c6698bd919ba06eebc783e5179e06ea021c20f0086057432083b0827f16bc6714043827e010a0bac15d03d2078c66c404997b206e2021c013309a06fcc26801302ba19141078ce31a1607f40f283eb07120e1c240849b093e349c67980430ae60784682404382ea057468580490cca18cc3318d290aee093c2138043010e2cfc8c396ec841f19040be413f808e057432186630c8a06e41f592d506de100409f420b9a1a100467541fd876e0eb468e41e59a360ebc69241bf8d6206fc68c8cde837f0e541d18cdc8087010cc3941bb8c825c5a0c3c2b32c990576003815d04da190432281b9030e15620aec15d04e21904ab041878c8601fa0b9c6410b55057632086430c8a06e46a28cfd02ab01fc66141518222044c0448e5080b30164184403180fe318432e81510062168c6f440319572008c517803118b5054618a877b18be2a5c0f240f7800e03dc009815102aa166c1ad815d127a4dfc48c88950ebe24da0aec0230dc222ba0aac35b004622bc33c85930dc224a20a8c01306b6008c03f8cbf127e4fbc4578439045640aa07bc0f700fe31ac18a8023115e19749a38abd0cf231a42d1803118c503de0f3955b2b36008c457955b2a06055407b8d9b0dc103de009889502a101fe329800301ee556c07b80dd00fe03cc3df87830b42000c32980232752041e0d7955481ef000cae481070046000c60e801b001e03cc3df86fd01ee19d40d781be81ef000c32984332ac103ae14788f28037006c14680dd80065722002c0050069006e0018653004603cc3df871101ee057441b8433060e03ac478801b08fa0814aaa867502e5006e2eb85f52e6e140c00d80dd1ec105ce93e82b882bb000cb4a414f84e2045e2ef969681ef03cc3df87830006194caae955b2b92210c5ac40eb80064e6c0a795c880ff000c03f40e98a5a14cc66440e78bd6350a05cc63d2e8a0a4c63b40839726197202ecacf192226c434c8c888023422400881731cf1016e0dc82fc8057154412340038046016c01580830006016c02e83f9030e469c03894172981017600183f700b6008c015c15d0055016e3be8002806f0e0c0df4003822e000c07485df103a09bc73d8037023212e490481dc806f0264a2040038046000c20381bb01d2004c01b8675080e3c0c1848c0300b500de0098653004612cc07b8037098e11241848c0315b2039c16984b9285e51b48b993750206017202dc9b915b20b4c3d140038172000c18c977080070c645e781bb01d2008c07581fd00060d148b9805b0815000e0058003002507f600980e903762f3c00583890007000c75540b98016008c0158319010602e438588ee817306ec3299721017209cc00c83890136002c04985a48173026c18c81bb01d2020c09b827313d636741e7838911de024c05c82670bd106ee9a3840701d22f14b2585dd03f903a63e580e92f4206ec0fed1f1062e008c0ae85f7010612e41aa802b2412177c1378e9f0b7106ee3e597a10257))) (q (ReplayFast.packedGroup 6 0x3acc66480c90bca53f4573864f254a110c075cc61019a037a064cc33180a410c221812318c224d406681048043573c01080a7196900860928503196a041459d812f07f2369407581850192387c010412580d21db2082c0df0b020b940fd8503046d037e0298dab004608546b781b9000e405a063d6290025029e28486790472332a04fd1f10ce219bc117850d0bca3012034c5df0451014eb908eb2808311c45a040298052004c2cd83510ef21b9412b8095035e001c0298041024a40fc307809b0b5215a46464053800e059c0538f128083001c0d780410026166c1a880951b1e4b7c81983a1207201a40478e6500a61da4014809f1e26064ca468ecf0f8211cc5a0841d067e40d204fc007035e02546c792df20660e8481c8053020a3b3c6da8145043e4a42034c007035e004c04a8d8f25be40cc1d0903900a61da401480410b360ddc1ba80691e260414767809f014f001c0b48165205e3df499982c3014b026c646409f814e1a7c6da808f1cc901a604a92df000e1da40d7903306a20a540b3848b091a1224053903b0e721a7c063809f04fa028405287b1291a3b3c7be83c900d211ccc34815327fe3a2a063c0df01c209e42989544805300a406384d106ce0ff41ff8154824b001c127825903fd031e00381af0026025496f8125018d00a601481af000e3ed2014c2570b5e183c30c85fd0b56153c96f80130b360d443bc8731035e0254214800704be0ee4063810909a640fc8128c8d1e2611b4212824f0aca036c0f78277205e17fc2f6802884bf4b7c04a8013000e049212bc1af0026166c003903c808306bc0208095000e363a020c1af0026166c1ee80070082095c81286190879095e04d902c808306bc009859b000e40f40d7801306b2001c818825d00a20f7492e8041039e3232020c04107ba0d9c23681e1035e004c2cd83590a9a1e2c3828007053209dc01280db8aca05ca020c01300820e840d780c7800e40e2020c013035e166c1ac854d0f121cd402080c7000e40ca063c42900260dcc1c692df04be0eea020c1af0026166c1ac854d0f121d1439a8041035e004c1ac800720620f7404a8367019a031a020c3dd0852004c1b982a707760ee4259825f06ce5e548ba80db0892010498580990a3610f48b8813509720f9ca63837d2cee095a12fd047013615ac1529026818f06bc0098359052a06e40039031035e0a540dc80130b360f741ac825f055210a41b381af0026166c1ac854d0f121d14add91d5018e1c944638f6b12d50aa621e85a30551097e0d780130b360d641ee829503720a9c00982ab0b56411cbd6825f209d0aae003865f06ce40c2154d77f08690a9e003917320610a960f0900a824b04946c742678ad2099a101c957017e26aa0c4d0d1215e0c9c7ef417f8cce091a080c00717020aa45c38101054e2a0c01189fb054a05fc0c48b852ea62bdc0368b6683130aa45c382a715060404152817f03122e0401189fb035e6004219883b03660e340098af704ba48b410187010f0e1aec1cb83a921cd0a961548b87112a0a92153c2a705522e1c08085dd17020a94702879f031104061548b87054a0ac45c283e30312008c4fd82ab170206bc3cf805f15061e2c382922d02010ac601189fb055625f45c082a9170e0ac40c4817f0f3e5d4c541811d15ed0ac62ef8e0505490aae1548b87054a225410d8b8116ba0a941548b8703120aac541802313f632dc729878b0e0a48b457b843328322e1446a9527055f4f640b542ab97020624296817f1702008c4fd81b1277259e2154c67916fd0a9e01189fa854b609c5c441998bb62b6a021c043033107ae02181ea83ab010c0ea42a38086323a14ec043069d0a5e02185b4836f010c0db4055808601520dac04303690a4e021940a851f010c19c428d808646b2141c04317c90a0602188ce84db010c1bf42698086530a133c0430d0d098e02183da84c3010cb5641618086058212ac04331a508f602182ea8477010c347423980864a5a11bc04313e108d602186c68453010ca1f4227808649a2112c04314ad088e0218458843b010c8bc420f80864a1a105c0432ec107f6021918a83f7010c98a41f980865b2a0fbc0430ded07be02197ec83d3010cbc941e580865e8a0f1c043251502ae02180aa83b7010c97241bf8086509a0c6c04324e505de021834282e7010c31f405d80ba29120aac0430cd104a600b80190a7d0376280801a818f020406e40c3808652b202bc57f0821006e02b801b0252324c33c8ca08037003400d8155112a074c06380c282ab4d1c02bc05702e6006a094c0c70035049e18484c108c9015e00d80c73085006e093818d00ae004c09381db0b16078c09481bf00362934011818d000e05544bf89fd150a49ac0bb41db825206fc093801b031a076c4c984f283c7049c156808103b7049c0c680568383010c52041bf824e19dc9a8818d8006049e01181c1024e328c01181af14a1049e093802314a206fc6118ca300260d64aec8749195a09bc0c68b2d04f648045af857f1cf632aa0c6d5d9037e308c651801306b2049c0118a510252177c1378a4d1936313c0c6842b053a02ec0c2859b308a0184400815a824f576402181e315ae2b540ed802314a2328c4db81b1037e5c84596922d0e021cbcaed80130f0e049a0f1c01315aa076c0118a51194626dc0d8958f0e02) (q (ReplayFast.packedGroup 6 0x18602586e300465554ab085df149a01a4aae80ad0256018400a80232d3a5574aaa804b04f6339437140ad888e5ffc41b822f002a11f42bf8307040a4d349e7927c80c35584526955d00d2006c37180c70255012e025827c809f1acc2ef8061016604c409580ad1d5a1b8c63685df280a006c1e280230d66293400a81a7009e09dc65393572aaa1e045af91bf2d3a455c3994131827e02ce2ef8061016609c412040b3810a02cc03086b30bbe069c0ed831b03fa04ac00a81b5026209c42bf81dc82631acc371955d05b2053c09884b504b106d62ef814f04e2142c22881b483fb0a2c3c240b3810a030c059404f809e0c0a059c015002602cc472812a816701b400d86b308762ffc0f3844306b61d04b3e80032aa901861388061041a08142ef843b01660b5a030c6b30dc6004c1068023002a0d64030812b05ea0be410282db0bbe09ac04481db280a055c1b3937d09a6023c0fe8d6084d71acc2ef8247034e4d5c3c087972d2217949e493570f121d6caaa9405307e5574a8888c302610186106812b002a14bc00982050d66177c00d86e3273e0d6416f879b00c21dfc13542df8a5e0f149cf835906e10b6e13885df01322ee47b0426d889e09b216cd555054b0a94461955c85af04ac2ef801517fe128c30f42d58bbe29a2169d08f045d09ae13582468007000cc1240158006005204fc003013d0176001805c833b000c0ce411f8006047a02dc00300b50b460018eee82f3000c0bc40e580060392167c00305cd0b1e0018694858b000c1d942c180063dba15bc003127508be001822e856b000cb6442b38006179a158c0032c250aae00194a68553000c76442a7800610ba152c0031c390a8e001888a852f000c648429380063202143c003148909f60018b0084df000c5b5425f800630f212cc0031259095e0018940849f000c504422b800627ca113c00313cd087e0018a90842f000c4e74207800627020f9c0031315072e0018cc08347000c57041a1800625d20c9c003168905b60018a7a82c3000c5774159800625620a9c003116104c6001891c8257000c011822b08720054a808baf115e04ac49f80f7161a04c45a1922d0e021bec3c3870f00be08bcaed91f10bee2bb418397990242048c00d84ff089613ec3cc814185460f5a098c0032a025c845d7412f863619c48f8828905fe076c962815904da04d2095d55b025658bc0f98b0c8257000c0978c6b139a04acb178b43004622bcb6687010f0e00548b08012825f000c09789cd1876008c457813119a200540d8814129fa2bb439280128283000cb178b430256008c457922d0e021e1c37d8015235e17dc18c822f1c2a2bb4c158351087e5742098c0031e3d04be2848239161904ae0018023087103ce00486de81d7112c00d40d7851205ca040c391206501fe044809300724912007cf0f1219000e001800f2b9101d6980801a8093142c0aa400f82da04ac024800f179e03cc3df878300ea04bc25c4075801e03cc3df8783179e012466781a701ae0504040807f01d604c42ef812b00ea55320a0c00f01e61efc3c1804927e2004a098d2ab00fd035e0958130801f01fc040812b01d630ac03a800e81030204011807f0256050425c80d702c2054c03f812b028212e407987bf0f062f3cbdf835127f2352a0b0c07f0256050425c850704c203aa0a9c049179e03cc3df8783199d05060248bcf01e61efc3c1812f834e333a024c6730cee01fc09580eb0046000c4fb8b69149a01240978af2809303ac5268048825f04ac00784b90f9203ca095c07f1d5a03aa092c5e10112049423c8089012605fa092c6890112024c0d041058a12089a075c003050d03a604b83be81bf008c1c181b9000e4dfc1c680df18f232bc1bc903281bf4dfc1c6831500460e0c10381b9000e0d6c06f82ad22ee40c4014836704b60f7408980890222042c7da8e651d9e5d5c78940df86b6166c0118207000e037c0e5883081bf008c1038965029626ea064c4cf29de008c2ef80cd02aa09c409c81ab032a25da058c9812c762a1a053c21700a70a4c1c4402186ae004a00aceb3196a16040108ef915ce00544e3802314c6014c6448073ae6e2324704823680a709e400395f10df61c1c2408651192e08bc0a08307106d008606f8015ae4209bc00a8e7b177616ac11d8446802b33241ef8ae70046298c59d827b002a32242d88013004257341028ec504320954b7781a3087e058465a822f097614ccb5287670e261434b0382ec80430f7c13785df004648241218021052e385c047828109a602244bb4021a412008449a826f0bbe090c00983df1676008c00d8137024601cc047808910920f6414080b0804309bc08b40158b62005459d802101be053c9048b04802b09cc18b8015288247c42ef8aa2804324d42d880210036048c053850d00a502ce0d3835e814f008c531827b0b62008400d93f50cda50043388ae70bca08bc183864f0a6648bc9c78713138e1e44066844318c10086011802108a214543548b4b2802082cc2882a326d1014e029802314c632d433c8ccb1d66332459d827b016617740538935024604ac11780e904e61e642f2938f06d2271a059ccb50cf2332c6648c33016608bca0094b9002658a407540b38046298c59d827b09aa03a40648c890166111432691ba819303a426a88490046298c59d827b196a) (ReplayFast.packedGroup 6 0x14409b8153024616347c940cf8046016c02983df2aaa016c029800b07be600409580150046014411780130b0a06bc067407db00201f402d805307be002c02880230cba08bc00a812b0b0e012cba99554819f012cba5955480fb1974011805b04ba014c005805100fa53f404b861303720dec08f858d209a14a47dc407d8cba005403e80930136016c02980510016004c1c68eaa816b014401180cf089602d40498271020502d602d8053019e04640728045016a27d2072c05b00a6033cc00805104da046427f844b020e177c1ef8a4d0c465bac2148099012a0e341e083d7067e004c31a93d901ca0b4c1604107819e112c028826900461f74bda40b580b6014c01180cf020e600427f800b063219aca70888310ea05340aa860d0169041e067844b00a2008cb2085df0fba041c3108095051d041e06796410bbe112c02880230126040e1348170819f033c2eb865d0256177c00a802300b6014c005934701c7012c08680e72aa9033e067810301c6016cbff983f08a2184c12a81dc8207033c028802301c660fc2288613012a06e414740e3819e0144b20843b012a004c1c6836704a215e2067d7ff00a2186c31180e30a2a024c04680cf039e09a4c388017003e5f9c27085e9131e0dba067c0230c462fec06740e380b6014c311809700462fecbff800b27ea02d60dc865d058a0dec727405b816a2ff40289721004613d432e858d00b5033e0498170816b014405a80cf01c60c6c14498012afa0bfc1fc807309de09a2071c0b500a2074a067c0cf0bbe02d402897ff2c8204bc309915929920902067c0b500a21eac58240b580a2004cc0080b50bbe076c04d861d011e17949c8817f040a069c32e822f025600542c289c2816b025404d80230372371a03fc38d07124c4c1a481d480e704d48af80b500fd014e03988e700a62c3a053c023014d02e633e810080e74dfc03940a783d20db2000c08906ce004c2678111000101fe8d5817280f7226433e889080a701cc8bb80530cde01ec139831c80f7014c33786bf0639014e03984d100e61974029807300460144071829d00fe029c0dc81d306ce0e3400981030c1e184403d80ed1226250c1088d5f0cd65e6c99984fc80f7074c04480b90cd601ec012801111da07244d040b98d7e3a72000c001019e001c47640a78046029a03fc0230281014e14e80530bbe040c04d8e9e80a702e4028802300a601fa05cc0e300a2008c526844b09fe082ca0980b917c501fe1b38013027e177c08180e30046041c1f594f902420f5c03f85e90262184408b8132827f16e46fa41318bd2244c30882112f8e5182090c0130bbe040c04680891d5e244ca298120820f0d9c00981032b9a041c044891302430c741084107ab9a01cc11f93c71be9040e071807304aa08542ef81030ce2138492940cf91ea23ec45b88f7019e23f2081c0e302060852071c5d70bea52cc07185cd09c60552071c8370c72038c0f281038d660c72071c5d701c60552073c1b1245a1c0437d879d0e1e032e13d86468167145400d40af8f3e0052039c023002a01cc1bd86b3020d01ce00a8051045e01cc38087870b1a4c9a039c01500a208bc2968023015e04ac059819d044e08ac00385870c9e09fc2a392232aaa1e0435980730e0e1e3414382bb09122e9a059c015000e2c0c05940af80a208bc0578587018f001cbf780b3a45a05b2057c051045e14b4011819d044e08ac00385870c9e09fc2a392232aaa1e0435987070e1e1e340ac8e4705762ca45d38f1d0912039a028c0b30d7e031c2fb80b300a2177c30e85a30c3e023c00991f1009e008c6a280150c0602bc0d38232815f1b8caaa8beb0095014601188951a8a06e4059837b204a17dc81f8015018e50042a780cb00a2022473280951222187c31090370256199c2bf841b2e0e4ea4390878b0dd208047c680911a8a02247328fb502ca059c7be8f13015e040c37194b707c240d2081c0890206058a065c013004622546a2837b002a06e405991f1280217dc06580990242166c81e4121804635140098c8d0aca15ac0f78519068201048b681f90229032e009862104b615ac64640b384ba17dc00980b3307e025c1398271112a032c3138433192d032e0638023002a35141bd812b0dc60d649ab878b0dea1c14aaa810d29ca48b471880bb0096510cac340b3a80209cc28b88950165031e2fb8799112a0a74a008517016701f400a40ad86f2004a03ec0132ac2008caaa807d034e06c408680cd2aba0d6c056812b0bbe09c41198241011e081430f8bff1bbd02b61388233011e244203ed561015a02cc2eb97ff106e52cc03e843304460a0c06585ab2f1e29c2059c12b2ac202b4011955500263514063867d0b365fbc9ed80b30345031e0118d452ac202b4aaa80130b365fbc9ed821f016709dc18d82cd23e2066c0e740ad80465554ab0804b015a04ac2eb97ff106e0c1c059871324fa081406540b380461bfc6a2922c815b012c056801b00465554ab080130a5e02cc11791f1060e031c38986ff0efe4efc9d3854b01761704aae40c780465554025827b14de5be4ac3810d00c3030c03040b38046555413d80130b0a35149ed40ad80465554ab080132e6e60fc28a89f5025617942fb80ad060e08bc025967b0b0a1e044d3870f078248bc090937c815b04ac0119555044a01b434182a52b0d)))) (q (q (ReplayFast.packedGroup 6 0x56fcb36875901aa2ea2033c3092cda22ba022c00100562934061804b002600ec26285df0452006c0b584430afe01440118045140627dc3458126808b01148d0937f020101163ac875d0f0e1c146978aff269a2bca01dc001005629340b585df0452613c6ca80c300262e5c5b1800706ae10ac0ca90de8057012c0008051004606e4015800b14362a5c65b803b008a0c1c03385d70bea52cc5e88d9700d62bf4500922d0df61c3c93e82050d0209a45b7406b8056286c54b803b0016008c0358037181e2602035c06b00a2012c000802b14362a5c01d804500ce52cc2eb85f517a20f042868d97004632dc00581b9002615fcabf806d12f220ec0d9809304b501b69358e530ec21e243c5875b0e0a57c491682a10c5e2bcc05d95bd038a14240b5969f15ed01ae02580010056286c54b803b008a019c2eb85f517a20f04a59802300260c24abf89f70df20202033c307004632dc00581b90afe311c03393270f161c1401b806b13d22514c2b88ae80d715fc0118cb7264e1e2c38287890eb6002c00982990c5e56f4157406795fa28044c18ba304f6067c91640458056286c54b803b0016008c33788370bca011457e8a0113060f345d140458056286c54b88370cde179401d804b004632dc2bf93270f021e5c02289e90c6e2512022c04b0056286c011800b0afe2a5c65b803b264e1e2c38280370f121d6c33785e5002648b414c896d0c5e08b4ade8af70cbe05aa01dc02b1436002c02580010afe01440118cb714062e8457f803b2402175c1a88ca716ca06cc8f5403b94062e8457f9753175100ae01181b900260004028805303a607443bb83f905ba32dc2fa824d000e2dbc5458a0316ca1c945d0400180a2008c015804500ce004c01d800103a601ac0dc8ba1196e2e5c46c8a89130610ac03181c72022023c730406b8076011402881d300d63a9436b867d195d01ae0118148800300ec009804500a600040368067005601440118b63144230bc4cf80ef155500ee009804500a60004036806700560144011803b00d601e40398b65029629fa03cc9a10296257a039c02300a200ac022806700a60004036803b00d606bc003804b0afe49ac13286e503fe01cc0e380fa80e719f4554406b93ee288c4ea8583128d00ee00980450056008c033804b0afe014401d830900d6228c4a28079140501ae009802300a2012c2bf802b008a019c0a4803b86b2001c0d787250a9a1e2c38282990c5a00ec33e8965078622f201dca8b0162256c03c88b28003010c028817b00a2010c022805300d602442fa8073004619ac1f4804b0c22183c01581d300ce01fc00084d1015200ec0f182f5000e022a000c01303722f0c07684d10112044c20580008123010c3368081a6fe145a035c83700d60114029802b236901ae028883700e5019e022972100a501160258045051a008c028802b00ce19bc18d804529fa08e4005806b009606e40c68bc30026002c9ec937f06ce40dc1c68081206101e61ac806307d901ae011812b01c60052022c6670056002c02580510046004c035838d037201e433680910a2e0a74270836704d2011430f80931225024627f851680f3012c308860f0056019c03f80510b56266c10a806b071a004c005802327b2024414e83671226042c03c866b011613a410540918096014401585ab27b21844307806700fe266c10a8023037201ac1c680130016142c13381371792145c045891304b61014c348213299d022e0dc8089022605440088899299e393a03fc051009645dc2d5407980a22c6a035c0512f62012a033c02b0016012c02885d70bea10cca598bd103f650b42718237107606cc04980131b2e244a015c5df00560552024c63917e9011604a8066805700ac472802b009210cca599863001617d402585df0afe0144011804500d6501413884e11ec2065c04c808f071a004c1b380f1034e1eaca7c826316aa01e446588ad125e21cc900407986ce004c00580250bde107a035c04b00a2181c2d54045809200ac2ef97370089012601580530f0a1ad4472828a805704e4015805303b6012c2ef80230092142c03c807f0cde27d4338860f0c22139417f81ab013a0a4403580ff1a8101fe015805303b6012428585df00a2008c13881ab00fe0d9c03e827103b6012c2ef80510046183c047866d2722091c27082f507d608f203ec013000e244a03cc02b00a6008c0ed80490a16055c02881d30bbe025c757820900f2013c07482f505c2026404883eb29f24a4c9c0824d047a4df400980ff1a9e031452f84e11aba092c0f88d5f014244ac0ec40798bbe076c024850b012e012c02880230cde27d4108860f011606ac12383eb25260e3c060404984e2012c2ef802b00a65014066804308d6004c028838d03b6008c0d5861f2d6a01e492e804905ea2f6203cc4d10af1012623781770a7e2fa2022c045009100ae0158043809601442d5402bb09e04bc02193d900a2012c1c680130016177c011802b03660a740db805b024a244a02dc40530760912015c023002604bc00585df06ce09c40d58913011e00aa021c12f0bbe0144022984f00f204e4126850b008653bcc1f941503d5012e32e980100b6014c005812b002a033c05a807d0096039c086407d80b6014c03e97cc816b016c0298023016a2bc4aaa40b58046033c02d9801056a08ac10a80b50036) (q (ReplayFast.packedGroup 6 0xf2c00197210572015c32e800100be010c65989b9009e32c202fc04304f615fc00a806d01ed015e0c283330126000c02b8333001a005404d836726fe20e4b90828100f90176001800127b9015e9a380030666024c04d81c1002a01dc9bf800d0502029c03e405381125ada021c043001a0c240008dbe8087000400683090cf2000c0068043002a00fc8bb84b3148628d42208d9b08ca56dc3ac88af0f0e014c9e5802b12ad014e2d480348087566c001403fa6fe000a01ec1bb1b1d00ee124815d137d00deb01843c806b19740014027b0b6073200cc0dd013d00569ec8002802745dc0014005b01a235a001c005000215ec013812b0032004c0018505043a0dec00a800102fa4ea43c187a90f161c1410a81b90b5e408c15a800700c2031c01b819303420c649dd80b52cad009e00980030002009c03985af132d009e00c8003000216742d380130a0a08741bd81b9058e08bc00a879f004e4d1c0b04027845e005429680130006141410e801900e6001c03380bb1e7e0e2c82580ad268e017200cc74f0007006401a85fd000600fc01a85fd0af5000e01d8003052a0882001c04300760b9401e8295006a17f400982d10006009c25886fb0e060374387875b00360a4c2208bdd08cd010eab38034807b00d40098105002a04ac03580e3057200ee33c803580020014b90803504ae064c0e580132ac6001404285bb0076034c0918147070248ba01dc0132ac6072c0c9803504ae021415b8015042e16ec15893bf0e021bec381879d237e1c3c369875b01964c948f4812b00760a5a01ac1930026142400a8085043a16ec10b8105025605e4073401b816600d400d403b816601d201ac9850ce1004e00283cb00020b1c01a8679007604f4086827b0026000412f82ab042e558c08380148077043413d8005006a19e407c80ed007a04ac01d80530df6097438796f9060e57ca01ec00100bd004e01a800100e6037c0028013176220e4037800100ae03ba009c019007a001422280350a1e043413d8001016219e407c82a3247a048c43793470ede1dd43b981610dfe1d8c38c86510f6a0c3418581870faa123c0c880bd0086004c06780e0807b006401a800100f200f400a80d10cf2329c00a82610256043413d80230002018c0bc8b5e80c706bc00a403d800200f406880f900c603b201ec0eb00f200f401a86790002008c0bc80e4806b00040e5810d00460c2401a812b002a01ae2ca8060806b008c11080230612043400a806b006a01cc154804a806b09ec0158035045d01ae086800501ea09ec10380151d5208bcbec806a821b038c000803e81a7037410e40af843a0d9a00bc3670bc24dfc00b865c803f034c5f981bb21d63e5c26b90e4802f03741fa84052f82008cc1d83670bc2005c00f8537068222acb87401786ce1784452836d015e005c06b8565025900a6291937f0046026419880fb0052543a083c1b106ba0a7cac887030eb605d2066c0dd01161022039c65f00e60332074d0d1018a434a066c65f01d2000408380cd054d03a608b850514d60336282830f017615141a8865f01d200040668015021a0b1c65482b2822f197c00a91d5019a03e4076800101a2329c16380d103623a0a086c01501da0b1c0d8810d053e19e413c81a2821b005415885bb2b160582083c65f0109040e86f8dd1018a439a07dc0011cb903e600082d081d34f6407440ef8002178c95540ed80020aca074c001099a1bacab0405f80be0012072c2a7087a3a3202fc217002a5c840c9803b0e021e1c02f822f2fb2015e1538057001a16bc21e837b03724132071d721000901fe03f815e81a7034c87840df8cf20a5a06cc0d90d390356a2e8a7081a743dc26b8f9a80e700040be401b80e602cc00d401386ea004a067c377002503261c88012818b0e5c00940b58862004a058c4bb002502be26a845a8153135409d401b89ee006a04fc4fb0035024627e801a81170f4400d408189de006a03fc503003501e627f801a80e7114400d406d800e17fa00bc017180d01ae2fe82ce80d300044f54067800e150a030c0072ea5014e0038d4c809f001c6ab404b800e624a020c3410081011600395f08087001c0d6403b800e5b3201ac0072e9100ae11d8484803300041634005aac20006000802b0032060c0024019800201bc01a4005800200ac0298a7d008600d4002831f0a2607440fe8051031e00ec00c80d302520e240ad80c908b65ad417b8172807700ac011803504e20b5201ac04300a600040e8805103a6001418f802303720fe42eb85f5106e0b740d2977b0b3205cc23e853b265e00d4488808d012e063c22f815a806b0004025808f08d6026407c80d302b500ae021802b0e4619f4002402b8096010c00280010afe014401580c3023a11741b3800b002619f414282b9006a32bc9bf838d030231e201ac0230612002c0d79200805711740218013000a014433e80de800b0144011802b045e239c1278035000a286c057821e800b00ac4738001006a29f40a181d104de01a40278005003604ac221809e806b00ac473800100c2012c029800b0056239c13e8023049e0144117857f03e600542968a668057000401580351d864d1c02940358056177c000822900362934061804b002615fc028816b00761314033803500a6002c02240678886008c033806b16c219845cd406b8886) (ReplayFast.packedGroup 6 0xa401183eb003a49b40258001004a2c240034029800a0c6c014819903c9009601a801300d600341c6856b070e008c032401d81120234646401b802601ac006838d006a0e1c002802307d6002c2b580250002006c017802b0222323200dc01300d600341c68035070e0014010831b00460fac025800b068e158c107926d00ae0c1c000801b012e026c04981150012102c07e80590146136c03f401b800a0c6c11a400d80ba0014005801b0182026c000843d00420c6c011800d058629c400e81b924121784121840302a9007600280210036002c060809b001a0b0c6464017806a00cc000843d0026012c01185e101865f0404c8029022a005c11f400d806a00cc00280010016030421e80130096008c04c8115015600340dc80c327010036009806b000a002c060800d011e007401f400dafaa52e4006401d8046001418d8029047e01da00dc00500420c6c009800b00460254085811102260024044809300ba00b401c803b008600a411f8011003a01dc00d404394e2236c07891648077001418d8013009600d400080070052170c53897d50bf20af402480da80730004009810b012602240258b09000e03540144021802601ac01a8005001619bc5a780210072030408582cb2e3209a201cc671002601aca5c800d00d10086009806b006a19bc5a7804b000a002c15685690bf20094b0d812d05960954026810b02120304027803b0136094c0b4803900ce0c44010871d1b9a033c0434039800a002c009806b006a19bc5a7803b009e077c192806d018a36e201bc035000a154c019cb4d000900c6009804b000a002c011807d307640ca010c005001600940f08023013632341f5983b070e0082003c23f000d00b6002801300460fac079402b800a002c76c81d71d9d00a60028ec505923d0c165401d800a002c1568f2f1dca3a1c96d8fd2803703248194005802601ac00d800501fe00a4009804b114a0074011838729f2029403e4029800a5e6c0df401f803e024200dc005001f042c009400d800210f406e85d9011600da002c00f00ba0144002801300960c540358023061212cc00680c3087a0024014815d182e0184554801b184900a656f802d1966006c63f400d804601cc01781b9070600348128231005900360118073005e06e41c1800d2049006e6cd8c5d1531003e33e8013001e012c031400f80ba003c01a801300d6019c02884b30afe19e401c8d9b035e006a007c00f00b9008685380c52149001e21e8009000e0084008899d016a268a002c0130096001c02e8013096600d42bf806b000a00ac018804500522b640218c78805300a433e803280535d3c014403180620112015c0230612003e011805100e90016028802300f600140078009005602d4023400f8176017a002c0bb002601ac259800f000a002402fc099012a0452007c0451b3602fc007805f118a1d743828a98800b02d418a80bf000900ee0748dc88043001c124815d007600840168265214901b60c490a5064a3f4a010c02104920c52013c027262201b203dc075061100360069636800b00340024029801a02e2001c029000501e6006807a80ef00345e14075801a4d62039c00d02dd01be006976880db0034a81406b899e000a033c00d0201018e006816a80c300345b0405f801a237a01cc00d174900ce0068a88805f003413a402d801a2e72013c00d01f5005e055986a8013003400080b700060024012804d002e004c26784d1004660ec1f581b921be0e1c10d90e701820cdc08581110112044c01c8f331dd23a347eb81bd014200cc731818b01b100260018017002613443d580030012008c32e856b3076030200bc00d206e008c5e190370026086c00b90a9004e3a3401781ed1ba2042c08881131e663ba47eb814502ce00b4960402781120d4a00bc271000640dc00984d1012637440fa843721f200942d4856b0206009c1b380170439015e5a794b90cd9013e7ea8d7d018a3f4a025c4d10005011600681e6808722749da4031800e366c230402b86960c5200dd663233d00360038003002a015c0069177003603f4087811116824dfc1c380c101360cca00dc00d079606e400d805f0056010c7748031206d010e00191770136010c08983328087000c00683cb00ba06e402f802b0cba005408d8c8d0062020c2b58027007f40cc81880c51b1d00c60008043001a00540d482028037000c00a805f0096092401f8007003600049bf8c4500865c84590827b079626ac32e857f22ee12cc01881a9008a49ac90087010a3e1d84064878726f2151a00dc00300be010c015865d0afe5c840009177096602fc9ce801b0c5a18bc13b827b0fce119ca7e87b90eb217940e180830f26156c59e401b8006010c01580bf00be012cb909177096626a414d8d9b0df61c0c387875b239e4c9406e800100862ce400d8c86807f001c00180430056017c0008015182202fcb908b1900965d349bf8c1a8057000c32e857f0002015c01f805f1266000c00a8001121a1104240804322ee12cc6cd95b7233e03dc3ac87530f0e516c450934700562314c158938807f012c0008057007e013a02fc6790095013e33c891a8097015c0278043002a0c54b9082b9000224ac4928d9b0095013e00397210572013c0018015062a00040219177096612c418283511b36008461285d9019a022c06e8036809f))) (q (ReplayFast.packedGroup 4 0x4c01a82bf02ee0154538821900b602ba004c007002a616c001800f00160024646400f806a0014bd382c30cdd002e0028003001a001c00a88a530b60d9c00981f72ede18f415f80190ce21274a5c4009801e000e003801530b600d400280030cde5e9c1654003802601ac002831b00ba0054011800730760034c2d80350016004c96f80090cda5f5410c97a7003a53dc00d833f0042000c275809300a6054400880788007001c02e97d5000a0054c2d80350cda5e9ca7b801b067e008cc1d800d0002002c00f80030136005a010c00d000a002c00981130132007a00dc00d002a001c002800b0026507c36684af1de2007a004c00725be00540028037004660ec02e8367001619aca5c81ef01ba01041a084af022a02bc04c800900ee00f4018400d800e0054452800500360034abe8132801b001c00a8367114a008406e800c8037001c00a8367114a0084040801a804302a40e097a48037001c00a88a506ce00d400280dd003601740068565025a04ca00dc015000e0d9c06e88a5000a035c099800d800e00541b380c3000200140098003005e060c038809d02225bf2003c01300d600d40028023004200341c683870ac615ac1a3820f07d6007400d80bb000e025c0498114800f004c0358021001a0e3401a856b070e0d1c0028563041e) (q (ReplayFast.packedGroup 1 0xd9cc2d800d0006017400780090ce219bcb0d849d297217942fc80190782009a004c009000e00541b3806f0002001402e802f30b6000c007812d0046) (ReplayFast.packedGroup 0 0x1c1a880350afe00040028013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39190 : (runProg 6 (evenMask 217) (s39190,get4 s39190 0) p39190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h84 h92 h94 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4299,Z7482,(R u1 Z4 1)⟩,⟨(R u20 Z994 20),(R Z5346 u114 114),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1963,(R Z5700 u100 100),Z1963,Z1963⟩,⟨(R u64 Z2886 64),Z6884,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4695,Z7613,(R u7 Z312 7)⟩,⟨(R u121 Z1265 121),Z5433,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z5800 u112 112),Z2189,Z2189⟩,⟨Z3319,Z6987,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z573 76),Z5010,(R Z7768 u92 92),(R u76 Z573 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5519,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,(R Z7178 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5240 u112 112),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1790,(R Z5619 u114 114),Z1790,Z1790⟩,⟨Z2667,Z6786,Z2667,Z2667⟩,⟨Z3775,(R Z7322 u92 92),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4411,Z7509,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1082,(R Z5367 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u128 128),Z6900,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4934,Z7675,(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5450 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2226,(R Z5825 u114 114),Z2226,Z2226⟩,⟨Z3375,Z7027,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z5030 u114 114),Z7813,Z599⟩,⟨Z1611,Z5548,Z1611,Z1611⟩,⟨Z2463,Z6666,Z2463,Z2463⟩,⟨Z3613,Z7239,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),Z5263,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5638 u114 114),Z1827,Z1827⟩,⟨(R u20 Z2686 20),(R Z6808 u92 92),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3809,Z7373,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4495 u100 100),Z7539,(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),Z5386,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5755 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6925,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4961,Z7716,(R Z461 u12 12)⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨Z2253,(R Z5850 u112 112),Z2253,Z2253⟩,⟨Z3425,Z7071,Z3425,Z3425⟩⟩,⟨⟨Z654,Z5054,Z7836,Z654⟩,⟨(R u65 Z1694 65),Z5581,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z6732,Z2570,Z2570⟩,⟨Z3674,Z7263,Z3674,Z3674⟩⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5296 u112 112),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1871,(R Z5661 u100 100),Z1871,Z1871⟩,⟨Z2749,Z6834,Z2749,Z2749⟩,⟨Z3861,Z7428,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,(R Z4595 u112 112),Z7584,Z247⟩,⟨(R u20 Z1189 20),(R Z5405 u114 114),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2145,(R Z5777 u114 114),Z2145,Z2145⟩,⟨(R (R Z3123 u92 92) u128 128),Z6946,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z484,Z4989,(R Z7746 u92 92),Z484⟩,⟨(R u20 Z1412 20),(R Z5492 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2322,Z6010,Z2322,Z2322⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),Z5212,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1732,(R Z5601 u112 112),Z1732,Z1732⟩,⟨Z2640,Z6759,Z2640,Z2640⟩,⟨Z3718,Z7286,Z3718,Z3718⟩⟩,⟨⟨(R u20 Z976 20),Z5322,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,(R (R Z5681 u100 100) u114 114),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6858,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4211,Z7454,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4339,(R Z7491 u92 92),(R u1 Z12 1)⟩,⟨Z1054,Z5350,Z1054,Z1054⟩,⟨Z1971,Z5709,Z1971,Z1971⟩,⟨(R Z2901 u54 54),Z6888,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z4715,(R Z7633 u92 92),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u121 Z1274 121),(R Z5437 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,(R Z5805 u114 114),Z2204,Z2204⟩,⟨Z3327,(R Z6994 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z579 76),Z5016,Z7793,(R u76 Z579 76)⟩,⟨Z1554,(R Z5524 u100 100),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6514,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,Z7194,Z3574,Z3574⟩⟩,⟨⟨(R u76 (R u72 Z801 72) 76),Z5244,(R u76 (R u72 Z801 72) 76),(R u76 (R u72 Z801 72) 76)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5623,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u20 Z2673 20),Z6791,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3782,(R Z7333 u92 92),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4439,Z7515,(R u1 Z38 1)⟩,⟨(R Z1099 u54 54),Z5371,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,(R Z5734 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6909,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4945 u112 112),(R Z7692 u92 92),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5457 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2236 u123 123),Z5832,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3382,Z7033,Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z5038 u112 112),Z7818,Z625⟩,⟨Z1640,Z5557,Z1640,Z1640⟩,⟨(R u64 Z2474 64),Z6710,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3645,Z7244,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z875 20),Z5273,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1831,Z5643,Z1831,Z1831⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6812,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3827,Z7382,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4531 u114 114),Z7547,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5391 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5761 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z6931,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4972 u112 112),Z7725,(R u76 Z467 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5476,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2264 u12 12),(R Z5858 u114 114),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5198,Z7845,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5588 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u58 58),(R Z6738 u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3689,Z7267,Z3689,Z3689⟩⟩,⟨⟨Z943,Z5305,Z943,Z943⟩,⟨Z1894,(R (R Z5666 u100 100) u114 114),Z1894,Z1894⟩,⟨Z2761,(R Z6839 u92 92),Z2761,Z2761⟩,⟨Z3868,Z7436,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4631,(R Z7590 u92 92),(R Z270 u8 8)⟩,⟨(R u20 Z1200 20),Z5412,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5783,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6953,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4995 u100 100) u112 112),(R Z7750 u92 92),Z493⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨Z2328,Z6058,Z2328,Z2328⟩,⟨Z3515,(R Z7132 u92 92),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),Z5218,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z5605,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z6766,Z2646,Z2646⟩,⟨Z3729,Z7295,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z980 20),Z5327,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5685 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2829,Z6862,Z2829,Z2829⟩,⟨Z4243,Z7463,Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4371,Z7496,(R u1 Z16 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5355 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1975,Z5714,Z1975,Z1975⟩,⟨Z2911,Z6892,Z2911,Z2911⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4924,Z7639,(R u72 (R u71 Z365 71) 72)⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨Z3341,(R Z6999 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z587 76),Z5021,Z7801,(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),(R Z5528 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2423,(R Z6550 u92 92),Z2423,Z2423⟩,⟨Z3591,Z7201,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R Z5250 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,Z5628,Z1819,Z1819⟩,⟨Z2677,Z6798,Z2677,Z2677⟩,⟨Z3787,Z7339,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4451,(R Z7523 u92 92),(R u1 Z42 1)⟩,⟨Z1103,Z5377,Z1103,Z1103⟩,⟨Z2047,(R Z5740 u114 114),Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6913,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4950,Z7698,(R u65 Z427 65)⟩,⟨Z1346,Z5462,Z1346,Z1346⟩,⟨(R Z2241 u123 123),(R (R Z5839 u112 112) u114 114),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3388,Z7055,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z5043 u114 114),Z7824,Z644⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5567 u112 112),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u57 Z2516 57),Z6718,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3653,(R Z7250 u92 92),Z3653,Z3653⟩⟩,⟨⟨Z882,Z5283,Z882,Z882⟩,⟨Z1835,Z5650,Z1835,Z1835⟩,⟨Z2719,Z6816,Z2719,Z2719⟩,⟨Z3835,Z7398,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,Z4547,Z7564,Z141⟩,⟨(R u7 Z1141 7),Z5395,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R (R Z5768 u112 112) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),(R Z6936 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,Z4980,(R Z7733 u92 92),Z476⟩,⟨(R u20 Z1396 20),(R Z5481 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2284 76),Z5869,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3454,(R Z7097 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z682,(R Z5202 u114 114),Z682,Z682⟩,⟨Z1712,(R (R Z5592 u100 100) u114 114),Z1712,Z1712⟩,⟨Z2618,Z6746,Z2618,Z2618⟩,⟨Z3696,Z7272,Z3696,Z3696⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5314,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,(R Z5670 u100 100),Z1905,Z1905⟩,⟨(R Z2769 u125 125),(R Z6843 u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z4071,Z7443,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4659 u112 112),(R Z7594 u92 92),(R u72 Z288 72)⟩,⟨(R u72 Z1224 72),Z5420,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2171,(R Z5790 u114 114),Z2171,Z2171⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6971,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4999 u100 100),(R Z7754 u92 92),(R Z517 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5509 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2336,(R Z6194 u92 92),Z2336,Z2336⟩,⟨Z3531,Z7151,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5228 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5610 u112 112),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2655,Z6773,Z2655,Z2655⟩,⟨Z3738,Z7299,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z984 20),Z5336,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1952,(R (R Z5690 u100 100) u112 112),Z1952,Z1952⟩,⟨(R Z2851 u63 63),Z6867,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4263,Z7467,Z4263,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4391,Z7504,(R u65 Z23 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5359 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z5720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2923,Z6896,Z2923,Z2923⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4930 u112 112),Z7665,(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5446 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2219,(R Z5820 u112 112),Z2219,Z2219⟩,⟨Z3355,Z7018,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5025,Z7809,(R (R u76 Z595 76) u92 92)⟩,⟨(R u127 Z1586 127),Z5539,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2459,Z6602,Z2459,Z2459⟩,⟨Z3596,Z7222,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z5256 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5633 u112 112),Z1823,Z1823⟩,⟨(R u20 Z2681 20),Z6803,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3803,(R Z7356 u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4473 u100 100),(R Z7527 u92 92),(R u65 Z64 65)⟩,⟨Z1114,Z5382,Z1114,Z1114⟩,⟨(R Z2055 u8 8),Z5747,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4956,Z7707,Z436⟩,⟨Z1363,(R Z5467 u114 114),Z1363,Z1363⟩,⟨Z2245,(R Z5844 u112 112),Z2245,Z2245⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u69 69),Z5048,Z7829,(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),(R Z5574 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7255 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R (R Z5292 u112 112) u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1839,(R (R Z5657 u100 100) u114 114),Z1839,Z1839⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6829 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3841,Z7409,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4571,(R Z7578 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5400 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5772 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),Z6941,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4985 u114 114),(R Z7739 u92 92),(R u76 Z480 76)⟩,⟨(R u20 Z1403 20),(R (R Z5488 u112 112) u114 114),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R Z7118 u92 92),Z3470,Z3470⟩⟩,⟨⟨Z693,Z5206,Z693,Z693⟩,⟨Z1724,(R Z5596 u100 100),Z1724,Z1724⟩,⟨Z2634,Z6752,Z2634,Z2634⟩,⟨Z3712,Z7278,Z3712,Z3712⟩⟩,⟨⟨(R u20 Z972 20),Z5318,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5675 u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2806 126),(R Z6847 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4115,(R Z7449 u92 92),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z292,(R Z4675 u114 114),Z7603,Z292⟩,⟨(R u57 Z1239 57),Z5428,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,(R (R Z5796 u112 112) u114 114),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6982 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5005 u112 112),(R Z7761 u92 92),(R u76 Z523 76)⟩,⟨Z1487,Z5513,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6354,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨Z774,Z5236,Z774,Z774⟩,⟨Z1773,Z5614,Z1773,Z1773⟩,⟨(R Z2663 u123 123),Z6780,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3754,Z7307,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z988 20),Z5342,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1957,(R (R Z5695 u100 100) u114 114),Z1957,Z1957⟩,⟨(R u127 Z2862 127),Z6876,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z4279,Z7473,Z4279,Z4279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4303,Z7485,(R u1 Z5 1)⟩,⟨(R u20 Z996 20),Z5347,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1965,(R Z5702 u100 100),Z1965,Z1965⟩,⟨(R u64 Z2887 64),Z6885,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4699,Z7625,(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z5434,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z5802 u114 114),Z2194,Z2194⟩,⟨Z3323,Z6988,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z574 76),Z5012,Z7774,(R u76 Z574 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5521 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6410 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,Z7183,Z3569,Z3569⟩⟩,⟨⟨(R u76 (R u72 Z795 72) 76),(R Z5241 u114 114),(R u76 (R u72 Z795 72) 76),(R u76 (R u72 Z795 72) 76)⟩,⟨Z1791,Z5620,Z1791,Z1791⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,⟨Z3776,Z7326,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,Z4415,Z7510,Z35⟩,⟨Z1088,Z5368,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2930 u128 128),Z6902,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4939,Z7684,(R u1 Z392 1)⟩,⟨Z1322,(R Z5451 u100 100),Z1322,Z1322⟩,⟨Z2228,(R Z5826 u114 114),Z2228,Z2228⟩,⟨Z3376,Z7028,Z3376,Z3376⟩⟩,⟨⟨Z609,Z5034,Z7814,Z609⟩,⟨Z1612,Z5549,Z1612,Z1612⟩,⟨(R u64 Z2464 64),Z6682,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),Z5265,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5639 u114 114),Z1828,Z1828⟩,⟨Z2697,Z6809,Z2697,Z2697⟩,⟨Z3823,Z7375,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4499 u100 100),Z7540,(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z5387,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z5756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6926,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4962,Z7717,(R Z462 u12 12)⟩,⟨Z1384,Z5473,Z1384,Z1384⟩,⟨Z2254,(R Z5854 u114 114),Z2254,Z2254⟩,⟨Z3427,(R Z7072 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z657,Z5193,Z7839,Z657⟩,⟨(R u65 Z1695 65),Z5582,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6733,Z2576,Z2576⟩,⟨Z3675,Z7264,Z3675,Z3675⟩⟩,⟨⟨Z917,(R Z5298 u114 114),Z917,Z917⟩,⟨Z1873,(R Z5663 u100 100),Z1873,Z1873⟩,⟨Z2755,Z6835,Z2755,Z2755⟩,⟨Z3862,Z7433,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z267,Z4615,Z7586,Z267⟩,⟨Z1191,(R Z5406 u114 114),Z1191,Z1191⟩,⟨Z2151,Z5779,Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z485,(R Z4992 u100 100),(R Z7747 u92 92),Z485⟩,⟨(R Z1417 u12 12),(R Z5494 u114 114),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨Z3505,Z7127,Z3505,Z3505⟩⟩,⟨⟨(R Z704 u94 94),Z5213,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z5602 u114 114),Z1743,Z1743⟩,⟨Z2642,Z6762,Z2642,Z2642⟩,⟨Z3719,Z7289,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z977 20),Z5323,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R Z5682 u100 100),Z1931,Z1931⟩,⟨(R Z2821 u114 114),Z6859,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨(R Z4227 u112 112),Z7456,(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4343 u112 112),Z7493,(R u1 Z13 1)⟩,⟨Z1056,(R Z5352 u100 100),Z1056,Z1056⟩,⟨Z1972,(R Z5710 u112 112),Z1972,Z1972⟩,⟨Z2905,Z6889,Z2905,Z2905⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z4721,Z7634,(R u72 (R u71 Z362 71) 72)⟩,⟨(R u121 Z1276 121),Z5438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5808,Z2207,Z2207⟩,⟨Z3328,(R Z6995 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z581 76),Z5017,Z7798,(R u76 Z581 76)⟩,⟨Z1564,(R (R Z5525 u100 100) u112 112),Z1564,Z1564⟩,⟨(R Z2396 u112 112),Z6526,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3579,Z7195,Z3579,Z3579⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5625 u112 112),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2674,Z6793,Z2674,Z2674⟩,⟨Z3783,Z7334,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4441 u112 112),Z7516,(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5373,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2041,(R Z5735 u112 112),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6910,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4946 u114 114),(R Z7693 u92 92),(R u65 Z421 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5458 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2238 u123 123),Z5833,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3384,Z7046,Z3384,Z3384⟩⟩,⟨⟨Z631,(R Z5039 u112 112),Z7820,Z631⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5559 u112 112),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3647,Z7246,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z877 20),Z5274,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1832,Z5645,Z1832,Z1832⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6813,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3829,Z7383,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4535,Z7550,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5762 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6932,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4974,Z7726,(R u76 Z469 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5477,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2271,(R Z5860 u114 114),Z2271,Z2271⟩,⟨Z3445,Z7077,Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5199,Z7847,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5589 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6740,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,Z7268,Z3690,Z3690⟩⟩,⟨⟨Z958,Z5307,Z958,Z958⟩,⟨Z1897,(R Z5667 u100 100),Z1897,Z1897⟩,⟨Z2764,(R Z6840 u92 92),Z2764,Z2764⟩,⟨Z3875,Z7437,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4643,(R Z7591 u92 92),(R u72 Z285 72)⟩,⟨(R Z1206 u8 8),Z5413,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5784,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R Z6961 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z506,(R (R Z4996 u100 100) u114 114),(R Z7751 u92 92),Z506⟩,⟨Z1464,Z5503,Z1464,Z1464⟩,⟨Z2330,(R Z6062 u92 92),Z2330,Z2330⟩,⟨Z3527,(R Z7135 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),Z5220,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5606,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2649,Z6767,Z2649,Z2649⟩,⟨Z3733,Z7296,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z981 20),(R Z5328 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z6864,Z2837,Z2837⟩,⟨Z4247,Z7464,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4375 u100 100),Z7499,(R u1 Z18 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5356 u100 100) u112 112),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1976,Z5715,Z1976,Z1976⟩,⟨Z2914,Z6893,Z2914,Z2914⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4925 u100 100),(R Z7647 u92 92),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1282,(R Z5443 u100 100),Z1282,Z1282⟩,⟨Z2214,(R (R Z5817 u112 112) u114 114),Z2214,Z2214⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z590 76),(R Z5022 u112 112),Z7802,(R u76 Z590 76)⟩,⟨(R Z1579 u63 63),(R Z5529 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2426 u63 63),(R Z6554 u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3593,(R Z7205 u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5251 u100 100) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5629,Z1820,Z1820⟩,⟨Z2678,Z6799,Z2678,Z2678⟩,⟨Z3789,Z7341,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4459,(R Z7524 u92 92),(R u1 Z44 1)⟩,⟨Z1106,Z5378,Z1106,Z1106⟩,⟨(R Z2052 u8 8),(R Z5741 u114 114),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2951 121),Z6916,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4953,Z7700,(R u65 Z428 65)⟩,⟨Z1347,Z5464,Z1347,Z1347⟩,⟨Z2242,(R (R Z5840 u112 112) u114 114),Z2242,Z2242⟩,⟨Z3390,(R Z7058 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5044 u114 114),Z7825,(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5568 u112 112),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R Z7252 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z895,(R Z5285 u112 112),Z895,Z895⟩,⟨Z1836,(R Z5653 u100 100),Z1836,Z1836⟩,⟨Z2735,Z6821,Z2735,Z2735⟩,⟨Z3837,Z7399,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4555,(R Z7568 u92 92),(R u20 Z157 20)⟩,⟨(R u7 Z1143 7),(R (R Z5397 u112 112) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z5769 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4981,(R Z7734 u92 92),(R u76 Z477 76)⟩,⟨Z1398,(R Z5482 u114 114),Z1398,Z1398⟩,⟨(R (R Z2289 u100 100) u112 112),Z5954,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3456,Z7105,Z3456,Z3456⟩⟩,⟨⟨Z683,Z5203,Z683,Z683⟩,⟨Z1713,(R Z5593 u100 100),Z1713,Z1713⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,⟨Z3707,Z7273,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5315 u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1914,(R Z5672 u100 100),Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R Z6844 u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z4095 u112 112),(R Z7445 u92 92),(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4661 u112 112),(R Z7595 u92 92),(R u72 Z289 72)⟩,⟨(R u72 Z1228 72),Z5421,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z2177,Z5791,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6972 u92 92),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5000 u100 100),(R Z7757 u92 92),(R Z518 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5510,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6226,Z2339,Z2339⟩,⟨Z3533,Z7153,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z5232,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5611 u114 114),Z1765,Z1765⟩,⟨Z2658,Z6774,Z2658,Z2658⟩,⟨Z3739,Z7300,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z985 20),Z5338,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1953,(R (R Z5691 u100 100) u112 112),Z1953,Z1953⟩,⟨Z2852,Z6869,Z2852,Z2852⟩,⟨(R Z4267 u100 100),Z7469,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4399 u114 114),Z7505,(R u65 Z31 65)⟩,⟨Z1076,(R Z5360 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5722,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u128 128),Z6897,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4931 u114 114),Z7668,(R u72 (R u71 Z370 71) 72)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5447 u100 100) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2220,(R Z5821 u112 112),Z2220,Z2220⟩,⟨Z3359,Z7021,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5026,Z7810,(R (R u76 Z596 76) u92 92)⟩,⟨(R u127 Z1592 127),Z5540,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u64 Z2460 64),Z6614,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3606,Z7225,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),Z5258,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z5634 u112 112),Z1824,Z1824⟩,⟨(R u20 Z2682 20),Z6804,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3805,(R Z7357 u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4475 u100 100),(R Z7528 u92 92),(R u65 Z65 65)⟩,⟨Z1115,(R Z5383 u112 112),Z1115,Z1115⟩,⟨(R u72 Z2072 72),Z5748,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u121 Z2962 121),(R Z6922 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4957,Z7708,Z440⟩,⟨Z1365,Z5468,Z1365,Z1365⟩,⟨Z2247,(R Z5845 u112 112),Z2247,Z2247⟩,⟨Z3417,Z7063,Z3417,Z3417⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5049,Z7831,(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5575 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6725,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,(R Z7256 u92 92),Z3668,Z3668⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5293 u112 112),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1841,(R Z5658 u100 100),Z1841,Z1841⟩,⟨(R (R Z2744 u54 54) u61 61),Z6831,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,(R Z7413 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4579,Z7580,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5401 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z5774 u114 114),Z2131,Z2131⟩,⟨(R (R Z3118 u123 123) u128 128),Z6942,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4986,(R Z7741 u92 92),(R u76 Z481 76)⟩,⟨(R u20 Z1405 20),(R Z5489 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5990 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,Z7119,Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),Z5209,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨Z2635,Z6753,Z2635,Z2635⟩,⟨Z3713,Z7282,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z973 20),Z5319,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5677 u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 Z2807 126),Z6854,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4191,(R Z7450 u92 92),Z4191,Z4191⟩⟩⟩,⟨⟨⟨Z293,(R Z4679 u114 114),Z7605,Z293⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z5797 u112 112),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6983,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5006 u114 114),(R Z7764 u92 92),(R u76 Z529 76)⟩,⟨Z1490,(R Z5514 u112 112),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6358,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3563,Z7166,Z3563,Z3563⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5237,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R Z2664 u123 123),Z6782,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3756,Z7308,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z989 20),Z5343,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1959,(R (R Z5696 u100 100) u114 114),Z1959,Z1959⟩,⟨(R (R Z2874 u87 87) u103 103),Z6877,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z4283,Z7474,Z4283,Z4283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4307,Z7489,(R u1 Z6 1)⟩,⟨Z1023,Z5348,Z1023,Z1023⟩,⟨Z1968,(R Z5703 u100 100),Z1968,Z1968⟩,⟨Z2888,Z6886,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4703,Z7628,(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z5435,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5803 u114 114),Z2196,Z2196⟩,⟨Z3324,Z6991,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z576 76),(R Z5014 u112 112),Z7777,(R u76 Z576 76)⟩,⟨(R Z1499 u125 125),(R Z5522 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),Z6442,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,Z7189,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z796 76),Z5242,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1805,Z5621,Z1805,Z1805⟩,⟨Z2669,Z6788,Z2669,Z2669⟩,⟨Z3778,Z7327,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4431,(R Z7512 u92 92),(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),Z5369,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5732 u112 112) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6906,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4940 u100 100),(R Z7689 u92 92),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5452 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2230,Z5828,Z2230,Z2230⟩,⟨Z3378,Z7030,Z3378,Z3378⟩⟩,⟨⟨Z620,(R (R Z5036 u112 112) u114 114),Z7815,Z620⟩,⟨Z1614,Z5551,Z1614,Z1614⟩,⟨(R u64 Z2471 64),Z6694,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩,⟨⟨Z859,(R Z5270 u112 112),Z859,Z859⟩,⟨Z1829,(R Z5640 u114 114),Z1829,Z1829⟩,⟨(R (R Z2713 u100 100) u114 114),Z6810,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3824,Z7377,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4503 u100 100),Z7541,(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5388,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z5758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6927,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4963,Z7720,(R Z464 u12 12)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5474 u112 112),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2256,(R Z5855 u114 114),Z2256,Z2256⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨Z663,Z5195,Z7843,Z663⟩,⟨(R u65 Z1698 65),Z5584,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6734,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3677,Z7265,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z922 20),(R Z5300 u114 114),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,(R Z5664 u100 100),Z1879,Z1879⟩,⟨Z2757,Z6836,Z2757,Z2757⟩,⟨Z3864,(R Z7434 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4623 u112 112),(R Z7588 u92 92),(R Z268 u8 8)⟩,⟨(R u20 Z1193 20),Z5408,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5780,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6949 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z486,(R Z4993 u100 100),(R Z7748 u92 92),Z486⟩,⟨Z1447,(R Z5496 u114 114),Z1447,Z1447⟩,⟨Z2325,Z6030,Z2325,Z2325⟩,⟨Z3509,(R Z7129 u92 92),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R Z5215 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨Z2643,Z6764,Z2643,Z2643⟩,⟨Z3721,Z7293,Z3721,Z3721⟩⟩,⟨⟨(R u20 Z978 20),Z5324,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1937,(R Z5683 u100 100),Z1937,Z1937⟩,⟨Z2825,Z6860,Z2825,Z2825⟩,⟨(R Z4231 u114 114),Z7457,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4347 u114 114),Z7494,(R u1 Z14 1)⟩,⟨Z1058,(R Z5353 u100 100),Z1058,Z1058⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨Z2907,Z6890,Z2907,Z2907⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z4723,Z7636,(R u72 (R u71 Z363 71) 72)⟩,⟨(R u121 Z1277 121),Z5439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z5809,Z2209,Z2209⟩,⟨Z3335,(R Z6996 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z583 76),Z5018,Z7799,(R u76 Z583 76)⟩,⟨Z1565,(R (R Z5526 u100 100) u114 114),Z1565,Z1565⟩,⟨Z2401,(R Z6538 u92 92),Z2401,Z2401⟩,⟨Z3581,Z7197,Z3581,Z3581⟩⟩,⟨⟨(R u1 Z814 1),(R Z5247 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5626 u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u20 Z2675 20),Z6795,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3784,Z7335,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4443 u112 112),Z7520,(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5375 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,(R Z5736 u112 112),Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4947,(R Z7695 u92 92),(R u65 Z422 65)⟩,⟨Z1341,Z5460,Z1341,Z1341⟩,⟨(R Z2239 u123 123),Z5835,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3385,Z7052,Z3385,Z3385⟩⟩,⟨⟨Z632,(R Z5040 u112 112),Z7822,Z632⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5564,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7247,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z878 20),Z5275,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1833,Z5647,Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u100 100),Z6814,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3830,Z7388,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4539,Z7559,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5393,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5765,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6933,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4977,Z7728,(R u76 Z470 76)⟩,⟨(R Z1393 u123 123),Z5478,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u76 Z2272 76),Z5864,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3449,Z7084,Z3449,Z3449⟩⟩,⟨⟨Z679,Z5200,Z7849,Z679⟩,⟨(R u65 Z1704 65),(R Z5590 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6741,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3691,Z7270,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5308,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1902,(R Z5668 u100 100),Z1902,Z1902⟩,⟨(R Z2766 u125 125),(R Z6841 u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3881,Z7439,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z4651 u112 112) u114 114),(R Z7592 u92 92),(R u72 Z286 72)⟩,⟨(R u72 Z1222 72),Z5415,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2164,Z5786,Z2164,Z2164⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6965,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4997 u100 100),(R Z7752 u92 92),(R Z514 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5504,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,(R Z6130 u92 92),Z2332,Z2332⟩,⟨Z3528,Z7145,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),Z5222,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5608,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2651,Z6768,Z2651,Z2651⟩,⟨Z3735,(R Z7297 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z982 20),Z5331,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5688 u100 100) u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,Z6865,Z2848,Z2848⟩,⟨Z4255,Z7465,Z4255,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4383,Z7500,(R u65 Z21 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5357 u100 100) u114 114),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z5717,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z6894,Z2916,Z2916⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z4926,(R Z7650 u92 92),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1288,(R Z5444 u100 100),Z1288,Z1288⟩,⟨Z2216,(R Z5818 u112 112),Z2216,Z2216⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5023 u114 114),Z7806,(R (R u76 Z593 76) u92 92)⟩,⟨Z1580,(R Z5530 u100 100),Z1580,Z1580⟩,⟨(R u127 Z2439 127),(R Z6558 u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3594,Z7207,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5254 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z5630,Z1821,Z1821⟩,⟨(R u20 Z2679 20),Z6800,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3792,Z7347,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R Z7525 u92 92),(R u65 Z62 65)⟩,⟨Z1108,Z5379,Z1108,Z1108⟩,⟨(R Z2053 u8 8),Z5744,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4954 u100 100),Z7701,(R u65 Z430 65)⟩,⟨Z1349,Z5465,Z1349,Z1349⟩,⟨Z2243,(R (R Z5841 u112 112) u114 114),Z2243,Z2243⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5045 u114 114),Z7826,(R (R Z647 u69 69) u79 79)⟩,⟨Z1659,(R Z5569 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z6721 u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,(R Z7253 u92 92),Z3658,Z3658⟩⟩,⟨⟨Z907,Z5287,Z907,Z907⟩,⟨Z1837,(R Z5655 u100 100),Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),Z6823,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3839,(R Z7401 u92 92),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4559,Z7570,(R (R Z163 u8 8) u12 12)⟩,⟨(R u7 Z1145 7),(R Z5398 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5770 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3088 64),Z6938,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z478 76),Z4982,(R Z7736 u92 92),(R u76 Z478 76)⟩,⟨(R u20 Z1399 20),Z5485,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨Z685,Z5204,Z685,Z685⟩,⟨Z1718,(R Z5594 u100 100),Z1718,Z1718⟩,⟨Z2630,Z6750,Z2630,Z2630⟩,⟨Z3708,Z7274,Z3708,Z3708⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5316,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5673 u100 100) u112 112),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2771 u125 125),(R Z6845 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4103,(R Z7446 u92 92),Z4103,Z4103⟩⟩⟩,⟨⟨⟨Z290,(R Z4663 u112 112),(R Z7596 u92 92),Z290⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5424 u112 112),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2180,Z5793,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6976,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z519,Z5002,(R Z7759 u92 92),Z519⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z6286,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,Z5612,Z1767,Z1767⟩,⟨(R Z2660 u123 123),Z6777,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3741,Z7302,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z986 20),(R Z5340 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,(R (R Z5693 u100 100) u114 114),Z1955,Z1955⟩,⟨(R u127 Z2853 127),Z6874,(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z4271,Z7470,Z4271,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4403,Z7506,(R u65 Z32 65)⟩,⟨Z1077,(R Z5361 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u128 128),Z6898,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4932,Z7672,(R u72 Z386 72)⟩,⟨(R Z1312 u58 58),(R (R Z5448 u100 100) u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,(R Z5823 u114 114),Z2222,Z2222⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5027,Z7811,(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5544 u112 112),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2461,Z6622,Z2461,Z2461⟩,⟨Z3610,Z7227,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z5261 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5635 u112 112),Z1825,Z1825⟩,⟨(R u20 Z2684 20),Z6806,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3806,(R Z7359 u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4483 u100 100),(R Z7529 u92 92),(R u65 Z66 65)⟩,⟨Z1121,(R Z5384 u114 114),Z1121,Z1121⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z5750,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z446,(R Z4959 u112 112),Z7713,Z446⟩,⟨Z1378,Z5469,Z1378,Z1378⟩,⟨Z2248,(R Z5847 u112 112),Z2248,Z2248⟩,⟨Z3422,Z7068,Z3422,Z3422⟩⟩,⟨⟨Z652,Z5051,Z7833,Z652⟩,⟨(R u65 Z1689 65),Z5578,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6726,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7260,Z3670,Z3670⟩⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5294 u112 112),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1842,(R Z5659 u100 100),Z1842,Z1842⟩,⟨(R Z2745 u61 61),Z6832,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,Z7421,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,Z7581,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5403 u114 114),Z1182,Z1182⟩,⟨Z2136,(R Z5775 u114 114),Z2136,Z2136⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z6943,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),Z4987,(R Z7742 u92 92),(R u76 Z482 76)⟩,⟨Z1407,(R Z5490 u112 112),Z1407,Z1407⟩,⟨(R (R Z2319 u46 46) u61 61),Z5998,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,Z7121,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u94 94),(R Z5210 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z5599,Z1729,Z1729⟩,⟨Z2637,Z6756,Z2637,Z2637⟩,⟨Z3715,Z7283,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z974 20),(R Z5320 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z5678 u100 100),Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6856,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4199,(R Z7451 u92 92),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4683 u114 114),Z7606,(R Z298 u69 69)⟩,⟨(R u57 Z1245 57),(R Z5431 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,(R Z5798 u112 112),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6985,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z535,Z5007,(R Z7765 u92 92),Z535⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5515 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6362 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,Z7169,Z3564,Z3564⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5238,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1788,Z5617,Z1788,Z1788⟩,⟨(R Z2665 u123 123),(R Z6783 u92 92),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3757,(R Z7310 u92 92),Z3757,Z3757⟩⟩,⟨⟨(R u20 Z990 20),Z5344,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1961,(R Z5698 u100 100),Z1961,Z1961⟩,⟨Z2878,Z6879,Z2878,Z2878⟩,⟨(R Z4287 u112 112),Z7479,(R Z4287 u112 112),(R Z4287 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,Z7490,(R u1 Z7 1)⟩,⟨Z1032,Z5349,Z1032,Z1032⟩,⟨Z1969,(R Z5705 u100 100),Z1969,Z1969⟩,⟨Z2897,Z6887,Z2897,Z2897⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4711,Z7630,(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1271 121),(R Z5436 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5804 u114 114),Z2198,Z2198⟩,⟨Z3326,(R Z6993 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z577 76),(R Z5015 u114 114),Z7778,(R u76 Z577 76)⟩,⟨Z1553,(R Z5523 u100 100),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6502,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩,⟨⟨(R u72 Z798 72),Z5243,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5622,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u20 Z2670 20),Z6790,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3780,Z7332,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4435,Z7514,(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5370,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5733 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6907 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4942,(R Z7690 u92 92),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5454,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2233,Z5830,Z2233,Z2233⟩,⟨Z3380,Z7032,Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z5037 u112 112),Z7817,Z621⟩,⟨Z1623,(R Z5552 u112 112),Z1623,Z1623⟩,⟨Z2472,Z6702,Z2472,Z2472⟩,⟨Z3644,Z7243,Z3644,Z3644⟩⟩,⟨⟨Z864,(R Z5271 u114 114),Z864,Z864⟩,⟨Z1830,(R Z5641 u114 114),Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u114 114),Z6811,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3825,Z7378,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4527 u112 112),Z7544,(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5390 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),Z5759,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6928,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z466 u12 12),Z4964,Z7723,(R Z466 u12 12)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5475 u114 114),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2259,(R Z5857 u114 114),Z2259,Z2259⟩,⟨Z3430,Z7074,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5197,Z7844,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5587 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6737,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3679,Z7266,Z3679,Z3679⟩⟩,⟨⟨(R u20 Z926 20),(R Z5301 u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,(R (R Z5665 u100 100) u112 112),Z1893,Z1893⟩,⟨Z2758,Z6837,Z2758,Z2758⟩,⟨Z3866,Z7435,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4627 u114 114),(R Z7589 u92 92),(R Z269 u8 8)⟩,⟨(R u20 Z1195 20),Z5410,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5781,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6952,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z491,(R Z4994 u100 100),(R Z7749 u92 92),Z491⟩,⟨Z1459,(R Z5497 u114 114),Z1459,Z1459⟩,⟨Z2326,Z6046,Z2326,Z2326⟩,⟨Z3512,(R Z7130 u92 92),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R Z5216 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5604,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2645,Z6765,Z2645,Z2645⟩,⟨Z3722,Z7294,Z3722,Z3722⟩⟩,⟨⟨(R u20 Z979 20),Z5325,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5684 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2828,Z6861,Z2828,Z2828⟩,⟨Z4239,Z7461,Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4363,Z7495,(R u1 Z15 1)⟩,⟨Z1067,(R Z5354 u100 100),Z1067,Z1067⟩,⟨Z1974,Z5713,Z1974,Z1974⟩,⟨Z2910,(R Z6891 u92 92),Z2910,Z2910⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z4921,Z7637,(R u72 (R u71 Z364 71) 72)⟩,⟨(R u121 Z1279 121),Z5440,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5811,Z2210,Z2210⟩,⟨Z3339,(R Z6998 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z585 76),Z5019,Z7800,(R u76 Z585 76)⟩,⟨Z1574,(R Z5527 u100 100),Z1574,Z1574⟩,⟨Z2402,(R Z6542 u92 92),Z2402,Z2402⟩,⟨Z3589,Z7198,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5248 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5627,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u20 Z2676 20),(R Z6796 u92 92),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3786,Z7337,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4447 u114 114),(R Z7522 u92 92),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5376 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,(R Z5738 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4948,Z7697,(R u65 Z424 65)⟩,⟨Z1344,Z5461,Z1344,Z1344⟩,⟨(R Z2240 u123 123),(R (R Z5838 u112 112) u114 114),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩,⟨⟨Z635,(R Z5042 u114 114),Z7823,Z635⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5566 u112 112) u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6716,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7249 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z879 20),(R Z5278 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1834,Z5648,Z1834,Z1834⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6815,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3833,Z7390,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4543,Z7562,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6935,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4979 u100 100),Z7729,Z473⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨(R u76 Z2278 76),Z5866,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3451,(R Z7085 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z680,(R Z5201 u112 112),Z680,Z680⟩,⟨Z1706,(R (R Z5591 u100 100) u112 112),Z1706,Z1706⟩,⟨Z2613,Z6743,Z2613,Z2613⟩,⟨Z3694,Z7271,Z3694,Z3694⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5310,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1903,(R Z5669 u100 100),Z1903,Z1903⟩,⟨(R Z2767 u125 125),(R Z6842 u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z4059,Z7440,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4655 u112 112),(R Z7593 u92 92),(R u72 Z287 72)⟩,⟨Z1223,(R Z5419 u100 100),Z1223,Z1223⟩,⟨Z2167,(R Z5789 u112 112),Z2167,Z2167⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6969,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4998 u100 100),(R Z7753 u92 92),(R Z515 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨Z3530,Z7147,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R Z5223 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u114 114),Z5609,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2652,(R Z6769 u92 92),Z2652,Z2652⟩,⟨Z3737,Z7298,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z983 20),(R Z5333 u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1951,(R (R Z5689 u100 100) u112 112),Z1951,Z1951⟩,⟨(R Z2850 u63 63),Z6866,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4259,Z7466,Z4259,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4387,(R Z7502 u92 92),(R u65 Z22 65)⟩,⟨(R Z1074 u69 69),(R Z5358 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1984 7),(R Z5718 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,Z6895,Z2917,Z2917⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z4927,Z7662,(R u72 (R u71 Z368 71) 72)⟩,⟨Z1291,(R Z5445 u100 100),Z1291,Z1291⟩,⟨Z2217,(R Z5819 u112 112),Z2217,Z2217⟩,⟨Z3353,Z7017,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z594 76),Z5024,Z7808,(R u76 Z594 76)⟩,⟨(R u127 Z1583 127),(R Z5535 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6562 u92 92),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3595,(R Z7217 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z5255 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5632 u112 112) u114 114),Z1822,Z1822⟩,⟨Z2680,Z6801,Z2680,Z2680⟩,⟨Z3801,(R Z7355 u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4469 u100 100),(R Z7526 u92 92),(R u65 Z63 65)⟩,⟨Z1109,Z5380,Z1109,Z1109⟩,⟨(R Z2054 u8 8),Z5745,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4955,Z7705,(R u65 Z431 65)⟩,⟨Z1358,(R Z5466 u112 112),Z1358,Z1358⟩,⟨Z2244,(R Z5843 u112 112),Z2244,Z2244⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5047,Z7828,(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5570 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7254 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R Z911 u84 84),Z5290,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1838,(R (R Z5656 u100 100) u112 112),Z1838,Z1838⟩,⟨(R (R Z2741 u54 54) u61 61),Z6824,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,Z7404,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4563 u112 112),Z7573,(R u76 (R u72 Z178 72) 76)⟩,⟨(R u7 Z1146 7),(R Z5399 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5771 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3090 64),Z6939,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4984 u112 112),(R Z7737 u92 92),(R u76 Z479 76)⟩,⟨Z1401,Z5486,Z1401,Z1401⟩,⟨Z2310,Z5978,Z2310,Z2310⟩,⟨Z3469,Z7117,Z3469,Z3469⟩⟩,⟨⟨Z687,Z5205,Z687,Z687⟩,⟨Z1723,(R Z5595 u100 100),Z1723,Z1723⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3710,Z7277,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z971 20),Z5317,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5674 u100 100) u114 114),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 Z2800 126),(R Z6846 u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4111,(R Z7448 u92 92),Z4111,Z4111⟩⟩⟩,⟨⟨⟨Z291,(R Z4667 u112 112),Z7600,Z291⟩,⟨Z1235,(R Z5425 u114 114),Z1235,Z1235⟩,⟨Z2183,Z5794,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6981,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z522 76),Z5003,(R Z7760 u92 92),(R u76 Z522 76)⟩,⟨Z1485,Z5512,Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R Z6310 u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3545,Z7157,Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z5235 u100 100),Z758,Z758⟩,⟨Z1770,Z5613,Z1770,Z1770⟩,⟨(R Z2661 u123 123),Z6779,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3750,Z7303,Z3750,Z3750⟩⟩,⟨⟨(R u20 Z987 20),Z5341,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1956,(R (R Z5694 u100 100) u114 114),Z1956,Z1956⟩,⟨(R u127 Z2856 127),Z6875,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z4275,Z7472,Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4407,Z7507,(R u65 Z33 65)⟩,⟨Z1079,(R Z5366 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5725 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),Z6899,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z387,Z4933,Z7673,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5449 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2224,(R Z5824 u114 114),Z2224,Z2224⟩,⟨Z3373,Z7025,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5029 u112 112),Z7812,(R (R u76 Z598 76) u92 92)⟩,⟨Z1606,(R Z5545 u114 114),Z1606,Z1606⟩,⟨(R u64 Z2462 64),Z6646,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3611,Z7237,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R Z5262 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5636 u112 112),Z1826,Z1826⟩,⟨(R u20 Z2685 20),Z6807,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3808,(R Z7360 u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4487 u100 100) u112 112),(R Z7530 u92 92),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z5385,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5754 u112 112),Z2083,Z2083⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6924,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z459,(R Z4960 u114 114),Z7714,Z459⟩,⟨Z1379,Z5470,Z1379,Z1379⟩,⟨Z2250,(R Z5848 u112 112),Z2250,Z2250⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩,⟨⟨Z653,Z5052,Z7834,Z653⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u114 114),Z6729,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3671,Z7261,Z3671,Z3671⟩⟩,⟨⟨(R Z915 u114 114),(R Z5295 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1843,(R Z5660 u100 100),Z1843,Z1843⟩,⟨Z2748,Z6833,Z2748,Z2748⟩,⟨Z3859,Z7423,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4591,Z7582,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5404 u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2138,(R Z5776 u114 114),Z2138,Z2138⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6945,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z483,Z4988,(R Z7743 u92 92),Z483⟩,⟨(R u20 Z1409 20),(R Z5491 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6002,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7123,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u94 94),Z5211,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1731,Z5600,Z1731,Z1731⟩,⟨Z2638,Z6757,Z2638,Z2638⟩,⟨Z3716,Z7284,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z975 20),(R Z5321 u114 114),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1925,(R (R Z5680 u100 100) u112 112),Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6857,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4203,Z7453,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4687 u114 114),Z7607,(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),Z5432,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,(R Z5799 u112 112),Z2188,Z2188⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5008,(R Z7766 u92 92),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5516,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z6394,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z7175,Z3566,Z3566⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5239,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1789,(R Z5618 u112 112),Z1789,Z1789⟩,⟨Z2666,Z6785,Z2666,Z2666⟩,⟨Z3763,Z7314,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z992 20),(R Z5345 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1962,(R Z5699 u100 100),Z1962,Z1962⟩,⟨Z2884,Z6881,Z2884,Z2884⟩,⟨(R Z4291 u114 114),Z7480,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39190 ok39190)
