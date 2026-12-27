import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s43744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162431) (lf 792723701350400036) (lf 90117)) (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8486529204579442917448) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 5682227753418909384712) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9740205152082650513412) (lf 3449251) (lf 8781505964177399201848) (lf 9740205152082650513412)) (node (lf 57728186064937) (lf 963872580610506792) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512069) (lf 128651317035098) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 8191147077034557440008) (lf 15906726061) (lf 15906726061))) (node (node (lf 1319057) (lf 94568469331996) (lf 1319057) (lf 1319057)) (node (lf 16174686381) (lf 8855355984270085161004) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 137998105378828) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 128655343566906) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119913) (lf 8486421108292781178934) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495457864) (lf 1130534359360454692) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293453) (lf 7010483406417541988374) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335429) (lf 3293511) (lf 6789194543922755797030) (lf 1335429)) (node (lf 55528894341157) (lf 819740902544556060) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1080976068271931468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 7969660047360073564168) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 1138814) (lf 972881980096708670) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 1026937269984591912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 131949851967584) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 7969885227341442498568) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 12482723880) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1053936877918961708) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 1130494776001740822) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708437720) (lf 8191029990041315360788) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 103914386186389) (lf 131955623329876) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 8855473083357955145782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 1130511270018580522) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 8191210135125922136086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 8191210143922015158310) (lf 2483101701)) (node (lf 1368103) (lf 8634112140179386712092) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8855473099850629562452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500754985) (lf 6789122469836043321352) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 837764092583575559) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 1080989262411497512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15906480331) (lf 1130484879457419272) (lf 15906480331) (lf 15906480331)) (node (lf 7584210993) (lf 6493920523659648335884) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519248530) (lf 116559775957036) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 6863008549512073887796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1130504671874973722) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523604031) (lf 6272631656766815633428) (lf 8523604031) (lf 8523604031))) (node (node (lf 2214846491) (lf 16643981402) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 8634040099078023069754) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967029918) (lf 1130507972423172152) (lf 14967029918) (lf 14967029918)) (node (lf 3227943) (lf 7305739400187512029210) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 7969786166841337839658) (lf 13221666949)) (node (lf 31338833174565) (lf 1116987273641295912) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 1117010363385905238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61030076604459) (lf 7010510420318724866056) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 86871083401350) (lf 117656804606038) (lf 86871083401350) (lf 86871083401350)) (node (lf 3288719399) (lf 810742499382820908) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 7010456379322219577356) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 131953475846196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642841239) (lf 1116991671688233012) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 1130512368859136032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 765693307493105684) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 15704506474) (lf 14966579355) (lf 14966579355)) (node (lf 12819243169) (lf 954873078608461896) (lf 12819243169) (lf 12819243169)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 891800694129475616) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 7453367401470543560740) (lf 155655)) (node (lf 11476983971) (lf 6715425576528734748700) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8634112164368642523208) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3383707) (lf 7453376419664914595896) (lf 900799099506311300)) (node (lf 89464347826474012186542088) (lf 1053944574500093992) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119310502125705) (lf 1053967664244621408) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676941) (lf 7305739390291907379208) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130491477332590612) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 7305676342096147333132) (lf 7986667575) (lf 7986667575))) (node (node (lf 837756402579759242) (lf 13422559304) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 136901614297269) (lf 963870382258569270) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 1130504672680280102) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3260747) (lf 8191147093527231856678) (lf 1335431)) (node (lf 125905692565667) (lf 8633913981795782049820) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1117004866230616140) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 6051207670890045292552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 8191327254005001420868) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 117656200593448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385855918090) (lf 9150621013826612281444) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 7969903241739952013320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182836931262867980292) (lf 14362001448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869924) (lf 1116987273641721900) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834406036) (lf 1130507970141470742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905573990584) (lf 6789095454835348815892) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 103914654638229) (lf 14362083414) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 1080963974583681078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 999881587628425238) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 882796793409601574) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1116978477951549468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 1080980467258097748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 720650714149552136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385035) (lf 1053936880133685292) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 1080990361923141672) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 1130493675550572552) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990128) (lf 7305577262904345001996) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 918833286473154612) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1130514567479771162) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040497) (lf 7231862348601457147924) (lf 1040497) (lf 1040497))) (node (node (lf 2080595991) (lf 15704342624) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 1035930175722438714) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510338081) (lf 1130525564609478712) (lf 6510338081) (lf 6510338081)) (node (lf 3408169) (lf 972862188887408666) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3342697) (lf 7969903260431649685546) (lf 319495)) (node (lf 26940786663433) (lf 98962489376808) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 1080981566769725526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 7969741112153366380552) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 128649974726663) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 16174915729) (lf 1130488178260787212) (lf 16174915729) (lf 16174915729)) (node (lf 2056419) (lf 6051252709085342334988) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1116991672091082804) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 1130534359092019232) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 7010591491709087449108) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104918) (lf 774704900767809564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416589985) (lf 963880277460566088) (lf 12416589985) (lf 12416589985)) (node (lf 8634112179769926238370) (lf 138001997692998) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 6494001601647080685604) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 7969885242734605287460) (lf 286731)) (node (lf 15235113123) (lf 810733703289798684) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 630578721601978376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 1138728) (lf 8191264197013148352568) (lf 1138699)) (node (lf 58827026571307) (lf 1026930672914726952) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564270217) (lf 1053968763756265568) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 8781478916191355863048) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 963864884700430380) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1130507970007253012) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 7969786150348663422988) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 13690994764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1053942375477100598) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 1130514568285077542) (lf 136354006221000) (lf 136354006221000)) (node (lf 3195157) (lf 7969741119849947774998) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3457357) (lf 7231952430489609371686) (lf 1597579)) (node (lf 125905692565637) (lf 8855401011470265925660) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 116554675732564) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 7305586267904576503816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 972886378143219782) (lf 112711552868493)) (node (lf 1053944578863022218) (lf 8456454184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053954476615417994) (lf 9150666049822886068324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957436268774) (lf 999873891047030792) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525670547) (lf 15435874344) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112755220) (lf 8855473077860397006892) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 693635713455046676) (lf 2056413) (lf 2056413))) (node (node (lf 103914386137229) (lf 131955757547606) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 7896125300132025040954) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 1130507971886301232) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 7969903258232626429990) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 900814488306286632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 1035945568885227606) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 6789140484234552836104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 102263641817146) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 128651317035048) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 1130504670667014152) (lf 14832738445) (lf 14832738445)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 11543756844) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 954862085505450036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130534358689366042) (lf 118211661586583) (lf 118211661586583)) (node (lf 925793) (lf 738671709728833556) (lf 925793) (lf 925793))) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 8486529196882861523002) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 1130512370872401982) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 6789149504627947126816) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3309935) (lf 855780693203468336) (lf 1368199)) (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 131948912312410) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 6494019600652427411464) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9731940489) (lf 136348502524000) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 837764094731173932) (lf 7449600047) (lf 7449600047)) (node (lf 131955087179920) (lf 1130496974353940492) (lf 131955087179920) (lf 131955087179920)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 12214599734) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 837769592691966006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1130504672546062372) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 855765300040679444) (lf 3227913) (lf 3227913))) (node (node (lf 1297089471455674384) (lf 963856087935942684) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 104465954111648) (lf 109957605965896) (lf 104465954111648) (lf 104465954111648)) (node (lf 1603338648727339076) (lf 138002266128458) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 8191102056431446442020) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 972867686445547556) (lf 548899)) (node (lf 55528088969251) (lf 819740900128636956) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042054213) (lf 954875279644983372) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 6124985639985762959368) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 1138784) (lf 1071957873766760504) (lf 614411)) (node (lf 58827831894059) (lf 1117002666804314152) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829174317131) (lf 1080992560946430048) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929839) (lf 7305793433487435923464) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 10470015004) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 9150548925446248644652) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 1130534358286712852) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 882782499758440460) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 14227865684) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 1116992771199860790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130534359494672422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 8191183113528157863958) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 8191183122324250886182) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 85770363420700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1080980466318442580) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 6789095448238279049224) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 102263641554984) (lf 999917871512141912) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 136347495694376) (lf 24741897609229) (lf 24741897609229)) (node (lf 182524098199620) (lf 1080992561886003306) (lf 182524098199620) (lf 182524098199620)) (node (lf 16108085478) (lf 5903624713299868942348) (lf 16108085478) (lf 16108085478))) (node (node (lf 117110136348821) (lf 1032232) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 9150638997438796218412) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 7231844334202947633172) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939724) (lf 15301640282) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 918836587021303866) (lf 12685058221) (lf 12685058221)) (node (lf 105785658223678075989245982) (lf 1130522265537675312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178789) (lf 7969732114849716273178) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 999890383721447462) (lf 10000375941)) (node (lf 1035927981061849222) (lf 94564442800168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 1026938369496318038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205487820872) (lf 738665112659066888) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1187975) (lf 102263642112058) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 6715425585324827770924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 675616916899020812) (lf 2056437) (lf 2056437))) (node (node (lf 100615985488019) (lf 12080382004) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 98962489688116) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130500274231050272) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 7969741118750436147220) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (node (lf 12819341489) (lf 8855491099955487916090) (lf 12819341489) (lf 12819341489)) (node (lf 15772459235) (lf 138001460822078) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 747685506053357600) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3473779) (lf 972874283515314224) (lf 40134926016521)) (node (lf 31338833158153) (lf 1053942375476805672) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 1053968763756265562) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444022773874507946) (lf 6789194527430081380360) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10805715081) (lf 126452897923174) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 8486403088396713525292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1130511268005314572) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 7969732107153134878732) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897477251082) (lf 131953610063926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 837769594705231926) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 85770363011100) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1053952271081799752) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 1130534363252768862) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 765702103586127908) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 828752498369429540) (lf 155653)) (node (lf 11476967587) (lf 774704903854850076) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 8855464086054305038408) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 5903588682303826657288) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740205152083120300038) (lf 3187075) (lf 7453367412465659838520) (lf 9740205152083120300038)) (node (lf 57727649128457) (lf 102260621656104) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125765) (lf 131949851967578) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 792708308187611144) (lf 16175177957) (lf 16175177957))) (node (node (lf 1450129) (lf 100066027552796) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 9150503889449974857772) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 7305658327697637818380) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776339) (lf 12483280954) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405154423445291048) (lf 918834387998048310) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311441764553) (lf 1130496976098770982) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 720658410730946582) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3342663) (lf 7010555472807673069606) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 7379535384781250838556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 1117004865827766348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 8191020976244990836744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 774704907143184412) (lf 7969885260326791331908) (lf 1155085)) (node (lf 102815948431523) (lf 116556688949288) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 136347898544224) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833839) (lf 8191246156226359771144) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801122323) (lf 13422362664) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 1116987273641672748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307415701) (lf 1130496975025029142) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437688) (lf 6051225691885624573972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572230805) (lf 136353669906516) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1035927978309894198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 1130512369530224682) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 855766399552307222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 855775195645329446) (lf 4630585349)) (node (lf 30239321546787) (lf 1035913684658733084) (lf 30239321546787) (lf 30239321546787)) (node (lf 7822338331541218279556) (lf 1035944470984310868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 7231844327605877866504) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385041) (lf 837764098019508268) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1117018059967332392) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 1130485978969063432) (lf 13758980237) (lf 13758980237)) (node (lf 16175194349) (lf 6789068428839538032652) (lf 16175194349) (lf 16175194349))) (node (node (lf 954862087049461892) (lf 117659287601196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 819754094670823476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1130507970409906202) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 1032282) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705591) (lf 8855401027962940342330) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967029918) (lf 1130512370469748792) (lf 14967029918) (lf 14967029918)) (node (lf 3260711) (lf 8191183115727181119514) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 792726999885283370) (lf 13221798021)) (node (lf 22542605918217) (lf 94566456066088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 117656200675414) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630363545429098570) (lf 7231871349203642138632) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 1035945568885194763) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 12080627764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 98964503003188) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1130514567882424352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 7010555462912068419604) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 136355548954736) (lf 12819095703) (lf 12819095703)) (node (lf 12685090993) (lf 8412670170690432434248) (lf 12685090993) (lf 12685090993)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 909815092638990368) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 7969876235535350530084) (lf 286727)) (node (lf 12013854883) (lf 7527082315773431414812) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 9150620998433449492552) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 6493884492663606050824) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 109960357789828) (lf 3539327) (lf 8191246182614638837816) (lf 109960357789828)) (node (lf 89464347826477860678565896) (lf 102263037575208) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564270277) (lf 1080989262411497568) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 7453313342881852227592) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8855392013067104190508) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7969759128750899150860) (lf 16712130791) (lf 16712130791))) (node (node (lf 837755303000948874) (lf 136352864600136) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 16711622839) (lf 963870384271835190) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962530504) (lf 1130507971215212582) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293455) (lf 6494001593950499291158) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3342667) (lf 792724800862027814) (lf 1597575)) (node (lf 125906229436579) (lf 8855274910680699322396) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 963886874932985940) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 6124994647185017716744) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 972885278631592004) (lf 81000833945388945089052676)) (node (lf 1053936882281627786) (lf 126450683035688) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99740291233317385788735498) (lf 1035953267077333092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 909801898499457032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981046450943836164) (lf 737320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869908) (lf 94566456492076) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9002984002601856041108) (lf 1130511268676403222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 7231817312605183361044) (lf 2056427) (lf 2056427))) (node (node (lf 121506840682645) (lf 125358687682646) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548475) (lf 1116992771602710582) (lf 1548475) (lf 1548475)) (node (lf 69825498701915) (lf 138000118644778) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 6051252716781923729434) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 7969885243834116915238) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 810742494416699432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167501956) (lf 1117009264277127252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 6125057697579801018376) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647179) (lf 1116987274916986924) (lf 647179) (lf 647179)) (node (lf 103915728511141) (lf 1117019159478976552) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738501) (lf 1130494775062216712) (lf 14832738501) (lf 14832738501)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 126455380754476) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638441930775) (lf 918833288486420532) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1130522264061280282) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040481) (lf 7305649324896429572116) (lf 1040481) (lf 1040481))) (node (node (lf 4228112411) (lf 16107044960) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 1053944574500356154) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510288929) (lf 138001058168888) (lf 6510288929) (lf 6510288929)) (node (lf 3457321) (lf 6125057710773940551712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 581639) (lf 3441003) (lf 972870984980430890) (lf 581639)) (node (lf 57727649128487) (lf 1053941275965161512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 125351037239386) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 8191102041038283653128) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 128652189450330) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8855256905078282829868) (lf 7449468971) (lf 7449468971)) (node (lf 16174882961) (lf 1130491476795719692) (lf 16174882961) (lf 16174882961)) (node (lf 2056403) (lf 6125039685380314759180) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (node (lf 135801968320663) (lf 7379535399074901999670) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 1130494776941264932) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 8191183112428646236180) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 810733698323644444) (lf 1318945) (lf 1318945)) (node (lf 104466222612656) (lf 963880277863219272) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 6789149506826970382372) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 891802893152731172) (lf 548875)) (node (lf 8338730055520019054755) (lf 6863008536317934354460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1080973870188331080) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 14227767303) (lf 909828286778523704) (lf 106507)) (node (lf 32438613270563) (lf 1035937872303685672) (lf 32438613270563) (lf 32438613270563)) (node (lf 972888033719779464) (lf 1080990361923141728) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929895) (lf 7231979435594699227144) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8412679162496524402732) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 1130512368053829652) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781943) (lf 792710507210866700) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 126457528238156) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1080963973643976758) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 1130522264866586662) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 8191102048734865047574) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3375445) (lf 7305739406784581795878) (lf 1335443)) (node (lf 125906229436549) (lf 963856090620674076) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 116556688998484) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 7969669054559328321544) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 94567328481320) (lf 999907975907491910) (lf 95118293049477)) (node (lf 1417261) (lf 125351037239336) (lf 1417261) (lf 1417261)) (node (lf 128656485138570) (lf 1080989263351119972) (lf 128656485138570) (lf 128656485138570)) (node (lf 131957436268774) (lf 1071931485487693832) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283283) (lf 15704342568) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 9150620983040286703660) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 137998776467478) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 6051252713483388846100) (lf 2056381) (lf 2056381))) (node (node (lf 121506572181645) (lf 136353804124246) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 918836584605384762) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 1130511270421233712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 7231844337501482516506) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 909818391173873702) (lf 10000343173)) (node (lf 127005875298467) (lf 954857684640038952) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 1053959967663145046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 7305649318299359805448) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647215) (lf 102263910252602) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1117024657037197352) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 1130507969201946632) (lf 15906480269) (lf 15906480269)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 100067638165556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 963869282344288308) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1130493677161185312) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 6494001592850987663380) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 128658162139236) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 8634112156672061128762) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 1130514569895690302) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 7305658338692754096160) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3482023) (lf 882802290967740464) (lf 1630343)) (node (lf 31339370061861) (lf 100061598367784) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745223) (lf 136347495694426) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234498218) (lf 6789167505832317108232) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10805715085) (lf 136348770959456) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8412553061706957799468) (lf 1450033) (lf 1450033)) (node (lf 16107798672) (lf 1130500272888872972) (lf 16107798672) (lf 16107798672)) (node (lf 1728691) (lf 7969714092754625363980) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 125356540198966) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 8486340043499488362550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 1130507971080994852) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 10805829789) (lf 85767947091996) (lf 10805829789) (lf 10805829789)) (node (lf 103366442483872) (lf 1053952271081750600) (lf 103366442483872) (lf 103366442483872)) (node (lf 1603338648727339044) (lf 1130534361910591562) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 747687705076613156) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 999889284209819684) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 819740900531290140) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 963882476886474828) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 6272559592575707807752) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 1032199) (lf 7305793463174249873470) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 109959619084328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1117021358502264928) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 11543085096) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 963864886713696300) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 1130488178931875862) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121032793) (lf 891789699013197836) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223397517) (lf 125358553464916) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 100064014630966) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 1130500274902138922) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 828744801788035094) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3539285) (lf 828753597881057318) (lf 1089541)) (node (lf 1026919682161262724) (lf 1116978477548699676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 1117009263874277460) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243913) (lf 693629116385280008) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 102263909990440) (lf 1071975465952804952) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8456503336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1117021358905032810) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040935654) (lf 6051198665889813790732) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283269) (lf 98967589650476) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 1053936879261270060) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1130494776270176282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126034063100707004) (lf 7305631310497920057364) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 8117414155484147122316) (lf 15435874394) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 954865381624414266) (lf 12685058205) (lf 12685058205)) (node (lf 1827030) (lf 1130525564072607792) (lf 1827030) (lf 1827030)) (node (lf 3195173) (lf 6789149501329412243482) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 8781650069469870669862) (lf 11074117765)) (node (lf 126456052375686) (lf 1035922479140667432) (lf 126456052375686) (lf 126456052375686)) (node (lf 98531217821735768159698950) (lf 1035945568885276758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1302673) (lf 102263910547514) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 6862999537914772619308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 1130522262853320712) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 1053941275965472820) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130504672277626912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 8191102047635353419796) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (node (lf 12819341473) (lf 1053944575842664506) (lf 12819341473) (lf 12819341473)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8781397864592202580000) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3506547) (lf 7969849224932702535736) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 1116992771199516712) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 1080990361923141722) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 7010555456314998652936) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 126452293746699) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 8633977040986658373676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 8191093036038052151308) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 12214845494) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772813353) (lf 8633977046484216512566) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769417) (lf 1130514568150859812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 6789095455934860443670) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1080973869248675912) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 138004682096744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 6789194542823244169252) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 7969849213937586257956) (lf 286725)) (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150611991234194735176) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 6051162634893771505672) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79174032212100) (lf 3219847) (lf 8191237175415384080440) (lf 79174032212100)) (node (lf 57728185999369) (lf 102261024309288) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270279) (lf 136347898544218) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 7010591485112017682440) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 7896161321232462676012) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1130485979774369812) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969741114352389636108) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 116561655005256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1405189058262908968) (lf 954863183003811894) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 136903762043093) (lf 1130500274633703462) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3162443) (lf 7305703377987562766374) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 7896044218846057807900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853827) (lf 112158642536524) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805189808295) (lf 666607518621007880) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 24740152582149) (lf 837755301926486044) (lf 891820485338775620) (lf 24740152582149)) (node (lf 129205167038635) (lf 117654187327528) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 8634112179761805312100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 891787499989942280) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 13690830888) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1026915279752134700) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1130500273559961622) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 6125012668180596998164) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103914386186381) (lf 14228111444) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 8855491097756464660534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510263619740) (lf 1130514568553513002) (lf 121510263619740) (lf 121510263619740)) (node (lf 3162395) (lf 891795196571336726) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 30239724216359) (lf 8855491083462813499420) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 8855491114249139077204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 7305631303900850290696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 94564040146951) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 125352782102568) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1130488177992351752) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194289) (lf 7010429357724455305228) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230220957683957892) (lf 11543461932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 8412535051706494795828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 1130511268944838682) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884494345342271550) (lf 6789140490831622602772) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4228128799) (lf 15301640288) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 963872583295090746) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338137) (lf 1130514569493037112) (lf 6510338137) (lf 6510338137)) (node (lf 3309863) (lf 8191210137324945391642) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3359079) (lf 828755796904312874) (lf 73735)) (node (lf 57727112241189) (lf 819754091852234792) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1026938371241181270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545429098538) (lf 7305658325498614562824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 126452897726554) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 819749696221659180) (lf 7449485359) (lf 7449485359)) (node (lf 16174915785) (lf 1130484879725854732) (lf 16174915785) (lf 16174915785)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851398) (lf 102266795671606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 8634112153373526245428) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130525562998865952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 7969786154746709934100) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 16107159664) (lf 14966579351) (lf 14966579351)) (node (lf 12685090977) (lf 9150539933640156676168) (lf 12685090977) (lf 12685090977)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 972865487422292000) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 8191237164420267802660) (lf 548871)) (node (lf 15235080355) (lf 810733701276532764) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1035937873914544200) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 6789032397843495747592) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 109960827576454) (lf 1105960) (lf 891813888269008952) (lf 109960827576454)) (node (lf 1400875) (lf 109957203165224) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1117018059967332448) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 8191183105831576469512) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 10469720092) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 954857687458938924) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 1130496974890811412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 765688909446594572) (lf 16712130775) (lf 16712130775))) (node (node (lf 837756402512576650) (lf 13422805064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622837) (lf 100062001315894) (lf 16711622837) (lf 16711622837)) (node (lf 119311374647496) (lf 1130511269750145062) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326223) (lf 6789149499130388987926) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3375437) (lf 8781442903887011250214) (lf 1204363)) (node (lf 99517413499013) (lf 8855392004271011168284) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 6493929528659879837704) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 94560953106439) (lf 999906876395864132) (lf 81000834017446539126980612)) (node (lf 1053944578930204810) (lf 128649974726696) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 112163810721930) (lf 9150639028225121796196) (lf 112163810721930) (lf 112163810721930)) (node (lf 110621361574202983892762670) (lf 8191327221019652587528) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981059645083369476) (lf 786472) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11363446580124630417428) (lf 1026915281496997932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002017000365523092) (lf 1130512368188047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 7305604288900155785236) (lf 2056379) (lf 2056379))) (node (node (lf 103914654638221) (lf 126458199326806) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 8486403096093294919738) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 1130534359763107882) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 6125039693076896153626) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8191246172719034187814) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 819749693805658152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 117654187360342) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 6272631650169745866760) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253959) (lf 837769590141796359) (lf 253959) (lf 253959)) (node (lf 97318390243469) (lf 126452293746728) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 1130496974085505032) (lf 15906480325) (lf 15906480325)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 128654404042796) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 954862083492184116) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 1130525562596212762) (lf 122609976631495) (lf 122609976631495)) (node (lf 991345) (lf 7969732111551181389844) (lf 991345) (lf 991345))) (node (node (lf 6375596059) (lf 16643981408) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 102263037837370) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 1130534360702631992) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7969732118148251156512) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3457387) (lf 999892582744703018) (lf 1122439)) (node (lf 31338833174537) (lf 837769590141796392) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 126450683084890) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 747672311913824264) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 9060728922) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 16107798728) (lf 1130493675819008012) (lf 16107798728) (lf 16107798728)) (node (lf 2056371) (lf 6789122472035066576908) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 117659958689846) (lf 50029725442067) (lf 50029725442067)) (node (lf 7010591510958326464662) (lf 7822257256844736544822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1130496975964553252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 8781478922788425629716) (lf 3178761) (lf 3178761))) (node (node (lf 1297054836638056464) (lf 918820090991149084) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 104466222612640) (lf 9150548940839411433544) (lf 104466222612640) (lf 104466222612640)) (node (lf 57731139264581) (lf 1130522267282505802) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 8191264186018032074788) (lf 286739)) (node (lf 1351717) (lf 7822239228152575868956) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1117002667207360584) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 5903624711100845686792) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 1106016) (lf 972878681561825336) (lf 221195)) (node (lf 58827831877675) (lf 1053952271081603112) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1117019159478976608) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 7305766411889671651336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8486466138791496826924) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 1130514567077117972) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577650871) (lf 8191183108030599725068) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 13691240524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 100064014581814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 747680008495218710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7453313359374526644262) (lf 1597587)) (node (lf 810742502000967812) (lf 1035913683048022044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1035944469373648980) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 675614717875765256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 100059182333963) (lf 8781650087062056714310) (lf 112711552966797)) (node (lf 26941055131685) (lf 126450683084840) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1117018060370149476) (lf 1679437) (lf 1679437)) (node (lf 131957436268774) (lf 5534689831825006821388) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 99516339626117) (lf 16107044904) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1035922480751755308) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1130534358420930582) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 6125039689778361270292) (lf 1941725) (lf 1941725))) (node (node (lf 6936696433977169445004) (lf 14362329174) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548461) (lf 8486421110491804434490) (lf 1548461) (lf 1548461)) (node (lf 69825364451359) (lf 1130512369932877872) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 7305631313796454940698) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8191327237512327004198) (lf 11074084997)) (node (lf 100066766635142) (lf 963864884028997672) (lf 100066766635142) (lf 100066766635142)) (node (lf 98531217785703672605851654) (lf 1080981565830021206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 7969732104954111623176) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81605370723245044590002182) (lf 1026922976333217799) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 131949851967528) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130511267736879112) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 5682272791614206427148) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044239291965446) (lf 109963242962996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 963869282746941492) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1130494776672829472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 6789149498030877360148) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 131956697071716) (lf 10805829787) (lf 10805829787)) (node (lf 105015844192414) (lf 8855473085556978401338) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 1130522266477199422) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7969741125347505913888) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3359091) (lf 891809490222497840) (lf 1122313)) (node (lf 26940786647049) (lf 100062001020968) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 8456503386) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 765686710423339016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456909) (lf 9060728928) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 8633913990591875072044) (lf 62125695672361) (lf 62125695672361)) (node (lf 16107765904) (lf 1130504670935449612) (lf 16107765904) (lf 16107765904)) (node (lf 9224480056518695862450) (lf 6125057699778824273932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 126456051843126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 8633913996089433210934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1103489671851704356) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 8191327227616722354196) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 85768349745180) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 109959619231816) (lf 1597507) (lf 1597507)) (node (lf 13134550210374361710628) (lf 1130534362850115672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 7305676355290286866468) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 6789167522324991524902) (lf 1138821)) (node (lf 55528357437477) (lf 8486322014807327686684) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 963882478899740748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 1106046) (lf 882809987549134910) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 963886874261880872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829040083011) (lf 128651317035104) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856897103) (lf 8191237149027105013768) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 12080021544) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 94564443177004) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130491477466808342) (lf 117112149942421) (lf 117112149942421)) (node (lf 66527500640313) (lf 972854492306014220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506840682651) (lf 126458065109076) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276699) (lf 8855464076158700388406) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 1130504672948715562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8781478923887937257494) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8781478932684030279718) (lf 872488965)) (node (lf 8412526040113556504708) (lf 85770363469852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 116556689047636) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 6051252706886319079432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046286980976582794) (lf 9328869416) (lf 1071978764487688286) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 1035953265466703912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758980293) (lf 1117024657439916144) (lf 13758980293) (lf 13758980293)) (node (lf 1974385) (lf 6124985642184786214924) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 100067101294636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996881045) (lf 1080958477025542188) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 1130496975293464602) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523735135) (lf 7969714097152671875092) (lf 8523735135) (lf 8523735135))) (node (node (lf 8117414157133615890572) (lf 15704342618) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 963872580879171642) (lf 12684992669) (lf 12684992669)) (node (lf 14967029918) (lf 138000521297968) (lf 14967029918) (lf 14967029918)) (node (lf 3162407) (lf 7969741122048971030554) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 1071947978162110502) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1053936877918584872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 1053959967663194198) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 6494001586253917896712) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1302667) (lf 954873077803057159) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488437388) (lf 7379508371979579588652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 126455917625396) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 98964502954036) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130507970812559392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 747678908983590932) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 15436071014) (lf 10671579287) (lf 10671579287)) (node (lf 12819308721) (lf 1080966173606936634) (lf 12819308721) (lf 12819308721)) (node (lf 15369789603) (lf 1130512371275055172) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7305793446681575456800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3539315) (lf 8191210153817619808312) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 100064014286888) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 126452293746778) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 7305703361494888349704) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187977) (lf 136348502573176) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795094032) (lf 9150485875051465343020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 738667311682322444) (lf 2007221) (lf 2007221))) (node (node (lf 87421711769747) (lf 12482986042) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136309) (lf 900819989488533558) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 1130525563267301412) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 6862963500321660567580) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1117002666804510792) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 5460866824533992112136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 855774096133701668) (lf 548869)) (node (lf 15235063971) (lf 774704906270769180) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1026930674659786824) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 6124949611188743929864) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900799099506311300) (lf 3416479) (lf 882806689014251576) (lf 900799099506311300)) (node (lf 89464347826477860678582308) (lf 1035930175722176552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13490512009) (lf 1035953265466703968) (lf 13490512009) (lf 13490512009)) (node (lf 16175177901) (lf 7231952413996934955016) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011216) (lf 954857685445673004) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 747674510937079820) (lf 7986798647) (lf 7986798647))) (node (node (lf 711654513434574986) (lf 117661166649416) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639157) (lf 954863185017077814) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 1103483074916057126) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244303) (lf 6493992586751244533782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3195211) (lf 7969786164642314584102) (lf 1204359)) (node (lf 99517413499043) (lf 837755298638151708) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 1080976069211586636) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 5903633718300100444168) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217805837) (lf 85771235835932) (lf 909834883848290372) (lf 42334217805837)) (node (lf 129205167022243) (lf 1026938369496236072) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 8855473108646722584676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 8781541966586139164680) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122309) (lf 14227767336) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638464533) (lf 1053936877919010860) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1130504671606538262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 6493947549655459119124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223348365) (lf 14362034262) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224218816401005428890) (lf 1053942376819408950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1130522265135022122) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 972859989864153110) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 7969876236634862157862) (lf 2483134469)) (node (lf 56628540153895) (lf 1053928083168247836) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670170696942895236) (lf 1053958869493825620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 8191075019440519381000) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253963) (lf 94567328858156) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 1053968763756265512) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130491476527284232) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177905) (lf 7231790286609372577804) (lf 16175177905) (lf 16175177905))) (node (node (lf 954862087519248516) (lf 11543511084) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499191) (lf 900818889976905780) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130512368456482842) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040505) (lf 7010501419716539875348) (lf 1040505) (lf 1040505))) (node (node (lf 6375612447) (lf 15435874400) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070832476190) (lf 102261024571450) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690018337) (lf 1130522266074546232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 882790196339834906) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3457383) (lf 8781478934883053535274) (lf 188423)) (node (lf 31339370061863) (lf 900818886352863272) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575462789254) (lf 1035945570495938646) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1630361895557480490) (lf 7453232278088559411208) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 126453166162010) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 819749696624312364) (lf 3154468903) (lf 3154468903)) (node (lf 13758963857) (lf 1130485979237498892) (lf 13758963857) (lf 13758963857)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 1053941277307781172) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 137999447556128) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 792714905257377812) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 16644030584) (lf 14966841503) (lf 14966841503)) (node (lf 12685025441) (lf 954873080621727816) (lf 12685025441) (lf 12685025441)) (node (lf 15772442787) (lf 1130525565549002822) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 999887085186564128) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 882795693897973796) (lf 155659)) (node (lf 12013887651) (lf 8412526031313100505116) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1053952272424058952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7305541231908302716936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 109960827576452) (lf 327691) (lf 8781541992974418231352) (lf 109960827576452)) (node (lf 32438747504683) (lf 109957605818408) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 125352782102624) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855504637150434525356) (lf 828737105206640648) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 10469769244) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 963864884297777196) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 1130500273425743892) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 7305703363693911605260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 117661435084876) (lf 1286173) (lf 1286173)) (node (lf 136351858475188) (lf 1035927976699183158) (lf 136351858475188) (lf 136351858475188)) (node (lf 1117012018962530504) (lf 1130512369261789222) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3440973) (lf 7010591501604692099110) (lf 1335435)) (node (lf 125906229502117) (lf 963856088607408156) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 963886876946251860) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 6789077433839769534472) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 94567060045864) (lf 8191327255104513048646) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 131948912263208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128656552321162) (lf 1053967665586847844) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507192090855) (lf 972852293282758664) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626131) (lf 15301640232) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 8634112148975479734316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834291348) (lf 1130514567211335702) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056429) (lf 7969687075554907602964) (lf 2056429) (lf 2056429))) (node (node (lf 121506840682637) (lf 128657222615126) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 900822188511789114) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1130504673351368752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 6789122479731647971354) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 891803992664358950) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 837764092583575592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 1026938369496268886) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139051561) (lf 6493992579054663139336) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385055) (lf 837769595577647158) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 1080992560946429992) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 1130500272620437512) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 131952938975276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 137999044902938) (lf 122609976631447) (lf 122609976631447)) (node (lf 991329) (lf 8191093040436098662420) (lf 991329) (lf 991329))) (node (node (lf 4228112407) (lf 1032288) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 102263037886522) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 738678306798600224) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3285391) (lf 828759095439196208) (lf 1237127)) (node (lf 57728185999399) (lf 900819985864507432) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 128649974775898) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 8781397851398063046664) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 9329164378) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 7822257251347178405932) (lf 7449468967) (lf 7449468967)) (node (lf 13691846800) (lf 1130494775330652172) (lf 13691846800) (lf 13691846800)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 12214550582) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 837769592289312822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130500274499485732) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 7305766418486741418004) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652048) (lf 954848888546983964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 104466222547104) (lf 963880279876485192) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731139018789) (lf 1130525565817438282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7969741127546529169444) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 8191327236412815376420) (lf 548883)) (node (lf 29139809902627) (lf 7896026204447548293148) (lf 29139809902627) (lf 29139809902627)) (node (lf 55530505183301) (lf 954875277631717452) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 6051198663690790535176) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 786443) (lf 8781650079365475319864) (lf 352267)) (node (lf 32438747488291) (lf 1080973869248479272) (lf 32438747488291) (lf 32438747488291)) (node (lf 50033081294923) (lf 126452293746784) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929871) (lf 855758702970912776) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8634040091381441675308) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1130525562193559572) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028512710705334) (lf 8781478918390379118604) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 117661971955796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 1053942375477149750) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 137999850209318) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326229) (lf 7969822184643240591382) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7969822193439333613606) (lf 1597603)) (node (lf 1026919682631049378) (lf 1053928081825939484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 1053958868151566420) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 5903651732698609958920) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 102258474024967) (lf 999910174930747466) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 128649974775848) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1117019159881777254) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085482) (lf 5682263784414951669772) (lf 16108085482) (lf 16108085482))) (node (node (lf 117108525670533) (lf 16643981352) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8855491092258906521644) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130491477735243802) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941693) (lf 6789122476433113088020) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939732) (lf 786522) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548445) (lf 8633995063081749282874) (lf 1548445) (lf 1548445)) (node (lf 105785658228184424664121374) (lf 1130514568956166192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 7969714100451206758426) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 972868785957175334) (lf 13221568645)) (node (lf 126455045701766) (lf 94564040146984) (lf 126455045701766) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 117656200626262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 8191093033839028895752) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 1053944576446644282) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 136347898544168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 6124994649384040972300) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 117659824472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 963869284760207412) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 1130496975696117792) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 15301853284) (lf 10805829783) (lf 10805829783)) (node (lf 12819341497) (lf 1035930177333149754) (lf 12819341497) (lf 12819341497)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8191102054232423186464) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134925950981) (lf 3424627) (lf 7969903263730184568880) (lf 40134925950981)) (node (lf 57727649128485) (lf 1026920777309929512) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 125352782102618) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224435015574619766954) (lf 8781415865796572561416) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187981) (lf 9329164384) (lf 1187981) (lf 1187981)) (node (lf 11215841098488869093392) (lf 837764097147093036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7305649320498383061004) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 128655075131446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1130511269615927332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 972858890352525332) (lf 3326217) (lf 3326217))) (node (node (lf 88521290514576) (lf 1026906483658653724) (lf 88521290514576) (lf 88521290514576)) (node (lf 4765294659) (lf 1026930672914923592) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 138003608305758) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277113) (lf 7969759141945038684196) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 765703203097755686) (lf 1204357)) (node (lf 55528894308389) (lf 8633895967397272535068) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 112156629221452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 1032203) (lf 891817186803892286) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 116554675683368) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 1117024657037197408) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 882780300735184904) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 12214255656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1035922479141044268) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 1130493676490096662) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775325369) (lf 6051207677487115059220) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 128657088397396) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8634112154473037873206) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1130507971483648042) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 7969849215037097885734) (lf 1409359877)) (node (lf 1026919682631049348) (lf 8855464061865049227292) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 8634112170965712289876) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 6125039683181291503624) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980775231620) (lf 126450682626059) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 1053967664244621352) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832738507) (lf 1130480481410842632) (lf 14832738507) (lf 14832738507)) (node (lf 62129856913457) (lf 6272559594774731063308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 1116987274044571692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1130500273828397082) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735103) (lf 6125057704176870785044) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302559) (lf 16107044954) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 1826974) (lf 1130534360165761072) (lf 1826974) (lf 1826974)) (node (lf 3211559) (lf 7231952423892539605018) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 7305703380186586021930) (lf 11074183301)) (node (lf 26940786663461) (lf 1080958476085461032) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044291) (lf 1080981565830070358) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 116557293273172) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 810742496966901804) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 137997836943368) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 6789095450437302304780) (lf 2007219) (lf 2007219))) (node (node (lf 819742003734659206) (lf 128654940913716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 1053941275965521972) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1130511269347491872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 6494019607249497178132) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 136355146301546) (lf 12819095707) (lf 12819095707)) (node (lf 12819308705) (lf 918844283602698312) (lf 12819308705) (lf 12819308705)) (node (lf 15772475619) (lf 1130514570298343492) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 882793494874718240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 855785091249979448) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 900822184887795752) (lf 31339370061833) (lf 31339370061833)) (node (lf 57730333745161) (lf 1080992560946430042) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 7969786148149640167432) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 136348771008632) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 900814491930394668) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 1130525561656688652) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 6494001588452941152268) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 12483035194) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 918834385984782390) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498068) (lf 137999715991588) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260685) (lf 8191048005539336503318) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 109959619280968) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 5534653800828964536328) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p43744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3e0a7807b11971e64458c8830ed908fe4428790818f1cb406388b1047e0e1c1ea423f91620f746df80c7047e232c39682371b02097c6cc835507a922c611f88cb1b9a22c411b8d8104f637ea458cdcd047e232c39986ed0db20cfc1a0805f047208046cc826704da338488b8dbe818f031c4589182918f015404240c7918e031c39586eb0dc2036c0f381e303be07646fc8d351aa2042c8b48df322222c3a8c3c165010e121c2ad4b0f9bd6159429c8b0ea30b222443a51838e561bac37081e703c6077c6fc8d351aa216546f991111bd6159429c8b1aa3031cb4395917d813e0ab28bbc4c3095d4566082810b22b145ae05084b2a29f1e840ff8a558492292e3b287c491631cac37586e103ce078c0ef8df91aa216c42d585951be644442b28b10847f1cac37586e114c6295c8be823f03ce077c6fc8d510b62165452a8df322221592457c051010908fe8a7872d116622bc46587330dda1b644588dcd047e0fcc8b5818d003e00cc08782391a320d046c08327149545ae399873122ee06e28a7c8b30e5a293c52b89e90312453a458c72b14ba1cb452788b315be36b414c88ad1162031c1ef83dd1ad245ac6df517d8e5a293c45988af14ae1ccc39881e3165a35440b7823f13d206e40db810d22fa0fcc8bfc35702bd45f60f1917781ea03828bac7c501aa1d943c54b2d8e5a45d256fc72d0e560ab211fca5714c629642d580cda1ba37e2063c72d019a033c0df80c71aa2072469a823f22fa0f543ed834706ca1d546cc87bd049245dc0fc8dad11660aa211fd17b1ad2031c6a881c91a6a0f7c6e6806f037e232c596917f047e057c1b28d9904c209b46c08ce100be455a11fc7330dda1b6456f8341046f08dc010823e95bf1ccc39686ed0db22b7a8bfc1c91a6a1ccc39686ed0db2007c019810d04722b7e6c08343043e2b7c0b88ada818f45ec6b481bf018e03044658b2d0e5a02740c4818d0332063c0cd801f0066041468c8d03008a02a43bd877d0eb21d743ee879322fa08e46c0821f0251123e247808aa2fb45ec6b480cf01820f8417b8dbea2f706fc39681c10386354469a9179813a45d28bbc0cf019a2c560ff82489197232c6fa8b14a2eb04540c6517385ee45c606a916f8fb645b64418782a2d703bc17b87db0eaa1e0c06a91630b7e37e28b4cd511ad2459c8b180950e661cc42ca8a0302ee06e40db87ab00b202ec3b084b5105212941fc84cf1bc5459e0c7819103263464681916580b202da8b1c72b09be136c8b0cdeb222237ca6fac72d01be0f52530ca610e8e298a58ac8cb167237d4670891b162a37341ee8dbf04d209d46cc914b95fe36026facafd01092ce63968b3381b60f5258ac27904da36046cc8b0380e22bfe1008254811701b404548cb8e5e1ba436c8b15119633840368afd0116123c2ff48cb91961b8436c8dfb0e460d546cc827112352bf639786e90db2015402b860491972c5439786e90db217fc4658afd09161d1c57f4afd9bf6195c48d48cb8dd21b6439786010bfe018c6fd86e111962bf453090d90c86338459982850c520d546e648cb91962c8c3958b390862109c5814b158e5e1ba437086d91bea2c548a586010bfe1c846fd806315fa11fc8afd0d919c1457601180370469456e02b90d8a2b345546a8514b8e5e1cac37486e10db217fc3908431084e2ce459188cb16072c0c258849f1be52c566fa8b1506ae452a8abc0f901094556396914d813a063258ad14d1bea1bac37486e11a6a37ec3148b150abe454e0f385be962b2c5429a8df922a3079c2e14b15962a190452a514f82de35428a6cdf506aa452e6e6871d1bf5452637486e10c51451e37d842f0b3e149a89cd1390ff14516105820d0de9221e37b85890e411f9e44387e6a2831bf48a051438e0a114429d514186220d0289fc70f0dee0e2c392513da1ee00e289dc05b04711fc644487f0a27322243f2513789f6143a43bc8770da920d6440883490931bdc391476b8ed621242cb5135906644ce4448848a2631bdc390512f8daa212c4408876907b222441e4b2d964a1d2c59647e991021fa2896c30501c144ae27e8598a2531ba436d90cea24f0edc39d51258df217fc39a8526a24713e42865121803e00d4221511f840a080c884511da212446e04f8203055544662aa854d023d445e03680fb0109445639c81f703b20faa889c4050959444605084050965443e09e80330475443617c910b8f7a220c3ed43a78e5a0ebc1d351098e5a0e9a883c0db0b7d44160f291038aaa16f2400c883100144061da873aa1ff01cc231871108c143f640f90fb90de1e7a87cc3ad06260cfa87bc205040e1bd287ac07308c143ce38685ba9eeb0cec09e4f7380da040424880869e433dd479085371ee543c60ed85bc8e4f1c2c39350ef81f243b60eb81f6a1d703e4874c06d0109439e086813e8e531bdc394456380da03ec04444ad814212b22aec5630dca1572872ccd90b2a3372871c1db03ed43862af855d0e22437a86bc0a107fe435a86fc07309020ff423150dd83b616fa86dc06d090e118a86cc06d01fa123404350d7897a12b286ac48708c1434e119822b007143462d183bd0e751b7637586dd219f0edc866c5a30e75216e443885aa197127c2ce50c98c464302863c11d030d431637786e504aa18b2861c5010a0600e2860c20904b942fe2d484fd0b2d) (q (ReplayFast.packedGroup 6 0xc040f381df04aa37e46a88037096637cc2ca8aaf0e922ac2027c0c705660a648c48d81058a36b40fe91b307ba37348d3834706ca34d403383e11ad245ec8e0814f0f321d543dc82230f361d643ab80970136471c8e5804f0082457c6f151cb8e56089400d85eb07ea12c46f983f907f6378c6f591c989021112111c03b00b2088c1938d18a38f07f404b84cf0986378c6f9804f07f2006a8e2c60908b5470e0c781eca3830414085918d1aa146fe0288088a34f46248d983dd1b9a01c46c08299234e09e44578ce0a36746246c08299234e36648d98263237d46ce8c48d811b3207ec03480c705661cb48d980c1019e06fc8bd8d6907c236fc8d883d4a367366414c809b234e46cc6df91c123860f748d051c3818e0a641628dad05ce025c03481e703c637e469a916301aa1e1c3ae87c1162a0d341ee8dcca3830a648d98dbf07c235a48d380eb237f338402890e8a36746246cc82990136469c06382b30e661cbc396872b05e60b5c1588029006646346a880952366464c0778d69237b076407051b38e5a1cac14c809b056200a48d3916301c2079c6fc519385c201a48b951898532469c06382b3058e0b3402d8dad1b7e025c16f919301be06fc0f381e303b237e469a8d6922c6019c07791b31b3245cc1349188a367464c0df8299018e0b1c6d68097059a36fc16f81e71bf2458c0f18d3500ce07646b480ef01aa1e1c3ae879d03be354408580df0402468e12a8347029d464e14c80c7059a36fc1638dad05be025c15987330e5a464c0c7919d1aa2468c8de83d506aa0d941f98d352366019c0e48ce101da03328dec299018e0b346df91b319c203b41638dad1b3207fc03491a32326063c8ce8d5100b6469c04d80b905be025c15982f70fb61d5426784c30ea61f346f18df30536010c1fc816b003522c645887bc819b03348b951a38532031c1668dbf00b6469c8de8d9904d2468a8dec299018e0b346df8071040209541aa8dcd04fe46cc67051bb8392053a8c9c299232635a404d91a723730f7c8d051b7833646728dac03f00f546ce14c805b00da46ca8d8c347236146ce8d38084a3630bdc8858248a35b220c3de519383d60a6406382cd1b7e0b1c6d6805b234e1ccc1f99193234743a46704299853203748d842999a06031c8d583e11ad2039c04987330e6246b46d691a32362037c0f381e303be37e469a8d510372064c085806722c645ec395918301aa0b9c6cc8255068e053c3cc879b0eaa1d643d887a703de05dc0ba85ab0532291a8d8c0c723560f846b48d03056646c40c78193233a35428d8c0e722f6024c0f687b30eb21dec054803b007a445c67051a3a34e00a40708d03018e46ac1f08d69006646346a88193235a36b4399872f05b608046cc82e700d200dc073917b01261cac0f381e3096637e469a8df322c6042c2ca91a2a35f22143d351ad818e46ac396872b05860ac40108033041236648c68d81018e46ac1f087330dda1b641ee8dcd067e09846818d690e661cc46a881b9032627ac193813d1a3146ae399872f23531cb439582d905ba0a3e04f828ea34f031c399872f0e5a1cac06b82ff01ee0b643b0c2dd051f080c15840c7a30236b4063828f07c236fc15b8d0301e646046d6828f07c236fc06382b71a06026c15a8d8100b602dc0cd8d51031e1d82066d16301991d8606391811b5a0a3c1f08dbf056e340c04d82b51b02016c05b80bb0ec2130c6f985950199469644188188ec336fc15b8d030ec2130c6f951a382ee456606a87a7105322143c247619b7e0adc68181a71a32042404b9158801b05dc3d387ab0eb21d843c2882901aa00342525159896a43742678df91bc6458c0e691a2851f031c8c08dad012e35a48bd915901b603740f381e303be37e469a8d5122c6459c085828f01ce03ac6818ce100a202ec25a84c3099e37cc6f1859523470fe40bb84a5233f1eac4378828851f042c03380970e5a1cac8c180d5051e0a445ed817517961e942d58755232b1ec40f751838216019c8ca51599ad2460c3999159233e0fca52aca550f1545668c08dad230646648ac83651b320b9c0ff8069068e35a48bd8dcd0e66468c07183f303da03ec3d88ce10eaa09b43de8248a34746046d680c7114a460c8d0d19101c1229639987310e5a1cac04d809d037222ac14a88a4a2b3460c8cc83471ad245ec8c887331a6a019c1f99159029e1e643aa87b1233e07b407180e701d6340c670809b00a2022418384e50175467e0c7919d1aa2459c0c980f51a054676396919b813a06228b3d1670326026c68151998e5a0f528c8c6ed0dc201bc03883731be9460e8c08dad23060094013806d01b2037c8aa8ce107be35441ee8d6922ce464c6df518387be460c1ee8dbea30746046d680c7056a360415b8d0300b6026c16f872d1ad245ec8c88ce12326063c05b80db167206241a3835706aa354469a8d99021607fc8c1519380ca03bc8bd82df012e464c0f381e303be37e469a8d5122c6465e08580d5232b1e0c3c287870eaa1d643ae87b10f4e1e740f781770b5205428c9c2df012e1cb41ea83551b3207fc227519180b6463e0788084a31b077c8aa518b821a057a227c26901de45ec03481ed0f621ed43aa875d0f061ef43b880d50496020c03d8609089e010c6f590df1bc546260428ce0a30701a4134814f049245a63cf886f0f85) (ReplayFast.packedGroup 6 0x1e1c3ae87c1049e0d1c1ea5223910a1f3a910c051243f121c04351e7a3ce1f0290ec06923f92cd634a8c7c965f364466c91fd01da4432557c72b165e2cd434a8aaea43707040c9921981aa02ac90bc78311061de290ac09b00a202da909c72d0e562f5c34a8bd2a42301bc043920f8e661cc402880530375483626e84e11bc91d9e41180d50ece1e32905c75d24131e1c06a520781aa1e0c3c387550eba1db440e91d9a3b201fa902c87f103948060f18b2d0e5a0f541a382fd0fb61d543c187bd01aa093c900520380d201ac6c7520182e234ea8ffc1f9056147f60ff824aa2ef026c3959176a3f70fec29c845aa3f345548fbc033056147d68db8d58967b1cac26e84e1166f36dc8888db4966319841fd859509552cb604e8b2c955f1cac5988b370d3e2cf23acc097056e03a40054223a222379a006c00d23564604038804f0e661cb437686d904461d646cd8cf11b3a0b9404980e9233e07641ea834706ca348c8f991f523ca47448aa919d03322abc00f803306820aec11a8d6ca3cb019c8f251f589c643746d451f3820a042c8c68d3c8eb3013c00682230e661d641f9517b9a8e44446a448c9821647923acc759009e0bac04b800d044646ac038872d03b20f541a38365119233d4673917b056a33b410091f2918f03e446351f38e5e1ba436c90dd19fe138c0e891e1197e015486c85ff0471478603380ed04fe03543c187870eaa1d743b6879d231301ec001814ea2f704048bd88b301c145ee1408d0085f70bec06a4a5f9a4e01c48f0827301f2231c68f48c9856e01c452f918904fe040415b872b01c2007405088c90cc245ea8c4c2b72312474e08080e0a3131cac05088c90cc2371252fc72f0e56297453186950d92297a557c7330dda1b648aa919d0332007c019818f03ea0d040428235155e332413f891a955f03a40238aaf01520bdc3bd88850fb91d6602782eb012e003411191ab00e21ccc39686ed0db233cc8cf81d907aa0d1c1b28d2521ba36ec8c484e305721d646b78d3f040245548ce8199003e474a8f8c5310b7546266928daf05d6025c39986ed0db236ec27187591a7e45548ce8199003e00cc0fa8341010a08d46678d6f04f2246a3acc1d100ce042c53c879d0eb21d740ca87871a1e035407180e5199e457e029808494f30744535c067029d1d663cd879d0eb21d743d3878702ee03542ca80e31b6e1da605080e0844746ac8c080710e661cc4396872b06aa0f7c59c83d504aa03740df81e703be008401b81f9040206e425982230ed2356469f8cf31ade366c6dd8db70326165415c8a028ed3019c535876922be0ad415b8cec8ed3019c6bd91890ed129ae3998731037233c46b68d3d1aae36946d482bb03261654501422383c603748c08a6b1a450036038800d0402088c3998a7923df07641f951eda3d203528f2d1e501a947ae43f879ca3d31e748f3c87f0f0d47963c490fb029d372e6e58cd10502337a53cca790136478e03880e09b9709fc1418dca85f71e2c17d87658eca1f8a8f0cd2704fe330a8efd0dd23bb476c6a681d11a35476e0e481cd1a614766003845480170b9439582f722e61f6c005806700d61d546918d2d0f9a444414e91d78cc234ba8eac095012e34f28e9c3410469003604d80710e5a00341ea835514f203828e8cd3d0392348a8e7c09b034e45928e6c8830f31472e02891c0a32f019c8cb51c180e202128d3c067008203ac8b6c07b151703548b6876c801b0034545519f8e660fca55fc53902ad2a2e0ec873307e60a66038822386aa0952006c7330e5e026c06382d7009e1cac0108033006e463414c8abf01b606fc0f381d9017602dc25984b5031e00340f18222801b00cc8c681f900421ccc39780c705ae01c404b82eb1516019c00691891a7e36ec6db810b09c6165433084a9233e05da3d5c86f0f55462613a82b522be45ee0428cd8a2bf0bac04b872b09ba1984590829d0f9e1d643c280d501de34dc2ca8d64801b35bc69c8d531afa35ec08580ef00192afe038872d07aa0d5453c8085155e35bc6b8827f19912abe5578ccf04f236ba557c27504e63342545c7330e5e031c16b872d14d60f541aa83651a4e34941398d1e94d700cc8c680370e56079c0f184b31a4a347c68d8d2f1a620ad433085951641088e1118d2285330084399872f0136031c16b8071009e1bb436c829906aa094c19f87fb14d623146b68d9d14f202dc1f981a71a1a0c9c48e4a798e6603cc1f94a6b8ff600dc010809b0e5e1cac37486d9158e2b44535869b159e03dc05d84e5099e02242318a950c0a296c1108abe94b735dc66484711af12316396829515161a7c54347fb8e562974531869f14b50a66019918d006e0084399872f0136031c16b82410e5a1cac1df8b3907aa02ec05b81bf03ce078c0ec84b5031e12cc1f98379053234946918d1d1a62347c68d8d2f05ca025c07784e30b2a0ad4462917285331ccc39782d70e56019c11187690cc20a6453c476985d6025c6db8d7b1ac637bc15a80ef09c645ca14cc72d0e56198452e8a89155a2b44187870306a21fcc3b487fb072e16546be82b51b75088e6ab8d9b1a7a36a46d280ef05ca0254085800d89c6165400640c78e5a1cac111404f8e661cbc396872b018e0a6404d91892366013c16b822384120ac2027d1b300e20a6404d80c70e5a1cac8d3804f07aa))) (q (ReplayFast.packedGroup 6 0x297c45682731647362412f82691ae22c64668427384ce09cc13f8d6b19962c6602a926094c3439466248b39b92099c6ca48ada30247bc37086ed0e5a0f541ab8a5f06e62cb48ea917f0e660bcc1f991910e56298c5278a57116622b435d86b701c2182435e80e303ea48044f485bf0b6605bc6a645b582e216d46a64a5f8e5a47bc1ea83570e560d9435d873305e60fcc36c86e10dd6188c39190dd0aca298452f925116322c6c29c8de90502370a58cd0dd24a21bac37085650db21c8c3a38b230b622c628f7c35705e61ccc8f752519b920a046fb517f85be0b846c14abf80ce36a46d191f303a22afa557c067199a36ac6d1847701050d5e1ab891b22fe494455783552492332c929c2831b2d49260299260955f0d5c17991f9123645fc92883df232648e48c091d50e561cb46fa83d503ce1adc35e8aaf1a42360c9248d9500ce0b7c17d924d89be136c9264aaf84aa00841009261155e337c13a8d7ea4a30f7c39987310e5a06dc928807106aa2ce41ea825501ba008405b893f120149463998731036e355469d8d0b032224028c9c72d24a545fe39681df231a0f54019801f06aa0e1c9308ccb046a459613a8d6aa21b03c490a4d77821e4632557c2770506332c66482010ff5251606d80dd22c924fe49f894519ca06446744945832e064c683493f9a1234dc0ca8cea86af0d5c930801f231a246c12f872d127e251402a920f1a7205bc4804a5d80de078c8bf4357a3020d5c1ef923b1aee2abc52e4d77999a09a448d4a5d85c201a439586bb0d6e182435e910d23f91fee19d823486af1d540df87fb00da0d5c8aa801f22ae1d543fd8357037e4554087801f013a1cb40c4806d0e661cc452e435780da06fc1ab801f07be45fc91c435780da43ac91c83571672021252ed18f03791fee39587fb14ba2abe13491928ff71d540df804f05c2090403491810dd21b84395872d07be2abc3308d7724724554019801f07aa0e1c11a92650ff548e691c8d1b038234726bbc755037e1cb49284aaf837e355c0e081c31a7a2cb469147fb8ff6298c30486310d2a4444597475585e61d52354c0690f121f0c06a86a904a122fe14e87cd81aa20a43e7475d91061f323aac04f23f201a4172800d0dd21b8445f80ef0eba49dc557809901aa1e0c3aa877924f218c493e803b00a2015402b91ab230248d43fd825f19da35dc25b80aca46b498c91a8cf0a4fb1d74930c06d24c149e60369261090e008c036800d0dd21b843148462955f1d744478aaf23f149061358df0955f003437086e90c6201b4027872f0e5603f4042801d0046014402a91ab0d92490c55784b3248149de27184e1111e454c6f3488f80da03f4243808c8ebb22fc02791f90eba223c26e84e124b1223e02791f9117e1d74077888f199a025c462919384d6337a447c72d0e56027c15682b1056646ac163803324ca46348c9809519891d76134872b111e1d7449c86a51265497e3958da52222368a3aec26901de01a4172872b01aa1e0c3c387550eba1db43e0807b127224cc002869f0495231603482e501aa1e1c3ae87c10f061d543ed872b23fa464c30488c524ed22fe8fc8069009e0b94006872b0dd21b8492f83df2476331c13492791ac644443188d6109c2184c45f8ac7159a49ec34a8d57118a0be293cc06905ca026426e80d50f061e1c3aa875d0fb61f0493c8d5724f7027c396872b055a0acc8c9527980d20b94395866123fa49de56892758d360bf2939c72b095e48f425a9271807a02aa937c069162a093c3098da2a4db21fc3e0526b829e348a934c0ed01d232fa920d2411af5499e37486e10c521fea932c25f04d23322931c2bb056e35b292fc3df00da497c930c0fd0109497e3998731003e014402a8053231a46ac67581b91aa6342469b81950576097c4f4525d8f6a496e43f8770a4b31cac66c911119ad46d60348269236947e639691f924a7078c928c35707a947e600680912492348492881c324b10246396872b0122025404b8d3b1b06077c8fc524981c603b4665806d24914946928800d1a42019c027924f05ca03543c187870eaa1d743d8879d24a6360c92b925987be355292bd23f00ce1cac0a8853103e216ec6ca85390b5216bc6c78c81222249563308d90a4a71cb4395809f055a0ac48d580210052080c6b58275231e332a928c00d1a42019c027924f05ca1cb439592531b06027c15682b124660acc0198d55231a03bc0e18d3b012a494417c5253801a3484033804f249e0b9404b83df1aaa03bc0e180d50f061d543ed82fd24a31afc6cb524f8e561374270924d9b2244446c7524b80ce03548f48156a49303b40748ccb115e33ba91fc105021648fa923c5310a72170c6ca524591121fe2921c60f0c2637a2920c2b3056a46046d2523fa31a34ea91ec72b0142444425784c319f548ee07780ed198d48e60e181c91a6d48de29a8c52a46b0ad46764ba58e562e9c5d2869b173d48ce39686ed0dc207641ef837307a948c66c886131bc945c6442877a85f345c417c522f868e2c52916c72b1a76352430991111a8d461636a918510b148ae39e8c80a45303dc913c05b016d488604c922100d2078c8818da9039a489c8b9522180de038c07680e9199a4884678522783c6440c6d481cd013201a459682b3244a035407180ed01d233346789215090e4842912c0690e5a) (q (ReplayFast.packedGroup 6 0x4be60ea872b0e864bde3ff8d6894e74b940648b2d03be1bb4370824106ee29ca977c0c9165a077c37686e104820ddc0ea81e1037e0374032872d21ca35746eb80eb00f61db43b88773110621fc43787990f6a4bcc0a78155172a04142d792eea5eb358c8888d60a5e71edc3cf81bf01ba0194396814f02aa04142d492ef8316063c0f752e583aa098c13892e925ca4bbc6bf52f18e860f22977d2b11b554bb606a83c90f1221bc40352eb9aae4ac46a952e981d6359a972c0c902d21ff40ea81e1037e0194350886f0f3e1edc6b392df837e0374032872d029e07b408292de8193077c972834f01924b9e1388dd8a5cb07540ef873307de2cb496c8ce7007a078469892dd03be34a417681d51a3a03ac0df806525c603543c288850eae1e0c44187b10eda1de40b487fd01ba1cb403d8243093a470c0c5449d965a075468e80dd0e5600d4082810f0966006c6828d2f093a065c05552d9965a078469892dd03be34a417681d51a3a03ac0df806525c603543c188830f621db45918d05007e01ec1318d1f25b24a5a971c0970126348c970d2c319cd4b7639584db09be34bc8888d2c819307540ef80dd00ca1cac396834f21ca3574075807b0eda1dbc44188850f061e643bd92dd01920b841738db11b3e2b7c96182b1056633dc01980a925bf063c0c552dd83be07546ae80eb03c2375c0df80650e564b74688810702a214e46e891111ba6026426d80d4a5bb077c0ea8d5d01d607846eb81bf01ba01943968b23021e33dc0c58093031e035426d84df24e6374a96dcdb1069e349296cc18f03aa2cb40df81ed1a394b5e0df81ed1aa51a8617381ff012e1cac3c487c301aa094430486a10d76458c6fc52d58e5a4942969d1eb0f5120a600d80d510521d5a968c78b05361f5642a87d4851f1cac3968d6f051e366a966d2cd1aa14ac610192b0a59f01bc0f2854702c14b361c98daca59712cc6db481390fe204a964c20305b14b1e0868a5ca58b1e3422c88239016208a961c09b0e561cb416282aca42f485c06a52c1840608d295fc78501a94af607580e51aaa473c67752bb8212041c69d8b2d1a414ae66cd83931b614ade04f80c6a56b109c86952b3831e064c94b8cf4a5631cac396809f05860aba92ed25d03d90a661008298a55f0e4c0ba52ab80ca039495552ad81d603946ac8d53252e33aa955c0a900fa4aa692d877ca54f042c0a752a587260a6a951c4fd0b521662950c5a9191d4a7e04b829aa53b455408781bca523027439987310e5a007c02f805b031606340ea81bc93bf1ccc397872b0e5a0ac416d47fd83121ff44ef528780ca03ac0e181ed029e2d968f587b493bf1b8436c872b13c21d1c4ef495f83124a1c39992911a7e2d944af8cc504fe09a46a08d3b06aa0fba4afc95f2492341a5b2c95f1a0e2d94662929b80da014c8ab4b65a52234fc5b29286a523257c6839291250701b49415291a50e331494883dd25354a460c486ed0dc21cac9488371071647ba948d287252206249438359253735041428d4ea5331f5442a8780a52f026c07a82cd244d4a561f08d3ea52334ec1388d4e92bf06244af87fd87161ff28f7d26313c1257e0c4812123de4a1c36c86e10e5635044af838113bf1c8c4ef495f8e56257a8f7c7330db21bb41c383408ec71f5400d88550ec5466669887431a691f2e3f588730f9532b669282831a6531768f78cba96b706f40c543978dc21bac2af872b1a4235546ca8d930a6a171c62e4189872e2d6c0c44b658506353a5adc72b12ee0f0c4f0498181b6037c8af47ff8d8a1ada3a2c2751a710e5e396872b13010626395872d13021cac4bb83970e661b64376872d03121ffc6a18dc107da02740ea8745031a043c1a0488b83b20f523ffcdf52332077c0f18d411a360d3457f8d3a83131cb40c483d50312077c0f392911a9906263ff83971a862d6c6d883e916ca0274396818d111606225b2c1e12522375a445c7330e6200cc00f810f111608d25adc09d0e661cbc395872d05e60fbc0ea818d236e00cc00f823505620b62445c2cd03791ffe1c687fda5261cac93147f9a3f236121cbd2870e661b643768397067e0d0c3fc8d7707ba34e469f82771a9d1fe637687330db20d0c943872d1a8635cc04e810f0316455409a80df01b6021466987f584fa37621cbc3970e8b4a1c395837b12bd0e5e9498703061e4a1c36c86e90e5e1cac3a38745072e1fe43fe888911021f943fa832906a2087c132825f0ffe180465647ff8db21b843918dd907ba36f23a2d2930e060c3c94386e90dc21cac1cb87fd0ffe220440687f511160d44120824716b62d943a286910c512d6e3958b5b0b562d7a949c72b13c14a4639589e1137a16ac4e452878e564a1c568528f8f160352946cd43165a34a2945c3e123554a266938b2d1a814a1e3a58ab6a50b0c2c195528381f6457a940c4b31ba549fe1588d9ea4fb01a4395872d162a09248ff8d3ca4f30bf435e86b0a4ef0c2c19452679ba613746ed4adf813a2b7a931c74713bd49460ef83d4a40311f4021807ea3df1d3c64e51cf83aa46da596c1dd16592c8e04e872d1645439604e872d007a00fc67b8d111647043c0cf818a94bf03cc8e748ad899e02ea3c8c791110a1dba139c2f3115a013c006827324cd0d5e69e86611a9109ce17988ad001a09cc17988ad001a0d5c59148ad86ae) (ReplayFast.packedGroup 6 0x43940a782e923d90a46684825d019612740ef81bf01be0374032872b0e5a0a440c58033006a0414259814f0f3e21bc3c4881f01aa0ba417582571ba6376c304862323f63742684c1d500ea03ac91d80e525ae3562148c1d500ea0a4497781df05224bdc0c7825d019612740b487fd03aa06fc03280d50f061e1c3c48d09110621fc43793130f621e7440382b7052a05546ac8db103de16bc1e552f785d20b7c6d8429183be06fc032872b05224b5c68480d505d20bac96fc7ff1bb53426065849d03aa06fc03287830f0e220c43f87b10f3a053c08392df19d62c8c68452d782d21ff40ea872b01d633ac8bb92f71ac50a460c781690ffa07540ef81bf00ca1ccc39880a301ca06f498982b305220ae406a878311061ec496b83ed04024a443fd531381ca0974065849d03be06fc06f806501524aac3be877b08d621fc442879d0f0a055406a85310a720ba41758dd11bb6188c233425da56e032c24e81d503c2077c0df80651bae35946d480eb012e0ba412e80d5261b1e0c3c3888310fe1ec43ce92de84bb4adc0f08da9012e0374395872d262237bc88884b31bce00d41ff84e1031637846fc818f008611c48bb86b719fe1b1495582b71b75032e24e80c903aa07840ef81bf01be0374032872b068e032c6ca8dd71aca4adc0758da9012e0ba49788d7d008207f498691a700f61db444188190ea64c446f791110966379c01b83f507fe097400d8de10c12052c2388456a6231cac26c84dd1bce37e4987c6230d754c3606581e1068e03246ca92f11afa09f46fb530b8cc237ba065c0c903aa077c0df80dd00ca1cac39680cb257a362c6aa87f525f247646c18adf05620acc01980370406062c2598d6b031e364404c9305110a1dec0548cef25863614171930984ea45ca982c7b303d9476606492f90fea077c6c592bd02d21ff40df80650e56025c17480d50f061e1c441887f0eda20748ec8d910cc2366435b8d9700f60a0c97fc6c51b094be601e803f19de2c8c685524d80ca010c23e807ca3b303243fa849d01ba019439591110966363c1fa83ff0a72114c2388d8c8feb1cac92640cb81ba1cac39692b70fea032c26d84e309be458c92f86bb0d6e188c6f28de9095e12cc91e84bd0d8a00d401e8ddd1b6a062c23e82b7031e4aaa3fac1d503be01948ec881911061db4982804125f2357407587f500f54be6982804123b22064441876d256e075403292ff1aae03ac97c807aa60f0bc46d652ffa60a476440e887f0f0e05a43fe81d5037e019403a872b012e0ba406a80eb2476356497f92f78cc24bda982d1d9103a21fc3c3834703aa077c0df806525e24c0c6b98d53012e0ba407580d4a603367c1a58d9ca3b30d1c24e80df23b24c0457f8a5b81ba019403a872b1af644442598d7907ea0ffc29c8a5b08a54c0e95b92f11ad94c068ec92fea38b037c06e872b1ba644442598dd1006e0fd429c91c504b94bfe95b8347093a07540ef81bf01be03743958255006e12cc6b18dd31b4a025c17491a704fa37c297ec5391789476695b8347093a05a43fe81d503be06fc04c91d90cc2367c6ab82f125e24bee6b691a725f309f46d552f181be2bfa8ecc347093a037c03291d925e24be430491fb2296188c57f8d78a2970d1c06f914aa5f3037c395825d0d7608046c052f181324adc24e81d503be06fc39592f90d76026495b80650c1247ec3118dd11ac24bc46d152f99bb635a46d692f185d2469a8ecc0df00ca095412d82010c1247ec6bf8d8104fa37ea6bfc6231af209f46f44cad84ea0a0c6bf449d819205a43fe81d503c2077c59681bf00ca348468e8d291a624adc07592dd1a46025c17480d50f061e1c441887f0eda2074656834725e234bc3308d35093a4762978c0df01ba01943959111096634b401b83f507fe0974695860925c711c422a4cad965a078469892dd03be34a40648d21256e348c17481d51a3a03ac0df8065012e03543c4886f100e1e1c43f881d0f06220c3b68cad23b24bc469a52d98c12095a8ecc0650e561aec31186091a5a34cc23b91d8995b2cb46568b2d03c234c496e81df1a52032469092b71a460ba40ea8d1d01d606fc032809701aa1e2443788070e561a848ffc7ff1a691a860df92f0893b2cb40648d2101be2bfc68f827d1a6503260b487fd03aa07840ef8b2d037e037403286ed0dc21cac396824106ee03243508d1d1a5234c407582ed25ba4be497192d901aa339c3c187850f0e00f4441888510fe1de43ab87c123fe098c68f92b11a4607fc24e8251031618240c786bb015234d414a874316f147fe06e872b0e5a2c5412491ff1a454be60ef81d514e71ccc1f746a183aa01d453986a125df03ac91d8d588d4329cc06481690ffa07540f081bf00ca4bbc13482631ab20a3c350886f0f3e1edc96f52ef819206fc97782ed161d4bce06e872b0e5a2c5412492e5a3fe355a587c065231221543e28249002a00145874a73819207840df80dd00ca1cac39692e525de0bb49798a73231221543e28b15049247fc6d4518980ca1dd43d09188a5e74b9497782ed019207540df806501d603946758b23258634246ab8107162a45a40a74a73a5ca4bbc17680c9037e01943958a7310de1e243e18249049e004430480d50d7629f6271916294e74b9497780c9165a077c37686e104820ddc53992f325f229f28f3d1e7049d)))) (q (q (ReplayFast.packedGroup 6 0x1fd437686e106ee032469d8095037e0374032872b0e5a0ac4156803704060acc2598d6b1b2216545ca834b1b120fa46c280ed2611024606481bf01ba019439987310e561cb40f580eb0d2e079c0658d3b1b2a1fd412683dd1b120a446cc80911b060ac496192b1006e33bc0dc8d6b0966064c13c8d910b2a27ca048c09105d603543c18787110621fc3d8879d24ad0a4639587fe849b1a5c0f380cb1b2a48fc07581eb037e019437486e10e5636148cf91f90d76365c31682830486020c03d924d08d611fc01d803d007e36346c98cef1a16133c1fe85230885090e3b68771110621fc3cc87b502a20a440f840cb83ce03ac06481bf01ba019439580cb049a371c67a87b50f6e21fc437875b0ee21e743e087890fc2113c03d8269048a090c69f8dbb012a042c06a801b09b60fd4965444f81d606fc0328001000600f40a8844f04d209146dd80d50a72136c91e8db6889f14c407580df00ca020c235844f051e36ec17391fd0a7218242338db4889f00f40028001007603ac0df80650e560b8495e82fd01aa092c0c786bd0d3a1adc2274cf5849a03ac0df806503da063c67a87990f3e220c437876d0fb61e243e1918300f600ec0008005007a010c95992bd837e036c06e872b05c20bdc17e80d504960acc35e869d016e1adc68152b381b60374679930d1b65460e1348d0784e236f267ac1bf01d607c412681e70192019467a82691a7e36ec08581510b5216bc4e14cf5837e03ac0f6818f03e2371c39981eb049a0fcc0f380c901b603740328d070216064c67a81510fbe0a4443f8cff1afa1dc402d80b900f6010c2678de09a0f34e46a6829102a204140838d071eeb017c7ba4dc78e5a093407580c9037e0374032872b04c62e4c3b68771110621fc3cc87b50fbe07c40f68cf51a7e0b8417b82b3056a0ab469e4cf5831e079c0df810b0322064c0a882911b7633fc68b82e105ee0acc4a242918b5216bc558424d81960d340f380eb019206fc06f806507ba35046e48095021609346b8804103f62e4c3b688830ea61e6400d815107ea14c429c85351b86371c2428460849b03246a0809501d606fc06e806525624acc6ce81ed23060b9c3db80d510de136c26f877f24e63712065c0eb019206fc95d80cb049a34fc69c92b11a7a0b9c587826d07ba3502065c1bf257603ac032809502164a9c94387990f3e063c0c9888310de1db43c487c317260a441ee80ca97270194131804100f5032e07581bf019633b467a92b104da33c41738b0e81974a5c065826d1ae11a5e07580c9037e019495e931725761a5c6a18db102164a9c9438799031e064c441927119ee1db403e9297008235ca34bc1bf257a4c5c07581eb01ba0194399872b0e5a0bb4587826304e21a5c1568b9302164a9c943879d031e064c43f880507de0f141c98cf1252e35b25c9c0c91a9d1a5e98b81bf257a03ac1768b0f04c64aec0a486ed0dc20ddc06486e90e561a5c3fe8d3f1a724ac469e83010d6e35441ab8661222248b43188ba30d2a2e8234bc1bf01d60bb4587826303d60194399872b012a042c95392870f3e1e74437887f0f1220141f7830101aa0f1435b839302de12745c8869717254c5e95e81eb029203240f480eb037e019469d8d8b02164a9c98b92870f3a33bc0c7819110fe342c4028945263a360c174931587260f1295ec1eb029203240f480eb00ca4af469d8d8b262e33bc98c818f262a29ca98ec2b300ca4b0c1638d851ad60b8c13a804105ee01ec98dd25b0fbd4c6698b8cef019234ec07581bf01ba0194395872d03da4b5c3db83c1072621bc6c187e105620ab49618203056636146b5827505ed4c5e0648d3b012a03ac0df80dd00ca1cac396819303da4b5c3db839310de360c3bf82ad056600f40545315812a06fc39592c3252e360c6b582e9072607f496b81911a162514159830105361adc3e78d99110a493c95f52d7821602549778174a57b07ac0a480c903d203ac0df8065069e350c08592bd031e4b5c0f652bd869e49c40648d43021607ac0a481e901d606fc032931500fa1db4441879925794c5606d80dd007600f40218cf7261a373a93fc0dd0e561cb40fc81ff24fd49c60f58149019207a423592711b9e11c423d8dd11baa4c4e2a185baa4e303246a1810b012a07ac0a481e901d606fc06d806523e205443cc88830ef24c4c27784b5099e49c467b531381b603740c881931a2233dc02c930d899e02e296bd2d70f694bbe3d492d790fe1e7495ed1f102a12c8e01e8b22849b03ac06481bf00ca1cac13181fb161e462417788551aa21f1412652bb81d609a41708b0e849b09348ecc6090d752c8e0c980a8893b36b49588d80852306fc395828f03fe0b9c06a8251167a182412ec6bb1b7d032e07581bf00ca1cac587807b05c20b9c177800500820a3c12692c30c121aec6d640c9837e0374395872d03c20754064849d019609746ca8d5523b2360c56f82b1056600cc01b818b0966063c6c8809925f24af40f692870f6e4aec4378d0b0efe2c8c0548cee84bb07540ef87330e564adc12e92d70522138c8b186b70d8a0fba96bc097012602646788d09a2ee3692148d2b703aa077c0df80650522367c6ab80eb25ae342406a52d7a56e1cac17882e31b5a43963ff8d9a9a1312740ea92b71aae03ac065930c85233424065849d03be06fc03282910006) (q (ReplayFast.packedGroup 6 0x2c8c67b4ced849a02440eb81bf01be1ba437085b90b6e14c42e38ced1b46369c242862908cd33b606487330e624b0c95881b91472064c5c98ceca3ff1ccc3988d8b1b22360c3a18595258606e46778193147145d6271824d037e019404a80d50f0e21fc40e8d0b1b261e2443788530122078c37486e1089a18c48ba8d8b1b221d0c2ca85c90b6d45d627181bf00ca025406a878710fe1f043c188830ef20374395872d0c26453c15882ad25864ac40fc82b30496098c5918ceca29f367c6d287430b2a31f26c9c0dd00ca1cac3968495096600dc1fa83ff056236846c18d9324bd342e271824d037e019404a80d50f1221bc403878710fe1f0440e878311061de404881d703c603743958d0b222212bc25984b507ea0ffc8bb914f23b245d467d819324e5476604a8d8d19de010c0c980aaa2eb0254032861323fa115403b8471243633e28a7c0651aaa35846af8d938c264b8a685c1bf0e56342c3548dd29a171d0c1c983c6819b1cac39680cd1ab91d663308bca849b02440eb81e301960324395872d01d603b40728d371aba35946b48d5919d64b0c8bb8d57019b358c1c986610b2a2f2a048c0cb012203240df80dd00ca1cac3968d1b1a4234c404a824d25ba033469182b10406347c13187591a6a0bbc685869701da03949708d249a17183c69947598122032468d80cb1a620374395872d019a348c1588d210406347c13192dd049a02540df80650d761adc30487810d2e0b843ac4697a2ea092a066c091019634c496e8d21049a032468d8095037e019439582e70d2e34d435d86b70c12033412587c510aa1e2c06a878181da1d663628d248d2f024469082e7019634c496e80c91a361cac34b8d2f0d53165434ec66124551a5e12680c91a3602540df80dd00ca1cac88884af096634b425a803500460fd41ff86131a56010c23884551032206c40e8883110a21fc40787570f0e107400d80d50a12042407580e51a0a347467381a7027d032e04881e51a42032c066c2711a65032e04881e51a4209340648d1b012a079c69482ed03b6347407581bf00ca1cac066824b0c121a5c35d8d251a6a184c69691111a5e137406a87830f0a220c44287790f9e032c69183930cc20a8234bc73305e60fba126c0dd0e561cb40fc81ff0562348a066c1e703b61ccc1f781e50122076c68e80eb0192346c04a8d2103ce34a417681bf00ca1f1442a878b01aa1f0443f88050fa21e0439580cb1a4607fc1c983c705421a948ff40cb8192079468d809503b6347407580dd0e561cb415692c305662c8c67340918dda1b840a4809101961a5c1df834f06ee1aa43ac80cd1a16039434e834f05da0efc0a480c9037e01940f4824d1b7633fc96192a7229e36a2126c10b069e0bb406e80650e561cb412683931ab609240fc81fb05620a3c6b68cf11ae307cc94b4d5b837e1f143e0885510fe1e844028157079216bc2d88b8c9a170d3c35482ed037e2c3a536c72b09ba138497a40cd8122032c34b834f02921bb437083bf06ee1aa43ac82ed00ca03b46ad80cd0d3a29b46fc469d869e1aa434e875894db0254176872d1a1636a41c98a6c9a1706fc06e872b0e5a0ac41568037056612cc8b984dd1bdd033603282ed069e1aa40768d5b0eb2025406481bf01ba342c12680cd0e86138c97640cd8e561cb406692cd05660ab26adc72b0d761adc30486bd16e3356c127475985da03240df80dd0e56113c93e87bd0f82220c43f87db100a0f243a18d510d6e1af41488d3f01da0bf2354c0c904e2353c138826304d20d3c17681bf00ca1cac39680950eb2356497492eb03fe0e4c5bc83c5100a201c43f886f0f821aa412891d91ad11d66131826904da0d3c0ed8b71049a0e4c14783e91b3a4ac46b8424d8e5a09345b7469781961a5c97380c90d2e350c0488d5d0196052437686e106ee47e467a8d93069a1d646e052278cc2367a3acc0c91a86025493f81bf01b60374032872b0e5a07cc1f492db01da0b8491f8ddb09c645cc15982ad1b3e1d6415a8cf7244e35ca91fc2e10e561aec35b86090d7a092c6add10b05f91a5e0a4809123f233d4065872b24661a5c6ad82e105ce0bbc6ac8d571ad2460418086b69ab7032469b8095037e0374032872b0e5a342c1a68d5b07ba3564076923f1ad21aec35b86090d7a0bf43ef887f0f82092c8fe92e4a4af0ac46ab523f9ab2138c93d88c51aad47e60ed81e71ab9467e231846b00fd371e3078dd89b2749fc08581bf00ca1cac6c982490f8a21543d081570a7237448888dd30b2a2e542d78b8c9b271cac17082ef25be36c2685c065037e4bcc3e288550f424a9a67acdd7246635925b8c2711bed1a761a782ed0d392596159829a8d3b076c08581bf00ca16ec29881570f3e21bc3e192f30d2f09c46b3444f9a9a076c69b424d8e5a2de42d58b70819702446aa81db1b2a1fd40a492331b16032469d8095037e0374032872b0e5a032c6cc86b70d7a09346c182ad05660c046c280ed05c60bea126c0c91a7605240488d552466362c1c982e90e56032c6cc86b70d7a076c6ca87f50dda1b841bb872d03e609346c283e91b120d2c4b2424d819234ec04a81bf01b6037403280ed05f60acc15b82b519de489c6b540cb812235540ed8d95029248cc6c580c91a761cb43a180cb1b060e4c4c140cb812235540ed8d95029248cc6c5874305e2) (ReplayFast.packedGroup 6 0x1cac00586b70e5e024435d86230c12032c06492b723aa06fc06e87330e5a34dc6ab8d671ac20e4c141847714da13646b184af22ee139416c8ceb22c70adc5764a6d80ca481a354c00b01221cac35d86230c12032c06492b723aa06fc03291f90d52355c6ae8d671ac2359416f81e308ee137c68e80d50a724b12354c0cb23f2002c048872b0d76188c30480c9256e47540df806503ae07646948b231bb237446eb84770a72137c3b384588017032c0648091256e4754032872b001a2c8c00591f91aba350c6ed8d9f1bae075c694810b0d5232b2005c091256e003459180cb0e66458c3a2800b07dd1d1626e8a6c8017076c0658091001a4adc5919163019247540df806501aa1e0c3c4888310de1f6c403800b0e86113c6d48393078a0d1c978920d1af9002e0648091256e47540068b23037e019406a878910de201c1e48347078e1e0c441876d03ae032c8b1800b2606010413a807a8017032404892b723aa06fc1c987fd052a4bc43a2800aa2c7032404892b723aa06fc0328d691b5a4b340ed8df922c603543c18789110621bc3ed8807078a452c906c275056a0bda8bac0dd00ca1cac6f791110966379c1fa83ff22e929b63958a6d09c613840ed8222a38b44446f74cad837e467c06a878710fe20743958dd3238a44441a38dd10a72492a557c091256e367c06491d501ba0194395804103fa006c14e83f513ff198494040cb8e6607ac048872b01961adc00683ee81971cbc06586c8915b48346f584d91be5090e6eb81e51a51032e12181eb0192024495b91d5037e019439586bb0c4627fc1598aaf05be0adc65681e71bee032c67f88ad22ee1db46f78883262247fe3c180d4a2df45dc6e948ad81b603740328083249a01ec23b8ddd007622b467d4aaf81221cac35d862304861af495b80751b5236ac0f381e505062c8c69182fd26362aba4ffc72f01221cac35d862304861af406492b723aa06fc032873313fe0b648bb916f1b5236ac6d18da503ce0a0c26c8b2305f145be39780910e664adc4ff82d922ee090c35e81eb05be45bc0f38caca2df024439586bb0c46032495b91d5037e01940658de71bde136417c4cad8e6607ac1f749ff83d61ccc13983ee848707ac04892b70192037439987310e5e1cac12184e309b6137c8bd916324be1aec3118de51bd212bc8bb90d7247a13940dc82d91bba064c15b847d13fd090e35e872f0d92169c0f580c901224adc8ea81bf00ca032c121824d16474bdc1718d9e848707ac2d3809101961cac35d862301924adc8ea81bf00ca090c16f824da2de0352121c09103c64adc0df806500ea348c8f98243155d032e04880c900ea32b46e592f106b20d540f44091819206fc032872b019602440eb824d0d6e1af459191ff1a7635546ca87f5012a03ac06a878311061f6c9158d8524a60bf2915c72b0ffe09328ffc72b049a02440eb80cb01ba0194396922b1aca03ac8ff82911b7648fc0fc81ff056236a2915cb230e56093435d86090122075c06481bf01ba019439691ff245634dc075917b24ae0ac401b81f909661a5c04c8d48a4af475469e81ff0d2d45ee39584db09be45ea915d1ff16461cac12686bb0c121adc04881d7037e019404a922b24ae49cc34b84db09be4bd2939c0ed0d8a356292bc0dd0e561cb40fc81ff24ad48ae04a91ff16461cac12686bb0c121adc0df80dd00ca1ba4370872d01d618b42269111245607e400281ff0562497c26d916ca4571af434b824b09b61ef444186c50fb60bf46db516fa2de0bf28ffc24d04d209c41488dbca33f1cac26d84df1ba644446e84b238e56093435b809103c62c8c17682e10d8a36c2591c72b049a1adc04881e31b160b8c97f424d8122078c12687b98f720bbc1788d8a8f7336641768dda849b093404881d703c6032c06481bf01ba0194395872d164636646a88d691bb637e48b1809501aa1e0c441876d0f72467c6d682b1055a07e410182b31b02098c020869700fe089431b8dfaa33f03246a88095037e01948b180d50f0a22143e787a701b60374395839303fe0a6c159916702ea05e400185951be612bc25a921b1b2745dc6814b23849a02440f180cb01921cac5918d951bae35346c98da90726467c26e84e10447088c6f7519f9b2636a40ff80c91a9a02540df80dd00ca1cac06a87850f0e221443f87cf103a0a843308def222212cc6f383f507fe184c8bad2e31bc1364e0648d4d012a06fc06f80dd00ca1cac39682b1006e07e410184b31afa37bc131804109ba1a5c06a86090c261e0c6f3888319d92c8e04881d703c61ccc59183ee9a1716546db4b2389c6093406481bf01ba01943958b230ffa34ec68591d51a7a0d5c06a8661222212cc3c3922d1a8e0fd41ff887f1a8a20749714d0b819206fc06f80dd00ca1cac39682b125864ac401b81f919d234e4049803d04c6035434b87830c12184c4418d4719db1db48cf4b2389c6093404881d703c606fc06f80dd00ca1cac396809501aa1e1c3c4887f10de20743e088531a16364c5918d551aba358c6ab92eb0e86165415882630b7200cc9798531068e058a591c4e3049a06fc032809501aa1e1c43f881d1a16364c3c4886f10a61e0c441876d0ef202440eb81e301920374395872d22ea47fc915874319da16546d282ad25860acc5918cfca457025406e872b0e5a367c15692c30566))) (q (ReplayFast.packedGroup 6 0x1940f4804f1a56035417593090216348a695caaf25fe4bcc0858d2a955f4bfc5989253245605b455781e726124bf297fcb31043248ac2268091256e1b8439586eb03d607640ed825d1b3e376c6568d290aca14e46e986610b2a314a0b5c16b16620864929922b0192024495b91d5037e019498b931901aa4c3c22686e10e561bac2b281e925fe013a98ccb310192024495b91d5037e01943c18785110622143b687a702ee000c085807d08ee34ca98bc16b16620864929922b0192024495b91d5037e01940b992f301aa4c24987c1e7261b367c1758ddaa613024495b80c9037e0374032872b03d2013c1758d231b5214e42ca8cf91b4a1e7c259886f07ea0ffc40f845308e23682983c243260747c467c52f38f0e21fc3ce878311061ec45988219037e07b49794d2b9662494c04880df01ba1cac69885951a5e12cc95983ff1a552cc610c92532456032404892b723aa06fc032814903c6090c6cf8ddb05d603543c28885104e32b45988dd2995b032404892b723aa494c0df8065043248ac6ed8d9f05d6035406f80dd0e5612cc95983ff1b9d05ae10c922b089a032404892b723aa0194370872b0dd605bc0b5930303d6075c0ec81db04ba34a42b28d9f1bb614e41758c530cc232b2981caaf03ce48ac557804f03c6113404892b70dc21cac375856525fa4bfe1758d231b5214e462986a718ad4bf655781e3001602441ee818f0432494c06492b723aa06fc03280d50f061e1c441887f0eda1e7497981931a4e33e429c8dc919fe4a5c6be92f584f2469a693c0651a4e339c94b8d1f008209e403d52f3837e019412e8d1d25db14e40a84aaf831e0864929922b0016032404892b723aa06fc0328d9f1bb635741758191032603546888cf70f0a4a5c4a288851ae60acc3ab87cf155d46668ea872d25da2f340bd810b23314bb696683931a4636a43a185390b71296e0648091256e475414d829f03fa36046be866114b54bae929922b0122032406f80dd0e564b8c25992b307fe351296cd2d91aad4ba625a84aea5bb355c0c88d0ca57b348c6738d1f128a25960fe896499f301940a842198192024495b91d524a606fc032922b22ea03543c4886f10a61e0c44187b119f24b8c9748dad1b4a4af46ab92cb25b20fec3c28885104e1d5c3c18883101e1db4929800b0192024495b91d501b60374032818f03224a5c6868d6d00b2010496e80b91b4212d423884a5083e01fc0b6821900354ba69158cf925c60e4c0648091256e475492981bf00ca45d406a878910de201c22680df0dd21b84313825b068e0f12973cd311a2e33fc085819502e94b9637585a70dc211342b2872d179a2f142ca85391a5d4b8e04892b701924b863fe83571aa14b7e33084aaa5bb036c06e930ca5b306fc0f652cb81224adc6ab80c91a7a06fc67892c5832607b251cc7430b2a28e295ec1bf03ae076c6918da90a721d0c2ca85b8a2eb0ba49834cf9a4a648ac0648091256e47540df80df01ba01943958495095e12cc25e9177096a33e46d68da105e24acc06a4cf987ea008c01a803724a648ac0648091256e47540df80df00ca0ba406a91752566378c6a28cf90e860e4c01e92bd2436075c6af52bd8b4e1134370872d0dd6159497e8d2aa5671e1c43f881d07ea00dc032847125b211528bac0c901224adc8ea9253037e019417480d50f0e21fc40e80df2566076c96c9174a567032404892b723aa494c0df806505d203543c18883101e1de4399873103724acc6af8ceb008611c420e80ab0a1204fc49f52b385d2494c0648091256e475403292b303ca35346f092bd19fd4ace17492530192024495b91d500ca4acc6958ce71a364af6021921aa567032404892b723aa494c0df806505d203543c3887f0f3a1e0c441876d01be4acc6a2804308e201f2959d2a724fb0d1c12a5253a456113404892b7019206fc03284e109be22b46a88dad009e37e48bb8ddb03b6079468183931ad234d40c992d6a4570a44005520d8a62481e0858150a2c712cc6d24a2387d2370212ed1f91bae07646b2400b812203240df80650e56002c69f825d1b62078c0f3800d1a4a36ec35d8d67021618246de8db508ee137c29c815121fa116212ec091256e002c6cd80c91a7e037439987310e561cb41c9825d167a36fc35b8d671b7a36d423b84df09b236ec6db81db095e45dc6ac84e5037233cc0c98a2284bb024495b800b1b36032469f83930e561cb412e8db5222236dc6b38dbf1bbb198439f8bda9acf1cac9874aed85d20e4c00b801902f6128c150425d8192024495b91d50016366c17481bf00ca03543c3887f103a03743958dbd08ee097422a83f507f64b2a12ec72b0c12183412e46a9806e0952065c5390e862f12005c0c901224adc8ea81bf01ba019439580cb00161aec35b86090c461af435482e31ace075c0ed8aed01aa1e1c43f881d1bba37a46fb8d3323f614e46f8845b07ea12ca6f4c28308ee29b26eec0c901224adc8ea82e3037e019406a8785110a1e9c6a38de71b4634b46f4839302160a0c0bd82f90b2a0adc91e8de495db1cbc04892b701920374399872b0e5a458c6a38de71b4637a426d83931bca12bc91e917721ae139415b82d91bba11f457651638e5e024495b80c901ba1ccc395872d09be13642278da91bee37bc1c98477095e45dc2728cff05b2458a6b3c6a905c6) (q (ReplayFast.packedGroup 6 0x4b7a4b2cdd1072625924a2d22b012205ac34c81e723ae079495b8d131afd1a6614f816b0192024495b91d5037e48ac69391d703c6013c1758d571a4647cc34c81770f4e2214982469981224adc693922b02d6475c02782eb1aae002c1ee8d9d24be4bcc14f80c923aa036c06e8065031e4b740c98cf1252e01644a28d6d0172010413c84b500f61db4441882509521a6435383011905349e9158091001605ac979829f01924adc8ea81bf00ca1cac06a8785110a1e9c41392cb07ba078c0278d2702ee005c0858d2d1a4644449774d278192024495b91d5037e019406a8785110a209c14f800b0e564b6497591111a4e005c08592efa5be34ba693c72b25d6444400592d90192024495b91d5037e019406a878710fe1e743c28885104e1e0c441876d053e349c68e8d6325be054429892ee9a4f1cac888818f0192024495b91d5037e019406a878710fe1e743c28885104e1e0c441876d053e002c0c98d2719f214c497792df1b8a33f494b92f51af54bbe06f806507ea001c230846b00f94bae0c7816b0016032404892b723aa06fc6b08d2d1b86064c67d929725ea35e296cc18f0192024495b91d5037e355c6918d9d032633c494b92f51ad94b2e3c28885104e1f3c3d391d5037e036c39592cb02f205dc00b92d9072637446ed911125be374a96cc78910de214c3c28885104e367c6d1925f1aae36a46d684a50e8612d42db85c71b4e4b5e24284eea59706fc06d80dd0e56063c6ee9167259637446ae91110322064c6e98d1119ee198402c84a9096a02e2965c72b0e5a0e4c4b28bcd17964444929c7432615459e6b48ddb22ce0e4c159817b002a0a6a6eecd9f1b5236b43c6c74313850f2e3c680d4853f05ac00580c901224adc8ea81bf01be0374032872b053e07640ed8aaf23ae086497980d50f1221bc403922b079644443548393179e32b46f74bcf87261cac3968ddc94b734c42ca8d2e8d5337e42ca8b3087974adc10c83930e5637ac6f385950e8637941e584b3068e1aa214fc16b012206fc3958a5b03ce079414f91d7179e494c3a291111ace4abe9338393255e4af669a84dd1a5d4abe03292d68e8b07940f3816b0192024495b91d5037e0194696874502164bba929d2b71b46359c68951d7a3ae0ba41758dd11ace376a8ebd2b71b3e368c6b39174979f0a7c52d81e503ce05ac0648091256e47540df80650e5603543c288850f4e1f3c3a291111ace1dc45e78175002a042c15091d71a692f3e52d829f0ee21e1c43f879d03ce169c0df817307264c1a3b8c78311061ec404892b725b11d166968da31ba2042c957429f94b607945e7922b053e1d146b4429f81224adc0b58d1301a605b40b7818f001603248ea81bf01b6037c032819103260a7c26e923d1a5e345467e8de5252e25146bd82b3008207f414d87d110fe1d6c3b8879d003601f467c83f508d614c4230429f8326034c0b6816f0e561cb459891671a06128424b82b3059a2edc14f8d81238e1f448cbc87f0eb5344e92f84dd1b592f3e52d81e503ce024495b8bcf1a2645868ba930c9a27296c0f381e5179e05bc0c7816b0016032404892b723aa06fc06d80dd00ca1cac06a87850f0e221443f87a70f9e209c3ce8d7f12ca44446898d6923f2358c5768661094e0a7c25a80a7056602f46754d1382da05bc0c781e50016032404892b723aa06fc0c88193260634146739297257925960c78d610322064c6898cfb252e25144b28d789aff032404892b723aa06fc03280d50f06220c3d8800b1aae348c965929725f52f3e0c7816b0016032404892b723aa06fc39586bb1ace35846968da31ba2064c1748cfb252e35fc8d38d7894b705ac00580c901224adc8ea81bf00ca0864979916103d248ac02782eb01aa1e0c44187b114b62f3c0f68d64979f296c04892b702d60864064916103d248ac02782eb00164bcc8ea81bf0e5616545e791111ac6465c6974bcf82d6032404892b723aa06fc6b091971a59296e0648091256e4754005816b25e606fc032821922c207a4915804f05d603543c288850f9e1cac0c7816f14b64bac6f34a5b82de063c0648091256e4754005816b25e606fc032821922c207a4915804f05d603543c3887f0f3a20743c288850f9e1cac2ca8bcf2222358c69781910326345467e9297128a0acc52d4bcf82da05bc0df872d1a5a33e42d485b1179d4586048800b02d64bcc95b8219019247540df80650e56078c557839305d203549298785110a1e9c3e7922b02ea005415091611bce37e4888930aa2c3032404892b723aa06fc03280d50f1221bc403816b22c14bce395829114fa379c98891c4a4a7063c04892b702d608640f18aaf05d20e4c06491d5037e019439580d50f0a1e24442886f0f9e201c91592531bce37e4975cd65222206440c98def1a2e33fc330894505660a7a929caaf05d20e4c8b0c595166232b63a183c696631cac8b04aaf8e5637446eb91110b2a374a10cd25f0b2a36a20b5c0c901224adc8ea81bf00ca48ac929816b1aa234f497582eb01a905ae10c922b01224adc395872d25fe05ac5578bcb1662079c6cf8ddb195a34ae3308dd296634bfc0b5872b0e5a2abc5e58bcd166248ac22680c90dd21b840f4804f0d3e189c5e44aafa5fe05ac5988219037e01945578d2b03ce4b5c6944d2ba5fe2cc4929922b0192024495b91d5037e) (ReplayFast.packedGroup 6 0xf841ef92b71b7637246d480ed04fe0b7c8c488550fc626f635b86998d7a0bf2012c72b0e5a0e4c34c8da90052009415840cb80161cac35b80cb014212bc25984e910a300ac07040cb8e561aec30486b70d8a032c2ca829702e605bc0b8809500161cb452d8dd31b6e37c41ea80ed068e4a1c6b19233256e359c6d28de505be137c6f4475b856a09ca065c5950e561cb41c980cb0052009401582b122c50a5e00580650e561cb403782970d32375c8c983d51b920d1c1b28d9504da1adc35d86bd0d8a18243ad8dba8d33002c399872f0e561cb41c986991b510a5e037800b00ca1cac396859501960a5c55783d5068e0d944de86b70d7644446f886bd0d8a18246c882711b6e1d6e07682e116e10a5e03780cb0b2a05cc0b78171012a002c032872b089a137c42889bd12ca374c072803d014212bc25984b507ea02ac3be877b10fe22143ad878500360a5c06a49bd8dd21b84395872d07aa1aec1b2862c928b07fc1368a5501a92146037800b0e5603246d280a1095e1adc3ffc4e901c1032e00587330e5e1cac39683930196086434cc09f055a0ac410186b701c21b14230c0f705b905ae396809f0e56033615880370965032e1c9859500161134065810101921da46d240cb89be11342ca809500ca1cac0648da51aae1e0405084af01d600f425a921b05c64392064c6e90dc21cac04f80c7012318b435d400b8e56032400580ed01ca024469f8ce922ee1ffc97140918016039407680910e561cb406681d903b6032c91e816b053e118434c8dd71bde37e41c987588d3311840b5800b01ca032c91e80cd03b21cac396869917962f3442887431a5521460b5872d0d322f344288bbd0b5e2f1a428c1bf0192024495b91d502d603340eb81d908c2002c07680cb053e1d143d4887f0f3a34d408580650a62054234cc4610122002c07680cb053e05ac072923d019a076c0ec81d70dc21cac37583931a52376c6e986610d32157c91b8dd48d3303340ec8091001603b4065829f08c20e4c6ed80e5247a374c3308cf71ba205ac06d872b090a2fcc27784cf1b9e11f46ec44618122002c07680cb053e05ac06681db03b2075c95b80df1b3e368c6918da91b5a1d0c34c8c570a6a369c2428bf508c20ff46d0847d1b551a66048800b01da032c14f92b71b5a03340ec8d9f03b636a43a181d71a46042c0b580c5037e019429885b910a221fc3ce8150853f1cac35b8d670d8a36d20b5c00b01ca032c91e80cd03b607640eb80ed01224adc370872d0dd62abc10c8945072605ac354829f1bde1d0c34c855f1bda14d45e24699819603340ed8091001603b4072816b0d520764557923d053e37bc3a18cfd1bca4adc10c839301b61cb42428baf09de133c6ef847d1be10a7e06580cd03b6024400580ed01ca05ac35492b7043207645e78aae82d71cac0b586b6819703340ed81d903ae002c0728091256e1b84395872d0dd611342b28699053e3424685839317962ef45e68d530cc21d0c4de80cb1a61354e6fc85391a69342e37586e1089a15943958dd71a52376c67b853922ee34ac6294d098dd61b8422685651b3e348c6d48dad0a721d0c62b429f8d321bac06681db0dc2075c226856503b2002c07280ed01224adc3c0894512ca0e4c06589bd0b2a0a7c6dd40cb9b26032c57fd17719fd032e39680ca937b37cc6f7874325c90a7e04892b70016039406681db0f0207644b2839303ae25140858699018603248ea83fb0b2a37e467f8661053e35c46be49659bae33dc2ca916e928b296c8bb8ce68f0336a467885951a111a6637580cd03b61b840eb844d0aca076400580ed01224adc395872d0d6e1e0434c86c5257236ec3b1c53917791a6600580ed0e561adc06681db01ca05ae3628cf31b7645dc68540cd801603940758091256e1cac6ab8ceb22ee358c0b58d690cc203341df825d0b2a26f2066c00b01d6039467591771ac6024495b8d5702d635a4330872b0e5a3574066839307f22f2c6af849b099e2eda066c00b01d6039467591771ac6024495b8d5702d635a433080ed1ab2030c06491d501be1ccc39886ed0dc2357406683931aca079468e810b053e4ab46a981b704020b3402d8aff0ff60dc214fc065008207f43b182a082d7002c075872b24e61ada005c09101921cac0b5800b1a8e44446b392e2801705ac00580c901224adc8ea81bf00ca0a7c34c81d703b2076c8eb92f301aa1e143c4888510de1e9c3e78827100e1dc46b3872b0ee244444a287451afe042c0bd83931bae1a7634e8dd28e8b34d43a28dda928b367c6918da91b5a1d0c1e483e926011dc66968da31ba21d16085839302f51a6614f816b0192024495b91d5037e0194395869903ce07948eb922b128a1d14888877112ca1e9c4428785255e03524b2c17702f2042c1c98d288ee302440b581e723ae032495b91d5037e0194689877101a92516915869903ca079c14f816b0192024495b91d5037e0194395872d031e25144b2916722224af4933810b07262f345e5817b0d4a1ea46b48b3110fe064c24c875b0f3a340c9538bb3238e452a8b3cd61115a064c91e4965831e2514915809102d61a640f391d703ca0a7c00580c9256e47540df80db00ca1cac06a87830f0a220c442876d0f4e1f3c413916712ca44446bf810b02f60e4c6ae8dd324e24b7c003807c9aff34a46978d2795da))))) (q (q (q (ReplayFast.packedGroup 6 0x138404a800b00ca1cb406a878710fe1e743608d9507aa0d1c1b292a71a611b0617584e1012a01940ff86c10c26231434b4781918602540e587809187039457f47819bf20bac39591111bce1384050806501aa1e0c4418779178236ec8bb8bf319fd126e01280cd1bf21cac0b691111bce138405080951b52031c6ca82ef0c261e0424d8dd70396230a3c0c78102d9230e05080c71b2a230c39591111bce2f0453688c584d236ea461c72b2222379c23890d71bc105b601280cd1bf2002c395872d1bde05b407180eb01da03946b28dbb19fe0f8404d8dd7258636a4330839311ae03823f1c60d17a51e2e6ca8df90dd21b84395872d1bce18c42dac61317a505b601280cd1bf237bc26e809502d2002c032872d02da375c24d8da905d619842da8d9507aa0d1c1b291dd1192296a2dac025019a37e424d8da905d602540b4872b0e5a1b046dd826915a223142da8a888d83025400580650e5a0f841ea8d65068e0f740e089451b91126e04a800b00ca1cac396809f018e46046ca82b107aa0acc17781f904060d1c6be826304921f143de885511061e2c3ed80d505ee07046dd83e11ac905b601280cd1bf205b495b8bcf1b5105b601280cd1bf2137404a81cb00ca0bc406a8785110a1f3c6ca816d1b5219841c981ff054105b60668d95004a37e426e80950396019417880d502da36ec13486c105e209320b6c09f0f0a22143ab878311061de4066809500ca1cac39692c3055a0ac467f82b303f200f469580a9093605b400d40cd804a002c3f180cd118629545e280e512ca21440064bc5819a00943f188c314aa376c17580a114fa073404a80650e5603543c188830ef22f140068db117e6259252ac1cd012a0e4c65680e51b261d0c52a4cad85d229f403280d50f1221bc4038bc1195a29f4174806501aa1e0c44187791b7e02843958d9317e70adc9748d2a97bb363c5ebc60d1b2d230e3f1800b118621446ea48c3819a00944618ddb05d61cac3f19111014229f40e680950016019406a87830f0e220c43f8779178a2f5c8bb90d7095e12cc25a802b07ea03845f981010c2647646aa4bd79bb6363c6d38db4978b2f043f1485181421cac42848c3804a1b8439587e322221ba431880cd039a0254005872d07262f143a18bd717b61a4c4618bdc978b2f140728d92978b36640ff82e90e5644440508a7d00ca03543c18785110622143b687cf05362f046df8ced056e0ffc68184c709612f0639580a10016214608188510965033639587e32222009453e81cd012a002c370872d0dd603346ed8de3256e08646cf83d5001a1e041a3836507c2348c2b28d57021614e4943924b02de2f043538bc49bc7378c0b587e29bdb1cac34a869b242605bc5204ddb809e376a6f1c0cd0e561f8c888802514fa073404a80651b5a360c6cf82ef0f02482c3e0879d05de002c39683d5068e49bc55f826d1a46464c6ce4dd5a2ee342a676c0651b3237ac6df8de304d2010c238807e819b1f8c050802514fa073404a80650e561e040668071256e08648ba80d521ae368495984b28f030284005872b0e5a038c072878105622dc601480e0819b00941df87b90e561f8c0508a7d039a0254032872d01aa1e0c441877916e203346764d2b807a02b2676c743004a29f404a81cd077e1ee403280d50f06220c3bc86e10e561f8c88886e90c62028439682191b06184c5eb816f0f0200f497480aa96e3028404a872b0e5a36b415682b1056600dc10184b11b0212d42618041015a340a52ac72d1305236e3a18393039a1e244378807078d236629881648fc700942ca8df314fa073404a800b00ca1cb46768da505d623646e983d5068e236c06a87870f1221fc437879d0f82201c69587e291b703ac0768b711ac523666d2872d07261d0c46d88d901c2040c52a4d8d9be61ba4370872d1b1933b601285951be629f40e6809519da03b40728db7258633f26d3c26911893636318923117ad1f8e175800b0e5a36443f18dd307aa0d1c6c64ced80ca1cac396809f018e0ac46c88029006e07e410182ef1af6035413180410f061a5c441860919da48c26c6c065162a09b41348dc507ba36da3f1c393039a0bac6564025801600943e8c0a10e5612cc015846188c21ada012c7e31bde009404a800b0e561cb435b86c51b760a5c6fb82831b521f448ed81c100de359408088bb01c11f4616f828301da1cac35d860900ca35c46f38d671b2a07fc8fe86970f82128443f87d1054135c607684d91bd11ac635887829abf09a417e910b162934ae1b292a714b5342e07680e519e52fce032881d0f8211542388d8d1b6607fc134824a978f1f7c17e4bbd81da137c3088de8975f09a434b46b191061ac43ed86988fc716540e680950016019439586b70d761af43628609052e230c6d28db71be203b416f828305fa1f7c3f1887f10aa1f043c591fd01aa364426f8d671bc9230e39588c296e30f846db48c3814212cc01584609173002c39586b70d8a0a5c3968db714aa37c414188c311720382461cdb70e661cbc39688c2852f1cac396809f056200a414b48c3813633f416c82b7118529561df87330fff04041f744618e5602843ff84ae852f1ccc397872b0e5a027c15682b101c2080c230417388a6032e2988160804b05c40b78173052e032c698800b0e561cb40128dd707aa0d1c9438d6519ea) (q (ReplayFast.packedGroup 6 0x48aa065c8b317b1032624e8db10396032495b829f1b36032c23b8dbc819312746d881cb004a025400580650e5a05b46c280d50f0a1e1c442887f0f4e1e740648db5052e259495c87411b75032624e8db10396009404a844d0192366c95c80cb02f605e423a8471020a04240c78db91b66343c0308523027d47661c9834f16dd2cde3958b368ff309fc13487f91b1131fe3308d07155931ee04a8c5780ca09a48b949658016170c2aa853112c9314e0058296966b2cd463c4bd9889a1b8437486311b6236146df8dbb176f1d0c3098c7c81970254032849d25ee03543c3887f103a1e1444287a7051a0094005872d257223440bd8105002e042c22980cb1a492afe6dd85391a4923ae2268da91b4a348c1fd8abf0a721e8c411845291cf1cac6418c7f0d3e31ea391cdb10b6e36fa360c7b9176e46ca353d17f05ce361224ec02500161cac17988e700e24adc24e86a7053e1b046ed810301c223bc35288ea8d8329f490346a7889a214414888ac893b239c005849d03962f641f090dd1b89127647392b700e20bcc012816900161ccc398872b0e5a127435383e107aa0d1c1b2829f009e1b04081885101c2026c47581b90cc2229c6b1819319f91b060058d571a46040c08580e1250e026c0c98cf08d4f127447392b700e20bcc012800b053e1c8c93786c10d4d1c8e6ed810310a2482a360c72d0e451a9e6d691d91b3d16de39683930e862f3224ec8e7256e0094005872d093a0f541a383650522013c35385b70b7e1b022dbc44d0dc21bac2d385650b6d1a9e24e88e700161cb41ea8365256e009404a80651a4621441758d2f01aa484c8c187848b6f0254395810b0a72314c62b86a72495127647392b7004a025400580650522458406a8785110a209c2db9237012a019447392b70522458406a8071004a002c396849d0e470e4c46991d68b6f367c6ed88512426374a24ec78910de214c47392b7004a1b64370849d0e8616dc2e4874f1aae32141f48722a4df4adc903c025001616fc3ac4de78a6201946d18555240e348a3acc72b0e5a379c6d48df922220e4c3ac8deea4a716fc6eb52378f0a221441388e7256e002c915c5bf0f03009404a8df91b521e046f7921387f64b7a360c6c11b5137160e581cd1bad23b603288ec810701940414dc3850a220c476c76d0105239e00586ed0dc21cb447683d507ba0dcc4738d618522013c53e84dd10a222b48818dee91cf23b400583dd2322009439588e70206214414880e11b22013c04f88eb0cc2360a473c8ed0e5a002c1ee91910dc21bb41ea837307c200943748291009e370c0e092130b8615540818d610c62038430988e69b8723b40128291009e002c1ee9191012a1cac91b922b1b8644440818dc501c2027c47586611b3948de476800b07ba464401286e90dc21134048804f0c62184c47391d6a457002c39683d5068e019417780d5244f1e0c3c3888310fe1db43e0806504da01ec0028248a3cf479c06a5213839a07046b2520d85ce2c52476c8ed02060094005872b0522376c8e28dd100e64444905cdd301c2476e395809f244e23aa8e2cddb1b161ba4370844d0c2618c447288e701c123b6012800b11da16fc395829114fa37e427084dd238a459a476c8b311d92cc618082ac91db00940058291166236546cc8743020623b48e3c8ef01c12cc60e5809500ca0a443dc80d5004a1cac39691c7089a444459891db07262f2c9298bcca3b701cc00591db23e736a48f4c10322dd476e0398025001647663a188ef23af040c0704a39832628e2598c1cb012a019406a8785110a209c3e787a7004a1cb424e8b3102060e4c0ff8aed094a234c0bc829b096a029c0c782b3017a340a8e3c02500161ba4370872b0e5a18c48b391c70c26239463c8bc918fa0e4c3a186951b520c0c63d4bd78e862f5c63e51c7804a1cb46fc849d23270e4c3a0c7411799460e4428826a2df027c07044af814212ba8b3c6e90dc21cac3968de71bd618c43a18c7d179a320447686930726320c1818da2a2c7019406a878311061db403f80050d2d0c0e395872d013e0ab418180e0a29703fc0fb45b98e8616e2885cd83258633ba872cd990c2237ea6fbccf72586367a6f1c0d523d205426f0c0d50f061e1c441887f0eda207403e800708a5375686e8d5c97b305a439681c1247235741b283d497ab1cac8b54ac7958e2b2434a8acc97732ee45ed869b17b12ee6396921317a92ede17282ef1b092ed6395872d176e2ee434f8bb49b4f0d3c6c9c66116e932b686e8d58978b43746ab92c319d52bfe6d692c31a05024637486e10e560242544c0650c12460c34b40cd839602540664a87801601946c791031a4248342e14a55855e0acc17b496580ca4b6c0aa8d24928b0fec03280d50f0e21fc40e800b1289231617880950396019406a878710fe20740058da51b0625946d19103118a348a4b2c00b00ca0fec4a2c61311af116c464c5310b8500964598024918b170c085834f118714c4925449d8f0e21fc3e08dad013e031c6cc83bf0f72002c032872b0e5a127413181fb056209240148033068e0d3c0af8d349167002c2df449b869e2c3a0b6c2e305da3612066c10b069e492a012c6e90dc21cac3968025019a37e40b691111bce126c46187811bae1b040e081711aca0f841ef8dbb001a22cc6ca86310c262a1a360cdf905d6) (ReplayFast.packedGroup 6 0x9a454147f981921d043fa8269049a0e4c396802515051e063a0824d0192002c26f92530192137c26c849d004a0e4c459828d0e661cbc3968def22ee0b6467f8745856e2bc23a0c49d01921ccc3a08b3709b612a46dd47418192127426f88b31b75088e39582228d831ccc34ccdf9095343741f742f9967a36fa126c0c9093a05e60058297049a497c26d8178849b137c0bcc8b31b51032e14b8d9a8193127401280c9019605e4027800d0d8209343fc829f80ca01d437486e10e561cb45418ab1155a1a7c14a86610d2a2aac59791110c61093624e80cb02f20034360804f0192009404a81690016019437486e10e560a5c6c1826915622ab434f8aab0c62113492f922123a2489406a41798196032424e8025001601d4399872d07aa05e4038835507e6372c45e91d282f31cac064817905be0a7c35b86bd012a01944598d971b2a0a0c0e6824c853f03240bc82df0016032c39683d5068e01943958269162a1ef444187db13790a3e35e86b682f3002c065872d07aa0d1c24e80650fa20a5c6d581791ace0d942df8da308ee23aa0bcc0c90016127406582971b560a0c39586bb0c121f446d2872d07aa0d1c04a816900ca1ba43708d83116618b48bf91e724424772065c0c9093a009404a800b00ca1cac3a080cb256e2c8c06a8785110a1e9c3e78827051e0a7c34c81791bb637448888dd323b6198496f84a9002e006425a8177053a063c15982b719ee03dc05e417996461d0404a872b0e5a0e4c5e588d302f605e400a81090216063c14d82b3056e0ad491e82f91afe16dc33087592206379234cc29f051e1d0404a80650192127406592b7164603543c28885104e1e0c4418779004a1cac34c8ddb2426374c050917717e633da34cc29f051e1d0404a80650192127406592b7164603543c3887f103a1e1444288270f9e1e9c012800b0e561cb41c98bcb179a234c0bd8179002e0054084818f05360acc15b82b505f216dc34f88d70f010be668c8d031b02017c17c429f851e1d0404a80650192127406592b7164603543c4886f10a61e1c43f879d004a002c3978dad1b3e1a6414f87450b861d643a186c91b561afc64147459b5a00942988de70b721d6234cc73307d50a7e06592b71b3e0a3c6d68741012a0194064849d164603543c4886f10a61e1444288270f4e01c4012816900161ccc14f83ef21ba46643c088d90b710a7e95b8095068e0d646848d230b86042c461428f8e82025403280c9093a032c95b8b2301aa1e1444287cf0f4e1cac147829f0d76359c3048dd11bd2376214fc071004a0254005872b0e5a0e4c469817b002a0a6c15b87d10d76038445c860901ee34046b38d7119f50a3e95b872b0d76359c3048da31bd236aa065c7410192009404a80650e560a3c3dc80d50f061e143c38883110a21fc3ed87a70f9e209c3e0829f01961a646e88d8b1bb644441348dd323fa4b7c30483f90e47437c6e74699804a1ee43a080950e561cb41c98bcb02f6005414d82b7247a1a6492a8d988d331d0404a8025072605ec082872d11a22f34005806504d22c548fe834724ea057c3a240cb893a002c58f829f0e820254032828f0f7203543c3887f0f3a1274012872f0196366454387231b29032e3a0828f0f72032c14f828f093a009400587331b5a497c6d1849500e623143ac874311de1ffc07040cb813e0324395872d01950a7e3a0809500ca0a3c3dc80d50f0e21fc3e08785110a1f3c3d3878311061db4064844d053e1a641c98d8b1bb609a430991fc8d331b843748631093a009404a872b0e5a2f2c5e688d302f605e45e480150212063c34f829b1a3233b415982b700c2340c17cc0f7016d0a7e370828f0dd2113431887b90e820324012809500ca1cac396829f1b16367c6ed8269013e184c63c869718fa07e434a82af05660be214fc025051e1b84374844d0c620a7c6cc88b317ae365214fc28f0e82025403287b901aa1e0c44187db019209a434c86e10dd2113431880250e560a7c3098b3511cd0a7e04a80c9116637e45de8dfa8197032c156428f8e82032424e809500ca0a3c4b292f701aa1e0c441876d053e37446c5826903fe2a2486f8dcf2402376214fc09500ca03543c288850f9e1e9c064849d004a1cb41c988d302f605e400a818f05360acc15b82b5053e019406a878311061f6c3958269151249e24b2c49d0016259458fc2971b3d25963a080c9093a025403282e301aa1e0c44187db18a6360c134869910331cac35b4741839607046ea8dc4853f33bc9148d6a851f113404840cb856631ea064c49d004a002c39580c9019636fc0068d85051e2cdc14b8c7f1b350a3e0068d851b7e1ccc37486e10e5e1cac396844d0c2618c463c8bc91556098c147828d0cc20a546db8b1f22ee0b62065c0c9093a025400580650e561cb46de829707aa1aec6cd83470c12032c14f8d85116609c41738dbb039a479a065c00b0fa236dc39586bb0c121cb41ea8dbd00ca1ba4370844d08ee0fec316845506aa20646e18dae81931274012809500ca36c40e580c91b7e0bc406a87850f0e221443f87a70f9e209c3ce80cb1b6a2cdc3a092b71a4e366a3a0cdb11b7e072c012872f1b0a25946dd87238e861b243958c810dd21b8464186930c5231f2065c49d1b62072c04a8065019236fc17880d50f0a221441380250016032c95b8d9b0e46))) (q (ReplayFast.packedGroup 6 0xd5c358814f0e82136c26e86c08e832b7c15980990e5a0274005818d020a46740c788d1165a019406a87830f0e220c43f87790eda1e743a0878125f202a4677807b058e45923c0c09911711d060328d250e8236120a7c72d013a002c0c68105165a053c3fa46b1804a002c6a887ff1a7e35246a38d3b0132137435881cf018e440c68d46b181da019406a878311061db43ed826901da027c395872d0d6200cc52a46b180e6027c0128065172601ec69c803b0086080c01c83fd1a890d5e14b80c9004a1ff41ab92b70ffe2cb446887d1001645d42df87ff0e5a0274005818d020a2cb422688ad004a1ff403286b1013203543c3887f0f3a1c8c3c086611aa605423c0c06525da36a2391c7811a691ac60328da51a5e37bc04b85391bc512766db8d9b0cc236fa1abc8e5001616fc14b87b901920d5c04e8b2d11a21cb4005818d020a113445680650e4603543c3887f0f3a235c14b80c90f720d5c59687230e5a0274005818d020a1bb4370837711a21134456849d0d622b7c45cc2b318ad1c8e37586e1089a15943748631013237cc6978def246214e447146b19b6e4b6c6928abf0132492a24ec357165a234422688ad00ca231424e87231b6e025c0ff9231175d0d5e22686e10dd218c445680251aa2352469d83570c2602640128d3f04d203b44a28d4d0e862b3214bc02500161cb445c829700e2359c6a3809d233a0634070810f0d610a5e06488b9052e0274005919d0e5a0634013810f001623be07086b18e661cc4477429782da00940058d3f1a92351c69d80ed04d20a5c2e185551a36073c24d4297804a002c14b8d3d03fe026469f826901da019439580c71a9a45ec06a8a890d6122e600587330e621cb445c809d233a0634013810f01c223be08080f7037923ae6c88d2f04d2126a472c025001623662df80c691a3002c07580ed23ea342a462c3fb09b202640b6872d013a002c0c68105165a019406a87830f0a1e1c441888510fe1db43ab879d0f82231446888d79a42491c0a848d18e5a0274005818d021e0414596806503fe006c01f8d0f1a0a09a41a78b14918b1cb404e800b031a043c6cd8d0d236a360a45cc0c9004a1cac69f8d4905c6026435d86091a9e35c41abc1c5018e437469b4303a5ee2c8c6cd40c9804a1ff4005872b0e5a0a441818d431bb602740c6803513fe0324181c29100160c0c95b817906ad0c0e012800b0e561cb445c830301424444461c4b31a8e00d40c6430391720a443dc800b02f20c0a3fac0651a6a36b46cc81cf069e1fd43cf886f0f862c541388dfa829f1cb404e800b031a041459680250ffa019404c84dd0cc2360c691834f029e1e7c437878901aa03ac0728d57236e33c2391c025018e1cb404e800b031a041459680651b5a37e43fa809714fa1e7c43787890e460352181c0250ffa002c0328d471aa234ec6a487ff00e6026426e92b125860c0c2df8d3919d2031c6a681fb04c603943a186970d262b5245cc00b0b7e22e245ec44d115a00940328d511a7635243ff861307f64ac422d8d39104207ec13188550f8a092a45cc6e105221ba422686310f72009400580650e56031c45c8495014212cc01a83f507fe45546a28d511a9a48b423884e10e86115447d881d10fe1e1c06a80e522ee33a245cc291001605e445c472381d6039439148b98dc21ba42268631004a002c6a88d3b1a9a1ffc08187430c26027c47c80e082f31ccc398872d02f11ffe01292e08ff3348c9438d5686af00943fe800b1aa221441ab449d8dc21ba422686311b521a7424e47f580ca34d43a08d988fa3073c69a8d2f0f0319846914741869e053a391cd69236e340a34ecdad0c26360a24ecdad1b06348c3a1834f174512661768d8285f318446a74179813a46740c68027021e038407a80ff0379032e8d2876c81930094005872b0e5a350c6cf809d23ee0632063c1cf03a634c45968d4c804b002c06480e301d603b401280c71a16356404d91b8818f009406480e501d6038c00583e119d60f7404d91a0804b031c01280c901ca032c075872b02f2375467b8ddb1bae45dc34e429f9b16376c37486e10e5618c46e8861318f105e60bc80c7804a032407680cb01d60a7c6858cad1b6236fc6cd809b1b76031c3a18d85156203240768d06853f009406480e5019603ac57f8bc51bee0a7c95b878d1b510a7e06480e5221603ac5e280cb15fe002c01280e3053e459c03991f30e86471a14fc6e90dc21134309863111ca31f43a191f281970a4406480ed0016032c0bc8db0849b46bc40d417987260094396897c81930094005849d0192034c1268179009e003417c84e1249e0a5c6898269053d05e612680c9093a009400580750e661cac39683d50d6e0d1c35e81790fa21c8c038835507e6040486e80e10932372c45e472381a622cc24c86a50fea3652352c0651abd12666db84db1b750936064849d004a1ccc395872d049a126453e872307262f2c5e686a50d311c8e064849914fa22cc6eb4499849a0324005872300e2359c3e884991ba213646e944998e561adc00587d1004a1cb41c988b91796234c24c80e109d22eca391c741049a032406880d3001601943c087f9233e362c6eb8dd104d2170c2aa85311a52042c67c87990f3e220c437876d0f8601ec8fe80430c121c8a3fcc49d0e6612a43fc872d004a09341c987411b2a) (q (ReplayFast.packedGroup 6 0x126414892e10dc2002c374872b0e5a18c434c8cd31ba6362c6e88ddb00da03ec30986610d4e0a7a34cc6e105221ba4318849925c21bb40a783770e5a0e4c34c8d911a5e37cc918834f16e51a6624c82910d324b822dac72b0e5a0d3c6968d350e4616d2352cbcf1b311a76005872b0e5a332c6618da719c1126614892e10dda1b840a783771b3e360c6918dad069e088c22685bf043336a410c84618e862e52111cdad0dd21b846d186310d3a1cfc5d141798dda1b841bb800b0e5a332c6618cd314c247620a7c14f05224b8424c8461029e0a4497086a52206113424c80fb004a1cac1118dd31aba2abc6ed8661090e48440bc8a37032633da111d103089a4b848ea86c1179e36446b1822300d229f446d848701aa05e40738cfc8d830e4c881844d01f61cb46b486a9090e48440bc8a270d63064c681446180de1bb437084608d4b1b843748631093203ec037872b0e5a1a946e98d8b1ba2376c8e286130cc21a9e5e9816f1482483c04246a587261a646f98d8d0e8616fc6f746998b7e12a61c9872b0e5a12a43308bdb0e861e2a254c6e10dd218c46f58df90b2a12a2259cd9906923732254c72d072616dc8728bc88933002c37486e10e561cb46658cd319b233841c986611796298488186310b6a335a230c3e906de0d5e0af801f22ad0be62ca800b0e5a464c669414f829e002c666806f22ae483c877416b9b4a36b426e8d8300d21e1c43f881d05f205ac6d442f99b4a36b469e8d9f0e8616544e1428f9b5a1ba43708da30c621a748a7414f9b4a0a446d684dd1b0601a40058ccd01f634f4037802523aa355c0a780d501ce22bc678417980a203ec0378088829f36b426e8d8300d21e1c43f881d029e05ae88185c31b4614c41fd869d08b5053e6d485951bb9023e02b808e819301448c74025804a0ba41738d8a804b12646cf400d853600540ff817b1b2216546ca400b804a03240a7800b001a0274038919d0e5a1ccc1ea835508c1053e0bc800d81920094005872d07aa0d9400691df24710096005872b0e5a009405082f902d600960a7802482e721bc3ca414f8192002c596872d07aa48cc1a388b30e5a0274005818d020a46740c78b2d001a053c94381d11ac9053e68e81c71a6100960a7800d0182033c064802500160194395872d1a7634fc1348173013e460415882b307aa07e48d84173804a003406080cf0192002c395872d0ffe34f41ea8347051e1a920a7c00d019e0324012800b0dda1b8439683e117820f541ee8373165a34dc0e38d4d2206351c04888c911790036064800b029e05cc2548357001912a60058851029d05ce0a780a100161cac39682f9029e05ae5e080251a7634fc170816a829f03240a7800b0e5a0f541b28355256e1ccc0b984a9013a467425983f303ea46e2259c72d09520274005818d020a46740c780c907aa0d1c1f087f905d60a4402744a9804a1ffc69e82df052234fa0b9c0c9029e002c39683d506aa01c43998173013a46740bc846187e607d40704179801605e20b9c0c9029e002c39683d506ca0d541a392b7004a35243ff91d51a82346c1488d3f23c213646b38d46829f032437686e1029e05cc59688d1052f4b541ee837282e703b407580c9004a4a5469b414f8192002c37686e10e561cb40a783d5068e05cc04e8b2d233a06349198373031e00cc08283dd05621a9c3fc4173804a34ec17082ef1a7e0a446a8414f8e5a053c04e800b031a009c8ce80c91aee23ba0a7c14f004a34fc6a48d3b02e6136c4598d4c82e709a40128d490132032400580650e5a035493d87871a7a21fc3e0922f07a9053e06480250016019437686e10e5a0f541ee834706e6052459692891a9234ec04c92271ac20352064c02500161cac396814f1a8602740c68035250200940a7928d1a861cb404e800b031a04140138033019223443fe809902e6362c95b8d9f060619846ed8461052e1276032849d01a9118626c8d671ba105ce012814f251a05cc14bc1d1038637546eb41738192053c6d88025251a350c396809d001606340878d1111a246d43b688830f321e0c1708099020a019406a815109b614c42e18dd6829f0324012800b029e0a5c03892b706060d5c46c872b22220284012800b0e5a230c39580a100161cb40b982f9004a002c0328d3f1a3647546a880ed09c203543c3887f103a2f541fa83ff1a8a11c422985310a72170c6a64173804a002c0328b2d1a7e47546a880ed09c203543c3887f103a2f5401a83f507fe3514238817286af01c43958460852f032414b814e85f3063401a84b2852f05b40b5c72b22220094005806502d62f5401a83ff22aa351469f8d471a7634f4021847101da09a403f876d11061ef417c91fc829f00943fe8297029e4adc3ff8b2d0fa20a5c0a792b70ffe1cb404e800b031a041401980c911a22cb48ba80650e660d5c6978da5012e1a6406a8a7d095237ba34cc071093b01943c3887f0f3a468a1abc297029e4adc3ff872d013a002c0c6810f020a00cc06488d1165a00943fe849d22ea0194399809906ae035426d84dd0d310d5e01287fd256e01c4032878710fe1e741ab866124fa49aa1abc78311061db40328d19007e01ec1418dfa829f0d5c14b80c9004a1ee43588b2d029e073c0e280c721ba34720a7c0c9052e0d5c3dc86b111a22cb40a788eb166d053e14b87b90192) (ReplayFast.packedGroup 6 0x1cb416c8cfd056e03a4578829b15ee1f3c442878501aa16cc86e8dee819b009410c90dd0d52021c230869905f100360288393020243740b681cb0b2a003444288031ee601b408090dd02da072c37086eb262a0d1c8c380cc801b02543d387cf0966003217cd0dd00160be466e4461872600940b681cb012a1ccc397872b0e5a0b643588461056e03a457888c115ea16542508d9501aa07fc96846b180161cb45308745197d021e1c9810121ba002c399872f0e5a1bac6678dbb00da1654469822305ae35bc57882b919e6014405d8a5f010e43647b991471a1e36cc6dc850b17751aa60058ccd020207dc90790ea8d4b436426b469d8f12035234cc05121d512ce159921514be063c68b810902e912a6028806d231d1186399872f05b21cb46798cff0b2a2bc4227d23504470154875421994e6009600586ed0dc21cac39686eb004a03740df82191a8635246628d3b013201a4176829125c2354495892c3055a0ac426e8d3919d20acc010804704460294073844f1a6e169c3a181d71ee60ddc68d8d4b0abe0d3c29a8b8a8447002c66284b721b2351210cc02501ba002c37486e10e561cb4111821919a60a4425484611b3d12a610c829124ce376c3dc80251b1649fc6e9800b19a6088c22681bf01b6037c37686e10cc212a41bb84b323f2121c8df80690016334c04a8cf701ce03543c288850f9e022414e8055057235ca259cd290e5607a45578b91069a288a254c0db03ae079435344a380aa445a230c2b1006e118210cc2190446002c4478cd884330a443dc8223004a037439987310dda1ba4370872b0e5a12a41bb821903b6128c95892c3056206e401b8461012a002c3958ccb198633846638cc9197e01a41a784dd008e064c0738a1f2436127c50c44a3804a08640ed86ed0dc212a41bb82910446036c06f869d090e46fc37686e106ee1a7439987310e561cb40dc84a3072612cc3308a290b6b260449f44b38e5a36646b48d031a6a0d3c0c98a12894736b46c18cf11a46355c1a781930e7e288210cc6ed0dc212a41bb82910446113401280dd0dd21cac39681e904320ac401b829f08c318a486d429f8016332c6618ce114c233741a78460843308641c984a3053d08666d68d831a460d3c10c44a98522088c226802501b60374395872d03ae079412e8487242212a4010805105620a3a254c0db01be0222147c72d051e0e4c25487590b6e289c3588d6889531cac39685950d52359467f8661032628a214fc72b0e5a2dd45b786610d510a3e6d68cf11aae28e46d4425d80161ccc3988ce114c2337466385b7199a4b0c0dc8a39197d090e1a7810b05da01a4396839303fe2dbc5bc82510b6212cc3e24223812a00940df9203012222b43dc82231ba6362c6ed8dd124fe0fec30982431a52042c14786611b3e37dc9588d73008e006c3ab88850f0a206c06a91fb01ce0972147c6e11b1602446ed8dd10c26002c66986e90c621ccc398872b0e5a0a7c5e9859502de375c52081db130206da121cd8b0122376c6e886130dc21ba431887330e6205240eb82431aba165414f86611b3e37dc9618193037228d2111c6e1004a0244374863101ba1bb4395872d044636446f992310e8202446f992310dc21ba431887330e62075c0f28def0e86363463e839302de369452192c30371088e01280910f721b843748631115a480c04a81bf01ba1ccc39886ed0e561cb43608377051e076c2548223051a4ac496182ad056206e415981f90b6a1a946c78d211aaa442c6b583fb0216064c02380e700361a6405446a5869e34b468e8d1f19ce184c0738d3304ca1a5a2dac5b517ba490c2dac72d16e62e3c0b78a1c84471b8437486310e561cb411185b51b1e360c6cb83930cc21f8a254c6e10dd218c439987310e5a366469a8deb069e37ec3088b73171e4b340b792c303722872147c0250122036c06f80dd0e561cb425486a5051e053c158474186ee34bc1a78b73173e2e8c1c986951b4a2cc45d045b5869e16d41c98d2284471cac39682230726364a34ec00b199a0e4c34e46c1804a024406e872b0e5a079435284a90d820a3e1478da88e471c8c5d2869f0d262ea2360c6c105611c8e3958b8f173e127c5c040258e5a0094395809f056200a48eb46c181f61262352c6e10dd218c40058ccb19c2335c5308bb719b91a668cb877c893300a40a7c0210109029690b80ac804b1ba4370872b0e5a009405292e1039607246e28dd31b16367c6ed8d29220619843188dd1053e184c0b88bd2814b053c6a181cf018e029468d414f839607246e28d29014b440c0484025804a475400586ed0dc2053c1bb829125c2126434c80a519a6374c6c58ddb1a5203ec33086a5069a37041f485bf0d4f002c669844d00e61cac55784870112014c028920f127e28da352c10b03fe01a4226872b17222abc2e1853102ae1e7c43787c31b8e0942052c6ed0dc20ddc012872b0e5a0e4c0528d911a5e37cc03481ff02160d3c5bc8b750e861a7c6f782510b861f1429884b390aa1e840ab40a58dda1b841bb802507261a7407d80a50d4a0d3c5e78d34894703343ac85b707d212ca066c59514b60d3c6ca40a587261cac39688cd119e2dbc5ba84a10b2a1c8c33084a3021636646fc81ff0b8614c406681570f3e1e74437887f0ebe1f4c3d4801b053605d401d80a50566063c05b8d028d33)))) (q (q (ReplayFast.packedGroup 6 0xd3c1488ce109ba19846668adf25624b0c15882b3199232fc01980e7008e02948aa849f03c22e543a18cdc801b003495b80871a924b846b38d4700d613640b68a731a7e350c39983eb0016331407c92b71a7a0ba48ea80710446021469c801f0076014402b82b505f233a46a28d1b01d212dc0e780a482db021c00692b7018f0a449704087810e0034063816d1b62002c66980f9256e367c6e980710e661cc43978223010a35cc16b805300a2483c02b82b51a2233dc1938dce82db002c10c8cd2810f031c04380f908c20e4c00692b704ba0c0c0e580710e661b64376872f0e5a0fac111808d010a0b5c010805300a2483c1a1816d09660d1c98a8803110a05e46db8d1519fa48d40ca89fc82f32f3c6df8d8103fa05e2259c0710db21ba4370838f04b21c84244862685f301c40eb835902bd05b6043800d00e2031c07c825d0e660fac0428afd00a2014c010808d08d61cbc95b822305ae11841c98303039647546b3825704aa05b4304834706b2437498a88051012201c43f885510de20743d687d325ce12cc6bd81fd05f112ce0e58aed09b6165422a8770810f11841c9825d018e003495b8087001a1ccc1f585b3004212ca043c00b19c2437404344b3a56e12cc079809b00e21ccc39785b304020b5c05b81f301c116ce0058d6719ae01c4370872d0dd609541ac90dd1986298466e85650ec512ce0058ccf0e661cbc16c90dd0d61118612e800d00e24adc063800b199a03e46d28d9b0e661cc43978223010a0b5c0298051241e015c6868cf1246a3684193c4d7032a12dc500425d818e0034148825d064e086607f80710dda1b8410c83e908c10c9e0058cd9179e338212ec0c701fe003495b807100163334457800d256e33c40058ccd1b4a031c39987310db21bb439783e91b3a09746b6833f0432014c90780571a1a368426b8195064e12dc50544618042007412a8371089f075c070428f806e112212ec071118d086607f91c0818f1ccc1f7800d256e01c400586d90dd21b84397872b0522031c6698dd31b3e376c330825d1ba2189c6ec82570c1a008410090d91ae618046e785ef1949031e148800d256e01c400586d90dd21b84397872d018e33646d28df3072609746f286271be2095c3068021040243646bd86011bbe17bc5e840c78522031c00680710dd21b84375821901f609743138257004200bc04491d70922118212ec0fb0e621cbc243808900a2015c26b84ee84334adc0058ce1179e33320b6c72d00d622dc46a88c1043a35e2063c00d256e4754038800b0e5637140638cd31ba6367c6ae8dd701f6136c2ca82911bb6458433088e90d4e37449098827110a1e1406a80e7115e33da063c16d1bde0a446f98743001a4adc6d28d630016336439987310e5e031c2518cfd03720b6c6bd81930572281a0b6c00d0522097407d92b700e21ccc39886e90dc2031c0dc828f089a189c0a78256818f03ec8e540258f9a0a82006c21921ba08640068d49013200946a18d3b02da350c0638d3f00d235348bd800b198a01b41118d3904be113c0648ce8819b182492b400d804a00346e9821921ba362c6eb85951b62002c66982231ae6097c0668db11ae61ccc3978d9f05ae0ad452b416b80da05aa230c5bb03ca15820b5c0550111003610c90dd0019033607c806d013e1cac396822302d60212043c00b199a29842db8cdc801b0864066802502da072c04a800b001a33646c88db71bde01b4111806914fa35ec12f844f019233f2006c02504320334006808705361a640058a610f1a3372227c2bb01d245ca14fc69318f9021e043816d039602540058ce11bf201b41118a7d053e0324681429f9b0203a415d84b2810f027c005872b0e5a333c07c8223010e05ae010805113be0aba043c00b21d2333a006c0250432033400580870b660a7c0b58ccb1b063654230800d0b6d0a7e01287330432033437686e10e5e036c0eb81f306ee113c14f822305ae48520b5c025019a086404385b309ba1bb4370816b0d820ddc34c829e8d83086426e816b01e6026c354c06f01c105ae03480250432021c066816d03960254227846119e203a40b580d48b67002c399872f0e5a33846d692cd1bf2088c2ca82d71b020ad45784087810e366a259cd991b0201a412f9172894319846fc42ada2be24fa14dc09f0e661cbc395872d0ec20ab20bcc393012a1f3c5e7829b056e340a066c4a10e5e1ccc012872b019a027c39682ad0562080c16e821901e607e401b8029004205b437686e90dc21bac0eb81db0d760ddc3048179096618b47b9855f21a912ce0ed81d70016332c66e9265198601a4125810b069e356a250c72f0e66009439580cd013e1cb415682b104060b7410c80f316e1090e034923e82f300a4010800b0dd21b842508cce819b072c01286ed0dc21cac06686bb0c1205e46c88da50966075c0ed83771a5e090c6f744b39b4a07fc0348db71ac603bc920923e82f31cac06686bb01b6037c01286ed0dd21b8410c81d703b60ddc22785b3096605e22d9c1db03ae18240b68d9b1b0636a4691806902160d3c6d58d5b04d6093a227c025089e1184043444f8e661cbc16c86ed0dc20ddc0058ccd1b36360c6d48d230b2a0d3c2278ae489670144250d21f0c590336012816d0396025400580cd19b236446d2806903fe0e4c539869905f336946db87330e5e) (q (ReplayFast.packedGroup 6 0x21923fac80b10d11f8e40588468fb3202c40b47d390aa21c23e8c86f10a51f3e43788448f9b21bc3fb47b790de1eda3abc8850ead1f1644288108f7722143dd46d590fa1b523e0c87b0da91ef643c86d48ebf21d436a401b8ebe006a3abc75700351d4e3a9801a8b6703ac03285b28f730e4c0e582e907891e9e034920c8f4b042c03391ba8e4f1bdc393479f80e6435205fc09b017d02ee04d80ba8c031be430043438dfa0d0a3cec0712191095603882548963028425846738e5619ca12cc07104b1095e038825684b701c412d42b1813e0ac2154c09f05510aae04f82aa855f027c15743a38e5a0e8a294c6fb0a5119de395867688c701cc231415f80de057a0b2c06f02c9059e0378166811b01b404640b9813602e205bc09b016d02f604d80bc82c701bc0b1416180de05822ffc6f90bfd181e37c86068c071be430146058df21812297c6fb0a5d14ae37d852a8a4f1bec293452d8df614b233ac72b0ce919e639586788ce31cac338408980da02221a0c6fd06810d1637e8344867f1bf419f47258dee1c921d4c72d07510e9639683a487431cb41d04799813a431a0c3c09d030d061604e8184831702740c5446580e61192233c07308cd013e24a804e8433027c10c4795801649623c6c70b22611e2e37e90f88f13101487a456380aa158a3c3c07121811e160058ce08f07002c66e47818016336a3bdc00b19b11dc60058cd68ec7002c66a4761801633423acc00b199d1d160058ccc8e83002c665472380163322390c00b198d1b060058cc28d63002c66046a7801632fa34cc00b198916de0058cd28b6b002c66f42d385a61cea2d9d25d00f511a60eb846180de462a1cbc5e500710dce33f873a86af1fac193c8730fb10ab61da82d6853f1a2439d429780de075c0af41b5876e06d20c6c58703190976285896a831b1c34390417985c603bc17b414f80de075c1ab40d5839601a41a792a6819b1d440f840c980e611a2063d1eb1009024642a8808810b0d34587404f801a1bb4370804f165a0a5a027c00d07c21ccc398872b019a4b0c8c081b906021adc0279149010a03244af4085801a1cac066918106021adc8a4804f053e0034396809107aa1cac066918106021adc02780dd04320084399873107c24b0c0dc92b103ce078c1ee800b14c2127c0429149176a1c8c0638d3b1a360d346a040c782de031a066c091019a03540a7800d07ba1cb41ea81e30e562e440bc805103ce37d459c83e101122ab4148914918f2091c248839682f3002c6618cd1069a332a0a7c0cd12be0034396809107aa078c0f383dd0e56296c2ca8d951b920d344bb40d5819a257c006872d01220f540f383dd07c21ccc398872b037203540a785b5146d053e006872d07aa079c0f183bf0e56296c2ca8d951b9206341a68a1e81ab002c5308178819b003404880d5019a01446fa918e819b0034396809107aa078c05281e7037e0f741f0872b029e34ec69b8d4d1a7a4b846748d4105ce45ec6a786bb01ce09bc066414f81221ccc398800d07c206e40a783dd0e5a0f5406a872b04ba19848d986b7060216d45138295140509762d98d56831b33d40c98cfe829f003439683d503ce16541488326812300340c6919108c203ec048809f029e0862063c595093e36546e48d7d04c227b2048c461001a1b84376818d06e6031c048825c81931cac06482ad0e5605bc5238ded14890ab6395872d17710976399873107c206e407d91910e56457c2db893f1155032664088e70d3631e2063c00d23220322048c00d0dc21bb40c6837303c646441f087330e621ba40dc80c722060244318804f25c219846c18d5719e2368c0c986131152475a063c0c70e661cc400683e10372118407d818d23221a6412e82ad1ac909763998731037203ec12e82ad8b2a0ab4453425d8e5636a4193825d19fd1a96405882a8d33003423086e10dda06341b985b783c64644259429f91ce1a5414f45b39b063674678819313e609bc6d544b381f60382230c00d0dc21bb40c6837303c64644230809f2302128617f80e088c3003437086ed031a0dcc0f1919101aa118404d91d688c300341f0800b198e331439987310e5606e465f81931156475a12ec6b703260c0445288a2831b0f7400641798016331c4af87330e621cac0dc8cbf032628da0b6c8830f4903560058178810b1cc439786a4801b0214006809d00161cb40b681d5031a009c00f915719b2334c04c81d5233a06640c791b7165a002c6678cc324d232fc66082e300ce073c022825d01521dec442878501aa136c86e8cdc84bb002c15982b715be33320b6c73307de02160428071001a2cb404e86ed0dc21cb40b681d5031a00cc12a83e906e105b60428071001a002c12e816d19a509760428071001a09740b6c0fb02d90c9e2508da8860700d4224425d810a4adc038800d00163364666829119c2021c66e87430cc24a4a043c09d03c2475a042c00d013a1cb404381d5031a00cc04282198e561cb41584085801a021c59686ed0dc20ddc396809d03aa063400f802701fe05a40c48085001633640bccccd0cc20a446704087801a021c005817919a5021e0068b2d0dda1b841bb808702f303ec036816d813a1ccc398872d010a22bc00f805316b5029603380691a41021e0b48189165a0274005872b0e5a332c66c8cc7198601a41768099038a) (ReplayFast.packedGroup 6 0x1fe42f84ce1843a2de2530c4d914c12f161fd8bc496471bf459145998b561662418c03d00fa4aa44184cdf8e1a1c9266ec1951de5336e104825699b311f413e8cd78bde2a4266ad24d19a7232c53543e781fe333c10082550e2608e418382350d06175c2ff83e107ce0c444ff86f506820dc428d81ab21cd334602e80ba841f083c10886f4999f080412b4ccd96e20ef405c4ccb8b82036c2794cc9820613ca663c61308b133160858bc09987026426d881099830a0c5f9903a997f0bb40e99208995b03d416280ba994b077c1cf818498ff03fc8de4c7b83b6038263cc2ab060e19ec3384c578586314e10182a897e72fcc741826d20552fce140826704fe39b25eec74d0e8e304a5edc5d10bed28e651c84528cf319e433f84ac97b316542524bd3856e2f4a5ebc05f02852f4e0549299253d2f463118258915b01344564bcfa1ae3b2a5e6c50b0af91e4623d850b0f2201f25e5c10702163ada3c8c79102552f2626980bb0d0e13ca5e2c7570edd2f060338de2977b07240ba92d302a12eee0318038977317845dbc7130de902c617f83b50d1a02c416c4bb585be07f415a829c976713843068454975f077408a8166974b150c2334ba1838647b40aa4b9f81ea02ea5cac3ed03561cea5c8c3cd06320e825c7c5a3016a06f25c0d03706963e425bcc5cf0be51fde27c85690a1d051e3fb88588283051c00f814096eb19ec39d4b73880a118a225c6e1226108a62ee82290c011106220802308952dc607b80ba96df0ffc2214b65a2622d6e3718600967b1fbc1944b378de2181259ac31322112cc61178342965f13fc29544018dde18042ff80630802110a591c3b30e752c7e1d98340962b10e43024aff8866449257ec5dd00712bde27d884b106a143a57ac5dd0bb600e2578c3af0e752bb618083ee95cb17643004adf854a0e821ccc30b07312afe2e886668b3b13ec2ce4ab1873e4942410c0691042481452592090022092a557c09909ba2042556c09b01e60382555c01f04692a261fe848321e91ece0f687b301512a1e02e80b895070cec02f823a94fb2a0c0e48a7c95072a0c7be81d11f892a0e0e781cb03a63dfa53ec1cd03963e82539d171103529861fd847708aa032c03f4a5b83b6474a52bc0670a72214487e8156878b0b8c1e24a55808603b4141847d00fd291e2ef8670948b0b8c94780910789290e07484b7009202b2520c04308e2115451cc0cb00f928de02880b88d6b1b1435a4a3583ba04540c24a298d1a135a513c6b90bbe1ada511c11b06260612510c1dd02bd287e08781d50332061250ec3fd0aaa43d246ac67d11a92866248808c8bcf1b1427a43978bce0e5a477c6190c3e1bd2168c3e707d203fc52f81a700b20b4416680b911de167c37d89fe9417168439d44098812101c37a4a0787760cfa012c09705d20e4c01248b19162092a06ac34f01aa45a41244a0389a206bc05c4a0185aa110a4ffc3e70e7527f62428466911f0b44447488580a24a5c166888493e70c4419f49ed806604f24efc3e30e7526f603e8981a55202aa4bec1e502bd259633f867692bf17642ff444f80de113a4a2c6c70e7524fe1e780e091f7079c8eb48f983ce0382477c13f028e044419f48eb87ee114a474c06308851aa60f186a891cf058401a90f491cb07bc05587b3a2e21eca471c2d5088d236e3fe84b891b30d343d248d78aaa119a46ac5d90ced234e3c9877c91a319ec33b48cf891a13ba444c8890f4d21de92d879323d621dc03e4879807a039443c48cd86160e52463c59f0a51006e0a890fb0035231626784ee836306c439d41b381ee06cc26880b891870ff422148c1806e111245ed0f7047122e637b873a916f171c29a81ef16ca054232dc24b0f7e1f1c3e288230fea108422b856d0cb522ce29c8156915f20448ca48ad8a1604aa455d11f046922a61a3924a914f0e441ea48a58b3e1cea451c8b10f4d223e26980ba91131f0c3e68382910b02ec2d183b7036d220e2188689225217fa404c8090f81220692e807c90ff134439d487d81ee133c05d487b8d020b6243cc0a925320a7243bc12b0ad6054243ac7750eca0bda439c10103ed21c60d681af0e750b5620184010de90b4e16a82d290df01ec46587a490db1fc43f2486980a643a2433c3b70371219608084ee86eb0154874436d86da1b9c1ba485f8e3a0e1224ec07109391a5e034869690bb01a48f348578386469a42ac0972549214e17182fc8b73138c2dc485189b647ea427c0932555211e2d19114908b017c887484180e6475a41fc1c319f120e60e192ba9063024c695482b801629823fdc05f0ff501fe032807e80f7019403d408180ca020203ec06500f905d604a8174849301a412440ad812602b214ec097053905de04a817682f702540bd445780d6115a22ac06b08a902a604980a8894f0264253445380d6114a22dc06b08b51166035845884a301a4128424b80d2092a127c069049d055e033815682a3019c0a8415380ce054a0aac06702a9129604c84a48157024c05542a1812e0a82255c0990955063637b818c904f01bc8af4825910221da40ec881107d205e440885c8f2721fc3c94811910647fa3a9c8830ea5203644188248fdf20343f7480b90ae213a404c8571081201e42b8838900721cc43647ff90e6219a3fec87310611fe6439885e8ebf22243af47f79112))) (q (ReplayFast.packedGroup 6 0x3dfe2b889969e9730ec3a38c3c947b1d1c51e4e478e8e2d8a3d6c2e30f59330603a8cc0916f071c45b402583960092442c0f51109375e0738dd69bb303e4046408584da02125e9c09317a532fe0348cbe94af074452b40d585da03526e0c09b1c8d02b60848dd8808f011c0564d6b84da35aa6d8cdc11b61351e0e68d46979303dc5e44cc789c2331a5dec10b17792156174885490a703bc42945b983a616e2428c06b10a1213e01e884e9dcf082c7734f3783c216fa794c1e1030d37760228ddc9b6f075c0b04d59822a3562666c63316f12b9607b8ccc944304545104a038d062b92447c0f7111d23860798a0291531cb40c580350e56466c8b581df001901be39680290e560ac401380df22aa4754037806d0d821a6408580730ee200ac8b5877b09b236dc038874105c223843c185c30a6207240069233247622a41ea4e7f83c239fa68cc3b91a3106ce02c81b29de7025404b83989de3150c54442bf84420afa2c1c5830a4d3386293885b8dca44c23e4c63919c10a261448b7910b61f226f0c033003e08ea51ccde10002004c51c4ee786a60962772c8110026114a770c5d90cfa180233cc6790ce53b5618983ad07453a6e1fb845682f30ad40bc4e9983f609841244d4383fe350a0a2c05f02893a0e84990990cc241926f4c41b17b533766f48cdd1f6d19463238650981330246068693181d302634d86951811194e3288c050ca62a42328c6550ca22b0a73fc11d2299391e03680f101c138de2488d40946f03c451b4e15840608e2701c6f505aa377e2f180389b170ff487a4d6987aa0eac8844a5d8cda45aa507c20905552816176834910b927ee6c582691bbd27de08a8a5c93d70ee46b449e993d227ac4fd821f140927ae10d821d141d27a64f489f7044227aa700c20104b137ee02e80b69aab184c6aa4df98b4606f26fbc59f0a5937d60cd80b89be713ec2864dd7808a375a6dcc1fb1b7137c60e180ef178137be11a86049bdb01146f5c1970f67039c3d94de9832e06447734de783a2379629c81509bc714240954ddf84c63ff26eec19701ce02aa6edc71506ed3766022819502551ea63c987a89baf065c4724dd5896e02aa6e9d1310dca14a2469c04501ce234a6e8c5ff0dde14b26e7c07300e21c443164dcd85c23732470c5a701be01cc037806d0056009c37586e10d822f548aa85650a7220ac4704dcd85ce39c26e5c34f107102b615d80ac911b09c44464dc98d0634aa6e3c83b0fde0cc26e2c0ed04d20b844088bc10eda000c03d4dc388e611e474c4db19b62428c23f90a49b6311ec6d84dc188e211dc23a90aa9b7f07fc34b4dbd85ce48726ddcea508da3a7a6d9cdb31d4136e612f8d5e9b6f01b46db87588eb71d6c3a24db780e201b40158bd51b6b013c3bd4db39d3611bc7574db188fa42c26d7c8f10e8e23d26d6c81f240a43ec904800f02a136ae2eb86009af735ec7364da985da126a317c3d70e7518ae31786e30c55234e0cb88d29b4f369c7da81951de1369e0cb81911dc933160e48cc49b4b368c70a8dfd0326384a6d1cda31c06065471b4da3832e06447004da1844217e2469c0ab11a604aa6cfc6850cf612c26cec7e90651366e34185fe9b33010c03e841f883e365e3e2876e9b2b173c2f84d93876a0c041f94d918e1e0e2c4244d8f8d161cea6c6c5371f0929061fb8a409b173fb413a90249b0b097c1318e7e967b2cf45bc4d838612087c2e78b790e0e46126c0c70f0e4935fe128916902ad35f61db81f6913b227482c904d0c1a416a44ec89d2166183c85a489d8c22184c85e4895912a1d2c44e4d7b84be3a0a5c7c3bd171d35e61358e4e9ae73f5c72382711fcd35c61d583ee9adf3d0c7a882831c2d35b67b38e1d04e23d4a6b5c26904c63fea6b4c68b045e2cdc19f4d678bae18b2404c7051012450a6b2d0e91ac7008412a4d618cda19bc31343c5838a0f126afc2e10d2d357615882ab0632356e1d783a29ab307742a581609aaf0fdc23684529aab0bbc1254d538b42149a6a0c0511a81123e02b848e9aa3008c0158031006e430c2954d4f898e35361ff84ac9a9704240ca817697a70b9407492088fab451412a47ad87260adc3d68175000600545e947ad8f5a1eac3ea877f10aa00140544d49876243326a3c59502f52f4e16f8bd29a8b0f7c1f283a09a870b9c1284d4181e2022269fc669081a12c269ec16106ed2e461d58b909a77256c4888125133534e67a58f4d0a6e3c7a69bc72d07561cea69ac7150de934ce06484929a63014c0454d2f8b12451a366c5d10be11b2e36586cd19e134b60ec916e9a57175c2ff4b6f8c0217fc0318b6e9a530c5c09983429a4f16ac2cb4d25877a1a3405a82d89a47109c21b80388607007c1814d2180ba02fa68fce5f206211c48194d1da03a40d4330903c9a3717442f98b3d967a218a68cc09b013e1a2c11782da916322c403f4d1787660cfa68ac73707aa0faa689c58719bd344638588489a1f41f47d0834d2081343638688489a171f04403850c9a131a0c39d4d079e6e3ca40c98ec29a0b1fe43f54ce9876a026c04f830119d1340e184832a9a033ccc0c98eba99ff3b5476e834f1dc133f61ea83ee99f717442f94cf98ba20a5433248a191321d2c4504cf7893e165a67ac58519e71c348984cf18a1e33be1958ced8fde20ea675c03d00f533a634382d899cf) (q (ReplayFast.packedGroup 6 0x45540b491c10e8e47bc3a78c75237630948dc849f20b1471e27d90caa38b008401b8442a38333845b451bfa36e44743004bb78df2175c5db459989f616628ddcc25082a2ffa8c8c5dd0bb646428dcc579131115ee61e857b17cd46de37885dd172d2c1e54f821b160d46d663984fb187546ce4e6898b0aea268a630c0d709e930ae86082aa97db462c1d045738ae62fb42b889a28ae715cc8d98c608ae730ac61d857317c146ce2b6857917d546c687a862aa34f26343a3898aa34702740178b9698c32ff42b58c6096af0c4c09c838d06812d4e5a98b5d0b522d5a5a9c5af0b562d4a8d0c3a3074a027c8c54987813a027c1d245718ae215ec4c351918762462c01c8181172d463e4c485731351462e18f83210071461e04e809b0375263e4d7849f131d25be951896ea2f745ac26b4fed8baa3fb2684c6f91a11459637c872d063e177437a4ce18b420ec437c872d195e1cec341916519c210cc2764ce1a22e1684276858919c1459637c83b10e5a168439d86830e92443e3a589caa21730a424f84b8a123424484284b71e2943e60fa83eea1931a0c45c4f6b8dca145c8984d3d879a0c6469e4e4784360ca26bac5ff2322181a6a4c4f70a4d32d687a862c995f1be4344840c903b20744254c9193921d2c4f04c898d0e2bc2642d0c9096100ae0158b61095d313e2d58c4e990308848b24c6f98e61d2c6424c5d806a008c09e4c598e26178c37a4b97855644225b0c6fb0d0a167c69b4b5f8b623162593c7e9102e0cbc59385f6967f01842224b3b8e221bd2594d19317b52c9e20881210a592c86651915719292c5e031805f0a5900ae257868500561cb41d5910e8b0f161c1554afb85560f3c1d0402b80562da2550c21b15412bde18c83a8956f1fe43e448618dce2122015c02b0d0a12ba2c3c5dd1ed500ae01586f70b0e12bc20684bf231d17161bd8328881b1cb46a4402b8b0e171437c802b081a12c469b85a3147517162c3802b0e5a28ec1d884c9095e168c39d90d709ca45ac01b8023047a17145948b4b044235d420c8c150e962ff22e2c7470e9e323c5ff8b2b044210646ba44c99c8e2d82015c301095e13240158d248b0f468c2c3840d22d5161e8d1886115ee0dbc2e2874b19122d7c092858718de2e5c11084fb06122adc19787eb0fda1fe440387c90a1e2cfc64845c5892a32046578b6709f6049459d87e50fda44cc40385970a1e171464e4af790c2498c4308c5c8b0f12545908b271a4e2bdc58b8afb0b0e442a430c4af230e12bc8d183ab10c245ec3968cb50e9612fc27288b923162ff48d08b4a8f7b1d2c58e8ae7164a13ec18487030ba21ef44128803109643e43314cb5895e468c430917b097e32d48c54861a2f6468c2578861230f1be425f8d3690c31d3c3a384af191e2cac11088610832461a8d1c18f099212ba65ac3ab0e5a12fc27288b9196a30548d0c221083221828bdc72d1c8e12bc1d584bf22f5467e4d2874b1331467629c8ece957f0a3455f4c898e963222677ccef0a252186092886117b5466641784b8a32f087c531436f86322e441e6870f0716283c1b74afd8c0e180421e8afca32b0c2419451939a0a0cc28c8c6f12239463e8b08a3b947a28ea8c5d1611651461e2728bfea2f722e45b0517584362aca8b9c7e9065245a61bc8848967f159c3c64b29967e1d2c5945167842a36aa65ad1611969459610f8a58a2c31bdc69b515f8e26189a206c037004610328abc5d50d3e198a723c74f1c8d2846586874b160d2836508874b141928f63a78a3c96772cec5d3822106120cba646cc230e9630a25a5ccb50e9632325a4cb4b0e962d228aac3ab06320f341d14def844237a2206c40d07fe37ba7a5c05b017121b61a8886d1a05218643088630fde201c19786d30a212da67a58a498e961d3c6254a3b94921d2c51d4b6196d21d2c5b0514f87fe12c25bcc21f16f1452635d86c8a273106c89150b5880a12c2264c02b075e1cb418082d705b21324169916b0dbe00d41d383a103be061a576c3b515d92bc63968af0957b195c31f8abc9ff716c42cb4c4f8b5e313a015cffb216a0ef42d1872d0e761bdc01591349ff73fec85a4c39a2721d243a58c38a27331243a88c3c9ff70ebc3968ffb221e44d688a911fa22e1d243a38c9ea22f4454650874d194544563a587510e9e32f2887c4bf1171442e38691110ab614148b551038e9644063a889e49933326465cc74b0ea232e287cc73d0b2d439601982b0a1b300d40118142a1ab008c11d504189ce0382015d041005645aa820c5a3014213a4820817f01c143364038860a19310341ff85fea18f0ac4860c2110406180285ac2b1006e45aa852c1dd022a061a693d0bf226a1fda622c10109e92bde2ba8af71a4d30fe61f8c44a1471c2c3134c3f8d3630fa620c6950d3e310283ec1251231349e27d8d26a0cb00e4190905b8a0e1bd282cc4fb0b3a44d42864c5b8b62316a36bc6d70e753fee1d780a1060245ac01580351ff612fc820c72d22021b7c274893f1ab53fee1cf818703aa0fba1ccc399227249da7b6c69318853dae10186049ed33da47b687431ed53fb6412886a9fcf07540704c8b991e1d246454fd78dee440264ccc9d0e9232627e2c2ff05b92e860338ba09f6f04944874dc79b8e144a7dac70d0b193e8610482b097db15d42bb856917d93e162ba8569130d) (ReplayFast.packedGroup 6 0x12e62e8874b061220d44ca83090ba21d2c24f841711fe12e455f882e906b1d2c5ef883517dd237e44385890dca1ca4293852906f2104409088df1652278246fc22111e5068e3a5836f07621cb40d1870d1546440c478818d11be270c508874b169128463a58b871422311c60c8be70612088424f841722e6466246fc74b16a22d1c5ae41a386de0ec439681a3220623c43a589e112f61d2c4e185d112c60c244ca89b5106b127c47f41a38dee0ec43968313071a237c1a081690242068c0cc83f3128a1d443a5883519052d9e27d841b093e2f6c42c91330b2e169c015841b093e08dc8044b579a0a2f6a5a6c23720292c6e20b8701217d23fe38484fd11fd1dae3b58858960f0ec45ab4ae196b237bc60f4abf96362e2c110830922e61b945934aa38e1a24761c6884891ff44bc85f48f3a32e2b8241ac9b52546212c41a87f7134923c62d1871a87131c3c1c4884891570c248c2484d8b5616bc62a48338b5616bc4d3471b8d0a22e230bc21d1239173607c81bc8b93091c30b459b844246522ccc5850f1912ee24f841b1be6416441b816910062afc884437d88120322195c41b1be643342fc432187621cb46708caf0b360c8419591ef0626468c47f837d02d2060488f8daf0b3212ec5b485c90e8e308c4268bfc8b9330944268bfe897731d43a38c6e86fb30ac89a43218b3632bc670836f06420df425d8c39186e305c5c28c31187a2d34478849f061230d48ab8a9f160e21ac1bd8d9c89770df4190836f0b3632bc670859d11e225644db84fb139226444e78971128e24b44c489c7093e1c0c184837b082a175425d437d8b92166c670837c8b930ec42cd88df0e361672190c36f0b3632bc670832102d20df42ce8999136e27244c8849f0b920de439488490ace1b8c82c84111b35172627d90cb10961fa44ac8971128e23cc496459d93960e963a489ce86fb05a465783b10e5a0c4c1c683410e52212409081a30ace1c2c8648c9918722a8c27d850f106e20cc401913306fa1d242e64321876246dc46f83210e6a35d4300843711550c861d888df074a2e5c1908860874b0084019859c86430ec45cb83210b920f7c15583a4954731d43a48c7091bf0c4c1c68c1c8ffb0c2427d8cf08b9306dc0dc80590285166e6578ce10df20ec43a588df06562d9c61c8a11186630646238b510d0634dc257871b093e0dbc0b4819d170e0c24551837b04360ca43f291330ffa166c0c685c917ce23c47f1864318852d9e46f8caf06561d2c6708c2713862d264f08995197626325a3c74b16922d9c65d8b46984f0dbc3a58caf07620634881871b02d2309c646884b0ffa2782646c74b0fd2258c4bd8309191a0dec49c4c8d8652254410d8938984f1d2c4e14a498e96279247ec5ff00c608d246fc74b19c223f461c8b6911be166447b48fd8ea21d3c3a58caf184e323465e8c6f11fa16645244c2786261d443a58caf19c20ec4396838d11ee0cfc1a0818d223a04840d190c9184e31a46418cb9093e349a5d5cbab130915ae2b5898898571a0c8df4c298a0a434a5ccc11902c516661d88313234623fc8c886830b32366c300818125692c8628286f4909b127c20a91c720b221342bc857310062e645904c21847e206a60ed11d067d2e662eb86f90e22373c37a8505173115ae2b589a8975715bc4cb4b998886434c30148ff826a08cc1a148f7871a23d64248fb50e5116760a1859c91e70c2472348f18d061c2c6e491651b551716184821b0b89236e2ce805d037520b669185fe8ffb4a8c60e91c7185d1c6e8db86831aea459c30045cd98e23084649849f22ad1326100862c86fb30948e38c74865713241958c6f0e8e1d3c63a432b995e1ff4195837c8b331a0c8df8d75063e0c84691437d99c20ec45b491ef191a13ec24f837d0e96445447e88ff0d06326c5d583090b9a104421b84271856462c88481690b321c0646d884c8b9b1a0c6e4910b0e0e32da1bed1ef191a127c6708b6909f60ec447988f119461d2464f868319362e6418487031fda442c6d58437084e0854615918b221205a455c8c2906f63674425432b8e9e1d1c6708caf0ffa0ec45b491ef222e23d447b8b2b184a13ec34184af093e326c5cd83090e020df48858411086e109c19584bb231630ac2b6871b0b9a17541d08c632126180464b82990e2220b2885cd750bfe05a42e6912f2195326e6158b9098e7175c3014c3b8d0636aa416c45d0c591ff62648caf23821ff43a78c6f105a292627d874b0e9e47bc60a8575082a442c61d850c905b1d3c64647fda38232bc5248ce10ffa2e648da8c7319360c248dc44bb8ebe20943f2882d10d60ca425d82b90ccd46e6611849f17fa10541d88ca30e061d2464f8683237215cc7f68dc91b561c448b2c0630802459411a4fed992a3fb459051b98d06127c2869059106e05a44018b211b9236ac8b3c06311551ff63a3916718e90cae1d88df320b220dc41d81690ffa1fbc8db84bb06560ca40518121042a06ec39a8600a2cf13ec3a391ef17362ffc8dd911706121c041be85791be61a0c419883b0ebe1fbc2ea832922ce325a65dc4fb093e15d420a850d097230ee3fe8836949332bc8dc8ce1149247bc6378c8d22aa127c0b491b320b210544c54c29984646d463990cb193516760db81bb01e602ea2ccc5990b3a30a424f8cba9493292461d51b9995e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474a6e2d14504b105de01f8109032203ac0bb8dc500f944be1a6826d0f4d447e0e885351885445e26f8d56825b1e6c11f812ca22b03f403688f8a21713641fd8452a197120450e50c9821207040bb49bd88f612dc4de4211a2fa0aa410886708f2300fc3c850bf839205421edc3db0e7522ce0e888b29db303dc26180b91daf008c2564dff9db237fc1388ed6a1771764339507b869e41ea857c7f72509428668187f799da1fda849c21f065141de3b9807ca0c319b4258488181d6220282dc5a1224d41662198d9a9f270d2c1a48f92a0a31a1c18086c895bf0ebc56f50298d0640562198d2aa013188c12b4ce18cf63382514c0b514512c563448b149b83079c6e0404781d2011a114c68b045132361d68c8c9ff704346db46a185e21a825cac3b7172929160e28a449b5b019c6d64fed8386310a7f1c7c30ee63f1603d80050495331604a8cc49f6b0184890813e9f0b04949424f1187721cea785c06108853aa615882da9d0302bc7e24e798136028426b4db39b6236ca71ad0b9215e11dc7564def96ae2eaa6f4c6e50dce047a078c0f10175377e2ed842d0bfd1eb607487ac985330a43034ddb87c200326e7c6f10dc60dc26e2d1af0edd36be31086f49b3b12c40064d778d5e0ac26bac1d5229935ae0de81b9021e2f5a6a4c061028534de0ec81b49a6b12bc0064181807206048d04b218e2a2c82694d0191d5e098c82b4d2792721d2c4964bf384662fca5dcc311177133c614a82bc8d4f017c11a42738eb209cc3534ce18d5e19ca668c71120b532f604e809f221131360508c4c9977079c1d14cb99972418478882b91ffd32e665c82b505763c2a65ccef9056e3fda657c759001a1d6c391463f8cae18fc5664ae195c246c2651c73b253a06e260ccc1914050e5614a8394993f015c0454c9d81b613ba64dc1dd02c12e262ec860118aa2e2264cc6830c0109ce8c08273056e1d12649c203055d23f644a80e0840b1bc410288fc991b0c4c1a04c75a2aa0f7c76a838e98df31bc4e7874f13cd31be3a3874b1399306634185d916de3062631c1df22992aae0198aaa98b34144754826920ed315603185fe80df01bc0dc81bd013a30940878d7700c20034626c3ff00710e061c089629897003c4084c43820e054261bc30105b930d607a8cd10c0d30ce3a38c318e9e273a1c0c381127130ae37c873b0dd21802614c4430bb61802613c30105620b5a2bac5750e8e46ca3adc72b22fa1d6a14ec6610539309601b8033231a308e5ea800c983f102c2564c178df2305c37c8bab1851307606d85bc97e70eec5f94c1b82fa06dc0eb811e98331764341867704062e3260bc3111a6930561c98920981b1d2c5474bf3a1a62e145f94bfd8e262d5c37a4bf3825e0d025f3c03f00f92f7e606864115352c7658e8e511ad63faa2b8c571231d0a1e10d828697b7086c93b45458a7a151487b4bab8e2a416a5cdc6010de20cfa5c6c2a90ced2e2e09780389713176433b92c10c012e1618a831700712d5e18d8b8490fb017443e4b1d96ae2c725c3d0bb21421d0c85c4b85863a00e25c1d0711d2e09a48214b7f9c6a14e47524b7d96fa40a41418e6a96fb09ac1388e8096cf01a46e24b5d9a520d0c18a803896af09d412f8e5e96a304e41a24b4d9d1e41bc134903a969305f40da457b8e2a141c18e86f48af316848618039026214a22bac5750af215ea5a3d1530b7e16ec0f28dda8aeb30546258575194515e62bc857717fd20ce41989b70b6226a2595cf8517552ca64e18b278b5226d258ed0211ad639e251cc06b14710a065f98285050209bc72e4b1b8222044c37a4b118d021cac39d4b07960e40841388e789453168c514402583fe0092583c26b0506397a573c4c10e752b863888628957f15844be855a952f0ff423246458c9619343228a969423087c52948ff982a1d2460848f3871a0fb246fd185199922ae2d0852890d7080c89d432996ae0ca242cd12d07e520d622f8626905f1c4437a86638bc2377a015c02b0e8e198a412cc590071202e2088d488cc7198c4e747c18c9a2aea3dec4290a591dae03184450e7b00dc11c46638e9e00ae01589cd0056165e3a589e68adb20343bc44b98ada26a21b7c68508190c860d189c4805700ac19089c500560c840d1c74b13ad00ae25c8cf50346272425c85bb07620dbc58385a103460c8439685d10b3a23c401589b712b2165c27b86d309fa2c446318c1b0442127c593886b0cc61cf45a645978b2e2dfc5738b9b1712127c11085b11699165e2e883090b2e1f0440589a91322273c24f8ffa8b2f1c0c3848c628973068c25c89c8897733b428844b9864212ec55184b903460dbc2ce818d088226dc4ac89991322127c5b382210f7a2caa25dc1a313920dbc0d184b9097620bc41a859716fe2b9c5a18b89170a127c20d82210b6213f43b58bda8b2f0dbc0d184b9097620d441787030ba22564184899909f61d7c41288591096165c5888def1835165e27d85b10b2e127c4c848358ba22c746268c31171a2d64570870909f222aa417cc63193a31d45b18c3d09fa17446318b2b173630943848221061246146f444bb8972068c1d88313071a1ca42b389c9136e266425d899089731cb41d885a30e3616740d1c1a319ea068c58385a10e960dbc1d8872d220623c44b189c311be27843a584b917062e2c5be849f1635) (q (ReplayFast.packedGroup 6 0x39463078e511163000400888b08937126c75a527fa36e3afa93ec1e302ca151c76684731da149ee8ad8ec6a4f3151435d4a2789c23b4c47c8d3f09d2289a14bc105052d49d613284a31d7549ce45086bf24e32104760526f8c260fdc270845aa4d70b3443e5141867e4504683c05f027d2ba65748d06a4d30a0c13a90188a93152429f86f4a4cf15342a99144a4c703ac0f6525d8042496606d90e8950b2a144d252558ab21bd2900c15d0e2a157a7e5c9411202049449d4f9387260a827b7c3f717653d4e0e18f338a6e055277fc74f156539760318448906303944184e5185de09c48b14e4b81363d4c16d4e3f83be047a71ec4b509dd382e27188569af7130c85a4cbb8e162e963579166971b005c2294b4d969a400c81d82631d1d2d365a6827104ca39425a6cfeb04fa397a583c25b236e338213cc2791fe60a14725427984f209ec7364a9f86f23e4c6874a8f951e2a7c705826b1c0d2a7e13882831dfd2a3e78992011c210a061408b0716992a1683e896294eb28646bc4a6981ee1344277453d8a7a3f2c1388e3c8a7b09f41328e3e86731cac33d86f706721cec44a853d0d924144081925509de12fc33886750de232ec108453d8d8a14f22a2c6f10cd635a229ed0dd22a60fba19cc53d0d5e2e9487991311092286419c8d7b24b236441eb83ab071a0edc2a28a8f14ea2a7c5428abb14d20f0c7b745458e9624e229ed0f3109219ec1f186c8867343cc898884924b219ec39586f706720f8c36486af23ee14f42c64339a1e644c44248a1907c619ec87991311092496439586f71af20ce42c6854507560ed411b85d9171935b66b68e5d1c4a09a47ae4e718236061272ecf3304d638626bdd2590cf61cac92e4d799af639747388d78a4bf142c236898497c717bc5f1525d8e72494292cd0f32262495e2c285ba9cbb35ec13b827d04ca397292ac8a12259494e44a912ca4a32c8c1db8140a49f26343a58988974b2e9423385532261023e07d808ea30f03ec0464b6f96de1102868c021006e111a7f4c4810bfd3eae09c83bb0b42461a776c6891f55337666e8eec9f57167c21c8e789ea70074017823a9e6709c41418f529dd70ae415b8f42997b0eac65e4ee98d1a434276fc6e70de2189a32ec03d0cba3cbc3fac7f50eed34066808f229d4f3ba47d581951e6539c6138828304fa3fa21abcbdb06ae33c272dc6111d4d393e0ca8eea9b4f369c76f4e099c12393c70282b51c15393e15b82b91c9d393675d85ef1d8d35e66bc8e4a966b396c3308e6e90a3221c22443ad813e02741d68b34849b21441268d469c13382472682bb1ce12bf63448afca48f1a242ff52438d0e22e2920c0f5017148fe3c58c8d00be0a9a886c2c5221948f625183f292a7254c4b58125120548e63a7892ca2eb041c0e88150990308048044b25990245d45924843a34a210a91bc0cb221548d626180f709e148ce8b88ddca4631db403d522f81960202916c7cf245715f43a78580a453124c913c0f7099e2a1a912c1cf1885165e2cb89cc94d329a409289f492af255c4858125132d2ca64198b29139d48863898376854f0a941538238a43f167c60c45c98e0e17227cdd03b1f360d3c83f514b83aa452a143c7cb050d487637d83bd1415486e10f837b0612346a90bc5430f11102e205916a918300844605215862a0cfa909c68b0c0140ae2cf84390a4d37be6f780389977078465d4d7ba05635ec72c502ba05609a41319000a0573fcc13a902a9c63019471852118e661cbc16b8caea05b0bac17382df205938c6033806b1c61483639a8737037121d68ed827510e92bce39a873905b103c602880f095b7016c5b84a4f95e62b6c10f8a4e9f67308c1ff800c9f5f01842934cf789fa33da670c5df19c12ba67d98ae9032a3eba905c6890c0d481e2d0852c8b0713fc2c152038d5e291a7d9c19715d13b760cb81911db93cf6176824e9e6b14dc7f6441f80860fe425b841f1e5f039403f4b1d85022c72777c59f0a5d3b8e771819503223bba771cee3032e3eca76fcedf1d912d165a28ebc9e5b43d4792c02301113bb67668f2f03263cf276fcf3b03263cb25a2cf2503263cd2574ceed03223b7a56ccad9168a086c5744ad9843e087456c4cb18c9e32c2900c2691e0d47fe1d9833b07e5476e02091daa3fb0a0c04151fb867621128fcc2691fc547de12d825706b645128fac03d015147ce3a389d6a3df042c0a851ed841e0aa28f3c1c311013e9623f84751f49477e15b82df05ed3dbe70f8f6f08ee3dc27bec1c51ef9476e13a807aa3b322a434c51d5871a1ca28e8c4811b15472e1fd84d908a9471e01e807ca377007c8dd51c183ca05928c2c063007210b48c251bf8bf646128ddc035088946e601b80352371245e48b874d122946e619182d4943303f450c51b78412095264dc115193546d60298142a367007c04451b1880a03228d1c82108aa466600980190d2d465e13e8e18a17719f485d519189c61ab2156c6870559463e0868162a31b078c0b2428f824a340a11ec063051e08f28c2c06304792d6e430833f0e6e2d6a8c0c3ad068545f62f0845f0c5945ce37986e70abd2ee637e8bb898331cac33f88b8971b17fc5c684bd1831459e2ef862896b72d6c42449f3876627ca8b2c387228127ce1c389f2a2af018c62651558b2a3eea89dc6130c1e4232899c1d5013a) (ReplayFast.packedGroup 6 0x75c75c80eb1482122c7634e4d83ca079c0ed8eb5041a3ae26d6ced121d2123c02a8c731c9a24ba640d0091d92095c7688ecd08e609541a3860901b636b46408ecf03ca076c75a8eb9041a14dc7a990e90f46015c4118e9b1d8d32068048ec904aa137c2998c811252057475a4dad9d9a078c0f38eb50aba3b3c29a892899b737f40df82011d76010466a8cdb1d8a07640f181df03ce3ae475a8bcb1d9e03ac29a807b1196054266dcdfd040233541048ebf04160efc66d8eb903aa3adc60ac3a91829336e1df8dfd0402335466b8ecf1da207941068eb499af171c4964cd59d7609f47684c818a6a06fc12b8255201218241a38ec91da2055423987a310462e825e7c4e109c613747648ecf1d96121490b4ba18a72116224cc34701b609548db82011d7e3aec04b82eb1742335c24c8dfc97430d1c12a802101b643a42054a61837e0bc427086790a723b3c0f08eb7179602548f246799b5a2e8404b862180263afc22d860919b5102e768820d9bfa03ac76281bf041a3b4c205827d1d762c0c6678c81068e182476484770cf23b3c0f08eb717961e9466a87a321f63b1c411877300fa001c22a84d9179d102e1068ed31bfa03ac76281bf00ca3394671919d068e2c0c75d804104b609548db807b0c12188431181f91d7e1db492d91451d920ba4954875d14c2137c7658ecf0816078432f8f931d6d46761068ed31bfa03ac0df919d1d760104437807b1d6e1db40f091cd1d9e055429885390a6a3b24766862313f946761068ed31bfa03ac7628c811d9211dc33c80831d9e1db40f08c4ba39a29b63d28eb6841b37f4075820d1d6e078476784e3233a3b140df80df01ba01946728ce314da09f41428ebb1d8608045818679199e0d1c1ad83531d92187437a811d17763b1c9268cd518961db2536cecf09c629b41a38b031d76215e42b8f33a36e025c75f4a6d9d8a3b3c07581bf23121a8604886a08cf303ac0df80db08ee14e426f8a3905e20b8c1748ed31d823afc362849d85860c1a106d19d037e37f404a820d1d921834270847714da127413e82011d7508360f5814902d207a404a919d0d2237f46728ce31e6600dc10682010412499c75d80c904fa189442b914509ba19e47654f33821646746fe849d09ba3b2c9188f32a4f71afc17e5231880a06fc06f88a11bfa33946718b03068e3354763806321be12046268b570c3a2eac87a449d821602540df849ca33b37f406182eb05e20b9475f8ec51d8208240f181df1d6a3adc1e98f339d76010413e886f1e4b0d1c12a43d396060f4c62b4e0b80ca0bbc30786971ac72044002923080e701cc96c4cd783b2079c75c8e0b1d9d19e633c840a8053082475f82011d7600bc0148cd70c4608948ce8ec899af14c401b80c91d9214e48a88ece94f70b7c538c1031d81032e1aa80cb1d851c7616f8ec10206478a07dc0fb04ae43a475a80571d8e18240a78eb901f63b441a38a191d9a11e404684871d9214dc7a990fd1d3509ee13d8ed085f30d2c0a78eb90386124417c8ebd03f60984176824901aa1f0c75b90fb02aa14c429c8ecf06db07842e042f9a4f603f41df814906f2358c6e78411042a3b44301827b08de335a0a7d2d51e4a3b241b68ed1114201b450c8ecd22b6053c11190eb1c9a008400f82f91d6a14dc12b8c7314b61574553414f9da23c9476492d514323b3423992db1d8a3b0c38e8f33029e3ad429b834b14de29ec6898a709e673b4496a8a191d9a3b0c38e8f251d92456c763836d25b63b14450806d068e088c7268f331d6a43ac1b580210e4a2b0c63982569e67073c29b8f330f46208c88b8a5b1d9d4b5676892dd1d8609ec96a52dd9da2088c75d827707d23b02792c0f925b9196e2438f2521b50db675e80f906da3b0432d92df9d924b76243808c8cb73b441358a191d9a456c76383f708e6184417080f921d2088c01d8ebb1c9a07ec32d436d94323af445080f925ba0fa41f0844f06d94b767668ed107d21ca41f08ec31d8a0d24137871d14f54b6e875806d01f2076400e80e0a5b3228407052d584463aea6bfc00f002235fa5dac1c3038a1eee75a83651d89089611280fd1bf908960fe82150c463b24768860901c6010423b827d00fe29843b6876f1d961d7408187bb1d820ad45da82250cbe4a2472652d38b823b3a968cec307ba3b1243ac2df056a21d2966cce519c600cc08d92cd0dea2eac3888258a59b00cc30d8256a59746948e692cb068e0d940aa8eb4a5971e743c38ec90c121164961c4771da14af67668ec30e4a1c7449b52bb88d6038c07e8dfd256b47f47684e7f873e39fc0f383d519ca338c95a4085810a4ae61ee8ec2a56b336c389835f0c3a1bd2959c60f1da14ac600a824a896701b425952af87224ab60c78184a55707141718810819711dc14284550196020a954c09705d248228f4c2e105ce3b048f48ebe8f3f10243cf52a7880a1e7a5ddc2d517754a960388ce519c6476c03d8ebb00760804021803905aa3b1a951c6111da14a7e07e8498a33b23e48ce528189be4a04767529d8932095a6b1cd6301114a665818ebaa52b0df4764528d80d20f2c34b86a5003212aa6dfc0971b7d2f1e07e8bc708d605aa5e3cbc701de088c75c4bc79da21afc1779293251a2f1a949c26b1da14a3630984e1240a49b422a80191aa94a2625e914ea503136476580a12229))) (q (ReplayFast.packedGroup 6 0xb4019802919ca338c070824d05623afc16f82e91d823b142598dfd04ae182430d8623044a3b447648ebb05322c0c761834717fa0d940658285023a3ad4003886f1d6d09360168027093200d400f803319ca338c8c5824d04ae126e30d8dae849b00d41c88499020a00a408c811d0a0e3ad48b58eb71d961aec30486231d92093496943a99ab6283c1d44499804e3af41e9c02923d10e1638e82e71d790e0e4538d4687030f7476042f98cd245aa14ec3df1d7109ee0148160849f0d341a792d08417070c082800317964ab42d9414981d601f207dc2eb0539037e07e808c81ab09c4768402980523af406a8dfd1da2093c760927501aa37f40a78eb905f23b3407d87a302923ad41058ec9090e037a105c0291d7a3d4c10583828293093c76080d51bfa09ec76880291d7a036c0f184a31d8a3aec87482ed03f6008c0a4824a85f3093c76080d51bfa12448c3427b8f8e03ee41180df1da203546fe80291d7a11ac2488487091a3b347648ec70c223a6c299853701f63b3a127ced101aa37f40a78eb900523af40df826b05c203bc06f846b0922121c2468ecd1d923b1c30883f72346093c26f87c71d9e208c0f284570a6e3ad20a4c6090c22436c76440df81aa037c6fe40fb83ca3ad206fc0db0119035676880291d7a09c406f80eb1d72075c0ea81d91d6a3adc762834f01f603543d090fb000a292c3b981490c123cf206fc2f900523af413881bf01be3b24308847723460bb4762820b1196020a06fc38504f63b2c04c80291d7a09c41e98ecf05f206fc06f80dd19ca338c7058ed307023b3424c924d172601ec7638ebb0076001454483fd21be1c4429f86090c321bd434b8d5f23160b9c7608c571d7d12660148ebd00d206fc06d876d19860b842f38ec0870300a475e827107a63b3c23f8380870b09ec765809900523af413883d31d9e0be423584851d9a0e06041876d24b6473465f8ec503c6077c75a8eb70a6a2f2c85f427b80523af413882f9037e09ec23584811d8e010c1e48ed3070a0b9c1c08ebe870b00a475e8069037e45b404a8eb703ba077c1c243c984e20bbc728427b880a00a475e827116e643fc304827b1d8e010c23e807f0eda46b46de8ebf07924442107c20f05610f262ef866d0c510be60148ebd04e203141e98ecf09b63b2c17c846b08fa126217cc3c91da603141e98ecf09be3b2417c88ec893309ec76343d380523af40df81e503ce3ad46d48ec48793031406980291d7a06fc2718ecf03ca079c1c2c49b1d89093e06980291d7a184426f824f1d9e07940f38eb507070d3c76242f9a35a473406980291d7a0be43048dbd0496093c75f801507063ad41a78ec503b2079c75c8ecf107e136c29885351d961e242428ecc8707079476784db1d960e062028a5c85f347343ae80c500523af40df83811d8a0be476781e51b523ad21c0c1d903c6077c0f38eb91d6a2f2c767883f09b614c48d88eca85f3031406980291d7a06fc26d8ecb080a126c0ee8eb722d6297432f8ebf03fe3e4a13dc4bd1939083607780ed1d72053c6fe420b837e078c0ef81e71d6a2f2c6f28ece82b30b9493d4149810211f423b8ec721be3b2207dc1d703aa29b475a4029841a036c01481e303ca3b1476780fb1bfa43a40108c811da61d0c49c40fb81f600a40eb8eb901d601940f28ecf03ba3adc0f18ec5041a06fc06d807b0eda1dcc3ba925b0eba1edc3e68765029209548db81f904023afc75d81792552215476084e305660c1c3628ed2829300a40eb8eb903ca3b3c10681bf068e05741ac89291d860e141c181f1064a16bc1c040fb8052037c06e8ce519c601040218ebb1d8e080412b82550e260d8c0ac8bba8053083475a83d31da603ec0148499041503ee07d82f91d9103ee768827b068e053c75c83d31da63ad410681bf253e095c07d87130c3a3b0407782e50d7e0f240a4815505fa1d943d043c99da60b940a78eb9068e08340df8ce519c60d541a98ec50dea214c3ed880107921d0c767854d0b750be613d8347029e3ae41e98ed31d6a06fc270925d01f63b0407782e514c219e47628355029100a675a820d037e37f410580eb00523b3417c815521f61dcc041840b88fe3b421e9c20d1902036c01090e91d6a082c75a802919b63b32105ceb903b23b140ed8ecf03aa3adc106820b04aa32041a38ed30f4a1a843d0420b9d72076476281d51d6e08341058209182a3afa014cdfd041a03ac1e98ed31902080475d804100f61db48e6840b037e077c0148bcb02a10f4e6fe80eb041a06fc5e784991aca0004001804123ca3aec17282eb08163b041e98ebe9acb083424c80eb037e359403d800f19a53596032820d037e03ac24c886f22da3adc17881df1d890be676685351d9e3934768414981b60524766853725bd052613d81491d8614c41068d651d9214e476781e71d8a373c17c8ebb0402333c640915e9acb036c2448f2c84f7036c6b2420d81b608346b2820d1b5a3ad406d83591d8643a402a827b1d7536b68ce8dad0419467606d8255004208048748cd51bf936b66d680db04a6052476880fb1d8209dc1ba8eba9b5b036c94e420d9da237f413e828505063aec7618ec116060d641aa8eb5041a0fa475c4c8184ae3b448048ec904aa0d1c30481bf01b632046d68dfd08ee248c7268ecf09be467475a8539174243f40aa519d89be) (q (ReplayFast.packedGroup 6 0x3aea065c47f1d990096013802d0052038425980251d920464769802d004e00a407080350196138c767855521ea41042758cca8197045475b81c101963af408c8ed32566032c75e8069022a3adc04a8007005a009c01480e101c64a3c3e980251d92056c76581191da600d48b5865f0d5649cc768402582b63b2c08c8ed308aa00b4013802901c2038c0128ec501963af403481151d6e02540038105006a184c27081011d72070434e928f0956217441086970f561f4c767916b068e006432f845b0d5a16c4453817a82b7046476984dd005a009c01480e101c6009476280cb1d7a01a408a8eb7012a045c003810502e23b24150815b22320f547678391039a45646a342a182e23b2408c8ed309ba115401680270052038407180251d8a032c75e81151d6e001c0828035019218241c192d282e3046476980cb1d7a184c262411988aa00b4013802901c2038c0128ec501963af403481151d6e025408c8117000e00d46728ce30ab2197c1538ecb0b720da417c86f50cd6151475f834702b607fc3d387bf24da488c8c19209054205c424d43698b721ae435e8ce319ca00a408a8117023200947628559054e3b2c22a802d004e03840718eb7000e04141b483d5072244b476082fd0fba46bc6a38ecf0aae45422dccce319ca00a408a8117023200947628559054e3b2c30488ef098a3b22153c6690cda0a9c37a4559805a009c01480e10232045c01a8ce519c61aec35b860911de3b242628ecb09d212c2262c455005a009c01480e101c6009476280cb1d7a045475b8007020a13641c18ecf09560704259c1011d7112ae04a885d23460d1c93e438380d202540e6885d0d3a0d1c3d583828937197c2ef84ab01920fec7644455805a032c75e83a986ba3b42153c3691ad10946262873a804b094430d81151d6e072c1df80cb1d7a025408c8117000e00b4019802919ca338c012860911de3b24768835d07523afc12682a70cbe19b47678ecb09be165494643a98396001c01a81ff072636fc6de84d90f7e3b2c911916b0cbe0a821aec02904d609c476084b31bf90a9e126866b0dea1c442e04025806a0944153861b022a3adc0658ebd022e046401680270052038417c86bb00d200a46728ce30cbe0ea437a866b00490a9e128861b022a3adc04a80070396032c75e8069006a045c08c802d004e00a407082f907961a9415387ab077e04140198ce519c63b3c1ae8ecb0b2a351c1c98ebf049a19ac32f86f509560fec764855901910d7675b916b00d2197c3368025804a3afa17ccce519c60d7476784df09b63b2476580c905f249521aec02919ca338c1ae8ec908aa136476544558d7213a469f86f50753155c2e0435d8aaa0322153c035022e04641288773022a3adc0e58095000e032c75e80690c361a740168027005203843f087c3077e00cc8eb80fd1d8237f413482fd0d7a0a9c76484d91d961ae43048dbd1d7e19b412642a799ca338c47792bb08c50946013802d0052126476981151d6e072c0658ebd00d2025400383a909361a7490487d1240a094429882a71d9249bc6638ec708d6327c9618dfc854f14c408a8eb7006a009c01680290aaa3b3c2dc85951d96118c820911284a3045475b8095000e072c0658ebd00d2126c94787d31496094476792b30e860efc0658ebd022e045400380330052464432f824d1d7e350c1a3816484a3032c75e8069022a3adc04a80070396126c9049205251e292c01a80c91d92184c1538ec3069228141288e99252609b400c8ebb1d8237f422a846b0ac50a9e8e080cb1d7a184c03481151d6e025400381cb251e292c1df8119022e007c0198ce519c60d1c1ae8d4304a2217437a8ebf03f64a4c6ae8ebb1d8217641538c568937045c08a84e309c213747678ec91d9644648d843a980520ea4388871302c90ea676981151d6e072c1df80cb1d7a01a408c8117000e00d40198ce519c61bd42ef824d1d7e07fc1c983a9054219848b58eca875302540039223257e138426e8ec922223b2a126c2b11ab60aaa065c1151d6e025408c8117000e3394671824d068e0dac1b286f51d8a072c1d48ec900d61a8424d85df1da6032c7d084e11d7e186c94780910f71186e013802d0052126607180e08753093408b811919ca338c1b586f50066187412b43858c3a189437a40078066126412a86791da60ea4764800709320414016802919ca338c1a3831d0e3a182430d849b1756046475a85c31d9e295c765866d070a3afa38ec4990d4300cc12b4679800e1264019869105e20bac7628ebf0cf2095412b8a470d020f341544679893200cc12a800705d63afc33782f11d8a1a441d4849900660d9c31382568753001c24c8ce519c60ea476586a10cf23b4a350c03500662f443118669063a1a8233cc02d00520b9493843a9800e1264019849507520c7438e8ec506ca19e43ae8ed305d63afc1548681148e095a3aec0350c46032428392cd023d1c7618e8007093200d46728ce305e20ba47698ebf0c4619ac350cbab019119e61d4849906ca3ad418e8347019e041401a8027005a00a453590fb0ee60e144208ebf1d8203841cf92bb023e141c87a45b3a0123b4a1d4c499049b00cc12a4007893200cc0038254844b351c76540078932001c76982eb1d7e3e8417883cd1d89032e18e811506ca0ea2003c49901a6030c01a801f004e) (ReplayFast.packedGroup 6 0xa7607e865a84f71c4c581417982f20612112c00704f5083602a808a8417071c75c41d383a2074c3dd417987220f120aacebf176a0d1c760820d000e00a40aa8ec5053a08940bc835906b60d4c75a92a50416334a0bccec102aa05e4762429d9d8a3afc04e8eb715ee0e4c45d415585be025c5da8347041a001c1b2835506ce0d7c75a8ec323c2055444892a482ab0d1c014876d0ee647343db815503e214c42d692d2844b2ed41a3820d000e0e4418c83c5100a024492d9189254a0dac75a417983d60efc1f8407f80fe3b0411282831d86333c75d87750eca0a7476282a11d6a0d640bc42a18eda0a747628ccf1d761dd43b291cd19ca338c0e78179068e0d6c1a981550a6214dc94a41798f0e3afc08081791d710a766678ebb01c60d543c3824f90ea3afa112cec1050601fc3b987cd04b60d1c42f407f80fe333c75d407f8082038c0a4807f1d7209d407f8ec082f709a4106925b0105053e2ec860482373afc6528eb68233122c27740cb80e200a445091d6818f11dc5d94073838e330a013c0251d9e137c76484db1d9637f4013848509da3b4425e8ec708fa248a013ceb919ae3b32012c0290b7d001e0398ec901963adc00384df1e6e3b3a003c0c71d9e186c0128eb5004e00b40148a5b1d7203840e180fd1bfa23240398ec9004a3ad40038105178228e404c84711d96435c76340c78066031c75e8f25018e3af408c80251d6a07440398ec90a72032c75b811d0236001c082803319ca338c45987a31046186c92580970132004c75f8ecb08b60e7c3048fa104b219bc1b386f482333b140398ec9020a009475a811911661e8c41191eb018e3af40e8853900ce001c30d924b2552188208cc0c702f63af2063c0251d6a04641a780c71d8904660398ec902323b4c30980251d6a074429c8007020a186c6bf924a818f031c76080251d6a0d3495c4119823200d404b80991d7e297476541198c36009475a81d100e63b2429c8007020a2f02063c0251d6a07440398ec90a72001c082820d044a37f40a78eb902323b4c5e08033012e026475f8ecb018e19b41584119841a009475a81d100e63b2429c80070c264a4c08c40c781963adc0398ec9004a3ad40828391073e3b141a788b3018e0f12112c20d004a3ad40e880731d9214e4003826902a74a8c08cc8212332116a065c0731d92009475a8067000e02540e481531d7a046476080cb041a18241128ecf0a72137c1e588231742116c235801907ee1a5c7638269193e37f2112c2251d8a00b408c80270196054c01281691bd201cc764824f09b23b2c513862c849f0894762802d004e00a4070802502d200d400f824f068e0f548c5829d023d093e04a81531d7a009475a81c902323b0410680cb0c12001c949885c844b04641278ec08233009c016802923ad032e0128eb502a63af4065834f1d8a0d1c0b48035003e009c01680290542009475a8ce319ca00a40b48de902323b4c76080cb068e054c75e834f1d8a0d74767820d0392001c04a8067054e4afc8d7810500521aec1ea866d072208921aec02d004e00d400f803324f20f548329150854f009475a81531d7a032c1a78ec5068e0464769816900e63b2401a801f004e00b401484d91d961aec33682a187aa462c6b440cb9d82054c75e80731d92009475a8027005a00a41278ec501964a0407081011bfa20e475c40cb9d820834065424f82a63af40128eb5004e00b401480e101fa04046fe8dcb1d71046630d80731d9213840a98ebd004a3ad40e4809500ce001c9478a4b049e3b0494981191aaa358c6fe424f804a3ad40a98ebd049e01cc76484e101950a762838c1c82a705a40398ec9004a009c01680330052186c12a8347063a047c28380cb09be038460e8ece8197009475a81c9012a001c08291e480e7054c0128eb5054e3af41a7834d1d8a3b0c03981c3053901ce1538ebd004a3ad40a9834f1d8a0d347618381004a3ad41508dfd019601cc3048007020a00d410682691fc643ec0a8853121ea11ac4589162854f05ec0a942a1890e007c045415784aa3af2065c0cb1bfa009c016802901fa0382065c0cb02a60d1c01982550541032e0ab80c501a201cc30480251d6a001c0828035010611ac87a853102a243ec7f18ebd0c463b4c7688bcf0195055e01a810501a2009475a876d239a054429890f500521214766853525a501ce0128eb5020a00d406484630a62121c6fe807301a203140a888cb05f101ce01a8463090e37f40128eb5004e00b401480731d9e074424c815680e7054c0128eb5004e00b401480731d8223ec0818ec523c60d3c75e4073806a118c2438dfd004a3ad4014820d02ae070c75c810100e50a8606a8ebc82af00d4231846b019214c40128eb5000e04140a88bc121f6000483b4153803e0a9c0a9808b1bf9054e1508ec1006a0a9c87a85070a62118c0128eb5020a054c2a18ecf03a2055c87d820d0c12009475a800719ca338c8fc8ebd070a188c08d8ed31d6e138c662415385423b041068035054e43d4766815321f61dcc768847f23f90a9e23582a721f61dcc2438dfd05423b0410692b485f31204768924d1d8d0a9e0128eb5054e074476782f902a7009475a81050a62054a17cc0290b810a9e0128eb5020a29aa150c02d005221020bdc0331e4905c6768835d161d056e1418ed0823308343098db9178e)))) (q (q (ReplayFast.packedGroup 6 0x167c4ca8c3101a6279c2c4898c81a72784069835a86bb1024232435b8ace14c44e18b2913ba13f467b881d2285034e29889e10a3e1cd469589c31652275c20b80d286b3190455d40cf8e6a1ce40678b37068509e65a6826f04f109865a6827904da098472c43559ede13843b342f98066007c11c42578b3e1c6a127c67b1406018c4af424b9fe209c472b42498836424a112c67b240633848898d6084171cac5ba41f1883617c20e9c43b1bed06762f0883482f711746b34179898612ba0b8c0a118f5001e0038f131dfa0ad4786415b8e6e0faa0acc5a918d1055e62885af18d90556638884d1905054e1d583ec82371ce41f640ff81fe27344d18569136503fe07f84b9133103fe2bb8f7e81eb1b94379837081c31be46c740d986020faa06ac6870d1a13c2069c49f0e0233da038c07101a9033e216843f0a4a2d72066c3b9062e04bc59840cb8dfa3c42042c42f1ddd01b637186e515fd00a60f9819d02ca37a2013c7c1191d009634082a50ced006607b80b680270ec439686fb1415004607a805b0176433c94b400f876e0fba003c00720c60ae4800400785760adc7fc400583be34da001c3b322c90006001834700223af400080e114f649fa001c00f00263ad40368dfd0002038407180070052006476082df05c6000c75f8ec51d923b4423b91fd000a312c3b640118002038406c83d2800700041718ec505be3afc1728ed305c23af406980cf01c2038c06b806d1bfa001c6728ce30c461e741af836706fa14c495292cb0ed90006070800f0202000403680e100223b2c75c80251d92004c75a8dfd010a3af4001876d239a46b406584eb004d032e3c48b730a621824958883e8023136c00840039d72021475e80131d6a01b46fe801901c23b0400080251d92038c03d817905f2000c76390df1b16182429891f921f620fa042c085253201b46fe80191d82038407191db049e1dd43b280191d82021400080251d920384071879d1da605647684085800203440098eb501c2038c06b806d1bfa0d1c04281711d7902161a380251d9203440098eb501c2038c0368dfd010a3aec08081031d723b0413a8153231205545e5876504123b442d980e102063b040808eb9004a3b2435f84e310a63b3c73f8ec4810b03840128ec91da2003c100806d1bfa095c00c8ec10c463b4c35f8bcf1d9a11fc49a84eb1245009626f8011804a3b3a007c06d1bfa00640ad8ec0800301b46fe800f00023af4008815706aa3b0c13f80cb1d8101fe18991808023021400780011d7a00440098eb501c2038c0368dfd00ca45b4001804123ca3aec1a38b028023001c0148097012a3afc75b8005873e4532000c011001e004c75a80e101c601fc76080010eda1dcc3ba80ff0f6e1d9475c82fd03860332000c01101c2038c0368dfd00f60214000800481ff46b48e680131d6a03840368dfd000e0f7c0fa8ec3225e236408d408581c2004c75a81c30965001603f8ec10022004c75a80e101c601b46fe8065102248248b68b670eda49b400285310106092c23584510c12119c764407f801e004c75a80e101c601b46fe80ff1d72070c042401181c2035c1d4400f80263ad407080e300da37f476281cf001e01fc75e400f80263ad40368dfd01c2004476080ff1d72003c5818ebb10ae055e0368dfd16063352008c00f00da37f4008827504d2055c75d82011d79004607080e300da37f40098eb51d8a073c0088da91d790046007806d1bfa004402092988023004c75a8ec5039e01b46fe806501c2038c008916c82f301b46fe804302f500460078ec500263ad404b800100223afc0bc8ebb0406055c0bd876d235a074c5818ebc83a70d3c124415780da37f4134815682f70384071806d00f637f20bcc00f00263ad4762806d1bfa09d40bc8ebd069e22d20bccf33001f003c762415394d6232c8ed400f81c229c40a980951d6e003c1a380131d6a073c070806d1bfa001c01481011d7229ac94387a1031e02440bc4153868e004c75a81cf01c2038c0368dfd00ca204490487b123d6004c75a81cf01c2038c0368dfd00ca001c014810102063ae476087a5148a3adc957926281ab08045dd407f81aa36a200cc10301c1004e0708103044a004c764854b1d9a01b46fe840b00da37f4760807f1d7a05ec3da822500263b242aa8ecf0a963b3407080e302023ae40e385c703e1004e760807f1d7a0b840368dfd04d2089429881530eda46948d680132546092c00c84568027054c3b68ec100fe3af417082250a6201b46fe84751d9a4a8c2a380131d9d054e0368dfd1d8201fc75e8269044a14c407080e302a63b3c2a38ecd08ea020a0a9c2e100da37f413480e109be054c0e384b282a70384071815280ff3b0411280e101c6035c0368dfd000e00a40af871506b20d8c761827f00fe1db4952407f84163b240368dfd1d8200a4003815f06b23b0c13f83651d8a0b8c112853101c2038c03291a51da211dc1ad807f1d9a4b3c76784df03a63b921adc029000e057c1ac82250e2a14c43048013257a4b3c767420b80da37f4014800702be0d8c112871501c23394671854b0aa21024766838508c611ac03f8ed08027137c8d280e101c601b46fe806508b6004c080820b10210a9e25a84a681c33b440368dfd01c201c44468ebc81c32284070406d81fa228403680e180520382150c05721d1) (q (ReplayFast.packedGroup 6 0xec4544496792ce0dfc4914a6b877214b453585030a0208b41138038978f075c0b24b158b4214a428181ba94cf070c021888083772c540dd495594ce0884528490792aa241a205c40b068523660c3836905f201fa44ac89511b1195e44a8656823f225408f48d1912a2342350c8950d41209644a88248e0322543804821912a2082334c8950cd112e644a84b884f3225413c431b912a0c6a0b8c89502e1198e44a8662905f225441740cf912a033a1b5c89506d512ae44a84aa8ed322543b44bbb912a2eea5dcc89522ad2ed644a91d6975722548de4ba1912a2ff257ac89515e92e4e44a9064971722548c24b85912a474a5bfc89517d9128644a84a096eb22548994181912a06025b6c89518992d9e44a8bf2898b2254262493f912a24fa2bcc8950af12d8e44a8b8496bb22545ae4b57912a2d5a5afc8952081216644a885896b322548d04afd912a2bf25aac8951c052d4e44a8d22969b22546964b43912a45ba5a0c89518fd2ab644a8aac91f3225447c4087912a021a59ec89521a500e644a8038967722548614b37912a43124aac12512a9237e3c486308e0b173c38288de95271a347eb48f1876e23c2548c3b70b463062326c64d0c6a2a4a320c64115212cc627e8456965742b485385951f8d0e5e44a839696431cdc9284b159aea06f2587c4290b652bfe44a813517152bde086816095ab14dc7224ad387ee1072565c22f0d162e6a560c68511192af6184832c94d729ac1a14abba02e3ab413190549513082c01543c18d0a2c8a122c30f048a0f041a84a7b827e0d0a160c0a7058129c631c8d8294db098c7c5453d8a7a3f3c72482631fb129ae379852c94c314e47c84a5d877a02d434682dc8183030403e48cb91961a5a52dc1390776481c525c6f30681032e34380ca948b0d2c1a48f9490eb21d48214a3584ea39a2517ca35022a2ebc0ee8d3c944f289c5178ca90c9e302a517c6430c723012513ca99158618dc565416f8b6216ac0b78a2e8e9b407c1368e7489331d3424c4a0f8de21b9c37686f30faa18b2505d1ed0ced2816187830b1685278634484390b3e37424ebc431248d258689886e30c05257e2d0852e92bb1b8c372858915fd23ee12c88a78bba080430046538ca6340232bc09d1fcd194e753819703223b6a328cb53114e2d62322c6510c8a194c6018657158119463288c1119622b4a328c6510ca6192454c48f3888e110c3448daa91db0ebc1d048d9a18614b2468cb211bdd22fe28583c48843142c0268420823f1bbc08f4097812e026483448bb96fe3ac245ac8b50392070c0e78fb0916b22d40e081cb1f0122d67be8f7891670ebc43dc2a510f50e760ef839d1ce122c606d84f48beb173c10f85f4914f2d8c2d88b54914b2d7c64748918b5616a45f7488d8df6229243bc3ab074121d61a68fa290df2454092896090d73bac000486183ae0fb23d3c7a70369217e87e86968f9711c43e5485d812e0b7c9044857820613d242ac57113151f2e4758043245d0a2e3e5828a904b1a2c41282291a45214e37386f10c5120e605a868d22f517d631c85f4906b40ac3778b14901315bc27e85a9101104760c590a5023a00d42318564905b07848cd48258bfe2bd41188606904308a4416481d9682284c0928b6c85db0394675411f823e198a174c2ed05d24072402c6e70dbe1bb4379820e897304048de440d897210320bbc1c102ed200607491de8fc30edc87c47dd8e5a48423edc0ed23f91f4e1db8e808f5b072c3d6479184d21e4236dc48510c90d7636d835c8bcf040c2f3437d8e560df20cec71103391f46163886a8f7b167c3de4273a35609ca3e6c207237d1f1e07291c6855b0c0415647c3807a3cba3e0c71122f91efe29991168f770644864475d8d0e1d721b1c1a706c51ee62488d3086cf06641b347ab8cfa257a3d3c1dd22f11e963438c268f3b041c43b418187620602037c73300dd1e461798cc08ecf1cb4657475b8e5a1d6a3aec3b5186d192e3258abc8e870ff4203852c8e3b2fa45fa85af17e11c061d591a08dab08dc11d820315e51ab624084ee8d5703cc6fa46a180be44f234bc1c923dd19e615b91f4898f01741ff84c7088919be1ec873a8cd711bc7b7435d8dc61bc4374835c8cd304dc098866289670ff48e441f18b9e12cc31990cd03e1196e343921c881b00ac346840c893f127c61b46258e16359c5818daa8c430ef4921461d8d1a2bc230dc41b2272339c41b40d9876a0362197c5f31a0a0cba2b0c7110ac116e62188d9a8ad72cac2b589988b67167c293457d812e22fa2acc5d716750cbe185832e8a8b464c66644f1871a218468b432b843e0caa262c311182d12e633f840c829f19f40a7435580d60d52259c569227112ae896800e893f08dc11d8687259109e61cb88d084c309e4130449b8a8e326a24cc74715a90c7638c913486371bc418e831b1a46366a22bc5cf0e0a1b5222ac3b311e510fe31a8b3c882f018486c84468813102487a440b804200cc09f43f186762f5a1e9c913133a04944ae40bd81e602f21e5c1251b8d0f1626f85c70a66114c421857c8753206c3b78453018a01f21c2c27d0bde02046cb8420870704243c8438189b62f621bec6811fad0dc62ff895f0bb645ea1b5c311177220921b4c10f030d0d9e08781d5030d0d8e079835b80b202e2069cc3113ce034c2c289b481a7) (ReplayFast.packedGroup 6 0x111a5fbc4671b652fd6134907897bb00d4011813e93c722c42de8b2921710c7618e89e297a3411c238904a9113222484a47df81da0b8417b87df24b649b47e248899f4e415c1a68888966b1adc429433f87662afc188833e91230b0c88d400387661bf4001474d8e9a2f741378b348e9b0a14136874d20ba1984829471d97a21c744488bfe97e700fc01e8000966b2cd47334bdf8e9632aa5eeceab1cea19847594bb79b6236ea264c6ef0dca13225d0d0bd20da198485b41d38a4610a40e94b9f939a15bc4d94b5d876622845ae4b939a6208341a24b91887213b25bbc68911191e9e698820d193e0d0c379852a875b1e9c5fd41598dfa0eb41898c8d0bc22dda0aac15902a9279688789e48bc71bc420745e18de217842f1871382660d02001c00315fe1c4c58d49e397220e344f1838d0ea227325c8d13517131634394484d90ae31141f9415598be32842d8815482b321340ac81548f4f1d2c609433f867e0d041b4c05f21cd0b26646878b06260da416487a696ff423c81e861121310e9e607874b17f10b2616483a696ef146437a4b67871a34425acc6cf0a2117262ea869f0b9127ae343809f1c95202e7458e910cc239ca1dcc22f1a320ee44f5833f084e10dc5b145f18ba217c4405875e83a7074c1a04b5780be38525a8c21f232904d652d8fab085a04d22e6c08d1a8234c42e64b4b84b200840454b49826e04c457a486f90de268233ac6e70ce9289e2388e8e815f02bc47e411782c6059408b8c1a937b03944de41d38de6074a0c1c02d030508461088a268cf3039433c4b218e662c8247fcbdd11fd2bf62158afc900b47cc5a5406f8e6201ba215c5db08550e6e1cd88048f7b14043de4b45968a483a5a3c1ab0a4205025a2c01f11521ccc398872d00a2014c0dd4b3780ca45b2014c1ab00512c663968b92870b01041c24aff862245024dec04913791e961da87a48f3b00fc3ce43718d120dc2565c0ef2555261e33e8b888ba7261c5bf413596ce04d2209c4130ba617c255fd18f02c60c5c58f4a87a15a42cc2388eb094f7427c74b84712139295e16a806108910eee1dd8b5083a70c5409981d316c5222683590951112415a51ed261092528be111923c941f079c1ea4939859a2e7a430c165231a218249ac3090af523661848b7687631cb41d848d18de61b9c3ea8852914b313c28343af87722b2a0c1c3af006a007c5ac818311f91b7e36f8a0e905f2d1476e8e4f1f59055e0ab85ab18b520865a98d9a8f4f1e2c18988d88e9f00dc01a8023047229ea37dc6830df2449a33ac6f3062e2afa09ac3bb140e0d1409a8b628c7f08ac59e8aff1691180e06d81f507aa12aa2c5c33f06820be4683440b862a102a264c4c9166d0d4e1a982d68af7049467740f381e60b622adc55b09dd1586346888c8ab703dc16c44c598ee16a463244b9981a2a6a22ed1d10c5510ae215924686d72c6c09f436580b6017c0de435f8872491a1accb3b0a4d0c6e2ed850122490c1e49c874912690046008831c849b180c30386ef105d05ee345882080e3036c183402797e20032008c0110e8e1d3c1ac8c968023009c03888a10d0634ac61d8427002208ac0bd8aff000505ee013807109ca004481485a50d0634ac2758b2317e60f447d94011804e01c40bd86831a56109c21b8c3b2052228418d86f909d60edc5f983d103e6308c0078aed07da004411a8aab25820fc44538b910f4e48820bdc02700e21a0c695843718761c4c814871909ca228418d84eb17e62a1c1e8824d046a0d7c453817b01fd0936341905106020ed411486af0c82093416c435f8d0634ac2758a872052050421b8c3b0e2608d44538d67244211742418a2f21da337451e43539e960b62102c6f104090d1e1068c9f0c0d094e59e85db098908161028600844b364c0cec8a109720362038c0710e8e18fc5ef4071804e1c646e48c3b00c6175c38986090d060d1c4508071033a0d4c6ef8cb504a62c6437d8039044a16ec8a78fb30ef604143c190f506ca1dc452b86c086a706746e48c3b00c61c4c34186f91142110c20091210b1615cc1fe8d6716321e045db836b06be0d4c06c8204833b372461d80630bae1c4c37c88a1087210ac2c58573196a094c58c80390f022c6c001823501eb0ed42658d0880e3372461d80630bae1a0c37c88a100e203d46ef84ff17423ecc1e8925317e603f407b827281eb1c4c22184010b261f040ce845f0ac2156a038cdc9187610e42c9857500e208343c040719142372461d806308562d5c37c85d70e261a0c2bd88d100e243045a38b9101ea193627488fc8c9700dc01182388c831b14275865707dd188e00f80ba8a0f229463543778a52122c29642118c961934325864083d3084433a415da16a003207ac15d07a21a14389920122e6157428386dd01ea0ddc0c5862303d20fa43644bf3914223f2013c747004d2fc66da8272804f1d3c01346fb8df62cec5d04bed89d623f2099c13b02652f2e16b8bcb05b11586311856102ba16fa5f4cfaf0a510f3639a86c8826704cc01c4153879a054a5ecc21524ed20be39a85268a0b141441744fb821e04fa25dc4fb09764a125e8c71d0b5616c45f54bcf816a168c0dc4a478e962fda46fc8df148d2f2e02d823a912b46ec44a4a7189fa29c2544c6fb20b519063208c008763196c37d85a10761236646c911c8763))) (q (ReplayFast.packedGroup 6 0x2fe3a48c2c808339942368e62805b00b43078611211d00b6819860d207900965668e650c1a39ba001c0df005a0ecc37e80030d7a082c01289f309e23b842c78573017e0f34357825b04223abc80c905720f2010403d40bf8006009427883b3005a3b844f98301081609544904025805a0ecc37e80030416054c012838d07d2163c2b983cd0d5e119c43284cb07a100960a983b3004a0f9c1f5402582a602fc001819d005a0ecc33d8c570d8a00920a9c02d07661bf4001820b0e56054c07c83f3079a0fbc2c78573070e0ccc357829908ce1c5c13f87ab1b6608444918eaf17ea415a13fc0631401054e01683b300060c040a98387071a0f743628b0306661bf4105872b05c209fc76a80870e2e0aac1198a010f550aae2b9858f11c208445c3898c84ff15cc2c78c532176247a0a9c0030d8a000c180802d0cf61cac1d986fd11ea009462b8313247e32340a98b0305c21c5c2ec836b0f55009685d86730de2162a001c0250b1e000c2b9802d1dc219141d9840b13e62fe418e402589e2000e0018025017e23dc63a81d510e502fe646805f027e043c76a83cf10e500960018313005a1bf447b82ab067623fc13f8789004a362c3d540258ae6163c32289171fca3ddc0cb8f1d00b61f441cd8965004a02fa13fc02d00060c4c47b82ab0b1e15cc13f872b07661bf46d9922700c622cc223867d07de36cc31784cb09d909fe1ee827f10ed0aae00183130766323402f813f021e44241f9827f82061272128c6b90ce5000e016839d0556000c2b982af07d20e1c2c786451d5e41e418e82691606415a001c02d00060ebc115825080070aac2b9833f055e163c016872b0c8a4254757831d04fe09b483c905707c22c0c6678dcf00050c7624c8936855f0aac01686fd055e0cec199831d073b08ac117825185521eac33e85d90e560ecc37e8250863b15cc2c78645234e3f947bb8917032e3c7402d87d1063a0e6c33b89650d0202fa1cdc72b0dc6177c4718bf6863b1e242638db2855f0ecc15783f3005a1eac33e85d90e560ecc37e8c5704a323541288b6e855f0abc19f82ab0ae60ecc3228eaf1fca0fcc7d381c3212a0ecc192929718ae3c7401e831d05f22bfc581888904da415a18ec2b3045a1ecc0c981971f9213ec7bb42af8b1e0aae1c68b8881f30ecc1c683f2805b0c7401682ab1a821d741d9840b172634c4046838d068601fc06d830501f2163c2b98a23055e337465c890085570ecc016840b063a13c42c785730f020e741cd83130f1601fc6a283c105550e6e1ce802d09e2163c2b98781063a0ecc1cd86830e9a181a1cdc02d09e2469c2c785730f020c741cd84410d0a132c591439b873a0c7401689f30766102c27887a504aa211c6bc82af0b1e15cc3c088530d862c8c1cd874e908f0c7401689f30766102c1ce87a504aa0fa4498868317350e7601684f10b1e15cc3c083b3081627cc18e8255073a0c4c3c5807f07822e5c468810f07de35e409f839f00b21d3e65c891a87831d740d980ca873b0c7401684f10b1e15cc1d989f3081609543d2892912620fbc15787810e9e11041ce83c08e9f0c7401684f10b1e15cc42383b313e6102c12a87a5125224c41f791a7114236cc87a874f00460cd41ea80db016e28ea498c02d09e20c741d98920925300b4278858f0ae61e0418e83b30d06181c64c8d090de2176c1a184cb1e1524862b9858f123f469c470c7810dfa1b144a28a9910a736cc23388530e9d211e1d9840b13e609542788261108d23461ee82ab10ed20264048d851caa09a47ff4809a04e28d47f7436b80c20daa2eac931124224a4499892d123e24ac2ea830f1011211e91c8936873b489c2658cb91f6a0d0c1ce8cdd12011176531874b14b10e6e22e887285fb0ab406c839b1a2d00b6106802d108e16348ea857307660c743c082fd11a20ccc1e8874fa1ea119c6e4874e91a3018c223874d9a1221cc2658c9c87cf076443942fd908e16348ea85730f020c741d986fd05fa1a0c34286c30b16110446842fd805a040419f88470b1a47542b98781063a0ecc37e8b2310e6076464e911b07d6132c36288e10466372492383e708ce373c17e8db314de1d345bd48e18ae61e0437e858b11a30c444688bd0908f00b418e8301044e08b40ce838d0b1e15cc3c080cb11c204044398af309de07541588c75108d2fee373858a97a32fdc8d34a3b91fa077c1d3402d805a12e61c68c6e88bb134464e43d19b66469a170c6c50dfa18ac5e8845d21ea1b8c6cd874e80f70b8403d402d805a0ecc1f983ed06824a5c1ce86e71092163c2b983a799ba28ea016c3b3063a0cec02f91ff1b260cdc09f8035005a446c37e858d11ea0f4458184b908ca0c1438b83a689730c741d9833b066e47fc02f813f005a364c2c583d1160637242f3845c87a30c741d983ed07a221621d3c7290ae61e044a28a011b6612e43a683a69403132c5004bd18d8a1024315480b8f1236d23a6c9450d8a2fec3a68bd11a3a09c44054bfb897e13ba5e8c74d1d052b363078e5a956b2ad43a58acc9533132c220474795361d1c54c42e785ce0bbc73b4b819fd63c0415c901c948f291c603434d97a239a217ec2fd069a41ec7cb434d869a0d247cf42fd970240fa03dc0ed04d20bf498d807a953f2a7c6878f99069e40e25fcc2551a51000e1c380028e7b0c9c16044478e7a) (q (ReplayFast.packedGroup 6 0x1a2c6d5445f8e222c62223c74b1565092e125827d04ca39aa214c4a909460b62205c799214a157a1f3c9fb1cca097c73e43d180b624e208fc6f1023d0f0612c8e0124290eee8c6816503ae2bb21d7c92d06fe25c21cdc22b07350e9e33e88fa873b040c277439b95ea20821cbc5a310710d160dd834511b504ce2168132870f21ac7a0434580ba0d121b9c4cd0d1d0dae53d836b1d2611dc84d436b88fa11bc74a43598d9a36544ec4345837602ec06d914c86871ca407f41f192da25ac4bc897512d225cc0f88970828f173c30a81470be50b861708c41187d0cfe37985e285c331247b68c4682af055c1704337a202273a19acf8f08ea38aa199c72b06e50c76487874b12310c6e2b78970862f13f43824315a54231da17cc2f902a90c4e3a58c9485fb1d2c4ee42f985f2055c3198c4f0989055e0ab8c7d0b52319a17cc2e10c66141a170c157192d0abe4a3874b12a10aae59983ee800712e4001827f9a1a31ba13dc45f0dbd08b60e081c30d322cb436042278ec611bc2da421188ea369a0e9c905033b0f0c48c415982b236920a7c5951d5504ee27486a91c7e23f209ccdb31b62370c5db4135848e244a065cda71b4a11c477180010196064c795412d99a2141401c40f9820e04b462140cb9e7211c479d407f9af20c1a001c00300fe0e34065858d05fa296a065d1d500ff44d4001807f0b220e34065813511e9032e065800300fe16442c680cf071a0ecc7d581390776074c1a0876b0dda1882067c5a10b461102065c07f000616441c68a5b0b1901fe8ea8c6e80070ecc00180f9071a01fc2c887a680ff03e41c68591027601fc03180f90676089c00183b3019614a437585011582342422240cb800604ec07c807f071a0cec2cf80cb085a43d413f85bb165238d48d340cb84fe46ec9138c9d10ca061c1d3407f800603e41c3813b044e22841c683b30dfa164413f878115820aac0a7807f0a52342459180cb026634841fe82550f021b0c4a2862b042208b203fc3b3000603e4450822702760e3413f85910f020aac0a783870dfa1cd429280cf068601fc8d386f10dce09fc2c88781244e474486b875d0dbe282c12d82111a52175209dc0f902760cec113838d070e000c2c88d510a561bbc6cd90f509920cca09dc0f9071a09fc07c838d0b2203e41d98003055e089c450813b071a149c13d850103390abe1d9800301f22284113813b071a1bf4398859f0b220ccc13d8db321ea0abc2808d51066a23ba157c3cd193a210213dc5bb0b221c7418e90a9202e3364756413b84f604ea155c3b31582008401b88c116ba1494684427b8d061774302413b8d06181437885db027508b678e907920323abc15d92691235089e07c838d2269067687a8db282b709c412a905482b3194c131882e829f1bcc280813b82660d0a07cc3b3172603e4395800307661bf409d89f31a2e0d1437986e70de2056410582e10a4214940a783330cf61abc46f4159827603e42788ee1234e1914155822d027703e4395800307661bf40ad867b041604ec28d8525191a0d0437386f1062e0c545dc8225141504ee0ad800301f20ecc37e820b0f5605642c882af033a1abc670813b20a238520acc3b310920564394415b81f2000c1d9827b00c6089c450815b00c61dac17c8e150cfe0e5c86b8676844f000c13d80630766089c19b42fd8766212439486e70a460d0213dc00301f21eac17e864504f61eac325859104fe3abc18e90f51b6109ee340827b04fe2ca418942fd81f2000c1d9921f09d90abe2c882ae85c31bf43ea425792ce262a0a9c9b3138216c44f340f981f2345c37683b300060b8456088a1193a21cc42c40f985c20ecc00180f90b2209fc3c08ac102a6095c031876b04560bf212bc2e1000603e42c8827f02a60abc6e4864b21ea0f4207cc72905c2000c1d986fd10921b8437382570682148439d86c710ca03e2157c3b3033a0ccc09d822b06360aba17ec42d055f228415742e18766213213fc27f10a90b262d98eed1675056e115842d055d054e001815305fa056c1d98d17062a0d1409d88a1055e08b41d78333085213b20adc15302b508b6278859082b7345c18a82fd13e6095459a415382a608b4113822f00060ecc164815b01420abc1ff833305c209ea164cd9307ce03620adc153045a089c117800307660d6419f80030766164413d80f91b22056c0ec82c911150cce8ea8211066509ee2c8827b0dc221221acc003045e054c116822707660b3c6678db504f60cfe8ea821106660cde276842918c20aba199c31d04fe2fda18ec8550e3a0c4e2dd90b884f70ecc2c888491fae056637385210681054e0a9800302b20c0413d41598766000c113822d01420abc1ff8b3b063a16440ac80f90e5e056c0ec873506250c762d984ae855f2d8c389427b81420ecc2f087890d6e189c13d862a82a70894157815285c31a3427642af844e000c1d984ed23a21adc157415382a6000c1d982e10e5e1cd40ad83f303b20c4e11682270dfa07dc06b85e114d62cec19b85270dea1c2c2c842e182a608b411382e082b3000c1d9859101f21c2c1f581d9155a0b64945815905610b860018c4509da03e42cf8e790b220d620a9c22700060ecc18082cf02a613b42f391d1055f10a46308edf0e25054e001929702a613b2155c9e304ff15c45cf419d949614aa0a9c59f09ad) (ReplayFast.packedGroup 6 0xff48e890ff0a62102c778854b0a7e40e47c684e3038e2cdc6f88b1d020a43dc34c440ba3a212041fe90ff21be040c81082e50d2203f472f80f71e0200f404981011fa2361c6c4840b143a3e3421884dd206a459c9444431838614c41fe80e301ae2cdc6f88b1d020a154c34c440b81fa397c0808fd1206e040c81082e500ca03dc780809301c6036c81c85c709c6071c457818f0326102c7dd43e7914e09521edc38d0b2221221c3c1e50b810d967a88e2504c63d72199c6e90d16484c2ff8431099e1ccc199808f23510cce25e82c3801a2fc45818299046319fc3b0422d845a1c820c0c2310b460ef43458181185508c605080d719d20d920c0c42b077a00e40c08b8f021e2f3a0c0c1f3030212846924181816a10ac11882290666168c34582c303010d96514843109e9060637c829b218e0f6c0c043338b461be41de833285df19cc258426b86020ed4828893f0d7603dc43d42678bee201c5ac4257920e2612113c3e7101100060008386843300844f641ff9f36291443a41f5895606260fa88fc80d33644637404f86ca08d2005c023006a00c401b872d0e56002c0458189009e1af412a874100d207fc006877b1b6a2ce41588c6301321d640018dcd0fba457415988f917561aa43c191dd2476136c17d41ff804600d401b8495044d013e01b82550046022c02787610e82206410c8db503fe09bc2da42198046022c02787610e8220643c2872b0e5a00dc3ac826703fe1dec15887450cc22b3c3a48ad083ff1e143a086e90dc21cac24a91110f2a18c43098ac6809f206410c81890046022c01a803703fe36d4027822796da089c3ca41ff8046022c10c87410f0a0bbc034872b0e5a00dc3ac8257001a1dec15883df09ba000c3a287dd0e4248ec0ff866122ba08b4159857c84af1e143a086e90dc21cac88886310d7e16d210cc03704a90626011808b006e06241d686e90dc21cac12a88190f0a18a460441898046022c37081890ec2212412b41898cf6008c045872d006e09543a0818914fe1f0426441898046022c01b867b04aa1d0437486e10e5609ac1ee82191b6a013c2db874522221e541c9862d0c220c040c4829515f109ae33d802301161ccc397872b0e5a00d401880370eb20ac4135874514de2a5454d8a8d052a0f0c52885b705b22ce463188f9101745dc41547c18dd21b84120826b0f8218b440587588cf7008c04585b489932dac53f8247175909ee018827b02590c7e2eb870b160632d2152cd2b1de21892143c63d05ea091c14385c484f3280c54887ab00261322058c67b07560a9418082ad11662f2c6f0858f00b60c7c13c80b10959216642c8bee90bb0bd41ab48598e962faa1abc21b06ad215629985391f4d214e0838a78909b2fcc03e4847904221d441cc26f050a3982410ce85205e09c483f47d192f61d2c4b847b38d0632146a687aa8f4f1e9c3d98ea504d639923d9c28304d2413a3d3d0751cfa09c481247a580060e3a0e9c1d312051dae5c1876b050609c4811476b9cf609ac73040f395da0ed407945db9b36176c2ec84b08eb701ac04c84d924111afe35f860f04d62b22282c1bd0372043c8da443796122a845a7436f80c6017475443458b4222ac4af85030689087610e895482ff3a2c74685951c71004e00984e502fd054e6198152862b0c544528c6482ff004c1b78e1500be016c629809f086e06d40bf8bec886f07cc5f6436f8026080c04f836f0f56018c2138adb09d6314c21b8bed169a141411a471388c604e21b7c02b1925004e63786f70e261a0c629836f0056004c3d5824f0886000c8ae4713800608da2abc71308de11f4722454f8a9e155c87b45538aa6153487b474f8bbe19cc62b82c3247e08da3a1c0e910b9137e8e691a50a72137c5c68de6862b229418a46ed82c6059400f9258897f12fc57343e78dda1d0c3a6825f07ce14dc715474d9ca614dc714474393f609d41348d8c8ddb1bb429b8f8714da38b238ec9b50e9226c238bc5391d591c4e7ee84771c851c468db8d78826b04d4481470f90b614aa382cafb030e2e5a37ec68916c91bb61f38ffc8daf138c270908a8d9b10e49054551a066137c81c45418aa215045af8a5714790a7e37c829e86a718544fc4039845200e41188afc81e703cc1a946c1816e007c02d8afc898b1a0c37c89ff0e561312357c5d904a11a66031803885730ae482f435d86ba2a5c2ff429f8b460a7a2eac5d50e45111e2238ac48d1f322c3a5875119651a0656b8639196d19fe33f8c6e843b087c10e8adc8cff1c3c8b4467d8622281a33ac749139504c609881bc8003000443582bb1ebd1916492841b124d178e2f1891b043e24ea31fcc5d0e8518ce3a58a848c2f0bf44e346158e9627d2302cc5d0f7904de2808579087604dc29745f3918e11142954313862632da2f1c2210c2d17861ea83ec8bab1d6c3ac41cd839a3dec0e88fc2839b07240e68f988b231b8436b458f806e43520dbd2c713ee06da058c2a515be02c449f458b86162362288c41b0a210b2621c82c88ae70dec5a84571862219d22afc739164114062808b0e8a3725744434507a1ba00346ed8273239e20aa282c0dd0c7d0d562378354870b11f41c244fd837206f40878c6289af34146d044c98bb219f46a68676898f1bbc5a49206898b12bc6ed44b99ea23d9c13a8e24886f10dc21381808933))))) (q (q (q (ReplayFast.packedGroup 6 0x18240169151205e438c7e88acb20421ad4362865f054e13ca0a1c1430a62159c06c834282873e3481a8083206213242358143090e40cc885881b103e45c487d86971f760ffc0c78199033e3f44780804901ce37521ffc4c908d6121c819910b103e43ec34b8fbb01b213ea0a1cf8d206a020c81884c908d6036472f804302860c443b691cd0d2e13ec7dd43119cbe02043e3828104c24a5c7804143810640c402184c908d6063c4de8f01034e067c7e88fbb11960522041c4c908d60364030848b091a120481b8e5f2066020c7c68537028640d417b910b1e02207c91390fb04a7067c16841439cbe40cc81b8f8d0a6e11cc07181428107018406c80e3010612f40a1c3ff09e61ecc224408381b20434030813f206a13242468e5f1b12361c06c88a104a63f44075810d091640dc240806108d6050c04180ff1b02463a041d0331cbe14c42b882f72216281c780882324d61ddc140808284a7043403081d721ce11a47fd81430e2a0c4433e825305aa150435044ff98662ae2229d1a5239a114c00b81508993036447a84c889cf493481d44c9899203642c944c9a06e03642ba8cdf206e03642b54473899e12f478084e72069102e29890f487db18d44e641d990d2397a06cc0e301b213bc0ec83ed206a102c204442f931e269a205c46b20620fe428485310b0606cc7808049096e107440787d9234a1ddc88587c72066121c72f43ed87da40dc06c80e309de162463744098b762ca481c43ed81b2038c27781d90a12159c2568c1f22260fd429387392066159c23580a109264a6c7e883c5207244541f641d9a1ae07621c3c8a106c7038c47e41d983b240ec2468e5f08d6036407186ad2066148c81b852500c2142481a8363207213cc8f88d871b12442c27388231e021ddc57287db128a40821b1c3fb0a660f142738fd106c63c02189c8430b01076606c80e309dd054e619831281b3038c6c38d8901b240dc28081d92066054c21780610a3a133421c90df21fe22343c683b5117a022472f903b04c213220a9cd871b1240c42d986e50de613fc39284090f3e397c1c3910502a50e1e372872509fe3e341c3840b1fa10e1e878815382a640e20ecc0d9206e14240ec8fd1070e40c42d9846d07ee13fc1e290390b7a06fc0f081e51f763e34085853702a21e8c3f1922a870f07647e880d9206e142426784bd1e0240d41fd847322b6397c23a84e7078a14c41c3903889cf11d417b4473897a40d40ec8fd101b240dc2848f8d09ce11cc81d44e78a6e0fec1e2910b2072207c2df90fb03c20b4634b8fba83b303646c481d9085e147426682d111190d9e23a853705ef48dc3e342d1a06e038c8ad8e5f08ea35f40ed81d7131a40e4870883283b340dc81885b309fe43c41b38ffb20723eec7c6853510be1efa06cc4b50a12038c6c38d890f72148c72f903100860bdc06c90331a3e2b4c3ec87770f8e01f478080ed05a2408206cc5190a46167c2428c450d0a2b040d48d7d03b2000c5b080d90c0a297c87f846322f647b467042f7a0621ee472f8fd109560bda264c47f0e8d102e2359037096a142402181490eda1dbc8e687c5083a005c41f853506db16ec81c42f781d60bdc021807d0eda1dbc8e687c515a6107481983f5002e43d4298854b107e3e3217bc04308d6121403e90330ede1f145694113828204f4089852685db1244172c0e3011904160bb8fba8203327c81840e3820603dc07e90211e02397c071879105d9038e172903d01fa397c0808fd101ee3c0407180d71b0e3624082846b0816128481b836d1eaa138c264852321be0ff48e880610c3e1864479853f05ed138e72f903309c311dc81d44c9a06212ae23e903a894311fc81d440b838e070c24d90391f1a40dc23d8475081640c2082c1011fa204140e381c52072454c817440ba19640ca082c7730f6e04047e880f71e02038c082836186c23d52082c10501fa1284255840b21ae124a205c10301fa102a255c0fd0206102c20287750eca0b9481e80fd01ee3c04081902109ce0a048308801203912863b7917101fa397c07b8f010206408481a84ab206612842408281206212dc521841f008e0acc15b85eb1fd62d5c80e44ab820a40dc3b691a501b6442c29885330b8240e2250c0fd1cbe040c810879112450416071810301ee3c040808fd101fa126c1b68f55020a1214205c28112450db63b987b706c3065c0f64105a0661dcc3db876d239a0b9481e80fd1cbe01940808fd101ee3c04081902101c6036c1b0855106da14c42a38f8d0d2e05447dd810523863ca21b6c36d258a3eea1b0c76d234a496c0498acb0e8640bc80e83610a62454481c84df15ee3e321b0c45311d6442c1fa9031206a12f483042e585ca441c81c42e585ca40c4081902101fa397c03280f71e0204047e884e3038e2f4c92d8a5520750bde58d86a085cb040c81082e501fa397c03280f71e0200f404981011fa2038c6c38d89081640cc27084a1206e11d40a4876d0eea2b2c4088765205e071c0e081c320723eec7c683611fd60aec58e82f686c3045406b897d19361c541b0854f17751286205903309c2040c81082e501fa397c07b8f01007a024c07184a10f222cda250c1011fa2126e0e381c1038640e47dd849b1f1910c62a38f8c8817040c81082e501fa397c07b8f01007a024c0808fd101c6035c6c38d890902) (q (ReplayFast.packedGroup 6 0x2e920b6c4850f1206c43cd9171080a121487f8b7301c645ac96b81a11fa22e94622402d805a40d2082c0131eaa075c0ee81051fa100b62d3903700263d5472f803f01c605b4277846b00fa1db48d291cd223e3e340d992890d5a40cc2a8903b0a660e1c22c81bf03c600b451c902f0cda0ba20d9d03720621efc889903282eb038c227416d80263d5401f80e3096a130c25e8f01206211ec02c8197032a3f4432b8fba818f11ec056c50b1309021e91b807c802f014c0098f55008a01643e3884f096a1db43b782b3234a47340b6823f0366408400b8fbb021202b40948509064a1f3411e81c10bfa004c7aa810901c6076462b8891072219c43b481bf02e9005e81080631142004c7aa8087038240f40ec84b32066031c1fa80171bc639720ecd03d0bf642ec944903503b240cc24083fd15c2437a0ecc3fb018d07063628cc8810f408410a80131eaa0a34043903903b204a415e87d70fd2465442981c083b3004c7aa810703833e340ee8bb483670acc0318013056e40749608203191a0aa20d8c0131eaa14c42a591751f1906ae016903a812b004c7aa80e303a2310c3cd865722e237747e8404980263d547dd81951cbe039401f8065021202540719031070640dc96b90331a3e0fdc42787c70eda1dbc0b6875322e207e4024817507220a4c154901c8093004c7aa819501c6072c8178b4d168201220d4c0131eaa038c7f6879b22e2377425a84b7119e40c207fc0131eaa130c0d08f010efa1dfc8f587b703523eec07f8d59254e3e342988fec8353039c0098f55032e07040f640ff80263d5407f81e10b8614c42a38fed1f1903fe81980131eaa038c81c81c701fe310c0d8414581c605140d48e5e828b40cc0098f5503561db43b991a50f6e05140c781971db23c020d8cf8d03ba1da20a2c0e3023240c4279903b0cd640f4362849b028904660718118835703ac0098f55007e40cc270807c8353124427741a180263d5425a84c31bba3c020c9c0e30ed105160869020827f004c7aa813f1cbe03ac1c18143a1ae40c209fc0131f1a3d54084915b206222b43c791cd1e6a1a5c8198531254d043607781ec82171efc61088ac81ff14c429c8c9b1f1903662ca8d4a818b122447340ab88f240ea053c141027e017c3c5408380860522029d15b1cbd012680e86792041011e8ad90308027038c6c38d89099211ac041903100a6011c0c78013096a130c780804900b2397c3dc8487104e40dc8198f8d0a6e029c055877d23d61a5c7dd81a1097d029e264846b008e063c00984b500a6130c78080832062012402c8e5f090e40cc3dc903701c6209c7c68537018a039c6ab8fd1103e066487d82d080b31f1c07289808027014c07184f3008e020c81884c901b2361c6c480131fa206ac0d480592536444c2494059928a1ee42ed82810285004e81d805301c613cc02c8f01008e063c0419031099211ac889903307ee029c81b87b91cbe1f1c427876d056646945d9903d0d8a408415d82b71fd6004c80e40a7810640c42648053008e038c02c911320660fdc0358f0101ce40ec0248093031e11ac2b384930e52209c7c685370386029c2ae8f371f76042c34b8bbd00361e6c3d19171104602a45d98293207a12bc336901c814f036407f40598362011e02980e3008e130c1ad404781c607642648f01010640c402c810d008e043400f8033099211ac041903100a60364071814509e6029c25a84c1204220c415b82b3203a08e43d58586828b13942ed81438c8a24ba086c10f1f76132423587c70eda47340868f8d0d2e14c401a903b234a01d4029808320620a0413080a709ca176c36286c7096240f43a7866b236240ca053c10f1f76132423587c70ede45c407280832062012407184f3096a20c405582b3032601c40fb8fd080b301d406c80591a0e098202ccf0100a6020c81884c908d60364071804700be051419e80590bd6029c41882b30c96385411c901d040e0adc8108143033f13946cf86c505dd050e0718d871b1212fc27940a7896a106c27989ef014e08945294059a07611ac3e3876f0f8a039481880490142038c02c84b509e61af42ed8eff0cb901662358d9908460fd41fb8b3d20662acc24290370ad215dc5538d131585011e81d846b1e021f1c3b7917101c63fac2f78059096a1394418804705662e048108071168501662798c330d7a1972029c0832062132423580d901c640d4029810d104e397c81d8143027e016402f82a71e01050e041903101c6014c4138e5f008640d4264846b031e050c78087c701ca12dc4c0414380a6050c81b810d259e40e481a84c9090a40cc26c903b01c6209c72f80832062069c0cf8fd11f7603ac2ca8a41125600b431e82810d8a26fa0a1c1431e020364029825302863c040d8c059179206cc6c38d890361094e02c90e6828740ec07180d900a6209c04184c91cbe40c481a83f908d626f407284b7031e36642f783691fd5014e7c69035010640c4264846b2076094c81b814300b2014c02f8f011cbe0a9e7f582610bde107a129c0832062132423587b9090a397c81984d9054e0bdc88587cb1e02207c140826121f6094c94b42a78992121481987b91cbe019c041903108d614c429c9039054e063c53390f11fa10a9e26484852066136404190310f72397c021903b07f2026423580e306221db48d2880d2396) (ReplayFast.packedGroup 6 0x12dc24b8f0102ee026c0514047a07200b400d9035001213648198015206e004c7aa848722b640c4285801703ca155446b90f50e4e00d46a8903b17ca00440b3401780263d5481b850b003640d47c681071a8203447804015a06e128472f915b015640c2004c02d206e00242508e5f008e00b481b80ab0013005c81781c5005a40dc81c801b206a02640098f5501c6002472f803f01d60524078877305c60ba43db9021168600540f08f011f760b140c8838310fa40c2004c009207a005c817802d206e40e400d903500263d54071808501de022417182e920422d0c25181e11fd63eec084819122b640ec81885ef07f222b421087d90f2d03be016903900d640cc0338f8d0aaa40dc0098f552196121c87a90311aa2142c46e4085a07200b481b81eb00263d5407380ef1e02408404d8051176a1b1444781e1207622148ad8feb0c0e35048188cc90bde0214285899a811340e4004903d002e40bc0e2802d206e006c81a809900263d5407188110f620054780809b01120644051cfbb03c223f2044c1c5003640d404c88110f62005478092091026043481085e7091a40ec0519030802b071400983608013005c81781c5003640d404c80131eaa0bc40049031002a3c0402280e70112014c078c06501e102260098f55002a3c040cb80e7001240c400b902f05e2071401690372072006c81a809908d6022472f806508ea4824819879d143a3e32044c46b0012040200ac009206200b481b801501f6022472f40fb81c611d481984cf0d59005600b902f05e2071400d90350132004c7aa80151cbe019401f80eb01e32a2c0a44015801240c407184cf119d002600b902f05e207140169037003640d404c80131eaa104428580831cbe0054033800900d63e3481980d11e02022407884b5146e257c24388dc81e3006c81a83f900263d54026841d102a05cc095818f032242947dd40d1896e234a00ac01b206a02640169037002e40bc0e282f10106397c0098f55002a022478080e7096e48cc95f4015803640d404c802d206e005c81781c505e2020c72f80131eaa142c208801501ce03bc780902100a2223c81d80a3101e46943359033090e158c5348feb0c0e14bc5f140a3803640d41fc80131eaa142c0268421083a17bc25a83d11fd5005600d90350132071417880831cbe0fe40098f550a16013490492bf155e1e4c40992230f62107425a84b71e02014451b80f1031e0acc08688ad2042005465680fb2039020e032847b01d62a2c0414017805a40dc81c801b206a004c7aa80e3002e40c4026850b07f2034472f847b01061dbc3e2841d096e028c78040d180263d540169037002e40c42859039003640d40718dc111f23c0404e84b711a602a60848fba802f014c0169037094203ac0098f55007e40e40f380e3168605243b7917101a23c040cb80a91702005c81d40d181c6028e04d88f8811311ac6a0402d805a40e49899033011204fc8184089a07200b49899033091e138472f402d805a40e202cc0e701d63c04024cd411cbd00b62dd93132066006c81a80131eaa14c42a3910b01123e3200dc01b005a121408a9217207100b60248f01005a3f440098f55032e435c818804d0036051425a80ff1cbe347c02c404989860122044d0fd1fd901260168fd1003605142028d7b090a06845b9402d803600b478084c310ca11ac36d903321ae40c405080131eaa038c0b88b75089e40e42a88fbb1f1a14e408480891bcd00b600d8a19005a028c86b90310036397c07280490a8640e40d890fb0ee6139a024ce5f0a62435c818801b00263d548198d1f109a1db48d291cd11d603442a88c43086100b686b801b143200b423587891a3d00b6009801b21ae3d540168fbb032a286472f9031009a028402c884f096a0acc024402da1ae40c40098f55005a3e3408390f12072045481985511bce14e43d1882311d604fe237903a822b05b400d40939bce14e4044c7a3104623aa016c1151b6d006e016840500363c0426184ac805b006c780802d00a2038c04484c3017102260499039206e40cc0098f5501123eec084818f0216050a016c0932072006c7809037092a038c6c38d891cbe00b407680eb20423f4426181b3206611d409f81af035a05864a284f2827f14cc0098f55244e30cc818850b06261efa049c01b1e02130c04940f984422842049c01b1e02038c0498ed70175024e76b801b1e02038c05c818f01263f440d780f9095d024e81b808901263eea07cc3bd1b0e2c42044c01b1e023cdc81c84c3206e004c7aa8ed91a9e444c256819b206240cc1fa8fd10a1611b41e2401b80363f440ec90390112006c7e881d92072004c7aa8197206e024e09f81e50325006e24a801b0382437481c40899e6e3eea00dc01b00af121c172401b828640cc81b809300ae3e34236801a80af40dc0098f5501c6075c044801f00ae05848188b2f24bd024e81b80131eaa11ac86b90310a16006c7c690ef0e52257c5b4401ba0660fdc0098f550a1601ac022809301c6041c29b81ed2072076c0f78d571d36034462180f900362d0c3cd87a3061a40743e287e303fa108421f858083df142c916881e83db447c87e87be83b312540e080131eaa011481b80e301ce071c0cb85c711ca07bc25a90d70f6a40c490287bf2066121c27741c19cbe039401641b38986444a0d0d23521fe))) (q (ReplayFast.packedGroup 6 0x21c47f5805b111d012e0048fd1002a075c07181f6809340dc00988ab0ad5005e2988408802b40cc7c68017002a14dc0434015a066006c81a83fb09b23e3400a804908b601443cd9183094e197c30486bb2066006c81a83fb09b23e3400a804908b601443cd9183094e197c3d08091221611ac00b80131eaa041c035809901c640f468e86a30d3e05ac7f5804b0eae07e402c8fbb039200247e880e3169a40bc1e3839105610166035801b206a02640098f55020e0fec025875703f200247e884d92306129c32f846b01c6014c81781cf078e0e448d98d7480a70e7c1584051a0663e340098f55020e379c34b9225008f40e47dd902f01c6011a024c0131eaa041c071881f21f6379c34b922520723eec8178047813a23e200bcf8d2066006c81a80131eaa397c01f801709c6011c88540179f1a40cc298853906d900560098f551f1a041c00d9035206613640048fd1096a005481884b71e02005c72f8d1f012640e40ed88c9009a23ac023c81f104643ec3bb80c11885005e0098f55020e006c81a84d900123f440288a370d563dcc0c78fbb206e07242368537115a114c3c740159f1a12d481980e3002a3c0400b88cf1cbd005e00d903502320d9c81b40159f1a12d400d9035206613640048fd100263d546c38d89244e21f40cd81af1f76072400a902122b6397c01f80ed002e40dc24584ed0c4231ba00bc4750a6e01f4229876c802b489c02e888f10e1002600481c7003640d40098f55002a40c40268047002e01242358491090a397c81980eb00fa496c3ad4049802e011c00a90310012071c00d903500263d54024805300b23c0407384b71bba02243be877922e216a48f58073010a3fb403290331f1a397c0d881dd0189016600b8015010640cc02c8e371a3d020e0248017008e006c81a800909b6071c04c80e31b0e362405b854b03623e3487d806701061a7202cc04700263d5400a9031009a00240e3801b206a01643ad920524b6023a029c04900a6005c023801b206a005481883f900263d54026800909b6071c0618f01014640cc02c875b010a481492d9183094a1054047c07d2216023c72f40a3803640d426d80e31b0e362405b81b101461e6a061c3f9096e37742b684a4816f43d40118035015613bc268873b034a062c57880b68157134c06a8b70810b011c00d90350012136c0e3809900d6016495f404980a6006c81a801520620fe400480131eaa3eec2ca87bb0f5e1a941c084b7082a3c040bb804880a7004c7aa801520620134004801b206a02147dd810903221654029812a811312dc6eb4085802a40c400d903500263d5404481dd193a3e3408380d11e02020c0098f55020e019c25a8047003640d400a903107f2002426d81c701322f0495f85310a72460c81984a521ea16a42d887bd1879020e0758048802f011c00d9035002a40c400484db038e02640098f55206e142c0418e5f010a3eec0618017214a257c0558009206e171c5f040c3803640d404c80152062002426d81c7008e020c72f80131eaa142c1fc846b090e0f1481940a3a30638f42524085821206442ca88ad00a71ea43dd40478012038c0298531008e397c042808f1e5a40ca047c0090a66021e1769036810b121c24890330a6640da023c0c300263d5400a9031009a006c81a800909b6011c047846b00fa1db404380852065021e23580131eaa038c2429037223e22847c6808711f9023e00a90310956005403a80ef00a614c400990310012038c047903321ea13bc3de858c811f004c7aa804d018601f43b6801b206a136c22680859482137c3048f8d010a40840d586c50d71021e00d903503ba455408240538186004c7aa80152062013400d903500a63e340478e5f014603bc07890331a3e021a078c54b09562162077ce5f2062002481b85c708f62622051c0131eaa0054818804d003640d400484db08d601f43b68773234a1f3c4759033090a40dc2e38bcc811f006c81a801520620fe400480131eaa023c2358487092240cc45f9036811f014c7c680131eaa023c0848fbb03ba0222047c0531f1a0214810808f203a0bac2f3903c811f014c7c68085204200548188009003640d40098f55013e179c81e82f1205e078c4209033011e042c81b8e371e0212dc81d8ddd14e619aa047c0131eaa063c0cb910d1e01021607182e305be40bc80e809f0d51014e00d9035002a40c40098f5500123fb40238e5f03523c046a080131eaa041c00d903509b611ac24380932065011e87d8773018600542739030802b00240098f55002a011c23580851f1a041c0298fed0f3608fc04780c3116e40dc8ad8e5f007e04ac28488f50b25023e00480851f1a014c0098f55020e011c235801b206a136c0e38099178237c40759021011e397a029c5310a72014a042c04722b6397c042903a811302741b1408588fe11dc81b90330a964742029d1d12065011e0298fbb013a011c0ee8362808f00240098f551f1a456c72f803f01d601f43b691cd09be011a029c009003640d40098f550b2a05dc02940479fda40cc016c53123a100560098f55031e065c9138f008013006c81a80131eaa40e4016800909b240cc00a80471cbe00fc0a4876d239a02148188481143a0ff47c6840b1fd9021681c802d003640d40048015206e004c7aa80471cbe00fc0a4876f0f8a038c28583f9083a) (q (ReplayFast.packedGroup 6 0x57e2c78e5d1a65022e045818d01a326d43a589a8811733cc04540cf944211840af86230369022e30480cf01161824233408b8e52008c045913f006e09640d981c110b20edc1c686f701a21bec2c789451af10346394802301160e342d081390882100c00d915d1931033e06f8609036621640e0846501a2168439a80cf16ca23a438940cf8c1206cc42c81c108ca0344067813881a30edc37b820b0df61734310813908822cfc06841c1876e44fc3958731001612c42e6842f0ef506ce22588f083631cc42e68780835f0b7402a86d4835b1ca41c680c68357091c1bd8008835313342764041869a010423d847520890696232803704b1068627684cb1525066e1bd8abc83270f0c5774183824a242a0bbc63f21e905d60058c2282e7086c5894171a50a25fa0b6cb7d1f5105ae6bc8d26814f043c50f8199014d059e6c8896882a310ac2c74149861221b20a2cb3321d100be017801d0469050e20a924e8227260c3a5897e821b044c29740f18006126408680f0827f12bc415401b8006364400d810482770ecc1c68849044a2fea074c6e313ad01263418dc9009203a2075c55701d504de6c8806b0d9a278400d8aab1ee9024665e8090825b0dec143412b8b4204da051c6d911521cbc3998731184a013c1668ca303be4a4411d80a30e5634d2094c30111a10476416811c823308cc1cd411784d21f7a08ac0d70c05043639685d70df21a2c11480b708be04b418c827a82171cac0058d9c81e30c7c215915d0d16377c02540e98d0603a46e480f1085a012a084c82110723a5c1369042820f1aec1e64047808e41441128ce9076a006c08284eb104a041c245843302122bb447e8641089e07cc1c781411bd244c2084c047003604142758ce9104a041c219899909161044112837912b209ac354897f07aa077c1c791311bd2048425d89b6820f414401cc7ab0d75006e112830119d20ed434586f903020ccc274842b16ee00e400d838f02823f5c3d58d9b09a21bbc37886e305b204ec0c1820e820b33a464e886515da09ac1ea4047844a1a2c6e485d7071e18948e88fe90b32011a074cc3b08560c7a026c2210ba20c2c14a927707320ca43f587e5009a0c9c4019245057e33c43328667119a03a40ca84b705e213740e5921882030c2c11092770fd61f94401924519f21cfc1ca40ff84360a2c72340fb8c92087c2fc8d05065903d65838cba81e30c7c6d540ef876a0c042ad40ed8fd61fe41ac8320807b00f40218f1881d73f847ef84711c91038e1da8b1081c319242fc40d98bb2416206ac0c701aa26a44db897f138e281418b89ca81ab1d4419889b1137e276c2c587ef166103461db802b0689031e0328962818b2f1c8c683ee8187207419840c184ae0f4c2288956816f315430040ad8e7a20da055c2651c0d02a677e8f0704c63842051c2cb0666038204ec8bb1f4a11d429a90b281330f3c6b840958df21562008c0110011024e56c8a65149a088453b40158bc60052048c93f10ed023e3af85ed0a1902268c78b99022d021e043867f075e2732043c08701020dec496408792b202161bc867f139e24b468888490e52000c1d984f115460f044e386e70dc6159c2c48a2f13520d044cc8281024213e4179850f106e1fe4193867500be0854001892d113208944a387c9138a275c1cd8991025e0b04487408386be10e477684c6810319fc3e8407d8e9625ea039c25b050101ae42487290dc61c342dc835f0b1901963a5895880b7018c22285891cb901667a78f5b04c6388a02bcba917461a4c5d3405184b63fca025cd2b1b56189403188c28093120c31240479b56189403183fd0036110a01fc64f243500b6359909880370ccc07a40178f66261a00ac94912b6086c497401391461f0a008d13b16fd002600b8011001212048184009805a40dc00b846b00263d5400a8e5f007e00247e8801b206a361c6c483f90a1640ec1c28feb008e1dbc3e383111e02016c5e48870808f004c7aa802d206e142c00a8e5f003640d41fc8017007e11ac81d83851fd600247e880e30f8a08fc20e84b5096e3c047a5818f033602a4456402d802e12140084017802a397c00b90310956012481c802d00263d5400a8e5f007e00440048fd11b0e362402581b121f61dcc3e38f010db6134c023404b805a005c81880131eaa40dc59780ac809300b400b9031002a397c00880131eaa150c2a690370a56031a016c01100123f4407190f5080e012c016903903b64c4c02481f68097005c81880150956397a016c01121ea008c0098f55002a397c01f80091fa2038c6c38d89005a1f1c78080ab008f21c4188402d90b2006c81a84db005a005c81883f90eda203425285b1131900b60718e3c802f004401680151cbe00440048fd1003640d40098f5501c640ec8e880171f1a2314780804708fe40dc98986db207212d40e881b1012a1e6c7dd91af01b1011e0098f55020e005472f87c70eda47340a88697244a07440234017914200240ba8fd0802b015c008c0091fa2006c81a80131eaa40cc26c8015002e012c0c7805122b640c450c903712be142c6ab8997103640ec66f823f134622b4008829680a340cc72f84e100263d5401f804b031e005c00d903520660fec03580091fa202646c38d8905ee442c1d48f01104608fc0cd87771f7602045f3810901da1d5c0949021042e) (ReplayFast.packedGroup 6 0x40147f78f89069e254a060c12d12e1023e03c86fd0f1a01440268077007e139489f8729071a0104693801506f2023c04fc09f12a6072204fc12d232a15a43f5899b12822adc4ce408f9a4e1ca41c6809f04363f2c7b282771eed01e6028804d00ee00fc69380410a621ca41c6913f0ad601e4047878d01823d344a983d304ae11441239011034a3fba060c21b1f963d9413a825f1c422d2c7ac409f9e9a3ffc7e582f510dd023e01f8077009a014403c80410a6215ac8c38d27227e44c4371870b04b634a4927864f0c86215c64c89d080f3010429887290ad60e3437b915d046e08343c686890f0201e44ef924f09961c4a03cc0410a621ca41c6915d0f1a119489f8e01041a0304693405180ee01e4028809f011d03063d380c11ad9023e898870b0e520e34346808f09960544389924e813f01dc346807900a2023c02085310e520e3489881510e16132c699408f876a01042988729071a44fc2548223041a128c0d7809f2261014634683b5009a01dc01f80410e520e3489f805109520b6c3ae91b7011e44c438585310b761bb414e8b29113a0f4c790408fa2621c2c35c40518d1a013403b803f008214c42dd8b6500a1016669380410a622ca455d40519a4e1ca41c6913f00a2016489840519a76087c89889530e160f4c123863900a101663858d27008214c489f808f043e096c18a8058811f01042988b291e9d01e634683b500cf1644898404d80ee00fc394838d0dee0edc2d1840d00ce01345c780b507d206ec6f08a5c809b00fc03385a3227e1ca40208531076e022437b840d152201dc693838d06f201e400a8113061649dc3f287ed248a201c77980e109f201344a3893d129225342b48709011e346a026c113064249dc3f292451de61fbc185845702560134080889a82571e344ec40e1933625044cf8893009901e611b853100f23d3478f85350b763d3a03bc03f0e520e340a0806721b21bdc02180e10abe168c09583790082349c090840d00f21c8c47880770b3a15a461c40e195221bdc77480b514ba0e5c1f4806e80ef1ca41c6803f0abe05042d1812b00ee11ac03386f7081a0484693804106f2112c0708a9300f104ae0a084a925361412070c6f70e520e3402181410b46157c22588b9152623c45488373034d01e610d821f164a293c8578b0880ef00fc394838d0282019c37b80430b460104298856b082e34c43c08a93002a395480581a708fa4062033c0410a620654441856a808705045eb8aab1bc20ccc774403f8e520e340218067043200fc164805f106900fe394804300ce47ec0e5859f1a4e01041c6913f0dee493c03b821f002a25cc1da80e3007e06c203bc729071a086442d87290b3e071c39180410a6244fc8c78d270dee16cc03b84cd13be089c3c6825880ef1e3454b40678b3e374a021c6f7076e103402188ab12be2c5426a86dc808701041db81491522072c69380e10086493c01fc56f138a00fc4e4404381c20c24090913f0e521bdc20688a1025607e42cf80410a620edc04481491522072c0e38d27071a0de43c081b111e208dc021801506121c247c48e550336019c0a6814b0fd61f9408987f90fe2091403b89d5129221744e94077a48a3bcc41e807700f2193c20985f1065e17e441489c90d9e11c42d6853a80871ca41c682370242349c1bc83ad148e087402180fa81c304841db814915221ca42cf81cb038e349c020838d06f244fc0e78781036223c411b8ad906621fac3fc81d1075a291c02180e083a325cc4bb864f19f5073e18d924e8397216c8a341a7a016010e39480410a6244fc8c78f89031e349c72a804323ce3f341ef83e9034e066480288091ffe3be47dc91b70f5a3fda0e4c97912e615144ba412d938e272c09689468363158437587811a5e34c20cec85b1aa506561db829f110606c20a4c29f0dd640aa092c4d70b3501060208cf315521d2c55240418f1a0102074c6390511010602080d0813f1a2c1da86e30dda10a4251809f07de05ec5588de8811703a48984041831a33cc0204061833a240a020c467227e1ca41bc896d135a1c1c1c680c7048e04940a4808b10b2018406f804081170efc4b687871dce26d443b81dc80c31ca41bc838d018e022c89f896d024a340c3f587ff0ff226b438382470292216432184110bea26ac03083a7136a17244d740618e52327c89f896d10b20e3482b80611c3211d47ab4061877e3174030813d136a043c1e18701022504964d6913f0e5225b4123808b12160e340638859024204944cb80df039e072c0ec922704b63c140cb81951faa3ef40ea81c8839f119454b8d5083971ca4045885912160e34063812501be26b489f896d048e1c640e881cb07be2f1c8788a7d136a077c0e7833483bf44fc12d41dd8786044a0e5c8591216037c89f81d10396489c0ecc25b008107463948859121604841c680c7024a265c06f913f0e322ebc0e481bf04b60cd44da81cf98861e8c3f1874b0afd072e09082111b450726394838d030e1e64019801f006a231c29485f309da1cd400d823516c9071e64f8d310a5d022e3c6808b19e626b20e2c5fd046d06ce10f841b065a1fac3f687f904cd06b63a88c8682e7087c0b9408b811606cc0d686f722621b8477484ec835b33cc89f81ad011626c44b6812d1285070612d8d7880db08dc555806d07e106ce0c6808b0e39)))) (q (q (ReplayFast.packedGroup 6 0xfe0b8895880774b2416e40318d0e0c04079401d83e6003a00bc78d0e52005c2548075009a349c1c68379227e00c400e84eb10d20a841ba803b0eba005419086170c7203a480c900f1ea2091c12e403b854201c200ec017003a456c07e8070803b349c00e8025804a18e431e89d4804b274432489da803b1ca41c680c7009a00fc6938041227e009400e89d1133a264c10f841b0ad24064855858f1cb9007600e81a28063037c00b402592b2271c4e2801d8a622de443187ef0ae607c200bc017009a00fc69380410a621ca41c6913f003a096c276815f199235e200ed13f04b61ca40208531007e005c00e8025199200ec2359131009a349c1c6913f1af201b48ae802f1556031c6b68d3302c62d4c2fe81f90406437c6658adb1c621e9c35c86af0062011454780470962049c0918c59012e2f143e3403b804a005c6938729071a44fc04f4025a2621b8c00b804d007e349c0208531227e0ed43459213045217fc700802521be332c35c803b008a25c44e589cf138e091c34d808a808b15a44ce89a50b5e227201dc03b008e011442a90b8808f1c5c719404584e229840ad403ba162412c1388ea0806326844ce89a505c218f42d790bc804b005c01f80410a6244fc66480c4803b005c01f84ec802f013401f8729071a0074341913116ca1b8c05b8d9b002e471400d8234802f007489886e31b36104434180b716ca0854373804d007e349c0208729071a0de489f84eb002e031c01292c10122044c93b87ed100e448c8cf40258e520e34063913f0082349c01f804d003a1a0c5b291310dce1b8c6cd801721be104437f825b0602011c3d3874b134a27744bd84f90612091c685860b20ad005e1c68531004a1c6400b402582c60eec5554017818e366c86f84eb084e1a0c05b825b0bd60de4018801707a20c04450803b2582024401240178d0614c43d386c90a6614dc0b691510d762bb400b40318a620fa487887a70a6614dc0b64025822611ac35e82f30d8a494c0cf81e9037e00c4012805500f21f1c3fa804480ab3f8429b8f82808b09c432c8fd30c1a3f6a01dcdff0a6e3c6c78182711c1d00960228024806300c41ab8941215e251a018c99f215e2722012c30b032e37ac440835701fe00944ec401d809a00fc69380410a621ca41c6913f00ae110418181631a92057c00e803700620ff412c8d7907d20c0400a853d10fa015469c8077008a016200ec729071a00fc026805708820104298815f0606352489f81631a4e1124010801d0076017412c875d00ee35e41f480150a7a01548e8805988d634e45f68197037e22043a64057808214c402b8467011d015e89f8729008214c401f804d1a4e0e341bc913109d61b9c371815f1a66124c01b8405015635e41f183e907ba1b1c18086c518f2031c00a853d0ce20e84089830b00aa172c4cc89c9138a09244c8405597f239541388fee809b01340ce8055009a16841db913f22623dac37386e30e1616444558be900ae12a464f82a125064a6c21280d70fc2483412d8579028a0e7c1094057a27e349c02a91310e16070402685a1076e44c4370803f0dee040c0b04055809a16841db805510b6149c2fe806680ab01340ce8729071a163c01f80630f1a08ec100820303f201342d086f7046e038c1598215227e010429883b70112063c693837922623dac37086ff0b2222ac32d82d3059e456c5478ccb0d66048420885310962015402b8ba120da3ac4816887880af14c40aa815710aa194418a80fb028e0c2434d805680ab0be45be404d8e520e3402c804d0952083402a84a30a361b54422810d1ed614a2026c05901521ca402680410a6244c47b586e101aa14a404e91d1227e1ca40208d2722621c2c1c68e010a6237840b180c701822ca4031823b0406163c01f8445046e1cd437186e724523c8486b86d50cee0fa41ee86b51ae623b444e8191032e062c67f8974813b02a47b5872900b244c437080d50a521cd489f870b071a013469380410a62146c1ae80e11556058c594924f1c6a15bc04e8643138d0386898870b0dc200fc89f8105034103561c6821923f614943fd85fd1fad02a602c872922621c3c37286e3224a47ea02cc729071a013469380410a620164594870f18ba492406a824d015103562989017201a395c23d924f0f1a34ca054c0c7043e0c8202cc729071a013469380410a620de489f841122b602a41f183dd01561e3402c851b086a03840908525027a044408783a30dee031c594811304964a14076837d0416005406a868e81c3456c89f8729007e02a405583e91a4e016421a924100820e343c6851b018e03040ac81690a622ca42088101109604ac07087eb0ff244ac4dc85f5137504ae020913f12de25c2080c0c70fd2205c07089730bea25d2070c0c70b8a15cc4a483010d1d0306488890d122629c448140598f1a44fc055915b009a01042988a971a4e0104298913f00b22ca492781cf0ade271c2288247209902a6054913f01571e3412d40a9a2b605aa04fc0c112b1023e09c924e811718f482e407995aa389a03bc0a900ee38141388ef480ef09f4055407186ea2582028c265232d00fe394838d007e031a026d1f1008100fe394838d00a201e401f808b046d00fe03c878d00a2013403b803f0dfa023c272913f0e52096c1ee838d0082349c00a853106f201c40b2809f1e9a) (q (ReplayFast.packedGroup 6 0x142728002800b00b400f8389004e00142e0818d006900b600f800503ce076c22a4027800a1a0c024878d0a86189200fcd91003e06342dd8004803f001419c8683003600b410286f9002e007c38f82a5004e00e40f386bb184600d4364802f13be10f403640398b7e0012017c01b000a441c19c8683005a005c00f80270b1a0a9423183470e3e081437c86070bfe00bc55580430bba44a436090e322f61ce43829153023a00e4065924e8073493c0e9836a806b001419c8683073a4522013c017000a16140398c1d09dd007e00290f3109100760148d26800b1a0c002838d09e2247445086e70dc62c7c02e85fe800b3644341801f031a012412d80270036139402d851b0df200148b084c51a4e00a400e81410072128c555804b0ec2002433781350212062c01a404b8d061be44ef87b3058500e600f8039002d00761db8d6b1855001600f801d004e006c00f80171b2206340248039005e494c242851b15562f5c341825b09ca016c1798279005600140f986bb02360de469380c7031a32440898b2906ae22744a5401fa49e1a0c00d8003005a0d1c6c88017004e349c02583d907ba2124688825b0e1a1644231801e8097009c182804b00d613ba025c683002e006c001802d040a012c03980270e3e1be461189df00b21bbc05b806d0bfd01660018017009601cc341801b005a308c47881411b22228401383050d821be44ef82050b1a01641f4871f068e1bd42b285dd0bb22884094811309960dac065806080b3118c29f8c230129012e341801b000600b46c8801700b2118c02485850095016601386f90d0636441a38d27005201644ef801b07d2005c38f83050c4a096c00f8585080215942d28c9d019d007e2c6851f1652007c54340598ec20f74085401f80b2007a02ec22b067604cc394848b11e900e6341848b0c0d00d64178ae906920202013c0170d061b24013848b1b9200e2013c06900361a0c364802d004e364401a84cb0a3e012c221824f0d7500d60138dc90f56041a013cd9100d21a0c03b802700960172013c06900e21a0c03b858d07ce1c7c00d820514321be401a8d2b0bae18b443e84bd004e152201ac68309d201a445086c9003601e43608371097a00d203cca910d7501de034858500920174039c083026d01c64248d1111ea1b8c1af805c80db1cc450040698d06000c24585ff0dc62472024c0490f19017600d86830d921ecc01ac9870d7500b6011915d1bbe10ac614401fa09a09c4751401d8a3613942d2401b80d233a400e801f04524144016801b01e235da016c01d0f4a089200fc01d0d160ed418082d90df203bc199887e803b33a43458825044a41442728035095a007415688d5045e1aec2eb8fe90c4a0e3a00ed05119d2209400f8225045213ac18083b50d1600b4066801d127e0ac43d5848b002e0e3a016c4e50df202e414d873b005a169480a86ba80b70f4461a405988ee11bc74e404180820bea022d087144e423201ec41b043e00a40d986d10da617dc8668510805300a42ce91030053020433f8379008a016400183b300ba34441e0808509d613c41ba82fd048e00a47368639034500a6036808100ba016400180170b120de46888085123a1b9c58f805b05fa091c33f83b3078213c4275837505020f84022805f044a192c370813b11e2112405d818f08d60a1401e802880db020402e805900062a8c1bc8d11010a0bf412384f109d60dd433f8abf07660f0471582851f29016e02c800300ba13c41bc8d1109d60dd433f8aa3157e0ecc1e0808103fe211c137828500b50176040837f0b2d016e1a58e2a808b02041bf80450cfe0de42cb80c700d634445ad891d00060ecc1dc88a1010a046451786e7068201cc090812f05e60c7400b8003123a1b8c6cd84110b12159c10a82af0e9626944ca80ad0a2501660638045808a0dec33f807c808b0dec33f8970805b01146844029a3ce3f62012c2b705763fd2009c225076a212468886e3005a004c1f980290946484c0128306805308941838041044a34446c888490e1a00b400983b507e60bfc430825b00121b8400b826104e2127416782cd1c82383471786b905ce070c0738e9100b612142458e8906aa3a1a009cd911a22089402b825b00b22124370802d00ae01b41678d11044a0bfc24e86b907c20ed46c8825b00120174386886100b611ac014860f1d223e7483390811e2e09c41a7801280530ed41128d1110921b8402b806d059e016c01489dc80b723d444684ec80530ed4424801705fe00b402b806d059e1b8437b89ff21e6364438688610dc63444112849d0d7209441f0825b00ba2284373805b077205ec5a38029229637a202dc0170b1211ac00486f700b62c7c5ca8bdd014e073406482f91e2a425c74680e50dae0f2202dc0170b121bdc2c78b471ed20f4c77482f90962016c54f909102cd01b66888d9104b60894033c261060d01762548d911a22096c02e8261059a0a0202ec225060d00b66888d9100ae096c0168017044a017435c84850021017611280571a22364412d885700b30a0418340579432005a016c05705fe34446c8825b10921b8c1128d2713ba276c130849d059e09444ec86950059015e7478d111b22096c00482b3022e41ba02ac7f7066101362668d1107ca22e2023c3ab172d01162ec80d90b721692020c8970e96227a00ec01d03e9) (ReplayFast.packedGroup 6 0x3c2c4809d008e03244884047801e1852011c0370046103c19f85e50146011a03bcc6f002e162464e84ed0162000c05084ad24a6163c0b5404998de005c2c48095001e000c6c88039117201240bb809f18321a245b0808b10ae08dc35b807700fd027e63780170b120254007800302ee364405884ed073a01e4361823700ee05aa04bc0cd1cb1021e04a918f173214b203bcc6f04b601b437790a2809331bc00b8589012a003c6c88039009101ae0128076809331bc00b858900821c6c27a8c4510ae0aaa020cc6f002e162464e8865073a33f201cc72b005e22a400585bb22d620aa007cc6f002e162400183b70b42364404385cd001e22c464e800500821c6c11b817507ba1752007cc6f002e16242d083b70b9a364406b80950072003c00585b50ec643d40628770807300e4024400f98de2a2404b8d910b420edc00b8589013e13b403583d5001d027e04b85a1076e134c43381312299025e4508b8480fb01f46bc4091812e31ba043cc6f0b420edc424859101be364400b8589010e1c6c03583b1193a3452043cc6f1a22025400b89fd0b42035c42486e50a5a1ee41db85911b22162427688b1007213042e085e1005e06640489103010d024604f809081bf31bc2d083b7002e162400e85cd0ec1035e63785a1076e035c45c80170b12173402185b481af31bc00b8589035231bc6c8872f0b420edc00b85890e360ec408a84ee802331bc1c4801d18de2d9c30b800318de344c30480110d7231bc12d80570d8a0a04693401198de0044394860913f90046304825b0021032e0658b27139d032e2d880ca81ab344463740af98de02bc22040cda026033c807409f82fe033c04f40cb8b5626a2058cc6f0a3602be00284ec807f143c676803e813f422c7e085952111026e5558235027a0184398852c812b33d4637407183e60622034c09b015d018e1f783b51f960bd40ee907080bb000c6938d3b019216d202dc00310de349c06085b4809b3ac40a78e3a80971c2c6b385d70dbe0f9c3978f6b00b9010e6378043000a0362021cc6f1b22010c0268c6e8087012c03180690b42010c45080710cc619a41bb8095099e016c3268c45076e37e203bc94f0162252202dc66302fa016c08f407198de01a4021870b22b6189c316807104a9009670480cd004901c601b8071041208045ea82910fb901a67b58c6e809731bc021804b09161e32025cc6f0096495c637878d0085012e637804b009b33d48e8404b98de010c8ad8077005e01a402588650b3e0132034c72b251220aa025cc6f00c6010c385804b1b22111436f80688097167c03b922718de010c385801700062a4c04f85170a46012c00a8652813f145c266859f18de010c3858d111b222a4c039804b00da29d41a9407798de018c021870b114222a400b8d111b22000c28b851f0dbe01dc8dd8de1099a01cc693806d14e9018e6378d9118de010c3858435087633d4276913123a2018c01082550c561b14053409d9b4a03346d340438086054c06a809d013e032c219880481ab010c0a9874b01aa10cc1f6880481ab1d2c0218153019613fa021c0d70086025e06a80df012e2ad206fc005088d035606580c9000a2f7c64340438086036406b80d5060e032465340d988662e42021c6bd01ae010c05884ed087206b206bc48b002d03560658306819f11c492740cd88ee493a065c643249d0326327924e818b11bc92740c388fa493a060c655249d02c6323924e8037006c05840bb80420dba059c005016502e61d983da814b00a45ed4025814a009478482b51e1d009601282b8816f1fbc7c240b581d6493a059c0370042214446040ad864617a402e40ab846e0d9400a80a99c2e09c479f40a794ea349a052cff51dee0adc7fe403b858e08ec02f803a81471a1c24f409f98661a0204ecc3315ad025e31b924e80a7465493b80c28083007c32d403b85b2014c0da401f803e1cbc1db803b05ba12a400f872f076e00ec16b92b714ba1d6402087230e8249940fd8097045a0fbc91d82430ea9025e39583df1a6900ee397801f0fa60edc395872d012e3aa401d802107d243a404e4097816a12a439580970f061b84375809f165a00743b08b2907ba05742b2409f901600ba01dc7310e5e1cac3968ea9184a06e200fc03b09461cc439683b704460fbc254801e807700ec04e4041805e1cac1db83f307d609cc05980b50d56454c09f403b8e56027c020800d02f2028c1db87310e5e1cac396803b05b2439454181ba81471cc41db83e9059a06e40de833b01450106398872b0e5a0acc1db83df003e0f7414c81b7045a02d41638759014a45fc3aa923b22a61e0c40c86bd095e010426d877a813f006c0c0809f001a0f7c1ee822d0eb220643aa409f8e5612ba04ec01d0ec1025e39684af001a0f741188a0e812b00cc44a4091a10a420c2ca8fbe811f35b414182770532385a013c0270c5d022e013861c8113009c1054085804e47da041c0272371020601391ec80fb009c6e24079804e322203bc02716a901ce01389de80e3009c8a2406d804e1f52035c027128901a601382d480c3009c87b405d804e1bd202dc1d70369016607c8436808b493c0bb80448097009c58b88bc80930ec427640438c76493a01cc027081900d620c924e805f270c3a589b6805b26647db8958804f30cc37b8596803f0edc27e4005803e))) (q (ReplayFast.packedGroup 6 0x6e6378039000a0edc004801706f200ec008800313d60c0400d8043042a49dc089807101322fb403480370b19013e637800907162c0a021cc6f0602002402b8d2707161c44156401b98de0c0400480571a4e0e2c1bc803b002203d400d825b02262f646bc40398026279200ec03b0022000c02c40138ea20e92004cc6f1b22035401c8003002200241e98d270076254c00981aa80130024693401381aa096a004cc6f0026011c27c801d01aa00e401d80170ace143c41d87ef1b22096c0048135051e1f42009cc6f003a004c6378043000609fc6178a9d009e004400e8039028200ec582821b1e8a08dc00280be809f004400180390099010e63780390076010c0c6818318de010c0c6871d18de010c0c68d270022007401c8003028200ec0028013046e05cc7a2404d8c6600b2014cc6f060e00a401d90a100aa087c6c88b9c8097000c61c404998de00ec00b85670022000c5158a3f145a28c4185818d006a21bc677403d97622efc01e8a80807301243a48039221e012601c8336808b31bc01d80170ace0caa021cc6f000623d201ccc6f000623d46378d11031a00e402080d1008a011c0218616808f000c8cf404598de0014190404398de005c2b385cf0c3618e46934041932a1d2c4c84039807231ba01dc011018d00e600388f0806f31bc00388f1000a0edc1f7818d002200ac343875d01de0a8c01d400d98de063400180af099a132c006401198de0e34008403395c6064c586402780ea12e4047827d1e85009639b873900190086637838b031e000c0a08025236e0f741f18255004200cc01b85d3004e00e413e8f711ec2044c1c9818b1e6100e60c7800302823d1c7a081130726062c7914027831e000c0a08e1f1c36044c1c9818b1c2500961b2802380a202a200fcc6f07160fa45818d6c801f31bc001838d005a31bc1c680030c650036637838d000e3644001802700e645847eb88b907ca0034693800f12a6044c00c801f10de018c542401f98de00145428237002a0f0c803401998de0304064886f000a34ea007cc6f000e01cc6c8838d000605047eb800f1a4d00360898c6f001a3644450838d000605046938d6d0032007c25c828304ee385a00fce01046e2aac1008b531a5500666b691b71ece38747b18f5f04fa0e4c7a18f2715564bc40c2400f9ada0f9c11b80151add0036637838d00060de46c889530226349c7e5830f150a1c0c1e1876b04820d443f987e7014a0192005cc6f00060e341bc8d9100162834001890918de0de468187ed100e1f943f88309071a000c0a080170ace1b2c28784f913e228946b6824106a20f0c519400b942a28245098a1b215e285a003cc6f00061cb43978731005e02e4003818d0b76002c0a0800d0f064764358811302de2a12006cc6f002e1244003400b98de1cc439780b90e66000c00584a9168a43ac282400b98de001c0c6802f0b76032c3c1400798de1cc439780b9005e1ccc395872d1b2200342da800b003e001c3b880c50ec621f4944850700dd002e63780030282002c358800500b500368c3808d1bb20aaa005c00300ba1ac2003cc6f0dd21cbc6c8873101721b8442480070bfe11340058733003e173411b8795092a308c1ee8766800f31bc226802f0e661cc400b8c9f1de21e543c184950b2a20ac00691d9184a0f741ef801f009e1d9a001cc6f0006006400b8589193e147c0078024800731bc01180170b12000c00c838b007202548e8804b046e228464f80430b6a1c7c28b806d000e2ed40b5403998de006400b8589193e147c0078039004b010c91385b5004a06a47eb400798de003c00c80db1bf6037400b85890046327c38f851f0a2e000c02188b1193a16d45b0871b008a02041f180071af2117201ccc6f0032005c2c48023193e0e2c28f80030072458412d81c503521b1c0b5403980720102022caab00c22e2a020cc6f0032005c2c48023193e1c7c1c5851f0a2e000c02184ed016216d40598085046e46ec04180ad02d60f8c044403998de008c1c580170032162464f871f0a3e145c0018439046e010c26685b500e601f4693402398de008c00e8012804b31bc00b80190a3e0df41da8589000600143438301014601e405d4023803a31bc00c8017008616240018025000a31bc00b85890006008a012c04301b2008e11b8015200500666378017143231bc00b8589000600746c8800f00321b94371870b0e3e004c01187350bfe096c11b82611a4d008e00e80950a5a011410c86a701220964033401998de005c2c4800f1b22000c42480230e720ed41f18041003213b427a80f7004a0d7c90589e10dde017c04d4025846e00546938a75236e01ac04b401998de005c2c4884900460f94001800f0e7236441d58087008202d41eb83e3076a025401c8005046e00546938a75236e01b412a8503005e1464010818b0b76032c00c88b51e9e3bec80d80251bd9010604a8176804731bc00b85890092167c4328c6f002e01242cf8515012a16240078d910072000c03680b1004643d42c7839d014d008e6378d91002e0254024859f0b121454007803900da32740588003073a008c0c38de1014d008e6378049005e167c00b8d910a2a02542c4800f007201b403b8c9d0b7a13b40588003073a13bc02080f7004601340488047196a177c069404d809a2cac69380cf0f4d011e63780170a42) (q (ReplayFast.packedGroup 5 0x1e00d831c800b31bc10a8001000a010c015400198de005c50c84110036002400a8021001e31bc004800d000e012c272800500260e2c8db801b004a004400181411a4e009c1f78031003e007405e8f47000200ca003cc6f0026002400d800709ee000c1bc80170ace0044005802d007d004e63780090036001c379838b236e21dc00780268017006c01d8019001600241bc803b215e044a005cc6f0012006c0068025000e1bcc27b838b236e063400983790076005c2b380230a1e20ec3f78027250a0e845e180050015009e00480110006006c0a08d270532009c25c808f1c39008e637800d031a006c0c1803a801731bc006818d0036002400b83790076159c00580230a1e139441d80b70079001e63780170012001c1c5871f00d9008e637800d031a1c72010cc6f00120e2c8db801b004a000c6938013002e001c38f837900220f74581806d04b613dc3798c730742011c011886f0b3a00840148048804731bc001801b00120e2c1bc803b002e159c0088301005e014c3f688070046143a017cd270076087c10d8948802b31bc00180090022006c0a08d27002a00bc02580050602003c055402f807231bc001801100360504693803b000a0c040558023805a00663a5907c802b000c004801100360504693800f1ad9003663780110006006c0a08d27002a003402580570602010c4cc804f0c6635b2006cc6f002a00240088003003605046938013002e00ec011800500ae0c04021858d001a013c6b68d3b024e006401a904920e601ec74f402398de00ec00880030036004c004886f002e0e2c1bc8567005e1ff44bc401598de006c0098015000a008c025891518de349c009800907160de401d80170ace15ec1e5830904362baa011cc6f002600540028003134231bc00b85670022000c00d801300120054002886f00760de401183310fda201c89b802e804731bc2088015000a349c009803b0006085410d920b1616050c5804015802200546378023002208dc001801b0282349c00b80370032030c50c8e16806f004411b8003003605040268f50804731bc0088009046e000c00d81410716005c1bc803b005600dc24790d100463d444a98d3b024a3f2a011cc6f00120044001801b0282349c1c5801904aa008a01bc0110006006c0a08d271e920064807402b98de006c004838b06f200ec00b85670022024c00e893513d1006e637801b000e23c40098a4918de006c00388f10b39006e001919f18de00e40028041002e159c00d87ed100e00bc6f9841b0641006e6378039000a0104693800907160de401d8011003600541909277022600ac07a802f008a18e44a585c512e9) (ReplayFast.packedGroup 0 0x18de005c0018567007600241bc80010072001400383cb233d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43744 : (runProg 6 (evenMask 217) (s43744,get4 s43744 0) p43744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h96 h103 h104 h109 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s43744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,(R Z7520 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6715,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z165 u12 12),Z3861,Z7740,(R Z165 u12 12)⟩,⟨Z988,(R Z5106 u84 84),Z988,Z988⟩,⟨(R u104 Z1845 104),(R (R Z5834 u109 109) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2807 126),Z6836,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4734 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 Z1223 96),Z5265,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),(R Z6096 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6961,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,(R (R Z4822 u12 12) u76 76),Z631,Z631⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R Z2266 u12 12),Z6400,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3378,Z7193,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,Z7578,(R u65 Z22 65)⟩,⟨Z882,(R Z4965 u127 127),Z882,Z882⟩,⟨Z1736,(R Z5735 u112 112),Z1736,Z1736⟩,⟨Z2657,Z6744,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7792 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5151 u84 84),Z1049,Z1049⟩,⟨Z1885,(R (R Z5851 u112 112) u127 127),Z1885,Z1885⟩,⟨Z2837,Z6865,Z2837,Z2837⟩⟩,⟨⟨Z440,(R (R (R Z4754 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5288 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z6184,Z2175,Z2175⟩,⟨(R (R Z3118 u116 116) u128 128),Z7050,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z684,(R (R Z4865 u12 12) u76 76),Z684,Z684⟩,⟨Z1495,Z5500,Z1495,Z1495⟩,⟨(R u126 Z2393 126),Z6464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7262,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7602,(R u1 Z38 1)⟩,⟨Z917,Z5047,Z917,Z917⟩,⟨Z1759,Z5780,Z1759,Z1759⟩,⟨Z2675,Z6783,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),Z4197,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5180 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1953 104),Z5960,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u64 Z2887 64),Z6890,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4774 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1337,Z5313,Z1337,Z1337⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨(R u64 Z3221 64),Z7083,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,Z5555,Z1564,Z1564⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6536,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3501,Z7355,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,Z7639,(R u65 Z70 65)⟩,⟨Z972,(R Z5071 u84 84),Z972,Z972⟩,⟨(R Z1813 u103 103),(R Z5800 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2735,Z6809,Z2735,Z2735⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4590 u109 109),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u7 Z1135 7),(R Z5207 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6923,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4796 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1379,(R Z5401 u112 112),Z1379,Z1379⟩,⟨Z2239,Z6324,Z2239,Z2239⟩,⟨Z3324,(R Z7116 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1640 96),(R Z5665 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,(R Z7472 u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,Z7540,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4937,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5698,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z3881,Z7748,(R Z190 u84 84)⟩,⟨Z994,(R Z5111 u84 84),Z994,Z994⟩,⟨Z1853,(R Z5839 u112 112),Z1853,Z1853⟩,⟨(R u126 Z2815 126),Z6841,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4741 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z6975,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4842 u12 12) u76 76) u112 112),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1424,(R Z5474 u112 112),Z1424,Z1424⟩,⟨Z2282,Z6412,Z2282,Z2282⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,Z7585,(R u65 Z26 65)⟩,⟨Z897,Z4975,Z897,Z897⟩,⟨Z1743,(R Z5752 u127 127),Z1743,Z1743⟩,⟨(R Z2661 u116 116),Z6750,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z268,Z4104,Z7812,Z268⟩,⟨(R Z1070 u87 87),(R (R Z5164 u84 84) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1895,Z5855,Z1895,Z1895⟩,⟨Z2842,Z6870,Z2842,Z2842⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5296 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2185,Z6200,Z2185,Z2185⟩,⟨(R (R Z3123 u116 116) u128 128),Z7058,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z690,(R (R (R Z4869 u12 12) u76 76) u112 112),Z690,Z690⟩,⟨Z1499,(R Z5507 u127 127),Z1499,Z1499⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,⟨Z3445,(R Z7290 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7610 u116 116),(R u1 Z42 1)⟩,⟨Z938,(R Z5056 u127 127),Z938,Z938⟩,⟨Z1763,(R Z5787 u127 127),Z1763,Z1763⟩,⟨Z2679,(R Z6791 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z309 7),Z4240,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,(R Z5184 u84 84),Z1109,Z1109⟩,⟨Z1959,Z5976,Z1959,Z1959⟩,⟨(R (R Z2926 u116 116) u128 128),Z6894,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4778 u12 12) u76 76),Z493,Z493⟩,⟨Z1346,(R Z5366 u112 112),Z1346,Z1346⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7087,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u32 32),(R Z5561 u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u64 Z2464 64),Z6560,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3509,(R Z7393 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,Z7674,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5081 u84 84) u112 112),Z976,Z976⟩,⟨(R Z1817 u103 103),(R Z5815 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2757,Z6814,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),(R Z4633 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2072 104),Z6040,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2958 121),Z6932,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z599,(R (R Z4802 u12 12) u76 76),Z599,Z599⟩,⟨Z1386,(R Z5417 u127 127),Z1386,Z1386⟩,⟨Z2243,Z6348,Z2243,Z2243⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩,⟨⟨Z754,(R Z4904 u84 84),Z754,Z754⟩,⟨(R u96 Z1649 96),(R Z5672 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2556,(R Z6648 u116 116),Z2556,Z2556⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,Z7548,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4951 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2623,(R Z6729 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z194,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7756,Z194⟩,⟨Z1027,(R Z5132 u84 84),Z1027,Z1027⟩,⟨(R u104 Z1862 104),(R Z5843 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2825,Z6847,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5278 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6136,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6988,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,(R (R (R Z4852 u12 12) u76 76) u112 112),Z653,Z653⟩,⟨Z1447,(R Z5484 u109 109),Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u112 112),Z6428,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3413,Z7223,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7589,(R u65 Z30 65)⟩,⟨Z909,Z5026,Z909,Z909⟩,⟨Z1750,(R (R Z5761 u109 109) u112 112),Z1750,Z1750⟩,⟨Z2665,Z6757,Z2665,Z2665⟩⟩,⟨⟨Z289,(R Z4123 u84 84),(R Z7828 u116 116),Z289⟩,⟨(R Z1075 u87 87),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1922 u109 109),Z5860,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6881 u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z473,(R (R (R Z4763 u12 12) u76 76) u84 84),Z473,Z473⟩,⟨(R (R Z1314 u30 30) u58 58),Z5304,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z7066 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z695,(R (R Z4873 u12 12) u76 76),Z695,Z695⟩,⟨(R u126 Z1536 126),Z5533,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,Z6500,Z2413,Z2413⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,Z7619,(R u65 Z62 65)⟩,⟨Z943,(R Z5061 u84 84),Z943,Z943⟩,⟨Z1773,(R Z5791 u109 109),Z1773,Z1773⟩,⟨Z2683,Z6796,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R (R Z5189 u84 84) u127 127),Z1118,Z1118⟩,⟨(R u104 Z1965 104),Z5992,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1363,(R Z5381 u127 127),Z1363,Z1363⟩,⟨Z2230,Z6292,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7093 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4889 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1585 96),Z5572,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2512 57),Z6576,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7413,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R Z7703 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R Z5093 u84 84),Z980,Z980⟩,⟨Z1822,(R (R Z5820 u109 109) u112 112),Z1822,Z1822⟩,⟨Z2766,Z6818,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z361 71),(R Z4666 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5227 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6056,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,(R (R (R Z4806 u12 12) u76 76) u112 112),Z615,Z615⟩,⟨Z1390,(R Z5424 u112 112),Z1390,Z1390⟩,⟨Z2248,Z6364,Z2248,Z2248⟩,⟨Z3353,(R Z7143 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4912 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5680 u109 109) u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6668 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,Z7498,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7562 u116 116),(R u1 Z17 1)⟩,⟨Z868,(R Z4958 u109 109),Z868,Z868⟩,⟨Z1726,(R Z5716 u127 127),Z1726,Z1726⟩,⟨Z2651,Z6735,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4024 u12 12) u76 76) u112 112),(R Z7768 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R Z5136 u84 84),Z1038,Z1038⟩,⟨Z1874,(R Z5847 u112 112),Z1874,Z1874⟩,⟨Z2829,Z6856,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5283,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z6168,Z2166,Z2166⟩,⟨Z3071,(R Z7014 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z679,(R (R (R Z4861 u12 12) u76 76) u112 112),Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5492 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6448,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7254,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7594,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5035 u109 109) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5771 u112 112),Z1755,Z1755⟩,⟨Z2670,Z6769,Z2670,Z2670⟩⟩,⟨⟨Z295,(R Z4134 u84 84),(R Z7849 u116 116),Z295⟩,⟨Z1082,(R (R Z5176 u84 84) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5870 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6886,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z485,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z485,Z485⟩,⟨Z1325,Z5308,Z1325,Z1325⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨(R u126 Z3209 126),Z7074,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z702,(R (R (R Z4877 u12 12) u76 76) u109 109),Z702,Z702⟩,⟨(R u126 Z1544 126),(R Z5541 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2427,Z6520,Z2427,Z2427⟩,⟨Z3488,Z7316,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7630 u116 116),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5066 u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,(R Z5796 u112 112),Z1790,Z1790⟩,⟨Z2687,(R Z6804 u116 116),Z2687,Z2687⟩⟩,⟨⟨(R u71 Z319 71),(R Z4418 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5193,Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6915 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z531,(R (R (R Z4792 u12 12) u76 76) u112 112),Z531,Z531⟩,⟨Z1375,(R (R Z5390 u109 109) u112 112),Z1375,Z1375⟩,⟨Z2235,Z6308,Z2235,Z2235⟩,⟨Z3320,Z7103,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4894 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1634 96),Z5581,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2538 121),(R Z6596 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7421 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3839,(R Z7728 u116 116),Z160⟩,⟨Z984,(R Z5098 u84 84),Z984,Z984⟩,⟨Z1832,(R Z5828 u109 109),Z1832,Z1832⟩,⟨Z2771,Z6829,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z365 71),(R Z4706 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5253,Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6072,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6955,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z623,(R (R Z4810 u12 12) u76 76),Z623,Z623⟩,⟨Z1394,(R Z5430 u127 127),Z1394,Z1394⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨Z811,(R (R Z4920 u84 84) u127 127),Z811,Z811⟩,⟨(R u1 Z1666 1),(R Z5689 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6708,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,(R Z7510 u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R Z7529 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4929 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5695,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6716,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z166 u12 12),Z3866,Z7742,(R Z166 u12 12)⟩,⟨Z989,(R (R Z5107 u84 84) u109 109),Z989,Z989⟩,⟨Z1846,(R (R Z5836 u109 109) u127 127),Z1846,Z1846⟩,⟨(R u126 Z2809 126),(R Z6837 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4736 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1224,Z5266,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6964,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z637,(R (R (R Z4825 u12 12) u76 76) u127 127),Z637,Z637⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5463 u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2270,Z6404,Z2270,Z2270⟩,⟨Z3382,(R Z7200 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,Z7579,(R u65 Z23 65)⟩,⟨Z885,Z4967,Z885,Z885⟩,⟨Z1738,(R Z5736 u112 112),Z1738,Z1738⟩,⟨Z2658,Z6745,Z2658,Z2658⟩⟩,⟨⟨Z247,Z4056,Z7799,Z247⟩,⟨Z1054,(R (R Z5156 u84 84) u127 127),Z1054,Z1054⟩,⟨Z1888,(R (R Z5852 u112 112) u127 127),Z1888,Z1888⟩,⟨Z2838,Z6866,Z2838,Z2838⟩⟩,⟨⟨Z450,(R (R (R Z4756 u12 12) u76 76) u84 84),Z450,Z450⟩,⟨Z1282,(R Z5290 u109 109),Z1282,Z1282⟩,⟨Z2177,Z6188,Z2177,Z2177⟩,⟨(R (R Z3119 u116 116) u128 128),Z7054,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z685,(R (R Z4866 u12 12) u76 76),Z685,Z685⟩,⟨Z1496,(R Z5502 u127 127),Z1496,Z1496⟩,⟨(R u126 Z2394 126),Z6468,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7263 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7603 u116 116),(R u1 Z39 1)⟩,⟨Z919,(R Z5050 u127 127),Z919,Z919⟩,⟨Z1760,(R Z5782 u127 127),Z1760,Z1760⟩,⟨Z2676,Z6785,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z305 7),Z4200,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5181 u84 84),Z1103,Z1103⟩,⟨(R u104 Z1954 104),Z5964,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2907 104),Z6891,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4775 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1339,(R Z5320 u112 112),Z1339,Z1339⟩,⟨Z2220,Z6260,Z2220,Z2220⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4882 u12 12) u76 76) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1566,Z5556,Z1566,Z1566⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6544,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3503,Z7359,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7641 u116 116),(R u65 Z71 65)⟩,⟨Z973,(R (R Z5072 u84 84) u127 127),Z973,Z973⟩,⟨(R Z1814 u103 103),(R (R Z5801 u112 112) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6810,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4603,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1381,(R (R Z5402 u112 112) u127 127),Z1381,Z1381⟩,⟨Z2240,Z6328,Z2240,Z2240⟩,⟨Z3325,Z7119,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4901 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1643 96),Z5666,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7477 u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7542,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4941,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,Z6720,Z2616,Z2616⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3886,Z7751,(R (R Z191 u76 76) u84 84)⟩,⟨Z996,(R (R Z5114 u84 84) u127 127),Z996,Z996⟩,⟨(R u104 Z1855 104),(R Z5840 u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2816 126),Z6842,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4742 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6978,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4847 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1427 96),(R Z5480 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u112 112),Z6416,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3388,Z7216,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R Z7586 u116 116),(R u65 Z27 65)⟩,⟨Z899,Z4976,Z899,Z899⟩,⟨Z1744,(R Z5754 u112 112),Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6751,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4108,(R Z7813 u116 116),Z269⟩,⟨(R Z1072 u87 87),(R (R Z5167 u84 84) u109 109),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1897,(R Z5856 u127 127),Z1897,Z1897⟩,⟨Z2848,(R Z6872 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5297 u112 112) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2186,Z6204,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7060,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z691,(R (R Z4870 u12 12) u76 76),Z691,Z691⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5508 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2404,(R Z6488 u116 116),Z2404,Z2404⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7614,(R u1 Z43 1)⟩,⟨Z940,(R Z5057 u84 84),Z940,Z940⟩,⟨Z1764,(R Z5788 u127 127),Z1764,Z1764⟩,⟨Z2680,Z6793,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1113,(R Z5185 u84 84),Z1113,Z1113⟩,⟨(R u104 Z1961 104),Z5980,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,(R (R Z4779 u12 12) u76 76),Z509,Z509⟩,⟨Z1347,(R Z5372 u127 127),Z1347,Z1347⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7088,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R Z5562 u109 109),Z1579,Z1579⟩,⟨(R u64 Z2473 64),(R Z6564 u116 116),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R Z7683 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z5084 u84 84),Z977,Z977⟩,⟨Z1818,(R (R Z5817 u109 109) u112 112),Z1818,Z1818⟩,⟨Z2758,Z6815,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4636 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5219,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2075 104),Z6044,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2959 121),Z6933,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z605,(R (R Z4803 u12 12) u76 76),Z605,Z605⟩,⟨Z1387,Z5419,Z1387,Z1387⟩,⟨Z2244,Z6352,Z2244,Z2244⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩,⟨⟨Z758,(R Z4905 u84 84),Z758,Z758⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5673 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2560,Z6652,Z2560,Z2560⟩,⟨Z3568,Z7491,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R Z7550 u116 116),(R u1 Z14 1)⟩,⟨Z859,Z4952,Z859,Z859⟩,⟨Z1715,(R Z5706 u127 127),Z1715,Z1715⟩,⟨Z2632,Z6732,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4009 u12 12) u76 76),(R Z7757 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,(R Z5133 u84 84),Z1028,Z1028⟩,⟨(R Z1868 u116 116),(R Z5844 u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2826,Z6848,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5279,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6144,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6990 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R (R Z4854 u12 12) u76 76),Z654,Z654⟩,⟨Z1461,(R Z5485 u109 109),Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u112 112),Z6436,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3415,Z7224,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7590,(R u65 Z31 65)⟩,⟨Z910,(R Z5028 u127 127),Z910,Z910⟩,⟨Z1752,(R (R Z5767 u109 109) u127 127),Z1752,Z1752⟩,⟨Z2667,Z6760,Z2667,Z2667⟩⟩,⟨⟨Z290,(R Z4124 u84 84),(R Z7830 u116 116),Z290⟩,⟨Z1076,(R (R Z5172 u84 84) u112 112),Z1076,Z1076⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5861 u127 127),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6883 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z476,(R (R (R Z4764 u12 12) u76 76) u84 84),Z476,Z476⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2194,(R Z6228 u116 116),Z2194,Z2194⟩,⟨(R u126 Z3199 126),Z7068,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z696,(R (R Z4874 u12 12) u76 76),Z696,Z696⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5534 u109 109),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2415,Z6504,Z2415,Z2415⟩,⟨Z3470,Z7299,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R Z7621 u116 116),(R u65 Z63 65)⟩,⟨Z958,(R Z5063 u84 84),Z958,Z958⟩,⟨Z1787,(R Z5792 u109 109),Z1787,Z1787⟩,⟨Z2684,Z6799,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5190 u84 84),Z1119,Z1119⟩,⟨(R u104 Z1966 104),Z5996,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4784 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1369,(R Z5382 u109 109),Z1369,Z1369⟩,⟨Z2232,Z6296,Z2232,Z2232⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4890 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,Z5577,Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z6580,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,Z7416,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7710 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,(R (R Z5094 u84 84) u109 109),Z981,Z981⟩,⟨Z1826,(R (R Z5821 u109 109) u112 112),Z1826,Z1826⟩,⟨Z2767,Z6819,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z362 71),(R Z4668 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5229,Z1182,Z1182⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u112 112),Z6060,(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R u104 (R Z2080 u103 103) 104) u112 112)⟩,⟨(R u121 Z2963 121),Z6942,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,(R (R Z4807 u12 12) u76 76),Z618,Z618⟩,⟨Z1391,Z5426,Z1391,Z1391⟩,⟨Z2250,Z6368,Z2250,Z2250⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4913 u84 84) u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5683 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6672,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,(R Z7499 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7564 u116 116),(R u1 Z18 1)⟩,⟨Z875,(R Z4959 u112 112),Z875,Z875⟩,⟨Z1729,(R Z5718 u112 112),Z1729,Z1729⟩,⟨Z2652,Z6736,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4045 u12 12) u76 76) u127 127),Z7769,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R Z5137 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1876,(R Z5848 u112 112),Z1876,Z1876⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5284 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,Z6172,Z2167,Z2167⟩,⟨(R u64 Z3088 64),(R Z7020 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z680,(R (R Z4862 u12 12) u76 76),Z680,Z680⟩,⟨Z1484,(R (R Z5493 u112 112) u127 127),Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),Z6452,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7255 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R Z7595 u116 116),Z35⟩,⟨(R Z914 u84 84),(R Z5040 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,(R Z5772 u112 112),Z1756,Z1756⟩,⟨Z2672,(R Z6777 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z296,(R Z4136 u84 84),(R Z7851 u116 116),Z296⟩,⟨Z1088,(R (R (R Z5177 u84 84) u112 112) u127 127),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5871 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6887,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z486,(R (R Z4768 u12 12) u76 76),Z486,Z486⟩,⟨Z1328,(R Z5309 u127 127),Z1328,Z1328⟩,⟨Z2210,Z6244,Z2210,Z2210⟩,⟨(R (R u126 Z3210 126) u128 128),Z7075,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z703,(R (R (R Z4878 u12 12) u76 76) u109 109),Z703,Z703⟩,⟨(R u126 Z1545 126),(R Z5543 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127),Z6524,(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127)⟩,⟨Z3489,Z7322,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7631,(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5068 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1791,(R Z5797 u112 112),Z1791,Z1791⟩,⟨Z2690,Z6806,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z320 71),(R Z4420 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z6016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R (R Z4793 u12 12) u76 76),Z535,Z535⟩,⟨Z1376,(R Z5393 u109 109),Z1376,Z1376⟩,⟨Z2236,Z6312,Z2236,Z2236⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4895 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1635 96),(R Z5583 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7422,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3840,Z7737,(R Z162 u12 12)⟩,⟨Z985,(R Z5100 u84 84),Z985,Z985⟩,⟨Z1833,(R Z5829 u109 109),Z1833,Z1833⟩,⟨(R u126 Z2800 126),Z6830,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4707 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u32 32),Z5254,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6956,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,(R (R (R Z4812 u12 12) u76 76) u127 127),Z625,Z625⟩,⟨Z1396,Z5450,Z1396,Z1396⟩,⟨Z2259,Z6380,Z2259,Z2259⟩,⟨Z3373,Z7178,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4921,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5690 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6712 u116 116),Z2596,Z2596⟩,⟨Z3591,Z7512,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7535,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5696,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6717,Z2611,Z2611⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3868,Z7745,(R (R Z188 u76 76) u84 84)⟩,⟨Z990,(R (R Z5108 u84 84) u112 112),Z990,Z990⟩,⟨(R u104 Z1849 104),(R (R Z5837 u109 109) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2812 126),Z6839,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,(R (R Z4737 u12 12) u76 76),Z387,Z387⟩,⟨(R u96 Z1228 96),Z5268,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z6104,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6967,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R (R Z4839 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5466 u112 112),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2271,Z6408,Z2271,Z2271⟩,⟨Z3384,Z7202,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,Z7581,(R u65 Z24 65)⟩,⟨Z887,Z4970,Z887,Z887⟩,⟨Z1740,(R (R Z5737 u112 112) u127 127),Z1740,Z1740⟩,⟨Z2659,(R Z6746 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z259,Z4068,(R Z7801 u116 116),Z259⟩,⟨Z1058,(R (R Z5158 u84 84) u112 112),Z1058,Z1058⟩,⟨Z1893,Z5853,Z1893,Z1893⟩,⟨Z2839,(R Z6867 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z459,(R (R (R Z4757 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨Z1288,(R Z5292 u112 112),Z1288,Z1288⟩,⟨Z2180,Z6192,Z2180,Z2180⟩,⟨(R Z3120 u128 128),Z7055,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z686,(R (R (R Z4867 u12 12) u76 76) u127 127),Z686,Z686⟩,⟨Z1497,Z5503,Z1497,Z1497⟩,⟨(R (R Z2396 u109 109) u112 112),Z6472,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3441,(R Z7276 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7605,(R u1 Z40 1)⟩,⟨Z922,Z5051,Z922,Z922⟩,⟨Z1761,Z5783,Z1761,Z1761⟩,⟨Z2677,Z6786,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),(R Z4221 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5182 u84 84) u127 127),Z1105,Z1105⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨(R u104 Z2914 104),Z6892,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z491,(R (R (R Z4776 u12 12) u76 76) u109 109),Z491,Z491⟩,⟨Z1340,Z5321,Z1340,Z1340⟩,⟨Z2221,Z6264,Z2221,Z2221⟩,⟨(R Z3237 u61 61),Z7085,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),(R Z5558 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 Z2460 64),Z6548,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3505,Z7367,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R Z7650 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R Z5073 u84 84),Z974,Z974⟩,⟨Z1815,(R Z5806 u127 127),Z1815,Z1815⟩,⟨(R (R Z2741 u54 54) u61 61),Z6811,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4630 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5214 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2068 104),Z6032,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4799 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1384,Z5408,Z1384,Z1384⟩,⟨Z2241,Z6340,Z2241,Z2241⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1644 96),Z5670,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7484 u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7543,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z4945 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5701 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6721,Z2619,Z2619⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7752 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1023,(R (R Z5130 u84 84) u109 109),Z1023,Z1023⟩,⟨(R u104 Z1857 104),(R Z5841 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2818 126),Z6845,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5276 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6124,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6980 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4848 u12 12) u76 76) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1433 96),(R (R Z5481 u109 109) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6420,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3390,Z7217,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7587,(R u65 Z28 65)⟩,⟨Z907,Z5018,Z907,Z907⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6753,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,(R Z4121 u84 84),(R Z7815 u116 116),Z270⟩,⟨(R Z1073 u87 87),(R (R Z5168 u84 84) u109 109),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5858,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2851,Z6878,Z2851,Z2851⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1312 u58 58),(R Z5302 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2187,Z6208,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7061,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z692,(R (R Z4871 u12 12) u76 76),Z692,Z692⟩,⟨(R u126 Z1533 126),Z5527,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2406,Z6492,Z2406,Z2406⟩,⟨Z3447,Z7294,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7615,(R u1 Z44 1)⟩,⟨Z941,(R Z5058 u84 84),Z941,Z941⟩,⟨Z1765,(R (R Z5789 u109 109) u112 112),Z1765,Z1765⟩,⟨Z2681,Z6794,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z311 7),Z4313,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1114,(R (R Z5186 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u104 Z1962 104),Z5984,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,(R (R Z4780 u12 12) u76 76),Z512,Z512⟩,⟨Z1349,(R Z5375 u112 112),Z1349,Z1349⟩,⟨Z2226,Z6284,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7091,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1580 96),(R (R Z5565 u109 109) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2507,Z6568,Z2507,Z2507⟩,⟨Z3517,Z7407,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R Z7685 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,(R Z5088 u84 84),Z978,Z978⟩,⟨Z1820,(R (R Z5818 u109 109) u112 112),Z1820,Z1820⟩,⟨Z2761,(R Z6816 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4646 u109 109) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),Z6048,(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,⟨(R u121 Z2960 121),Z6936,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z606,(R (R Z4804 u12 12) u76 76),Z606,Z606⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨Z2245,Z6356,Z2245,Z2245⟩,⟨Z3351,Z7136,Z3351,Z3351⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4910 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5678,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2563,Z6660,Z2563,Z2563⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7554,(R u1 Z15 1)⟩,⟨Z864,Z4956,Z864,Z864⟩,⟨Z1723,(R Z5707 u127 127),Z1723,Z1723⟩,⟨Z2634,Z6733,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4022 u12 12) u76 76) u112 112),(R Z7764 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5134 u84 84),Z1032,Z1032⟩,⟨Z1871,(R Z5845 u112 112),Z1871,Z1871⟩,⟨Z2827,Z6849,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4748 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5280,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,Z6148,Z2163,Z2163⟩,⟨(R u121 Z3060 121),Z6998,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,(R (R (R Z4858 u12 12) u76 76) u127 127),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5487 u109 109) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3417,(R Z7225 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7591,(R u65 Z32 65)⟩,⟨(R Z911 u84 84),(R Z5031 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,(R Z5769 u112 112),Z1753,Z1753⟩,⟨Z2668,(R Z6762 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z4131 u84 84),Z7831,Z293⟩,⟨Z1077,(R (R Z5173 u84 84) u112 112),Z1077,Z1077⟩,⟨Z1924,(R Z5862 u127 127),Z1924,Z1924⟩,⟨(R (R Z2874 u87 87) u103 103),Z6884,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z483,(R (R (R Z4765 u12 12) u76 76) u84 84),Z483,Z483⟩,⟨Z1317,(R Z5306 u127 127),Z1317,Z1317⟩,⟨Z2196,Z6232,Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7069,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z699,(R (R (R Z4875 u12 12) u76 76) u127 127),Z699,Z699⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5537,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2417,Z6508,Z2417,Z2417⟩,⟨Z3471,Z7300,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7627,(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5064 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1788,(R Z5793 u109 109),Z1788,Z1788⟩,⟨Z2685,Z6802,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z317 7),Z4397,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5191 u84 84) u127 127),Z1121,Z1121⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6901,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4787 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,(R Z5383 u112 112),Z1372,Z1372⟩,⟨Z2233,Z6300,Z2233,Z2233⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4891 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5578,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),Z6588,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7419,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7716 u116 116),Z141⟩,⟨Z982,(R (R Z5095 u84 84) u112 112),Z982,Z982⟩,⟨Z1827,(R (R (R Z5822 u109 109) u112 112) u127 127),Z1827,Z1827⟩,⟨Z2769,(R Z6827 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4670 u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u112 112),Z6064,(R (R u104 (R Z2081 u103 103) 104) u112 112),(R (R u104 (R Z2081 u103 103) 104) u112 112)⟩,⟨(R u121 Z2964 121),Z6946,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,(R (R Z4808 u12 12) u76 76),Z620,Z620⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨Z2253,Z6370,Z2253,Z2253⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4914 u84 84) u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1659,(R (R Z5686 u109 109) u127 127),Z1659,Z1659⟩,⟨(R Z2584 u58 58),Z6700,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,Z7505,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7568,(R u65 Z20 65)⟩,⟨Z877,Z4961,Z877,Z877⟩,⟨Z1734,(R Z5724 u127 127),Z1734,Z1734⟩,⟨Z2655,Z6737,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7774 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5148 u84 84),Z1046,Z1046⟩,⟨Z1877,(R (R Z5849 u112 112) u127 127),Z1877,Z1877⟩,⟨Z2831,Z6860,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5285 u109 109) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6176,Z2171,Z2171⟩,⟨Z3091,(R Z7032 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z682,(R (R Z4863 u12 12) u76 76),Z682,Z682⟩,⟨Z1485,Z5496,Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z6456,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7256,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7596,(R u1 Z36 1)⟩,⟨Z915,(R (R Z5041 u112 112) u127 127),Z915,Z915⟩,⟨Z1757,(R (R Z5773 u112 112) u127 127),Z1757,Z1757⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨Z297,(R (R Z4160 u84 84) u109 109),(R Z7852 u116 116),Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1951 104),(R Z5872 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2878,Z6888,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4769 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1331,(R Z5311 u127 127),Z1331,Z1331⟩,⟨Z2216,Z6248,Z2216,Z2216⟩,⟨(R u64 Z3219 64),Z7078,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z704,(R (R (R Z4879 u12 12) u76 76) u109 109),Z704,Z704⟩,⟨(R u126 Z1546 126),(R Z5551 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),(R Z6528 u116 116),(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7632 u116 116),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R Z5069 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1799,(R Z5798 u112 112),Z1799,Z1799⟩,⟨Z2692,Z6807,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z324 71),Z4473,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,(R (R Z4794 u12 12) u76 76),Z538,Z538⟩,⟨Z1377,(R (R Z5396 u109 109) u127 127),Z1377,Z1377⟩,⟨Z2237,Z6316,Z2237,Z2237⟩,⟨Z3322,(R Z7105 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1637 96),(R Z5585 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2542 121),Z6604,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7461,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3841,Z7738,(R Z163 u12 12)⟩,⟨Z986,(R (R Z5101 u84 84) u127 127),Z986,Z986⟩,⟨Z1834,(R (R Z5831 u109 109) u127 127),Z1834,Z1834⟩,⟨(R u126 Z2803 126),Z6832,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4730 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1207 u32 32),Z5256,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z626,(R (R (R Z4818 u12 12) u76 76) u109 109),Z626,Z626⟩,⟨Z1398,(R Z5453 u127 127),Z1398,Z1398⟩,⟨(R Z2264 u12 12),Z6392,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4923,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5691 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6713,Z2605,Z2605⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7537 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4936 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5697 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z6718,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3875,(R Z7746 u116 116),(R Z189 u76 76)⟩,⟨Z992,(R Z5110 u84 84),Z992,Z992⟩,⟨(R u104 Z1851 104),(R Z5838 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2813 126),Z6840,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5270 u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z6969 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4840 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 Z1421 96),(R Z5472 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,Z6410,Z2276,Z2276⟩,⟨Z3385,Z7204,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7584,(R u65 Z25 65)⟩,⟨Z895,(R Z4971 u109 109),Z895,Z895⟩,⟨Z1741,(R Z5751 u127 127),Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6749,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z267,(R Z4092 u109 109),(R Z7806 u116 116),Z267⟩,⟨Z1067,(R Z5159 u84 84),Z1067,Z1067⟩,⟨Z1894,Z5854,Z1894,Z1894⟩,⟨Z2840,Z6868,Z2840,Z2840⟩⟩,⟨⟨Z460,(R (R (R Z4758 u12 12) u76 76) u84 84),Z460,Z460⟩,⟨Z1302,(R Z5294 u112 112),Z1302,Z1302⟩,⟨Z2183,Z6196,Z2183,Z2183⟩,⟨(R Z3121 u116 116),Z7057,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z689,(R (R (R Z4868 u12 12) u76 76) u109 109),Z689,Z689⟩,⟨Z1498,(R Z5505 u127 127),Z1498,Z1498⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3443,(R Z7288 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z7608,(R u1 Z41 1)⟩,⟨Z926,(R Z5053 u127 127),Z926,Z926⟩,⟨Z1762,(R Z5785 u127 127),Z1762,Z1762⟩,⟨Z2678,Z6790,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z308 7),(R Z4224 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5183 u84 84),Z1108,Z1108⟩,⟨Z1957,Z5972,Z1957,Z1957⟩,⟨(R u104 Z2920 104),Z6893,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4777 u12 12) u76 76) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1341,(R Z5362 u127 127),Z1341,Z1341⟩,⟨Z2222,Z6268,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7086,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u32 32),(R (R Z5559 u109 109) u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2461,Z6556,Z2461,Z2461⟩,⟨Z3506,(R Z7375 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7651,(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,(R Z5076 u84 84),Z975,Z975⟩,⟨(R Z1816 u103 103),(R Z5810 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6812,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4632 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5215 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2069 104),Z6036,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2957 121),Z6928,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R (R Z4801 u12 12) u76 76),Z545,Z545⟩,⟨Z1385,(R Z5414 u127 127),Z1385,Z1385⟩,⟨Z2242,(R Z6344 u116 116),Z2242,Z2242⟩,⟨Z3328,(R Z7126 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1646 96),(R Z5671 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2551 121),Z6644,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7486 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7544 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4946,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5704 u127 127),Z1706,Z1706⟩,⟨Z2620,Z6724,Z2620,Z2620⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7753,(R (R Z193 u76 76) u84 84)⟩,⟨Z1025,(R (R Z5131 u84 84) u112 112),Z1025,Z1025⟩,⟨Z1859,(R (R Z5842 u112 112) u127 127),Z1859,Z1859⟩,⟨Z2821,(R Z6846 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5277 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6128,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6985,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R (R Z4850 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5483 u109 109),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2292 u76 76),Z6424,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z7588,(R u65 Z29 65)⟩,⟨Z908,(R Z5022 u112 112),Z908,Z908⟩,⟨Z1749,(R Z5760 u127 127),Z1749,Z1749⟩,⟨(R Z2664 u116 116),Z6754,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,(R Z4122 u84 84),Z7827,Z287⟩,⟨Z1074,(R (R Z5169 u84 84) u109 109),Z1074,Z1074⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5859 u127 127),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z2852,(R Z6879 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z472,(R (R (R Z4762 u12 12) u76 76) u84 84),Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),Z5303,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2188,Z6212,Z2188,Z2188⟩,⟨(R u126 Z3197 126),Z7064,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z693,(R (R Z4872 u12 12) u76 76),Z693,Z693⟩,⟨(R u126 Z1535 126),(R Z5531 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2407,Z6496,Z2407,Z2407⟩,⟨Z3449,Z7297,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7616 u116 116),(R u1 Z45 1)⟩,⟨Z942,(R Z5059 u84 84),Z942,Z942⟩,⟨Z1771,(R Z5790 u109 109),Z1771,Z1771⟩,⟨Z2682,Z6795,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z314 7),Z4316,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,(R Z5187 u84 84),Z1115,Z1115⟩,⟨(R u104 Z1963 104),Z5988,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4781 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨Z2228,(R Z6288 u116 116),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7092,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1582 96),(R (R Z5571 u112 112) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7409 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7695 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,(R Z5090 u84 84),Z979,Z979⟩,⟨Z1821,(R (R Z5819 u109 109) u112 112),Z1821,Z1821⟩,⟨Z2764,Z6817,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4648 u109 109) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5225,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 (R Z2078 u103 103) 104) u112 112),Z6052,(R (R u104 (R Z2078 u103 103) 104) u112 112),(R (R u104 (R Z2078 u103 103) 104) u112 112)⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,(R (R (R Z4805 u12 12) u76 76) u109 109),Z609,Z609⟩,⟨Z1389,(R Z5423 u109 109),Z1389,Z1389⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩,⟨⟨(R Z780 u12 12),(R Z4911 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5679 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2576,Z6664,Z2576,Z2576⟩,⟨Z3570,Z7497,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7561,(R u1 Z16 1)⟩,⟨Z866,Z4957,Z866,Z866⟩,⟨Z1724,(R Z5710 u112 112),Z1724,Z1724⟩,⟨Z2635,Z6734,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4023 u12 12) u76 76) u112 112),Z7767,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1034,(R Z5135 u84 84),Z1034,Z1034⟩,⟨Z1873,(R (R Z5846 u112 112) u127 127),Z1873,Z1873⟩,⟨Z2828,(R Z6854 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4749 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5281,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨(R Z3069 u127 127),Z7000,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,(R (R Z4859 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5490 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6444 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3420,Z7253,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7593,(R u65 Z33 65)⟩,⟨(R Z912 u84 84),(R Z5032 u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,(R Z5770 u112 112),Z1754,Z1754⟩,⟨Z2669,Z6764,Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4133 u84 84),(R Z7840 u116 116),Z294⟩,⟨Z1079,(R (R Z5174 u84 84) u112 112),Z1079,Z1079⟩,⟨Z1931,(R Z5868 u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6885,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z484,(R (R (R Z4766 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1322,Z5307,Z1322,Z1322⟩,⟨Z2198,Z6236,Z2198,Z2198⟩,⟨(R u126 Z3208 126),Z7072,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z701,(R (R (R (R Z4876 u12 12) u76 76) u109 109) u112 112),Z701,Z701⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5538,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2425,Z6512,Z2425,Z2425⟩,⟨Z3472,Z7303,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7628 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5065 u84 84) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1789,(R (R Z5795 u109 109) u127 127),Z1789,Z1789⟩,⟨Z2686,Z6803,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z318 71),Z4406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,(R (R Z5192 u84 84) u127 127),Z1124,Z1124⟩,⟨Z1975,Z6004,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6904,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,(R (R Z4790 u12 12) u76 76),Z519,Z519⟩,⟨Z1373,(R Z5389 u127 127),Z1373,Z1373⟩,⟨Z2234,Z6304,Z2234,Z2234⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1633 96),(R Z5580 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7420,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z157,Z3837,Z7719,Z157⟩,⟨Z983,(R Z5096 u84 84),Z983,Z983⟩,⟨Z1828,(R (R Z5827 u109 109) u127 127),Z1828,Z1828⟩,⟨Z2770,Z6828,Z2770,Z2770⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4672 u112 112) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1203 u32 32),(R Z5234 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6952,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4809 u12 12) u76 76),Z621,Z621⟩,⟨Z1393,Z5428,Z1393,Z1393⟩,⟨Z2254,Z6372,Z2254,Z2254⟩,⟨Z3359,(R Z7168 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4915 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u1 Z1663 1),(R Z5687 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6704 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3585,Z7508,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7576 u116 116),(R u65 Z21 65)⟩,⟨Z879,Z4962,Z879,Z879⟩,⟨Z1735,(R (R Z5725 u109 109) u112 112),Z1735,Z1735⟩,⟨Z2656,Z6739,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7780 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R (R Z5150 u84 84) u112 112),Z1047,Z1047⟩,⟨Z1879,(R Z5850 u112 112),Z1879,Z1879⟩,⟨Z2836,(R Z6861 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z436,(R (R (R Z4753 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5287 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z6180,Z2173,Z2173⟩,⟨Z3107,Z7039,Z3107,Z3107⟩⟩,⟨⟨Z683,(R (R Z4864 u12 12) u76 76),Z683,Z683⟩,⟨Z1487,Z5499,Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6460,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7601,(R u1 Z37 1)⟩,⟨(R Z916 u84 84),Z5044,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z5779,Z1758,Z1758⟩,⟨Z2674,Z6780,Z2674,Z2674⟩⟩,⟨⟨Z298,(R Z4171 u84 84),Z298,Z298⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5179 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1952 104),Z5956,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2885,Z6889,Z2885,Z2885⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4770 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1336,(R Z5312 u127 127),Z1336,Z1336⟩,⟨Z2217,Z6252,Z2217,Z2217⟩,⟨(R u64 Z3220 64),Z7082,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z705,(R (R (R Z4880 u12 12) u76 76) u109 109),Z705,Z705⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),Z6532,(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127)⟩,⟨Z3500,Z7354,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z7636,(R u65 Z69 65)⟩,⟨Z971,(R Z5070 u84 84),Z971,Z971⟩,⟨Z1805,(R Z5799 u112 112),Z1805,Z1805⟩,⟨Z2719,Z6808,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4586 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5200 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6024 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6922,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4795 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,(R Z5399 u112 112),Z1378,Z1378⟩,⟨Z2238,Z6320,Z2238,Z2238⟩,⟨Z3323,Z7107,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4899 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1638 96),(R Z5662 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2544 121),Z6608,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z7466 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R Z7739 u116 116),Z164⟩,⟨Z987,(R Z5103 u84 84),Z987,Z987⟩,⟨Z1838,(R Z5832 u109 109),Z1838,Z1838⟩,⟨(R u126 Z2806 126),Z6835,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4732 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1222 96),(R Z5257 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z6092,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6960,Z3018,Z3018⟩⟩,⟨⟨Z628,(R (R (R Z4819 u12 12) u76 76) u112 112),Z628,Z628⟩,⟨Z1403,(R Z5457 u112 112),Z1403,Z1403⟩,⟨(R Z2265 u12 12),(R Z6396 u116 116),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3376,Z7185,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5692 u112 112) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6714,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3596,Z7518,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43744 ok43744)
