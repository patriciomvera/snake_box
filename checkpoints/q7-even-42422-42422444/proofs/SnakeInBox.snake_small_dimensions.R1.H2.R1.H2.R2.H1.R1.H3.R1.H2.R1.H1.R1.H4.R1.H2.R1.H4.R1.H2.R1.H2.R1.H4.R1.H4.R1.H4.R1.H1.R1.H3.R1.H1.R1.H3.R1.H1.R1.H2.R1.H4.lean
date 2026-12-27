import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 7231979442191768993812) (lf 57349)) (node (lf 99517413499013) (lf 117653784674332) (lf 882796793409601574) (lf 99517413499013)) (node (lf 6644359235) (lf 8412616123096857378880) (lf 6644359235) (lf 6644359235)) (node (lf 7047274597) (lf 6272631650169745866760) (lf 7047274597) (lf 7047274597))) (node (node (lf 109960357789828) (lf 100064886947894) (lf 7453250300183650320406) (lf 109960357789828)) (node (lf 1351106279510458380) (lf 8412679162496524402732) (lf 8781560007372927746104) (lf 1351106279510458380)) (node (lf 48933703852041) (lf 963880278534307912) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 7674737322161552801800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 7114227723) (lf 7453313352777456877594) (lf 1812111379)) (node (lf 12148170899) (lf 1080962874132299828) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540187664) (lf 131948912394324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3408153) (lf 936825693675978764) (lf 3408153) (lf 3408153))) (node (node (lf 32437539397651) (lf 1116987273641295900) (lf 6494001601647080685604) (lf 32437539397651)) (node (lf 8120639541) (lf 963870381855916086) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 7674476113383164837896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 6125012668180596998164) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 109960223064092) (lf 891794097059708948) (lf 1204359)) (node (lf 1035923583015338118) (lf 126452293746716) (lf 828755796904312874) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 1035933474257272896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 7453232278088559411208) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 42333143932933) (lf 1080966172666970123) (lf 7231979443291280621590) (lf 42333143932933)) (node (lf 7449485359) (lf 1080958477025542188) (lf 1071961172301643838) (lf 7449485359)) (node (lf 7969930299079227113608) (lf 9150620998433449492552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2039929) (lf 1071931485487693832) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 125353654517850) (lf 90166933094432) (lf 5704687637)) (node (lf 101167217918116) (lf 1026919679543509044) (lf 101167217918116) (lf 101167217918116)) (node (lf 117661905731730) (lf 1035945569153761366) (lf 117661905731730) (lf 117661905731730)) (node (lf 3408169) (lf 7305658327697637818380) (lf 3408169) (lf 3408169))) (node (node (lf 1279039888305635340) (lf 864791188308672540) (lf 7453277329477995986980) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777873) (lf 7674512142180183867400) (lf 1777873) (lf 1777873)) (node (lf 3424597) (lf 855765297221861396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 94567328858156) (lf 6125012669280108625942) (lf 2483134469)) (node (lf 7046832165) (lf 819749695819005996) (lf 855780693203468336) (lf 7046832165)) (node (lf 98531217821735768159698950) (lf 1116998268757950528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235950) (lf 8781415865796572561416) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 8781623039076013375510) (lf 1187975)) (node (lf 16040583343) (lf 9150422829054728552500) (lf 999907975907491910) (lf 16040583343)) (node (lf 44535388921869) (lf 117656200593484) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040505) (lf 666609717644263436) (lf 1040505) (lf 1040505))) (node (node (lf 118209782145171) (lf 125352782102539) (lf 855785088431357984) (lf 118209782145171)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 8456585306) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391797) (lf 7010591487311040937996) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 900825483422728220) (lf 972867686445547556) (lf 14966579355)) (node (lf 69823350956091) (lf 8855301948771138011194) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 7674521149379438624776) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 98965375320116) (lf 82470351667222) (lf 188423)) (node (lf 90067113590792198824411146) (lf 7896107278036934131756) (lf 8191210153817619808312) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 109956800544840) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 8781478916191355863048) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1117002667811340360) (lf 6272631660065350516762) (lf 2214731789)) (node (lf 132504104607889) (lf 8486403092794760036404) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448523) (lf 117653784674388) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 6789095450437302304780) (lf 3195149) (lf 3195149))) (node (node (lf 5973155863) (lf 131950456062064) (lf 972885277557686304) (lf 5973155863)) (node (lf 9076653869361651826838) (lf 8412616117599299239990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1117024657037197418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 1071933684510949388) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 1080973869248479260) (lf 7453313359374526644262) (lf 12013838499)) (node (lf 864796144030826654) (lf 963872583295090746) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214755541699262988326) (lf 8191047997842755108872) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3285391) (lf 7305676346494193844244) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7969849205141493235732) (lf 155659)) (node (lf 810742502000967812) (lf 1117010363385823260) (lf 909818391173873702) (lf 810742502000967812)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 7231862342004387381256) (lf 7047274569) (lf 7047274569))) (node (node (lf 106507) (lf 1035927979182309430) (lf 7305703369191469744150) (lf 106507)) (node (lf 97318390292621) (lf 963864886713696300) (lf 999900279326097464) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 1026930672914874440) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523800663) (lf 8781541966586139164680) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 136347495596043) (lf 7969849208440028119066) (lf 12013707411)) (node (lf 12550824099) (lf 8412679166894570913844) (lf 12550824099) (lf 12550824099)) (node (lf 16174948559) (lf 131949851967572) (lf 16174948559) (lf 16174948559)) (node (lf 3244315) (lf 6272631652368769122316) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 900818886352863260) (lf 7453232293481722200100) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 8855401025763917086774) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 7231817312605183361044) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 5637373963) (lf 909808495569223700) (lf 1335435)) (node (lf 3288653861) (lf 1117024657037197340) (lf 936842187961401386) (lf 3288653861)) (node (lf 125357748953282) (lf 105561572671552) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856929895) (lf 747672311913824264) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 105562445021248) (lf 855766399552307222) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 819754093328646196) (lf 7969930296323065118788) (lf 4228243495)) (node (lf 972891882211803272) (lf 109959619362888) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 136905775325369) (lf 6051198665889813790732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12080816274) (lf 131948912263179) (lf 855775192826560544) (lf 12080816274)) (node (lf 101167217803412) (lf 1116991671688314932) (lf 101167217803412) (lf 101167217803412)) (node (lf 12544182333624451366932) (lf 1080981565830152278) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260715) (lf 747674510937079820) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 1035927976698888220) (lf 7010591500505180471332) (lf 2214846491)) (node (lf 1414164371814563866) (lf 1116992771199942710) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 8781316786604770230280) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 936830091722489876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 8191048005539336503318) (lf 9463472261)) (node (lf 3825606665) (lf 819749698637578284) (lf 8781541988576371720240) (lf 3825606665)) (node (lf 127007486189767) (lf 8855464081656258527296) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 7453277314084833198088) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302667) (lf 105562445430848) (lf 747682203089240090) (lf 1302667)) (node (lf 4362477613) (lf 864790090541957172) (lf 936859780147445834) (lf 4362477613)) (node (lf 1495237412451287052) (lf 1035953265466703948) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991297) (lf 6124994649384040972300) (lf 991297) (lf 991297))) (node (node (lf 963870385950048390) (lf 1080990363735162982) (lf 936849882931986464) (lf 963870385950048390)) (node (lf 135802102669479) (lf 864791189650931766) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 8855473108646722584676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522869) (lf 7969822179145682452492) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459926) (lf 105559156588572) (lf 7453250308979743342630) (lf 999903581552459926)) (node (lf 96111964126363120197550110) (lf 8855337977568157040698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369781444) (lf 8781325793804024987656) (lf 15369781444) (lf 15369781444)) (node (lf 3457381) (lf 6272640663966070390804) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 98962086723595) (lf 7010501420816051503126) (lf 1237127)) (node (lf 102815948431523) (lf 94563637755948) (lf 7674728341350577111096) (lf 102815948431523)) (node (lf 57729796874311) (lf 1080973869248512072) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 7969849198544423469064) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 125353654517836) (lf 6494001596149522546714) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 900818889976905780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893198023) (lf 1117010363385823316) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 3825377289) (lf 136348502573176) (lf 1071965570347876384) (lf 3825377289)) (node (lf 3825655861) (lf 900819989488533558) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 5460866824533992112136) (lf 5973401685) (lf 5973401685)) (node (lf 3195205) (lf 6124994653782087483412) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 125351037075484) (lf 828753597881057318) (lf 15235080355)) (node (lf 35738356162593) (lf 1026922978078392378) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941383) (lf 765686706262507528) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 7010555462912068419604) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 98965106622492) (lf 7453367392674450538516) (lf 548899)) (node (lf 1026919682631049348) (lf 131948912263196) (lf 8781587019075087368230) (lf 1026919682631049348)) (node (lf 14161633475) (lf 105559156686912) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 8191093033839028895752) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155211) (lf 864793392365174842) (lf 8781442895090918227990) (lf 1155211)) (node (lf 96768634470564) (lf 8855464070661142249516) (lf 7969876249829001691198) (lf 96768634470564)) (node (lf 119311039013063) (lf 109959619231816) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986667575) (lf 909801898499457032) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 117653784674315) (lf 972862188887408666) (lf 14161207443)) (node (lf 1387139475112869908) (lf 9150548929844295155764) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16174948497) (lf 1080981565830021206) (lf 16174948497) (lf 16174948497)) (node (lf 3440925) (lf 7231862344203410636812) (lf 3440925) (lf 3440925))) (node (node (lf 102265185853578) (lf 98962086723612) (lf 8781397866791225835556) (lf 102265185853578)) (node (lf 136902151184567) (lf 1080963973643976758) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382309134366) (lf 6124985639985762959368) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178833) (lf 7969687075554907602964) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 126450682527755) (lf 8781587009179482718228) (lf 1597603)) (node (lf 3825606695) (lf 810742496564248620) (lf 7231952435987167510576) (lf 3825606695)) (node (lf 125357547602052) (lf 963875880487796800) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324327) (lf 7010528434717234380808) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 94567664820362) (lf 1026926277485690944) (lf 882787997316579350) (lf 94567664820362)) (node (lf 11879702695) (lf 8412535051706494795828) (lf 909835983359918150) (lf 11879702695)) (node (lf 99739700883462732043010058) (lf 125351037141068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708208312) (lf 6789068428839538032652) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1237015) (lf 9060728922) (lf 909820588183601184) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1116991672091082804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775721031) (lf 1080981566769725526) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391789) (lf 7453250294686092181516) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 864793387331960860) (lf 7305766427282834440228) (lf 2080595991)) (node (lf 105015911211163) (lf 1116992771602710582) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 1071938082556870676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 819754097288069172) (lf 792716001010778134) (lf 10000375941)) (node (lf 10920724719606016802824) (lf 7379562415175108132908) (lf 8781587024572645507120) (lf 10920724719606016802824)) (node (lf 127008023109831) (lf 9150620994035402981440) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856716849) (lf 7010591485112017682440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 963880280480464968) (lf 855768595756744730) (lf 1433735)) (node (lf 7583703057) (lf 8855301945472603127860) (lf 8781623070961850581072) (lf 7583703057)) (node (lf 6376005711) (lf 1080990361923141708) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7231799293808627335180) (lf 3227907) (lf 3227907))) (node (node (lf 1543675913) (lf 131948912394251) (lf 1071957873766367264) (lf 1543675913)) (node (lf 100617327796375) (lf 8486367065097252634678) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522871) (lf 7969849200743446724620) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 105561572507676) (lf 7010555472807673069606) (lf 1335331)) (node (lf 106115691372719) (lf 1116994970222952506) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369535652) (lf 6272586614173472079880) (lf 15369535652) (lf 15369535652)) (node (lf 3408231) (lf 7305658332095684329492) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73733) (lf 98965375500340) (lf 6272640665065582018582) (lf 73733)) (node (lf 837764100167843978) (lf 1080958476085723180) (lf 8781532985775163473976) (lf 837764100167843978)) (node (lf 57729259986953) (lf 1026930672914825288) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 136347495530503) (lf 7305658335394219212826) (lf 9731940489)) (node (lf 3691421747) (lf 98963160662068) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 8456454228) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 747674506507845644) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 819749693805658140) (lf 1071967769371164704) (lf 5972959241)) (node (lf 4362543159) (lf 1080963973643862070) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 6051162634893771505672) (lf 5973385289) (lf 5973385289)) (node (lf 3211591) (lf 7010438369321756573716) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 117653516222492) (lf 7453340380972290916390) (lf 1351717)) (node (lf 12953567416) (lf 102263037968442) (lf 12953567416) (lf 12953567416)) (node (lf 1108016365720846534) (lf 882780298318970888) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539315) (lf 7010591491709087449108) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 100064886702108) (lf 882786897804951572) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1117018059967332380) (lf 1071947978162110502) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 105561572606016) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032777) (lf 6494001586253917896712) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 102263910252602) (lf 7969822184643240591382) (lf 1155085)) (node (lf 1433647) (lf 1035922480751755308) (lf 936853183077679166) (lf 1433647)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781975) (lf 8191327221019652587528) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 792723697592205344) (lf 1220629)) (node (lf 101716973740197) (lf 98964502954036) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 1026938369899003990) (lf 6107603027) (lf 6107603027)) (node (lf 3227943) (lf 6272640659568023879692) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 1080962874132037660) (lf 765702103586127908) (lf 18143888236557)) (node (lf 136351858475188) (lf 8855464076158700388406) (lf 136351858475188) (lf 136351858475188)) (node (lf 122609909481630) (lf 7010429355525432049672) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293521) (lf 747678904554356756) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 136348770959388) (lf 999880488116797460) (lf 1409359877)) (node (lf 7046897703) (lf 810742499382820908) (lf 7231979457584931782704) (lf 7046897703)) (node (lf 98530627489893313900199942) (lf 1026926274868363328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332299202606) (lf 7674611221371986198536) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385031) (lf 105562445267008) (lf 909809595080851478) (lf 385031)) (node (lf 12819226795) (lf 9150404814656219037748) (lf 936857581124190278) (lf 12819226795)) (node (lf 13826089098) (lf 8456405068) (lf 13826089098) (lf 13826089098)) (node (lf 8523735103) (lf 7453151215494289850380) (lf 8523735103) (lf 8523735103))) (node (node (lf 5838725143) (lf 125353654567012) (lf 909823886718533664) (lf 5838725143)) (node (lf 93696104730989123407757334) (lf 7896044233139708969014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 125352782102618) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522861) (lf 7010555458514021908492) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 1035930175722176540) (lf 855774096133701668) (lf 6375596055)) (node (lf 102816283967642) (lf 7896071256936496496698) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 7010438362724686807048) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 6789140490831622602772) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 900818890580885556) (lf 891795194289324054) (lf 13221666949)) (node (lf 1400875) (lf 9150449846254446313516) (lf 7231979461982978293816) (lf 1400875)) (node (lf 8486466157489772093574) (lf 105561572851776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175186096) (lf 7674674271766769500168) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695919) (lf 1035937874786959432) (lf 936833390257373210) (lf 1695919)) (node (lf 132504104607919) (lf 900818887158333492) (lf 1071975465952804952) (lf 132504104607919)) (node (lf 7449731147) (lf 8456585292) (lf 7449731147) (lf 7449731147)) (node (lf 3449251) (lf 675616916899020812) (lf 3449251) (lf 3449251))) (node (node (lf 3825475607) (lf 9329164394) (lf 999903577189629984) (lf 3825475607)) (node (lf 7010591510958326464662) (lf 864791192469504054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 126452293779558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473723) (lf 909804097522712588) (lf 3473723) (lf 3473723))) (node (node (lf 3422871587) (lf 109957203165212) (lf 8781442903887011250214) (lf 3422871587)) (node (lf 7084410014100092207262) (lf 1116994970223018042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 7305604282303086018568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391851) (lf 747678908983590932) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598025) (lf 837769595577647158) (lf 7305658333195195957270) (lf 598025)) (node (lf 26941055131661) (lf 1026915279752036396) (lf 891813888269008952) (lf 26941055131661)) (node (lf 57730333745221) (lf 1117002666804412488) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 8191237149027105013768) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 125351037141003) (lf 8781397861293667696666) (lf 14026940553)) (node (lf 3959873587) (lf 98962086985780) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 126450951569492) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227927) (lf 855760899175350284) (lf 3227927) (lf 3227927))) (node (node (lf 10330573028832359645192) (lf 963864884028997660) (lf 1071975465952673824) (lf 10330573028832359645192)) (node (lf 4362543157) (lf 100061598613558) (lf 4362543157) (lf 4362543157)) (node (lf 16711885015) (lf 6789032397843495747592) (lf 16711885015) (lf 16711885015)) (node (lf 3342663) (lf 8191029990041315360788) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 7114227740) (lf 855775195645329446) (lf 55528894341157)) (node (lf 1597507) (lf 900825483691229248) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 972852292208558088) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424633) (lf 7674674278363839266836) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7305766418486741418004) (lf 155653)) (node (lf 125906229502117) (lf 1026938369496236060) (lf 7453376409769309945894) (lf 125906229502117)) (node (lf 13356277955) (lf 8486403099391829803072) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 6493992579054663139336) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 109960827576454) (lf 963870384875814966) (lf 765694407004733462) (lf 109960827576454)) (node (lf 1351104630041640972) (lf 8486466138791496826924) (lf 936849884542795832) (lf 1351104630041640972)) (node (lf 57729796874249) (lf 8855401035659521736776) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 9329000532) (lf 7969822186842263846938) (lf 1812127763)) (node (lf 12550856883) (lf 1116991671688134708) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 136347495776340) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3490073) (lf 972854491231813644) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 94566456066076) (lf 6789149506826970382372) (lf 50031738724379)) (node (lf 8120639541) (lf 8412679167994082541622) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244363) (lf 6272586620770541846548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 109960491499548) (lf 7674755343157132083220) (lf 1335431)) (node (lf 1035927981061849222) (lf 131948912394268) (lf 8781478934883053535274) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 105560230494272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 7674593206973476683784) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 1116994971498381370) (lf 7674701301061115166742) (lf 42334217805837)) (node (lf 3154468903) (lf 1116987274044571692) (lf 7674737355146901635140) (lf 3154468903)) (node (lf 936859236700815496) (lf 1035937873914544200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032793) (lf 5534689831825006821388) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 126450683035659) (lf 765703198936973344) (lf 46732801187861)) (node (lf 101167217918100) (lf 9150620987438333214772) (lf 101167217918100) (lf 101167217918100)) (node (lf 48933972254741) (lf 8855473100950141190230) (lf 48933972254741) (lf 48933972254741)) (node (lf 3457321) (lf 7453232280287582666764) (lf 3457321) (lf 3457321))) (node (node (lf 1279038238836817932) (lf 900819985864507420) (lf 7969786163542802956324) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 9150620988537844842550) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899937488) (lf 7969660047360073564168) (lf 14899937488) (lf 14899937488)) (node (lf 3473749) (lf 882786895388737556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 6789095455934860443670) (lf 4630618117)) (node (lf 3825508361) (lf 8412535047308448284716) (lf 8781505959779352690736) (lf 3825508361)) (node (lf 118210990497987) (lf 105561572720704) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080995317645164718) (lf 6789194527430081380360) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 999881587628425238) (lf 1302673)) (node (lf 1450033) (lf 7379562419573154644020) (lf 8781650087062056714310) (lf 1450033)) (node (lf 42336231399437) (lf 125351037190220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040497) (lf 8781316788803793485836) (lf 1040497) (lf 1040497))) (node (node (lf 118209782210711) (lf 125353654730852) (lf 882806686598234144) (lf 118209782210711)) (node (lf 105015777091735) (lf 837769594705231926) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1117024657037197402) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424565) (lf 7231952416195958210572) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 105558217064476) (lf 1071946878650482724) (lf 12819095703)) (node (lf 69823350956087) (lf 9150449853951027707962) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 7969669054559328321544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 7969732111551181389844) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 6125057705276382412822) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8855337969871575646252) (lf 855785091249979448) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 963880277192048712) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 7231979435594699227144) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1117002668079775816) (lf 6493992588950267789338) (lf 3288473613)) (node (lf 864788446912544912) (lf 900818888634728500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 1035945568885194836) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 2214764553) (lf 131949851967499) (lf 107759119400992) (lf 2214764553)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 131949851967594) (lf 1777753) (lf 1777753)) (node (lf 3440961) (lf 5682272796012252938260) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 1117002666804314140) (lf 7674674288259443916838) (lf 15235063971)) (node (lf 860289795624386718) (lf 1116994970223067194) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526599) (lf 693629116385280008) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 7453250299084138692628) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 8191210134026410508308) (lf 286731)) (node (lf 1026919682631049378) (lf 117656200593436) (lf 8781559997477323096102) (lf 1026919682631049378)) (node (lf 13624729795) (lf 900825487046672448) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 7305649318299359805448) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 221195) (lf 100064887128118) (lf 7674638250666331865110) (lf 221195)) (node (lf 95119232770189) (lf 1080958476085837868) (lf 1071957873766760504) (lf 95119232770189)) (node (lf 114912455614661) (lf 1035937872303833160) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800631) (lf 7674755336560062316552) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 136348770959444) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 12550824083) (lf 8486466143189543338036) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 136347898544212) (lf 16174948553) (lf 16174948553)) (node (lf 3277083) (lf 6493992581253686394892) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 98961147199516) (lf 7969741127546529169444) (lf 85232590957989897410068490)) (node (lf 991289) (lf 9150548930943806783542) (lf 991289) (lf 991289)) (node (lf 69825364451415) (lf 5682263782215928414216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440973) (lf 7305604288900155785236) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 9328820252) (lf 8781559987581718446100) (lf 1597579)) (node (lf 3825524773) (lf 131949851967516) (lf 972870984980430890) (lf 3825524773)) (node (lf 109964384813188) (lf 963875879414054976) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826572574827) (lf 8781397851398063046664) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017453136398098442) (lf 105558753935371) (lf 7305793441184017317910) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 819754093865517108) (lf 936856481612562500) (lf 7449468967)) (node (lf 58829174317131) (lf 9150666034429723279432) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712122584) (lf 6124985642184786214924) (lf 16712122584) (lf 16712122584))) (node (node (lf 98966046916740) (lf 136348502523994) (lf 972868784883023904) (lf 98966046916740)) (node (lf 1499191) (lf 98964503085108) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 1117010363385987158) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3309867) (lf 8781397853597086302220) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1080963973643681820) (lf 8191183121224739258404) (lf 2214846487)) (node (lf 1414162721943142426) (lf 100064014712886) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 5682272789415183171592) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 972858889278324756) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 94567060717612) (lf 693636812966674454) (lf 10000343173)) (node (lf 7046897713) (lf 7084387488397454164012) (lf 909823888732012592) (lf 7046897713)) (node (lf 127008023060679) (lf 9150611986836148224064) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 7969786148149640167432) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 109960491532360) (lf 765696601867157530) (lf 1433739)) (node (lf 3288702993) (lf 8412580087702768582708) (lf 972888577166475338) (lf 3288702993)) (node (lf 1695823) (lf 1080989262411497548) (lf 1695823) (lf 1695823)) (node (lf 925761) (lf 6272568601973985820684) (lf 925761) (lf 925761))) (node (node (lf 963870386419851398) (lf 1117019160754192486) (lf 972878680487821344) (lf 963870386419851398)) (node (lf 135802102669463) (lf 7896071254737473241142) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 9150621013826612281444) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359031) (lf 828739304229896204) (lf 3359031) (lf 3359031))) (node (node (lf 2214846493) (lf 1026926274868150300) (lf 8191120071929467584550) (lf 2214846493)) (node (lf 106115691405495) (lf 9150485882748046737466) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369781412) (lf 693629111553441800) (lf 15369781412) (lf 15369781412)) (node (lf 3506533) (lf 6494001592850987663380) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 98965375369268) (lf 7231862349700968775702) (lf 1368199)) (node (lf 6862972516324592599178) (lf 963864884029259820) (lf 7969876246530466807864) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 1117002666804346952) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 8191210127429340741640) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 126450682920971) (lf 6789149501329412243482) (lf 3288604689)) (node (lf 1080969475564880016) (lf 98961684267060) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14966972619) (lf 117656200593492) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 7674539165976971395084) (lf 3162383) (lf 3162383))) (node (node (lf 5972860937) (lf 136347898544139) (lf 936859778536783904) (lf 5972860937)) (node (lf 3825655861) (lf 963870381587398710) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 5534653800828964536328) (lf 5973401673) (lf 5973401673)) (node (lf 3227973) (lf 6272568606372032331796) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 131948912148508) (lf 8781478932684030279718) (lf 12013887651)) (node (lf 11806208975238511067168) (lf 9150620990736868098106) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 135805726941351) (lf 792708304429383688) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 7674638249566820237332) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536390155) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 136347495645212) (lf 972868785957175334) (lf 1368103)) (node (lf 15235375299) (lf 1026926274868248640) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 738665112659066888) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269899) (lf 900822189384204346) (lf 7010591492808599076886) (lf 1269899)) (node (lf 96768634470540) (lf 9150611975841031946284) (lf 882809987549134910) (lf 96768634470540)) (node (lf 114912455614601) (lf 8486529204579442917448) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712130791) (lf 7969930263337716285448) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 117657073041494) (lf 999883786651680794) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 963869284760207412) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1080978823360086160) (lf 1117010363385856086) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3490077) (lf 7453223273088327909388) (lf 3490077) (lf 3490077))) (node (node (lf 102264984453258) (lf 1026919677798285340) (lf 6494019616045590200356) (lf 102264984453258)) (node (lf 136902151184565) (lf 1116992771199811638) (lf 136902151184565) (lf 136902151184565)) (node (lf 105785658223678075989245982) (lf 6272559592575707807752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211601) (lf 693635713455046676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161948) (lf 8191327227616722354196) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 7896017206044386557996) (lf 7674674293757002055728) (lf 3288653833)) (node (lf 125357748953220) (lf 8855401031261475225664) (lf 125357748953220) (lf 125357748953220)) (node (lf 61030076833839) (lf 7231889363602151653384) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 94567463469188) (lf 1035933474257109003) (lf 7674737329858134196246) (lf 94567463469188)) (node (lf 12819243183) (lf 8486322028001467220020) (lf 8781560015069509140550) (lf 12819243183)) (node (lf 99740291179273090748661770) (lf 126450682986572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711876792) (lf 7010429357724455305228) (lf 16711876792) (lf 16711876792))) (node (node (lf 2080563219) (lf 8456454155) (lf 936842186350477344) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 7379535399074901999670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 1117010363788755030) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 7969759128750899150860) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 963872580610506780) (lf 7674701308757696561188) (lf 4228112411)) (node (lf 104466155454634) (lf 7379562422871689527354) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 6125057704176870785044) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 819754097556504628) (lf 828744798566613014) (lf 11074117765)) (node (lf 10920940896786848202788) (lf 864785691555921964) (lf 972874283515314224) (lf 10920940896786848202788)) (node (lf 7896134315035445444742) (lf 1035933475868033088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454063665) (lf 7231952413996934955016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 109960491647048) (lf 882790193923620890) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 9150449850652492824628) (lf 999913473465630800) (lf 91882494649641645491191824)) (node (lf 7449747535) (lf 1117019159478976588) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163))) (node (node (lf 3825393685) (lf 136347495776267) (lf 882809985133166624) (lf 3825393685)) (node (lf 105015642742935) (lf 864791191127326774) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 1080989263351119972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3359035) (lf 855760901994168332) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 109956263641116) (lf 7453277330577507614758) (lf 2617548835)) (node (lf 106115691372703) (lf 102263037722682) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 6493947543058389352456) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 7453232284685629177876) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899020805) (lf 1116991672963498036) (lf 6494001593950499291158) (lf 4899020805)) (node (lf 837765199679471754) (lf 1116987273641558060) (lf 7453376419664914595896) (lf 837765199679471754)) (node (lf 48933703852101) (lf 1035937872303784008) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 136348770959436) (lf 7453232287984164061210) (lf 11879456909)) (node (lf 3959857203) (lf 1116991671688069172) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1035953265466703956) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 765688905285763084) (lf 3293455) (lf 3293455))) (node (node (lf 5973155873) (lf 837764092583575580) (lf 114356189265952) (lf 5973155873)) (node (lf 466999) (lf 1116992771199696950) (lf 466999) (lf 466999)) (node (lf 8120901717) (lf 6124949611188743929864) (lf 8120901717) (lf 8120901717)) (node (lf 3227975) (lf 7305586274501646270484) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 6040485916) (lf 7674701309857208188966) (lf 3557138469)) (node (lf 12953567408) (lf 9150666026733141884986) (lf 12953567408) (lf 12953567408)) (node (lf 1108016365720846502) (lf 891787497707929608) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 7231952420594004721684) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 102263909990428) (lf 7674737328758622568468) (lf 1335429)) (node (lf 127005875298467) (lf 125352782102556) (lf 7010555475006696325162) (lf 127005875298467)) (node (lf 55530505183301) (lf 963875879145603136) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 6789149491433807593480) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 1026922978950807610) (lf 8191183113528157863958) (lf 24740957921293)) (node (lf 3288719403) (lf 1116987273641803820) (lf 972881980096708670) (lf 3288719403)) (node (lf 119310502109321) (lf 1026930674659786824) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 972852293282758664) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425491) (lf 1117010364661170262) (lf 855774093314916384) (lf 5704425491)) (node (lf 101716973740181) (lf 1026919678201331764) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 8855464093750886432854) (lf 6107619411) (lf 6107619411)) (node (lf 3260711) (lf 6494001588452941152268) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 1116991671687872540) (lf 6789194542823244169252) (lf 15944730714125)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827033) (lf 7231790284410349322248) (lf 1827033) (lf 1827033)) (node (lf 3342673) (lf 765693303332274196) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 9060728860) (lf 1071938082557460500) (lf 2483101701)) (node (lf 7046750217) (lf 6863008545114027376684) (lf 7305766433879904206896) (lf 7046750217)) (node (lf 98531217785703672605851654) (lf 1035933474257322048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058063) (lf 7969759126551875895304) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 1080969472745799744) (lf 936831192845123606) (lf 647215)) (node (lf 16040452267) (lf 819754096684089396) (lf 8781587036667273412678) (lf 16040452267)) (node (lf 13624688778) (lf 1035945568885194828) (lf 13624688778) (lf 13624688778)) (node (lf 8523604031) (lf 7674512144379207122956) (lf 8523604031) (lf 8523604031))) (node (node (lf 5838921751) (lf 1080989263955099748) (lf 936845484885409824) (lf 5838921751)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 1117019159478976602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309873) (lf 7969786150348663422988) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 1080966172666970140) (lf 882795693897973796) (lf 6375858207)) (node (lf 855786745484361882) (lf 8412580091001303466042) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 7231799291609604079624) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244383) (lf 7010501419716539875348) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221798021) (lf 98965375254580) (lf 936831191234117654) (lf 13221798021)) (node (lf 58827831877675) (lf 864785694911365164) (lf 7305766438277950718008) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 9150666030031676768320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507124760752) (lf 7969822176946659196936) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7600842271574581133446) (lf 109960491778120) (lf 972862187813208090) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 7896107282434980642868) (lf 1071978764487688286) (lf 106114751766673)) (node (lf 6375989319) (lf 1117024657037197388) (lf 6375989319) (lf 6375989319)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795))) (node (node (lf 5972959255) (lf 1117024658043895920) (lf 104460584468512) (lf 5972959255)) (node (lf 9076653869361651925158) (lf 900819986133090358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 9150666050922397696102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3506491) (lf 936825695286984716) (lf 3506491) (lf 3506491))) (node (node (lf 6644097059) (lf 1026930672914726940) (lf 7010591501604692099110) (lf 6644097059)) (node (lf 864796144299327662) (lf 102263037788218) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 8781397857995132813332) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79174032212100) (lf 900819990092513334) (lf 7969741119849947774998) (lf 79174032212100)) (node (lf 24741897609229) (lf 1080958476085788716) (lf 8781541992974418231352) (lf 24741897609229)) (node (lf 48933166948361) (lf 109959619182664) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255098540210) (lf 882780300735184904) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 126452897726548) (lf 765696606027989018) (lf 14027202705)) (node (lf 12282405043) (lf 1026919677798547508) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 1080990361923141716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277079) (lf 882782497342226444) (lf 3277079) (lf 3277079))) (node (node (lf 10330573028833030733832) (lf 94564040146972) (lf 122052770775072) (lf 10330573028833030733832)) (node (lf 4362543157) (lf 1080963973643927606) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043081) (lf 7010393326728413020168) (lf 136903762043081) (lf 136903762043081)) (node (lf 3408201) (lf 675621314945531924) (lf 3408201) (lf 3408201))) (node (node (lf 99517413499043) (lf 131948912214044) (lf 8781505954281794551846) (lf 99517413499043)) (node (lf 4765294659) (lf 900825484228100160) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 999873890375434248) (lf 62129454243941) (lf 62129454243941)) (node (lf 3449251) (lf 7969822183543728963604) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 7453340371076686266388) (lf 286725)) (node (lf 125905692565637) (lf 1035945568885194780) (lf 7969885243834116915238) (lf 125905692565637)) (node (lf 13624713411) (lf 900825485704495168) (lf 13624713411) (lf 13624713411)) (node (lf 7584161895) (lf 6789140484234552836104) (lf 7584161895) (lf 7584161895))) (node (node (lf 109960827576452) (lf 100064886997046) (lf 7010555464011580047382) (lf 109960827576452)) (node (lf 1351106279510409228) (lf 8855401020266358947884) (lf 972878681561825336) (lf 1351106279510409228)) (node (lf 57730333745161) (lf 9150548940839411433544) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147447) (lf 8191246156226359771144) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 131948912214027) (lf 8191183115727181119514) (lf 10134659219)) (node (lf 12282388643) (lf 98964502904884) (lf 12282388643) (lf 12282388643)) (node (lf 14027448521) (lf 8456585300) (lf 14027448521) (lf 14027448521)) (node (lf 3522841) (lf 76972793528332) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 819754091852234780) (lf 7010510435711887654948) (lf 85231410240267290920763402)) (node (lf 532537) (lf 8486466144289054965814) (lf 532537) (lf 532537)) (node (lf 1558297154224275482) (lf 8190984947447971807240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260747) (lf 6789095454835348815892) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 9328754716) (lf 7969903248337021779988) (lf 1597575)) (node (lf 1035927981531652230) (lf 136347495776284) (lf 7231979454286396899370) (lf 1035927981531652230)) (node (lf 125907571876035) (lf 1080969471202066496) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355938164155175485482) (lf 7969741112153366380552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 80999653353768227677749252) (lf 102263910547514) (lf 7969849206241004863510) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 7084369478396991160372) (lf 7969885260326791331908) (lf 4228243499)) (node (lf 972888033719779464) (lf 1080973869248757832) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032761) (lf 5682263784414951669772) (lf 8121032761) (lf 8121032761))) (node (node (lf 98966046916740) (lf 7114276875) (lf 792724797103849504) (lf 98966046916740)) (node (lf 828761849185206420) (lf 1035926878798266420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531272257522516036) (lf 9150621006130030886998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522857) (lf 7969741114352389636108) (lf 3522857) (lf 3522857))) (node (node (lf 1279039888305586188) (lf 100061195714588) (lf 792723701350400036) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 1035927978309894198) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 891794094777696276) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1035922479140667403) (lf 7010456384819777716246) (lf 4630683653)) (node (lf 7046897701) (lf 8855256905078282829868) (lf 882802290967740464) (lf 7046897701)) (node (lf 127007083520195) (lf 8486529200181396406336) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436039342) (lf 7010555456314998652936) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433745) (lf 105562176995392) (lf 1071939182069088278) (lf 1433745)) (node (lf 35737416622125) (lf 864790090139303988) (lf 1071965570348154950) (lf 35737416622125)) (node (lf 44535388872717) (lf 136347495645260) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040449) (lf 5682272791614206427148) (lf 1040449) (lf 1040449))) (node (node (lf 819742003734659206) (lf 126453166194790) (lf 891813885987192864) (lf 819742003734659206)) (node (lf 135802505339063) (lf 7379562420672666271798) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 131949851967578) (lf 122610110881991) (lf 122610110881991)) (node (lf 3473717) (lf 7453313345080875483148) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 105558753935388) (lf 6789167522324991524902) (lf 14966579351)) (node (lf 34638576148527) (lf 864793391492759610) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603338648727093284) (lf 8191029983444245594120) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391845) (lf 8191093040436098662420) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 963869282075574283) (lf 6272631657866327261206) (lf 581639)) (node (lf 90068884532267569981440010) (lf 9150485875051465343020) (lf 7305793459875714990136) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 1026930672914759752) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 7305766411889671651336) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 109960223506504) (lf 7010501423015074758682) (lf 5435957261)) (node (lf 1080969475564880044) (lf 8855337974269622157364) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966989007) (lf 117654858416212) (lf 14966989007) (lf 14966989007)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 3825475605) (lf 131950724497520) (lf 936857579513495584) (lf 3825475605)) (node (lf 1515577) (lf 8855337975369133785142) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 136347898544234) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 675621310113693716) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 109959619084316) (lf 7969822193439333613606) (lf 11476983971)) (node (lf 1581121) (lf 102263037837370) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 738665108095631368) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 765693307493105684) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 136348770959367) (lf 855765300040679444) (lf 548875)) (node (lf 1026915284114751620) (lf 125351037190172) (lf 7969930279830390702118) (lf 1026915284114751620)) (node (lf 14161600707) (lf 105558754033728) (lf 14161600707) (lf 14161600707)) (node (lf 7584161893) (lf 7453223270889304653832) (lf 7584161893) (lf 7584161893))) (node (node (lf 352267) (lf 1116992772206690358) (lf 7969786155846221561878) (lf 352267)) (node (lf 97318390243469) (lf 1116987273641672748) (lf 7305793463174249873470) (lf 97318390243469)) (node (lf 119310502125765) (lf 1080973869248626760) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 7969903241739952013320) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 9060728916) (lf 855768598575562778) (lf 10403111059)) (node (lf 1482805) (lf 963869283418030132) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1026938369496268886) (lf 14027399313) (lf 14027399313)) (node (lf 3293467) (lf 6789140486433576091660) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776339) (lf 98961684070428) (lf 8191102056431446442020) (lf 102815008776339)) (node (lf 106115288719541) (lf 963870384271835190) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913148743045081579550) (lf 666607513789169672) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457357) (lf 7453178241490100633620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 9328869404) (lf 8191291198819703324692) (lf 1335443)) (node (lf 2617548809) (lf 136347898544156) (lf 1071950177185366058) (lf 2617548809)) (node (lf 1026930679425286276) (lf 8412679173491640680512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574823) (lf 6494019600652427411464) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774698310208405636) (lf 105559156588555) (lf 7453367393773962166294) (lf 774698310208405636)) (node (lf 7449600047) (lf 7896026217641687826484) (lf 972885278631592004) (lf 7449600047)) (node (lf 58829040083011) (lf 1080973870188331080) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712122552) (lf 6272559594774731063308) (lf 16712122552) (lf 16712122552))) (node (node (lf 98966046916740) (lf 136347495645195) (lf 999890383049900064) (lf 98966046916740)) (node (lf 31339772698647) (lf 9150666023434607001652) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522401300) (lf 117656200757334) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326251) (lf 6789167508031340363788) (lf 3326251) (lf 3326251))) (node (node (lf 4228128799) (lf 1116992771199516700) (lf 828752498369429540) (lf 4228128799)) (node (lf 105015911276715) (lf 9150666024534118629430) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 675614713043927048) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 999880487445200916) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 94566456066059) (lf 738672804677025814) (lf 11074084997)) (node (lf 7046832137) (lf 9150422824656682041388) (lf 8781560002974881234992) (lf 7046832137)) (node (lf 127007486173379) (lf 1026926276613275712) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856913489) (lf 792708308187611144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695883) (lf 109960223162440) (lf 792718200034033690) (lf 1695883)) (node (lf 7583703085) (lf 8486367063997741006900) (lf 1071967769371410506) (lf 7583703085)) (node (lf 5436465227) (lf 1117018059967332428) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 6789077436038792790028) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 126452293746699) (lf 999900278654697504) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 864791190053584950) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1035953267077333092) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408183) (lf 8781478918390379118604) (lf 3408183) (lf 3408183))) (node (node (lf 4362346525) (lf 1080969471201902620) (lf 765703203097755686) (lf 4362346525)) (node (lf 106115691405487) (lf 900822188511789114) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909249589412) (lf 6051225685288554807304) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 6789149498030877360148) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 1035926879402246196) (lf 7969732112650693017622) (lf 1630343)) (node (lf 783720904639398026) (lf 1026915279751970860) (lf 8191237175415384080440) (lf 783720904639398026)) (node (lf 57730333745223) (lf 109959619117128) (lf 57730333745223) (lf 57730333745223)) (node (lf 1666396739890462770) (lf 855758702970912776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 126453166161996) (lf 7010510430214329516058) (lf 5436088337)) (node (lf 1080969475564863632) (lf 963869282075770932) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040714443) (lf 131948912263252) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 7969687071156861091852) (lf 3211535) (lf 3211535))) (node (node (lf 5973155861) (lf 136348771008632) (lf 972888576092618784) (lf 5973155861)) (node (lf 66524279136309) (lf 1026920777310109750) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 5682227753418909384712) (lf 8120901719) (lf 8120901719)) (node (lf 3342661) (lf 6493929535256949604372) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 136347495530524) (lf 7231979452087373643814) (lf 15235113123)) (node (lf 106115691389105) (lf 1035930177333149754) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 828737101985218568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424627) (lf 7969786154746709934100) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 98965375057948) (lf 7969876226739257507860) (lf 1106053)) (node (lf 3691372583) (lf 8456454172) (lf 999890383721447462) (lf 3691372583)) (node (lf 1613893) (lf 1080969471202000960) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 8781388844198808289288) (lf 8121098345) (lf 8121098345))) (node (node (lf 1400971) (lf 102263910137914) (lf 7231952421693516349462) (lf 1400971)) (node (lf 95119165653132) (lf 1026915281496997932) (lf 7674737351848366751806) (lf 95119165653132)) (node (lf 119310502125705) (lf 1026930673317609544) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130775) (lf 8191291192222633558024) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 747687700647411744) (lf 14161240211)) (node (lf 1387137825643986964) (lf 98963160776756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 117656200626262) (lf 1728595) (lf 1728595)) (node (lf 3522845) (lf 7969732107153134878732) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 1035926877187244060) (lf 7010528450110397169700) (lf 837756402512576650)) (node (lf 105565532897460) (lf 100064014581814) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038159) (lf 6493920521460625080328) (lf 14967038159) (lf 14967038159)) (node (lf 3244369) (lf 8781343814799604269076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 9329000476) (lf 972858890352525332) (lf 1089541)) (node (lf 7046832167) (lf 8855247897879028072492) (lf 828759095439196208) (lf 7046832167)) (node (lf 1630279) (lf 9150548936441364922432) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 7305676339897124077576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647185) (lf 1035933476740448320) (lf 891795196571336726) (lf 647185)) (node (lf 16040468655) (lf 819754095341912116) (lf 7969930297422576746566) (lf 16040468655)) (node (lf 99740291233317385788735498) (lf 131948912214092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800671) (lf 7231790286609372577804) (lf 8523800671) (lf 8523800671))) (node (node (lf 3691175955) (lf 9329164378) (lf 855780690384781344) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 837769591349788726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1080989262411497562) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 765688909446594572) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 102260621656092) (lf 7969849213937586257956) (lf 6375596059)) (node (lf 104466155454618) (lf 864793388137316410) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 6272631656766815633428) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 837768496066019380) (lf 855766396733489174) (lf 13221601413)) (node (lf 10920940896786177097736) (lf 864785692092792876) (lf 8781623053369664536624) (lf 10920940896786177097736)) (node (lf 8486430125394151096454) (lf 1080969471202246720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507191877809) (lf 7305739390291907379208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 891797393312579610) (lf 1433759)) (node (lf 106114751783085) (lf 864790092957876276) (lf 1071971067906293840) (lf 106114751783085)) (node (lf 5302214727) (lf 126452293746764) (lf 5302214727) (lf 5302214727)) (node (lf 3326211) (lf 7674521151578461880332) (lf 3326211) (lf 3326211))) (node (node (lf 5972877333) (lf 136348770959466) (lf 936853181466918944) (lf 5972877333)) (node (lf 135802505322647) (lf 8855301946572114755638) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 1117018060370149476) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391803) (lf 7305793435686459179020) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 109956800512028) (lf 7969786164642314584102) (lf 2885984291)) (node (lf 105015911309487) (lf 963872580610719802) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616135) (lf 6789095448238279049224) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457383) (lf 7969741118750436147220) (lf 3457383) (lf 3457383)))) (node (node (node (lf 139273) (lf 98964502642699) (lf 6789149499130388987926) (lf 139273)) (node (lf 1417261) (lf 94566456328236) (lf 7674737348549831868472) (lf 1417261)) (node (lf 57729796874309) (lf 109958277005384) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 7674728314962298044424) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 9060728908) (lf 7674593216869081333786) (lf 14026940557)) (node (lf 3557187619) (lf 98964502839348) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125297862) (lf 1117018059967332436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326223) (lf 792710503452639244) (lf 3326223) (lf 3326223))) (node (node (lf 5973155849) (lf 900814488306286620) (lf 1071971067906097184) (lf 5973155849)) (node (lf 8120639543) (lf 100064014467126) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 6272523563778688778248) (lf 8120901705) (lf 8120901705)) (node (lf 3260743) (lf 7674521155976508391444) (lf 3260743) (lf 3260743))) (node (node (lf 6778363941) (lf 125351037141020) (lf 7969849215037097885734) (lf 6778363941)) (node (lf 106115624272048) (lf 1080966173606936634) (lf 106115624272048) (lf 106115624272048)) (node (lf 1071983720075411622) (lf 909801896485847048) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375481) (lf 7305739396888977145876) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 105557411463179) (lf 7969885233938512265236) (lf 1597573)) (node (lf 127005875364007) (lf 1080990361923141660) (lf 7969786166841337839658) (lf 127005875364007)) (node (lf 55531042054213) (lf 105559156752448) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 7010510420318724866056) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42333143965709) (lf 1035930178205564986) (lf 828744801788035094) (lf 42333143965709)) (node (lf 3288719399) (lf 94566456573996) (lf 8781623061066245931070) (lf 3288719399)) (node (lf 119311039013001) (lf 1035937872572366920) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577650871) (lf 8781623031379431981064) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 117656200593419) (lf 972867685371379744) (lf 3557007381)) (node (lf 99517816152213) (lf 8855464075059188760628) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 3309863) (lf 6789149493632830849036) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 98964502642716) (lf 7010555471708161441828) (lf 18143888187405)) (node (lf 136352328261812) (lf 1026920779055136822) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827025) (lf 7305577260705321746440) (lf 1827025) (lf 1827025)) (node (lf 3375445) (lf 792714901499150356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 8455946251) (lf 693636808134836246) (lf 4630585349)) (node (lf 3825606693) (lf 7084369473998944649260) (lf 7674701315354766327856) (lf 3825606693)) (node (lf 98531217821732469624815622) (lf 105560230543424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192058031) (lf 8191120055436793167880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 1080969471201902603) (lf 8781587010278994346006) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7896044232040197341236) (lf 8191327255104513048646) (lf 12819226791)) (node (lf 113263322349706) (lf 1080981565829988428) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826438225983) (lf 7969660049559096819724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 1117018059967332363) (lf 96764002959392) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 126452293746778) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326257) (lf 792710507210866700) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 1116994970222805020) (lf 7969885242734605287460) (lf 10671579287)) (node (lf 1564735) (lf 8486367067296275890234) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339076) (lf 7305586267904576503816) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277151) (lf 7231862348601457147924) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7231862348606289805445) (lf 98965106884660) (lf 972859988789952534) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 900814488574951468) (lf 7674701319752812838968) (lf 58827831894059)) (node (lf 1646665) (lf 1080969472141819968) (lf 1646665) (lf 1646665)) (node (lf 132507124760752) (lf 8191183105831576469512) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187857) (lf 1080973870792310856) (lf 84669374922778) (lf 1187857)) (node (lf 132504104607917) (lf 900818887560986676) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 131949851967564) (lf 7449731143) (lf 7449731143)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 3825393673) (lf 1117024657037197323) (lf 891820483057057824) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 900819986669961270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1080990362862747750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522875) (lf 972854492306014220) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1035937872303685660) (lf 7231952430489609371686) (lf 11208532131)) (node (lf 864796144299327646) (lf 8486466146488078221370) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 108203214782563847118798918) (lf 7674539163777948139528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 6494019607249497178132) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 100064618512438) (lf 8191102048734865047574) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1116987273641623596) (lf 7674755362948341383224) (lf 26941055082509)) (node (lf 57729259970569) (lf 8412679177889687191624) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 8781532959386884407304) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248239752) (lf 126450682986507) (lf 7010591495007622332442) (lf 936845489248239752)) (node (lf 12550840499) (lf 1035926877187506228) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1117019159478976596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293463) (lf 891789696731185164) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 1026915279751708700) (lf 130849266532384) (lf 1269787)) (node (lf 66524816023605) (lf 1116992771199762486) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 7231754255613330292744) (lf 16711885001) (lf 16711885001)) (node (lf 3457353) (lf 693635708623208468) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565667) (lf 136347495596060) (lf 7674728331454972461094) (lf 125905692565667)) (node (lf 5033730115) (lf 7896107289032050409536) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 74773770272776) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 8191183112428646236180) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 7674701299961603538964) (lf 548869)) (node (lf 125906229436549) (lf 1080981565829988380) (lf 8191246172719034187814) (lf 125906229436549)) (node (lf 14161584323) (lf 8855337980866691924032) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 7010501413119470108680) (lf 8121032807) (lf 8121032807))) (node (node (lf 1138699) (lf 1026920779927552054) (lf 7231916392896497319958) (lf 1138699)) (node (lf 97318390292645) (lf 9150548925446248644652) (lf 8781623057767711047736) (lf 97318390292645)) (node (lf 99135754527523827993837576) (lf 963880279876485192) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8523800679) (lf 891787499989942280) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 136348502523988) (lf 828747000811290650) (lf 10403094675)) (node (lf 12282388627) (lf 963869282344288308) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 1117024657037197396) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195163) (lf 6125057699778824273932) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 864790088797028380) (lf 7305658340891777351716) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 963870382929657910) (lf 8120705081) (lf 8120705081)) (node (lf 1558295504352788506) (lf 630578721601978376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293515) (lf 7010456383720266088468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 9060384796) (lf 8191264177221939052564) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8456585244) (lf 891806191687614506) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 1116998268757901376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 900825487650652224) (lf 8191210135125922136086) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 7379517383576880857140) (lf 891820485338775620) (lf 7449468971)) (node (lf 972891882211819656) (lf 1117002666804592712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13872496543862660726840) (lf 666609712812425228) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10000416900) (lf 9329000538) (lf 828753594659684384) (lf 10000416900)) (node (lf 99517749035156) (lf 1080962874132480052) (lf 99517749035156) (lf 99517749035156)) (node (lf 1531272257522515988) (lf 1035945570495938646) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195179) (lf 8191102043237306908684) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 963870381587218460) (lf 8781442902787499622436) (lf 1302559)) (node (lf 1414164371814629402) (lf 1080963973644107830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 909808493555613716) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 7674539171474529533974) (lf 4630814725)) (node (lf 7046733833) (lf 9150404810258172526636) (lf 891809490222497840) (lf 7046733833)) (node (lf 118211393167559) (lf 1026926275271098432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080995317645164718) (lf 7305703361494888349704) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 105561572507659) (lf 738675003700281370) (lf 1695889)) (node (lf 7583703087) (lf 7896071253637961613364) (lf 8191291228506517274698) (lf 7583703087)) (node (lf 1495239061920104516) (lf 8456454220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991345) (lf 6051207673089068548108) (lf 991345) (lf 991345))) (node (node (lf 963857191810515078) (lf 1080990361923141643) (lf 909828284765110304) (lf 963857191810515078)) (node (lf 101717107859607) (lf 864791189114060854) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 136347898544218) (lf 122610110881943) (lf 122610110881943)) (node (lf 3506485) (lf 7674674273965792755724) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 963875879145439260) (lf 7010528451209908797478) (lf 14966841503)) (node (lf 69823216705591) (lf 7896107285733515526202) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 675614717875765256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424613) (lf 738671709728833556) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 963869285632622644) (lf 6493992586751244533782) (lf 1122439)) (node (lf 102816082665643) (lf 900814491930394668) (lf 7453367412465659838520) (lf 102816082665643)) (node (lf 48933703852103) (lf 1035937872303718472) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 7453340364479616499720) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 109960491941960) (lf 6272640667264605274138) (lf 2214731785)) (node (lf 1080961229026328720) (lf 9150485879449511854132) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040730831) (lf 1080981565829988436) (lf 16040730831) (lf 16040730831)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 5972959253) (lf 136347898544135) (lf 108858631045152) (lf 5972959253)) (node (lf 35737953558581) (lf 9150485880549023481910) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 1117024657439916144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178821) (lf 6051207677487115059220) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 5637767196) (lf 8191183122324250886182) (lf 12013854883)) (node (lf 35738356228129) (lf 9150611983537613340730) (lf 35738356228129) (lf 35738356228129)) (node (lf 127008828350631) (lf 747672307484590088) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 6789194534027151147028) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 94567328481308) (lf 7305793440084505690132) (lf 286739)) (node (lf 1026919682161262724) (lf 126450683035676) (lf 936839988938145830) (lf 1026919682161262724)) (node (lf 15235342531) (lf 963875879145537600) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7969732104954111623176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 1116992772475125814) (lf 792716004769005590) (lf 614411)) (node (lf 792728653582860428) (lf 94566456442924) (lf 7674728344649111994430) (lf 792728653582860428)) (node (lf 110514274869385) (lf 1117002666804461640) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 8191264170624869285896) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 8456405003) (lf 882790196339834906) (lf 12013723795)) (node (lf 1387139475112869924) (lf 8855401024664405458996) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 132505178546321) (lf 1035945568885227606) (lf 132505178546321) (lf 132505178546321)) (node (lf 3375389) (lf 7010501415318493364236) (lf 3375389) (lf 3375389))) (node (node (lf 86871821664394) (lf 963869282075574300) (lf 747687705076613156) (lf 86871821664394)) (node (lf 136901614297269) (lf 1026920777310224438) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913288357382577569822) (lf 6051198663690790535176) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490125) (lf 7674539170375017906196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 125353654517788) (lf 936830093333495828) (lf 1597587)) (node (lf 7046750245) (lf 6715425585324827770924) (lf 7010591507102250238000) (lf 7046750245)) (node (lf 1026930679425286276) (lf 8486466149786613104704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856897071) (lf 6789167505832317108232) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 79174300680324) (lf 105562445135936) (lf 7674728322658879438870) (lf 79174300680324)) (node (lf 11879702699) (lf 819754094268170292) (lf 999906876395864132) (lf 11879702699)) (node (lf 58829979623499) (lf 1117002667207360584) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905708208312) (lf 6493920523659648335884) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12080816260) (lf 136348770959450) (lf 91266444738592) (lf 12080816260)) (node (lf 34638307581975) (lf 1080962875072053300) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 3375405) (lf 7010528436916257636364) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 100064014286876) (lf 7231979450987862016036) (lf 6375612447)) (node (lf 105015911276699) (lf 1080963974583681078) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 81370840039444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 94567329153068) (lf 747680004065984534) (lf 13221568645)) (node (lf 7046897673) (lf 837764097147093036) (lf 7969930285327948841008) (lf 7046897673)) (node (lf 127008023044291) (lf 8855473088855513284672) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856913457) (lf 8781442887394336833544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302663) (lf 963880277192015879) (lf 828746997589868570) (lf 1302663)) (node (lf 7583834161) (lf 864790091615698996) (lf 972891875701358672) (lf 7583834161)) (node (lf 5436465223) (lf 125352782102604) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 7010438364923710062604) (lf 3195139) (lf 3195139))) (node (node (lf 2214780949) (lf 126453166358630) (lf 101162049536032) (lf 2214780949)) (node (lf 105015642841239) (lf 8412580088802280210486) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1117018059967381604) (lf 122609976631495) (lf 122609976631495)) (node (lf 3424567) (lf 7231979437793722482700) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 1116998268757737500) (lf 6789194543922755797030) (lf 10625612834976808796176)) (node (lf 106115691405471) (lf 1026922976333365306) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909249589412) (lf 6125012661583527231496) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359079) (lf 7010510426915794632724) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 1035926879670681652) (lf 738672809240461334) (lf 1122313)) (node (lf 837765199746654346) (lf 1035922479140929580) (lf 882806689014251576) (lf 837765199746654346)) (node (lf 48933166964745) (lf 963880277192114248) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 8781505937789120135176) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 9329000524) (lf 7231871359099246788634) (lf 5436219409)) (node (lf 1466419) (lf 1026919677798481972) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 136347495645268) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 738667307118886924) (lf 3244303) (lf 3244303))) (node (node (lf 3825475593) (lf 810742494416699420) (lf 111057654333472) (lf 3825475593)) (node (lf 4362543159) (lf 100062672289846) (lf 4362543159) (lf 4362543159)) (node (lf 66526426865737) (lf 630578716770140168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162439) (lf 6789077440436839301140) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 8456339484) (lf 7305766428382346068006) (lf 8338730055520019054755)) (node (lf 106115624272048) (lf 1116994970223198266) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 855758700152094728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506547) (lf 792714905257377812) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 100059182235659) (lf 8191237155624174780436) (lf 1138821)) (node (lf 6912663591) (lf 1080989262411497500) (lf 8781650069469870669862) (lf 6912663591)) (node (lf 55531042021443) (lf 1116998268757835840) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584161865) (lf 6272640657369000624136) (lf 7584161865) (lf 7584161865))) (node (node (lf 1663115) (lf 102263910203450) (lf 7305739397988488773654) (lf 1663115)) (node (lf 96768634421388) (lf 9150620983040286703660) (lf 891817186803892286) (lf 96768634421388)) (node (lf 119311039013061) (lf 8855464086054305038408) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712130743) (lf 936823496263729160) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1035945571368353878) (lf 765702099425329184) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 1116991671688183860) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839167571) (lf 8486529212276024311894) (lf 5839167571) (lf 5839167571)) (node (lf 3277089) (lf 738667311682322444) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 98963160465436) (lf 7969759141945038684196) (lf 18143888236565)) (node (lf 1116998273120780468) (lf 8486529194683838267446) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967038111) (lf 6789068426640514777096) (lf 14967038111) (lf 14967038111)) (node (lf 3260753) (lf 738671705165398036) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 131950455947292) (lf 8781623037976501747732) (lf 872488965)) (node (lf 3825524745) (lf 9150395803058917769260) (lf 8781478938181588418608) (lf 3825524745)) (node (lf 56630687899719) (lf 963875881829974080) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 7453250292487068925960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 105560230330379) (lf 7674755344256643710998) (lf 385035)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 8191291226307494019142) (lf 11745452199)) (node (lf 113263322349706) (lf 136347495596108) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523735135) (lf 7305577262904345001996) (lf 8523735135) (lf 8523735135))) (node (node (lf 3691241495) (lf 1035953267949748324) (lf 882802288551657504) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 837769591886659638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 1117018059967332442) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506477) (lf 6789194529629104635916) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 1026922976333217820) (lf 8191210142822503530532) (lf 4228112407)) (node (lf 104466155389082) (lf 864793388674187322) (lf 104466155389082) (lf 104466155389082)) (node (lf 1035953273856082082) (lf 6789077433839769534472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 6493992585651732906004) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 864790093830291508) (lf 882787994900365334) (lf 11074183301)) (node (lf 10920940896786848186376) (lf 864785692495446060) (lf 1071953475720249392) (lf 10920940896786848186376)) (node (lf 8486466154191170060422) (lf 1116998268758081600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175186128) (lf 7453313342881852227592) (lf 16175186128) (lf 16175186128))) (node (node (lf 1695903) (lf 1035937872303685643) (lf 909811792090497050) (lf 1695903)) (node (lf 132503030849709) (lf 900818886621462580) (lf 999917871512141912) (lf 132503030849709)) (node (lf 6375989323) (lf 136347495776332) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 7969669056758351577100) (lf 3350935) (lf 3350935))) (node (node (lf 2214780937) (lf 8456585227) (lf 972881979022753824) (lf 2214780937)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1117019159479009382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3440955) (lf 891789699013197836) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 963880277192015900) (lf 792724800862027814) (lf 2886000675)) (node (lf 105015911309471) (lf 1080966172667183162) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616103) (lf 7010456377123196321800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 8191102047635353419796) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899086345) (lf 98965375664180) (lf 7010510428015306260502) (lf 4899086345)) (node (lf 26941055131685) (lf 963864884029325356) (lf 7969885253729721565240) (lf 26941055131685)) (node (lf 44535120437257) (lf 1080973869248577608) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 7969876220142187741192) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 117656804573268) (lf 8191102050933888303130) (lf 11879456905)) (node (lf 3557187603) (lf 963869282075836468) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 125352782102612) (lf 1712209) (lf 1712209)) (node (lf 3211543) (lf 828739301008474124) (lf 3211543) (lf 3211543))) (node (node (lf 10330573028833030750228) (lf 94563637493788) (lf 118754235842592) (lf 10330573028833030750228)) (node (lf 8120639543) (lf 963870381587464246) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 6493884492663606050824) (lf 14564384969) (lf 14564384969)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 6778429477) (lf 126450682986524) (lf 8191210143922015158310) (lf 6778429477)) (node (lf 12953518256) (lf 1116994970625966138) (lf 12953518256) (lf 12953518256)) (node (lf 1108012517094375590) (lf 936823494652723208) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408249) (lf 7453313349478921994260) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 105562444922908) (lf 8191246162823429537812) (lf 1138823)) (node (lf 819750800901554310) (lf 1117019159478976540) (lf 792726999885283370) (lf 819750800901554310)) (node (lf 55531042086981) (lf 1026926274868314176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 7305658325498614562824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 24740957888517) (lf 102263910383674) (lf 8781478923887937257494) (lf 24740957888517)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 999903577860980798) (lf 4228259887)) (node (lf 972891882211819716) (lf 8855473093253559795784) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1117028512710705334) (lf 999873891047030792) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5704491029) (lf 125351037190155) (lf 999889283538255904) (lf 5704491029)) (node (lf 101716973625493) (lf 9150611980239078457396) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1026938371241181270) (lf 14430134419) (lf 14430134419)) (node (lf 3375401) (lf 7010510422517748121612) (lf 3375401) (lf 3375401))) (node (node (lf 1279039888305635348) (lf 837769590141796380) (lf 7305703376888051138596) (lf 1279039888305635348)) (node (lf 1531963) (lf 1035927976967716918) (lf 1531963) (lf 1531963)) (node (lf 14967054545) (lf 7453151213295266594824) (lf 14967054545) (lf 14967054545)) (node (lf 3391829) (lf 828743699054985236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 9329164316) (lf 6051225692985136201750) (lf 1409392645)) (node (lf 3288637449) (lf 819749695282135084) (lf 7969849220534656024624) (lf 3288637449)) (node (lf 98531217821735768226848774) (lf 1080969471202115648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235982) (lf 765686710423339016) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187979) (lf 1080969473014235200) (lf 972859989864153110) (lf 1187979)) (node (lf 16040452263) (lf 837768493851426868) (lf 972886378143219782) (lf 16040452263)) (node (lf 44535388921925) (lf 1117010363385823308) (lf 44535388921925) (lf 44535388921925)) (node (lf 14093884494345342271550) (lf 8191020978444014092300) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 100615985488019) (lf 1117018061242564708) (lf 1071953475719790624) (lf 100615985488019)) (node (lf 101717107957911) (lf 8855274924974350483510) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 136347495776346) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3375413) (lf 8781442889593360089100) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 102263037575196) (lf 891802893152731172) (lf 12819095707)) (node (lf 35738356244535) (lf 864793390150582330) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339044) (lf 7453160220494521352200) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 98961684070411) (lf 999881586956828694) (lf 73735)) (node (lf 58827831861283) (lf 900814489111822380) (lf 7969849224932702535736) (lf 58827831861283)) (node (lf 44535120453701) (lf 1116998269160849472) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174940336) (lf 828737105206640648) (lf 16174940336) (lf 16174940336))) (node (node (lf 1140957193) (lf 1080973871060746312) (lf 6125057707475405668378) (lf 1140957193)) (node (lf 132503030833297) (lf 8412616116499787612212) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449862223) (lf 136347898544204) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 1117024658312331376) (lf 936856480001851424) (lf 5972877321)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1117019159881777254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309887) (lf 999876090070286348) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 109958276907036) (lf 7305739406784581795878) (lf 11476967587)) (node (lf 864796144299262110) (lf 9150548933142830039098) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108203214782563847118798886) (lf 7969687068957837836296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 6789167512429386874900) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 100061195714571) (lf 747680008495218710) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 94566456393772) (lf 909828286778523704) (lf 1351106279510458404)) (node (lf 57730333810761) (lf 8486466154184659615816) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 126453166162004) (lf 7231952423892539605018) (lf 1204243)) (node (lf 12148170915) (lf 98963160727604) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540220432) (lf 126452293746772) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3326231) (lf 909804095509102604) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 1080958476085461020) (lf 6272640672762163413028) (lf 32437673631771)) (node (lf 466997) (lf 100064014532662) (lf 466997) (lf 466997)) (node (lf 136354006221000) (lf 7453115184498247565320) (lf 136354006221000) (lf 136354006221000)) (node (lf 3490121) (lf 6051225691885624573972) (lf 3490121) (lf 3490121))) (node (node (lf 125906229436579) (lf 8456405020) (lf 7969876236634862157862) (lf 125906229436579)) (node (lf 5033746499) (lf 900825484630753344) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 6125057697579801018376) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 828743702276407316) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p37779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba975c09525d509c604a827088ab01b422a414580d205120a5c06902950536034814c8107019c04140af812202ba056c091015902c604880b0829301a40a4414780d2051a03fc06700fd4b8604992e0831f024c0c741938126064a22bc06d08ad1166036845888a701b4229542b8d261aaa987c40b261d4be602692f8a5bb01ac96e54299b3e066c6bf471b80d21c6aa13c7450e6b1f9c39a54258af6508e34a86aaa84350840cc81971d71508677f819b1f4d1c2e04681b307421c2c0c24729804200bc22a445b80da116a385c2650e521c2a3afc7bf0ebd1e263b08788a83f27243628a14a83b0c7c1ca541b805e10c2a0cc09303824e4aa0bc1dd04194e36234938ca5db0254976541585761922378c067009a01fa2c7c7e10f7a163a05ec6f101794de6024806726f1504e0269326a8231b1c6a2539381f6139406d407b8046006c03d49b1a72602a24cfc99f078626c2042c04f0109503e285865ea7db017c047938f27d950363838770a81714bc2cc53eb87fe4faaa04c0fb2809501e3b88781900a1e02a02c095055e036a25cc0970971500e16f80daa8031af42c953ff86a60f8a25ec09709794ff63288500a7f701ac15880daa7f30cbc43c53f789ca16629fac0c705d54fce32b82eaa7e300dc05453ed899a017c1ff93eca7df017c9f6c46b08751bd637a80bca7d7186c25a53e9a71e10fa375c6eb01791fae40387eb0cd94c2e02b930aa7cf1be4384537d802602f49be86ce8e571efc39553e5856a19229f1c069038a151c0a3476b8fe61daa9f0c1df05254f7e08282108ef31d843bc53dd8d8227929c9d39301794f6e0ef82088ddb1bb405e537f874202f49bf8184a5eb02f428092f50dd54f6615a8656a7af03cc17153d583ba4e1a9e9c6c11aa54db6082806926d909861d08260a6df01ac9b753d1837e0acc1ef53cf811a09829e6c6c5159d1d5640387548e531f8439453b580ce4ed29e5c79b0ec21ba2373c72b0f7e1b9a9cbc31f07390a3604880f3051a4e5a9e4c6c116551b5e36b879a93f327e457f811f132d27e608e812113f14f1e158821ea78b1d14391c7e70e454f0e07b83f2a783030c0679388a77f195432246db8db61e929b7c2b126dd4ef616183f28f5f201c3d753bb8d8635823fcc7fb0ff11bce37980bc8f3f201c3cf53b985e60c429dbc2f3074d4ed607b9388a7672efc9d983bf078e31629d9cbab07822d4a9d8c6c71ac54ebe179830ea75b1b0459453ab837e0f8a9d4c6c91ac94e9e17c83c7074d4e96546858b150d4e8e27380daa72303c49c8421180d2070c10853a1863e08229cfc2f3273d1c663f987188e77018405e873b02794e7e1879357074d1d4e4058752a73b035c1f1539b98ae4e663608c588dc3201437053778cda4ddc3e1539780a602b2393c8050e4d4e560d48199017a029c9c9c6eb10061b7a9c8c091009202b29c7c7790daf02f436b86f48ddf1bbc05e538d817a10ec37787738fe61dca9c5c3ff0a6e11029c4c04b00f51be63f986f88e771be43f986ee8da71b4c39d5387857a01ac1a0821ea70b1f843855383857a0d7a383c8050e0d1dbe401876ea7031e4427d537f8e0e4df640286ec8323024c0c8537b81860b8a9bcc0f100f51c6e08281448df71bec3f0871aa6ef202c3f4530d812e4c3238ec6d30e391f6640387d884230d0c0a2420b8416006c1085375893602020cac093021a06529b9c0c3018a0f8a9b8c06b057a4dbe0ee821ea6db070c0a2408180ce02029b5c06b057a077411053698d82299a9b3c01d26cb00c4104407d809e01f29b1caa30d862a7a1eec09303290f6e1ee80d507b51d4606b83de8dbb1b743a85357a6ae1d4a0f4c1e703d219ea3ffc13b042e41ea36dc6db0ffd4d860c1819e8e83201c3a0535f85f60c8a9aec69707221aba9adc1e300654d66029820c8e97202c3a5535790161cfa9aac5190a4d4d4e09d83348fdb1fb433653518e221e863fd87a08f5b1eb4405870e8e071b6c381534f80f215ac6e1534d8b0a0e9c3adc7b50f821d6a9a5c79d2693202c3d653478b3a195a36cc7ab0b061b643d853458f3a1ea640587a8a6870474188534186221c443a1c7fb0e854cfe17082d901b54cf628d8584a67707b415d826ca67304ec29e5337856e09b299ac5652667145c2925331803200bc215532f83c2077c1dc532d876a0ee4995c09503be0ae413653298aaa153c08b532780ce03dc03d5325863a04240925323812e13a420584bca6434c8474984691d054c8698e8e9708da3a0298fc125005a083a98ec47f08ce3a1a98dc06d08aa1a6422953198eea4c5e3f086faa62b0bf41905313812a0ee444b5311819a034c01941e383c2078c33d530f80da13a4229530d89d612f2985c31f02494c2632b865f056a4c1e27980daa60b042c29053038cde19d42ad5301a0663de429a901e8d631a4c35852ff80ce01ea3dcc8030f714bf60828126a5f715f435952f980ce03dc03f52f789f61dbc97ac8030f21157e15a86468ab3157c3388558896f025c20284b6a5e7138c036848b08061152978c06709c6124c22a407d80ce03e424c807c896f138425b52ef840e07fc01952ed857609ba975c1e504d54ba62578620a5cf1fdc3e2c8070f894b962578586a5c7141428680da9013202c40452e1822a063a96fc6750ce217dc2f882bf043d4b760f282b7044d) (ReplayFast.packedGroup 6 0x549e0cb81991d653c0e0cd8f02aa4b3d040cc9140aa470adc0f28220aa430ac4a0341eb83d607b433d551f811a0a6c379540783ba088225ac4d507fe1104a0384b48d9b018c0e986ccaa3b176c21f551b811e135c37550efa1e6130c8775519849a09248f455178aa2103422d551589e21162a89c2af04d95446157828703be09aa124c2491c9a08dc8eb550f9e9600fc7ff4249849608c41248e28aa1b1b24629550b8d821b1c6ae54ff8d8e53faa84c65d2a05541e36395058d8232b2a81d5012a061b0c3628c5aaa07359c3658c5eaa031b1c36094ff8d923172a7ec51d0aa6103c33d54fb888600caa7cc5a90b8553de02d9442a9d353a406d8093077153d626084bf1d690ce634a85790d550cc61988665067153ce26080a6a9e3160425854ed84f253b2a77c057025553b605286e7279d53ae0d88103030953a604a82b901b5539e02d8032a9cb075413d93cea9c716cca70c69b0cf5537e26e85d50875537606c80c70442006c03f54db837a04340a654d989de1162475c4e911d5535e34b838f0d5d0bb62bb842a85cb0bb406282e4a9ab0f2c18183b2929b0acc1f1494789e6157a47ec5a70b7d235e3e787c29167058c73448458d2e1ab2097c10707b904a60978019025120c64228713011220c404581a31062047c47e4845929a1cdc36186c5128e22cc42288d6a9a74d440d148d7a81e235a422c089011a0b0c16e8844a9a30ae41f048eb8816115246bc8d711d623f2a67c7650fb510ce2d881fd0b9510a6214801d08655336202842aa9971aac33785caa95f1d2418749238cee173a475d4af0f6223ac49188310f42106428c811f0a55532633786aaa98f1ecc3c684c8a98b0bf41dc54c38f3e1f142de86670a490ea61e083a8a983080c19354bf8d3a1582a5ec69d06b952ee33a85cb0b92016c203842aa6af4d5c9dc46218c561882a5cc7a10ead52de045808f293e14643d887a10a4d52d621194b38ed21e4aa58c5b10b5e00caa01c2d7280521161408844a95f022c0478923293e23f2a56c2dd07e552ae3a9870ea9530b7432d54a783be09b2a52c08f011a5282a51c4e50a22036aa50c5a90c45527e28c8586a7570ae41d893aaa93b023c26c86eaa9370064104549988061234229510b80aa02ba853c31f00ae083a824d0490362429a824d049208a06e48855049836e06cc0dd9048a14f06d40d990a6a92f1b843b8549580c214dc3f8931902790f2614f83e90de61d7c1e4549381c6130c02180a8a923130c021880aa91f523c6fa80df1dfd523e07380e11afd523615a86550c87139c3214195837a0652a45c0c7018a1912a44c11305fa0f72a43c1bd028952160728043098a02a2a41c2e701b2144aa40c49d010551fe1f683dea8fb00bc084810b08b651ee2f185e90cf551e62db867aa8ef0cfc1a59475881e103433d537f811a0a949bf5473881210aaa38c4e308a951be2488458a8db0acc171546b85f60c82a34c4ef08b5519e26886eaa8cb009c0a2546380d2070c06d5461805a0492a2fc79b0a0151760e28144a8b70844a2cc01925fd515e00b92fea8ab0ad41715453854e1bbaa28c3030771513e1e780daa89b0acc0e39392a60f071c983544b824e04bc0848320a8930fec21c54478a5e051aa22c05b0855510e204842ea8831e34263435586aa0d3c33d530785824c1a9cac0eb033a00fc9ca543f898a029aa1ec0f925fd4e5613c9394a877138c2295439818a030c1ef543781ea02baa1ac403085550ce018842ca863078c106542f8a6e04f2a00c40308b54fc61cf83d8a7df13c42018454a7db1b5439f53eb87f610ea9d0c4e308b54e5605286e704c5102620484070cf54e2e0da86eaa7130c3c199931f8e961cfa98ec04b25fd0d860cd83608e171c2c0a35313809a4bfa4d8c10526151c2e34e835a86c30404385435986b219cc1b0480b811226c2403c0e12729201626a93ec8e170a943854261811a0982401c4d10a011fee04793ea8fe7137ca0047f189ae4e2a3f7c09326251fb602b931e8fcf133c9f747e581124fc23f1c05727411f86240931c830b022c0c240a9811202a2131c08d04c5061e04581868317022c0c5443d80ca10f221dc0650875029604480a48967023c259443980ca10e2220c065088110fe032843e8313022c0c4421980c6086209ec061027912c604784b0814f022405340ab811202aa132c08d04c912d604784b48fa701a49c447c78ff61fb23e0c7fb0fa51eae3fd87aa8e9f1fec3a747658ff61f1a398c8070e611b463f986d08dd7200c37546cd90061b323aec7650eb91d263b287488e731d9439c47258eca1c9238ac7650e291c163b287048f6b1f043da47a58f821e923c7c7c10f1d1dfe3e0877e8e271f0438947dd8fce1f723eac7e70fa91e363f3878c8efb1f9c3be47c98fce1f2236ac80b0da91f5e40587d68f9f202c3e747618ec21f923cdc7610f351db63b0876c8f7f1efc3f147bd8fc21ef238bc7e10e2d1b3e40286ce8ed320143b4466d8fe219b23f4c7ef0cd91b563f4866c80271b5400946d18da2004a367c6cf00251b363668012a85b0e840d982a507914f1e03593c6a677025499d5337812a4cda992c057264902ce04880b2843f01ac10f44bb812e12ea113c06b044d088e0358222844301ac110422580d60892139c09504e509ae04a826a84db0254136426f812a)) (q (ReplayFast.packedGroup 6 0x4ddaae3c15f20c523ee47d821710f9245632285f89107245410b8882ab8736b40b08decab7f3e7cadf95c32b8b365c0ac8d88ab8701a403381652b83053c6db55bf80d23e7c0338dad1b1a054c6f64f9f9f3e05bc0ab81631edd3e7eadf8f9f02ba3d92adfc15102d2414a96dc2190df604f28a6c1572299485e11d9038a40f4b0c90a92070baa485a961d2db2582175c96152db8bb2176c96d55bd84523932addc741062156e6197915a9eeb055c0b18f74ab6f11c485d55b58bb23642701c2351c0556ce6f382351bd556c611d824d224944b68968dfb047645eaad7c28705c554fe03580672a7d56b609093b90e8e1e94aa055ab9fde365411d8fcaab5343949dc55a785ba0822ad2c233045a466aad1c20312460c82ad0c37306fe2142acfc5ad0bed567697f801b043d07be33a867903dd566e139959986060ed2acbc1bd2b2b152c0a342d187f6118421c404980920b429bac04f26e9564e9888454ab2313c422a54eda27a08cc89753ff857a4ffa386c0c7018a1922372c405097900160f4821e80070e8413c8005030a000c00794ec800b1c349c2872b0dca098400280a4831716040c554ed853653b2ac7c1b1020604f2ac6c4130cf537a615182188e5b016421842d181e201fa165c08f0c36075c16582630e5a1c9c3b086ed05a218da165c2cd059637a431b558b89da104c25e485d8fba1eca413c827023a04844fa48279326047c57d481190ba2044090882690bb047c08e885cab133efc7e185351ecd561e0348147004e036aac2c7ad034155ae051956aab071a7433d53a1894a4e84254558180960202abfc6970d5555f620e852d0f461e9c3e487490b8619a4189557b883a55e62d485bcaaef198c3329534aaeb16b42e455738f1e1f2aa66c5cb0b92016ca6655718d3a155aab7c6290b561872ab6c425084e00caab5c1a526a214aaa0dc019283555a602a80b2aacf49c4730846524f55596302894aaac716a4ab0c5bf295f52bc3e6555f812202541018294aabb48847a582792469556e08f9540aab307d42e255578af654a2768d5571daa12fc76855578982130c857555585461baaaa9c6930d595546065954f8052087aaa6c5792a5140fe40c80cb01923e161f183f08fd31fa4429c7a50a49213e7cf8f8503323ac240cc853207e2064aa686c1109d5536363934312cb1b044b255318b7e54963e48744a687024404a82dd052543ee17893429e5f0bc4188481990a640fc40c86c111493c4e05184af1e253c2690d827d1e5d3be631c8de98f7e1bca41fcf9703323aa240cc853207e519477c802904ea0d946f48f090fc63e0c40c883f05f21a141d287570eb21fe43a78735066609fc11a882b21c315cc3534f099bd2032c014821f012a45fc7849193046a4662784c093012a43840658029043e0fb47844de9819600a410f809521f6515c6f48e17048e47326f4c091012a08b4aa68db31aea0fb47188de9065e066440c5457817e515a87dc0950126439c11790fa9df351940658029043e096caa783ed111620d4a9295390122024ca988ef8aa9f032c0649116aa9b08b41148e2ca0cb09ec13b8f389e1341947848818aa973c3c13c919caa9307d4aa3c5a90b7d445e1f183f29f0702547c191170332066c7cd51179f06024404a8ead032e3bca784c091012a3c240cc9116aa4b549441a5545895e1872832d19520ca0cbc8bf48978c1a16fa440c5a904b6187a433c4af0b05214e01380170726049405f92ff06ca5194048809310c2219c43c881910a6220417983110e8e1e94aa2954b0a322212430c897023e04744304897902a04844154867aa8e009c00b8393024a225c433882aaa8f009c00b8393024a032c014821f017e4bfc1b294650192025404995491036205417c83110e7e1d1c3a587a52a9a551c6c88d89065e0f8c6cc554785f2055c0b89547066a198c293554d9f3236347b2832f04663e841f68f9caa93009c00b8393024a02fc97f836528ca552442a82f106221d1c3d280910126551444c85192a97149c0ad815f1b19552601380170726049443355459ec63a8c0cc8f6490cf51941b28393019600a410f833905f20254049886706221cfcaa2954702760cbc48981831f01551e7b583a11ec5219e049886b10ce060c09d8f62aa8b0be43a58753074e060c48995438d224d4aaa0c5170ad2149a81fd465114640fc41c8183125d54fe7cc8d8d04763ebaa9ec691027615a408f853d2a774d142935539804e005c0935537895e188aa9ac5272a670c44872c7490f4d40fe81f8838a19b0c7c1cc503f86ca54cca9a903f03e24e7c439831f12aa096c7c1503faa6a54cc0658029043e02fc0488017012a024c97f95371db6439481f90e11b9a09e41f68157219954de04a809312aa096c6e8822d21cd54d6a9a888eaa67223c42495332a6b0f1c4b65531aa620cbc7b1903d033a3b12a99c0bf0122005c04a809305260fb482292ff21a2055c6eb546581925192a98c091012643247c0819d1db954be3ee8758aa5b1f242de50cb83ea23f27c1c091012a024c76f90cb033a3e0a41fc83f1031549e06580bf05cd54960c18926a1fb549487e4ef98122024c771cef91dc53d46804819b1ea13be6a938fa103363be23aac7550e993b8e77190d0aa571b74400483f878e20faa94c6950d5d3bae0ce81971dd53b8e7c3819d1dc5) (q (ReplayFast.packedGroup 6 0x5a82b51c413080a17220f6c1ed03be172ab50c273006212f2b4fc6750cde155ab4ec1bd021a063ab4dc7f72d331d043cf83112d2f19ac29356918b5a5a42b4ac065101533e667c8d00ad2703ec17556918d2617c267cc62d19f15a3e3158631193d5a362c5953cad1718ac3188cfaad134c1433d568780660c2c990c51f0cf51f8699087e0ad071464b41949ead0b49942955683a6961492b40c6c113a159fe28f8141297d59f6276865aacb70abcb2d567b8d8a1b245fb4c25acf630a43618c24acf71b143658d08acf318a467f5677983659d63628cea8bbb10dc2ee46258b5618c431246238f8e1f6c311567387822f9ab38c41d266958a6b148ca4acdf0d9c797566d9452048c68353b1a7621b0c3608d60a7634ec46b2496192c21b0c363896892c32584360895aacd759ac36186cb15a959ae59786c515a159a636086c7165d599eb2b96658d861b1c59853ada75a2caab31d2650a5959863608c26acbf2c143608b02acbb1b04626565b85761962b2cc1e5056e09cab2bcb2f0d822cb2b1dc67f0d0a2aeaad8c6c115a9000e14f8002aa3301bca8c537f83664dfa7a8c6831ea1552e27684bca9db56c4a765065a0ca552aa4ac1b9292951f6278947ca72b0a6c9ca480581d22012b16c6770769581627b962cabfb0104b0255a5846e5692367c0630d9d5676158959cabd711c4af555efabfa57ba0c5c1b50315547626e951ca87f0394a1f553d8a2e54f2130c2a504c1200e07688028ff713543fd47f383761fca3f8c0650fe1079e0f3963aac2b1334b0a56558382063ab04c03f2c114ffe0e193feab2f0434acb56538bf623f2a43c10d290d1f9606f87e4aca30bf41d9562183825882a1bc051286d4bae15b92ea9c933924706823323413926114822d1c91593e2778545293159361d883f2ac97077410f564986060d6ab23c1212a81225e0fb8896a1971804865564585620892b21c60103ea590612a88fd2c7f1f14390563d805a0064107563b867a088ab1cc1dd044558de33b85f6ac6b0bf41da443d87f610f2a9dc0f5016137a60eb8de89ea3145c7a885672a75442693f928b0c36488286dc41f29f13d462b385170a7d3c0e7a891089ddb3bb478190daac671a3434186891abd05b60b68d88ac6303ec2d1562f8d3a1a6c22b562d88d6579ab15d629194618a465456298c5a18ac64e56278d3616b42f855ed8c2a18146505321abda4c82b12c0f705d557e61dc828726590e261c4838315851f86af68e970fc23a6aaf6d5f92bd9588e30b86151931588608a83dcac3f012c97e561d83be0832b0dc67b081258662da8032ac2f100ca1d561587fa12fc258561387720f8a99bc1e5266d25f602384750b76108a320c64112de07dc4be464183e607d44c9414d8bea17c41ab8699029918fe31f80d90c8157ce1588220abc70a7c077865325e956fe6d1815d1eed52ce23984c501ca133c1fd94b325ee0b42a59c473098a010c0728569084252cc27d413987f6133c2628043290a202c37181390ee610e2adbc08301024576063801d08a5405603495bf202a4574adb846f08e242faadbc06900ce370c2368dc6a2bb16840348067202a4574af18dc0a2bb56fc80a806908d656da80ad01502a257cc80a95bf00ce053c8ae56118a321492b07c2090b9d583623292aaac17148433d4eed833a065c77655f58cea17daaf3d5f508ee11f495c55bfa02a582c08c95e72b7d582e80a81632b7d58260ce96088d9f02340eb86ceac1303840534df39be636f2adfc06700da01a46de90151be7053c6f94df79be237dc22f8df2a2bb37c403384631bf940568ae95f3202a008400a85a1024e56fab03c45f1b8157ae23495eaab7f019cadf8da0ac031a642b0515da2ba11f4b00806d00d242d40ab9166ac0b09f405455f5abea4a8a8aec06d2be65804034915cac0311c423295f32c021194af9847102ae458ab01c1572161580603490b08daf1b5c27f55f388ba57ca932c7a70e920c5a80ed01d1caa11ec932501d88de1184729501588ba00940108015085640740939014a03b008400a812700da019c80e8d9d08f6403a80ec46f08c2366a80ac06d00ce368c80e8465202957fe23684791ce157beaf792a5090a4a9aaf7c47b2bdd57f6232847108de4ab2afdc3172a4a1712afcc46f08e211ac96755f79d0e118473d55f1abe23a0a745c77d0911360674584c31b0157d624192a6abe7009400a842aa2bb457485555f19cee118c74d55ef88fa4afaaf6d5ed0902120c95f55eda56a121495c41d983b6076436a46db8db61a9aaf5c4631ce957a62d685caab7b19d4337855ca1ab56f471448078116201a2fcc741062d17d62fc866f0be93b9e77390d503363bf2773c19d032e3b9a8aec15722b9579e036806920b205447d24dcb9ade36346b481991b1535beaf38d6f0336372aaf3c19d032e35b2af2c1f90b89578e036806900ce371c2348dbcabc310dc74355df8b4e16f2aeec2dd07ed56fe03695bf08d611dc80755bf80da019c6ce845f1b3504de03480672b7d04d609b813526f9576ea4b80a6abb31a5c1c886acabaf048429655d580d601a4ae9c15f02e2413a9f6d3ed061d5746114822d1c9552bea5788fcab9f41b470781572239573683d81572255572e035806900ce572c6d8816b1ed1572e035806702be05546c855c985e207dc2d388fd0d1e) (ReplayFast.packedGroup 6 0x4ec695585f8806115ac2ec5090a2253a2c2dc5a90c39616628584a6b0af12bc65f48e1a02a238299cc58b267161563fb86a6b0a704ec84c58518a166122c27c44b0aee1292c26c6a12751612e15983e0b09315dcc0158478d3617ca615c5190a2e30aa99cc51b2671607620f981cb08b0e5435658438ce61aaa593cb2b0d862c9ac20c6c514cd55f6090957cb07f32b43628c06b07b32bc3618caab07760bc6a3583994b21b145515837995e60d63628c08afdf5fbcb08583383ea436ac18c6972e0d60be3618d42b05b1a243458b8ab0570e4c1f858299a7a609e3499706b04b5fd457447ab8a361eaac11c0c70b31608636286cb1a89607e3618c3eb03b1074635581b983a1b2c67658198a32146c67448a7a02a229a42ec85d25c9605e2d5861ea6b3077c9ac58158cd65daabf8d7f1061d604e99f83f6b023113c2f8580f8d3219ecb0cc5b32c316036baf8032b01700c4106580986f2317abb8d771300f0e14569580587c20b0415e85f4b007112c24f50db883e5b3c86d58018a3a538abffd3cb09f54fb6178836d27d91eae34887aaaffb0e6c98a57fba1ca14aabdfd7bf29f15e86bd0873ea6ef4ddc86d47ab82761eaabfcc1f92fcd5fde67897f585e20dacb8857f3ad4a436abf8d52529f11eae3d58584afdf5a94a7c57ed817a1ef42c6572782425c9ab5cc4af2d715fae178836b02420c42bf4c3930d595f9e0fb8a38afcb107465c57e38d2e5f861c786acafbf16a430f57dd83f20a0ca13d427062d5f6e39c87ccafb30dcc55357d7842e590abeac5ab0d1e18a4be9c2170bbd518600d94608f571eac29e57d189da5f3eac684bcaf9b217430e57cb80621482be4c52b2d4a55e2be3c5ff11f9131e25784c6af8b07e4b8c57c3827605e2be0c1f514ad5efe9a487c2af7b197cbddd41309455ee6a3a845aaf6f5a942e2553585e21464a9a57b58242598abd9c2bf00095ec60909532af5f172402d8208af5b1a34bd5c5170fd15ea628e92eeaf4f13ac25c57a58a3a19eabd1c4e109715e869a48584ae6f0bc40f99736af3f55b42e4579da66e5e6e1a083b2a9a30ee4a6883b4af331a1c63f5797884e1732b88c1212e215e560ee85f6af27106499a56c38b5a5b0abc8c44b094d5e3e0ef9512af1b16b42e656c388965b0abc5c2f106695e2615783f2ad0712bcb415787953a29d454797858a324b92bc1c01b006210aaa70c5ad29c15e061bb838715490e261c48ae706f6302242cd01510b15dfebba83b2aee30e0c1bd9770aefb19fc342868117495dee2d586290c3d5de61c38ad4aeef0ed41db80952ee92e1e0498095076d2dae5c38b6b095e2e02bbac309061600cabb9c0d9018e0b9abb8c36916ad5dbe1d9933b0cf55db618485b10cf55ca612c9728aed707cc18757698bee17ccbb3c4f108a55ae628d96b8ae2753541e59712aecb101425d47ab8f561ec2b51c4e12d4612f2bb1d52511f95d861588658aebf1a6c2da867aaebb0ee41da82b904d95d6e23f847908da4a8a9a0c2f1023a0dac9a081a2aeb330640518a5aaeaf1a6433d575585ee1b42ba9d71729f15d46a988316ae9f0c0c1ea83b28f831f6c3e085deac7f58fc129560f86061a5c33d54a9897212ec27084ed2952583aba6c6730bed5d2e18183ba90a7214cabc5749883a55ec429c8530f955d1e0c783b8ae8b107cb9257438a325d0628b8d12ae7f107cb41573d8ce61ab2b9dc7bf0eed5ce60908526ae6f0da418756f7adee2672b9acd550d8a312ab99c05b085d530e20f94c2ae6307c404c825905295cbe524813b15115cb606380d905c55cae05181a4ae5305f41db559d81ee5672b93c5712af954cea99852cae4b048cb6894f8ae470484b67d6cf0f955c8618194d507961a5c1c8933706b55c7e57a86c115e55c760f884152cc517762d586310bb95c6e334861c919b4054466571985e20c3ab8bd525062d4f669ec865ea7cb4f9432f57158d360d7ab89d3372c915c46a999646ae1f1e9c382817aae1b047c296570b82761e9c3828176ada75b4c56a570985e20d9c1875573899255cc2e157078afa1aaab82c4c92ae655e2b81c3650d595c0602980b2adff158ca1556fd8d6e1872b7dc9ef0d8a270ab7cc2f106da0c3ab7bc6c113355636208958cadeb0da4b3156f3abd217d432e962726dd583e018801d2c1d5bc62d586310c395bbe3628b20addb028c26456eb81f60b8ab74c50b0cad5b9e3608b20adcb1b0468256e38d822c12b70c74906295b7e18183cb0769596eb2d826cac1f104c202960eadbb405441056db80a602bab6cc333263e3cbab6bd6cd2d031b24b4056d18f961f343a487a52da20c52b6ac2910526014c05780f50cbd5b4e3188accada319ac29556cf8f4a14b2b66ca2d0d8a273ab65cc170d8a337a7d8cf951f620664761567d89c259f2b64c1f711f95b1e27084bcad8b107c99956c38d3217c2b60c30329c55afe24f804f094d5af618183d707655aee160865a83db07b413956b98b16160ab5bc76529f15ad606b83e0ad675acc36286c118815ace62186c91a8d0eae3ad83aaacc3598436186c11a0d598668486c71a154ea69d486c52cc14ea661486c91a154e6e9cd86c527515ac6b5886c92b615ac659886c515a55abe1578272ad5b00bc00e812aa9431f74a5056ab803a083ab54c51d00655a9e29596a58f4a1f2ab50c4ed0576)))) (q (q (ReplayFast.packedGroup 6 0x10b2cb6c14f02b23ac2cb5c4c52c1225f43b6c76d0dd165a67e78fbb045e4032a40c0f92901659e02685c9041d07960f282b7043d659608293c10289658eb259961809a657e06292feb2bb64f4112811101aa0512cadc22501aa052acacc0f705620baac77c10d31dd655e025812ab2ab052c0a480c3003201faca9c4e90816116aca8c20b282e653e17d838d00ae0c8aca6c2471b21652e23384faae77101498646378baa1104b9d8636b25304140a4573d857e0892b84c1c3029556ee09095baa63f048c797436d85e20db4b884a6f899a13f2535d31f2e1129a610d820894bb5cf41904a3fb28e2974aa98a3e94bb651c1c98a530d8a29d251fd94b147e29bc30386090c02085c5398a5d14da5c1ca128a6b25f604ec1c98a5306ca19bc2e48a75082a0f0c53483310ad264a43a6594bb2965f8c539594b8c0e29bc34d97e1328f651c53959498b66113c2fb59478d8229d2b87d70f0a5965161c6935eb2870e34a35475b8eb61612bbcc06f31065de2ca0c0692eee0434019593f8bb6175c93c53cf87fe1354032808f03621bd437687890e4e1b8425893cf030602aac9ec1e904455ee60f3845b2f7200c41a4822285a3133c29a82d0b27713541ff8438acab0434b2a542f837250ba291c3fb08c2148c210593982c6055c7b659379db235ac11d8ec8afe31e7c3bd506d82ae41b28a6c1f72fe1426e84d914d1cb914ee28b853ab26b17f447e593382a2053c6fe593185e61b522f0c8d70bc164be035806900ce36c483f904f048e058c831831f1ed164b617c83bf066564ae16e8658b2531e7c9995927857607acacd59258bda627aafec0e32bf904e60308138826b018409a43c9835a0f22c91c04d26b5648616d82d501b5647e02c9331024d4d460e69350b23b10dc03c8e82b237060c2c2591980b210aa9a8c519023e149c9a89360a7cb4f9432b5917ab7e3fec72d81512131645614b829505aa09cac89c0d501ae1912af8d5ef2be14b5e0a0835ea57b4b5c95e84711d316446c5198acb21f19c433981168007038c00158cfb19e1742c86cc030c623012c85c163029e36d2c84c6c51185232636086c91191641e2f5867ab20b146429559038d3617dac80c63d04e563fe02c812ab17362e462f58858b62172abd2c69d2f4958ceb199884b1fb470474d822d242563ee14a829705ae09cac7cc2fb29c5570612d827ea88346b47a5827b244137b67cf8ded2b82365a990c74910021a9a90ec4af2881465e34c93209e771c3432e4f33838e0ed278acf15243a3cec13d91a29e2b3c5413b827d1e653c5678a8279232d28ee1e183c1147563de05f80cb05c509be157826eb1eb0abc13558f384b60e92c74d57531d257a2c78c04f010163be0de8146b1db48bc7a0827d235163ae1a283b4a6f703549bd58e980b64d969b2842ab1cf1c34a2a543f808650fac72c1df04e15ebe33b81e12f5d638e1b98ab986fe2ae2c70c2fd064556feadf816902a6370ac2bc1bf07b9526e016949a9a27344cc2b8d2ab1bf016c2e458dd8cee172ac6dc4bb0b5e10142e758d7b1ae3eac6d181571eed636616e8296b1af63546e1816320b963560a781511bf1634e32c85093179634602a98cf885616bc2e558cd85ba0a441f998cb857209cac64c61b04c5631e20884bcb18b0774c61c35f06b6070c0a358c1ab065ea6c5697a8b047030cc1158bf857a0882c5ec2c10c9162ee2778454b16362c4551578b8d165e2ac5ccbf7077e2ec2ac1c2fb2b051c2e3858358ae836064ba08ceeacfb59f425c5895b12a4022c47c69b314619ea5abd88f16ad2cce1e08b32b16f181c6515877978a096c62c55a5b0ee3814ad2918284a707cc12958b586be62ce088867ab163359412d8bf6b15f11a42418e54b15b1a7499058ab8b9619dc19058a987360c82c53c2ff060200cac51c3053145624e06b8454b00f15342a1867a86fb0df43609806b0ef61dcc4958a5a5b24a6c35e92d6b1470c1c01958a18c921972c4fc2bf04416276915929b07424442165c2ab0595198e331852496af2f0c1e38b56b1370ca419382fb073562665a9863116a15b4eb698aceb0ef08fc1148e1a99cb3394c3b58099cbe5de691a823323d12b5634e851f060e19ea1becad506fa60245984ad598be0e0c56a437d86fa5de259cc3c107862ce2bc5c3c306ce5e2ac4ad8952149625e7288ff102c64502c4ac1511cd1624e8e795a51c85601e1bf9806b1230e141b98b56976f2edc1e38b48b11f0f0c1e08b40b11b07141ac42498492093c12582391c310426084810b0cf560b633f982cb107620c8e7823b1c85622eaf68c9f0c0e32aac44cbaf077e2fd2c43c59702861582c42c6811a4d620e11a824d1c355e061c19780a89f0f34a27587fb10615c4c3f588399d615ac63d5881b10615c4c405883983615ac5fd5877b0ee309a672c57319c962062b48bfcb0ff15a4643587d994a1b0c654587b89de129a672c56d183531d66728c74b0df61bc2b88569190961e668385691a5d61de2b48c34b0eb15cc2ba8a5eb0e71a642f94ce58ae215a46404c7599ca15ac63a587199061b0c643586f99d215ac63c586da94e5942c35c377157542ae8578dbb08d642aa36cc6910a3612bc2c586d92671155e2ae945d0aad61a633f86831a61619e33f8685175d61960ab9098af7f5efc9725863818a030c1f058619752) (q (ReplayFast.packedGroup 6 0x136c1ff809d09621e0c3b9843b08ba118c2178dba813b025c6df80911ad600ac00b84c3086236ea04dc5d3110e019404b8091010e00ac00b80950126682c42b9465026a12d4824809d1b5635ac6d98dc51b7e160415284db07fe21dc6e0809b0ff612c46e484c333fe36ec24b842c81370a942c083a10f0e1e143c4872b270a1bd40c581890136003c130487780ca03949c647f18ee610ea2c9c779335112d606680c90672166204ec8572aa6519409a85d30122009c04a8093013a36146f08e3d07420a9425a87710e4e1c1ca7294eb1c22066c9858da4896b025c74783ff09aa00ac00b843b08ba118c2178e78813b174c04b802b002e025404984db0a6e02746ed8e3707420a9425a8441087e0fec22e842f1ce512d604980971bb6025471b80911afe1dc4393870729ca53ac7068e4b285102762e9809101261fc43b88707096a02746b683a10206062a25ac7f10eea1ef498b853709b606dc04a80931ba2040c2c0958f281a0f1c2c9409d8ba61fc43b984db036e019406680cb010e024c152809d0dde038c0728dd31bba55449df85f4826b174c04b8091010e02540498d7b1cce375c71881351b7202747354135812e399c0488d7b0d2600ac00b98270d5610bc2cf95eb1cc6130c465409d8362040c1ff84d50a6e1604a4a87f1096a1dc438387810316061c258825d04be0274050813490af1a4c3568093012a5d2caec838f341a21dc42b889b0c26609c4494857802e00a4107809501260f044588dcd10ad21de00b8029041e02540498943114a21dc6e6c1f71b99683600b8029041e02540488e07019602fc1208e45052a0b8a700cb87207d37366e683a11c01382e705893eb41724fc7058613340e238ad02c09501265312a06c095012637446d98e3d1c8f1fc4a06818a9c1718344af4887910e382c7235a01874239929fcc0cb0192025404983412c25391e4aa80951c6a025c73f861b1d1224fc06680cb0c8a681c4799a0911c6106c7384e0b8d261ab40488017012a00a49fc95d9071e083c705829531ee090472353f98d26032c04a80290126087c2fb867727f20ee440c53f9819600a410f8e1f0126376404a8e350192009c1dc814507b236f473283a127f1221ed009a0b0c02681406580170052088470f822f042e382c443838f041d682e300893eb41300ac00b8430b40f00ac00b850b0862128ad02c6ad019a032c01486970c92089cd01ce890bae387ad00c94b340224dc309860d11b261644a45a01926e032c0648027002e00a4309822111b2387ca128239045e051c48b8e551c1636f409d86a9041e5f8444459ff819a032ca158648b3fb025471a80971cfe3a2430d89552d222512cfdc67306415936b268292b3f30a54cfbc0f3015d67d63608ae885130a249c857db850a5f6c2e159f3a8260fdacf5d9eb160567c63608b2eb3df160458b59ed8d8230dacf5c41f15e567a69fd85f2b3cf07dc50d59e58cd20c3acf1c6c113fd6786c9083f2b3bf1b0463d476f9a0e1b0c68547678ede1d9ace8c4a533a2442aaedc0e532761304aed59dd8d863552cedc9fd0242266acecc6c51a65675e27884a6b3ab143c32f59d38c7a1962ce8c0f501e2129a291c0450a45673e34d8362afa71a3cbe959cdae7a591432c59cba3d24274197926284a74f1412959c98f9e1cface3c1f706d20bc4ab159c5821200caa19c01b2865670e1a6821eb383014405959bf85fe0c82cdec2032bd16446c8880329e67070479951d7842e0be419950d5a3ae435470951d7a3ae08cc11691a4a3af463c11f91d6b377626c1ce59b9836206d486159b7859e29eacdac1dd214d66ce1e382f90749433e28d88669dc366cc770819b219d66ce0ce8ee0b36306740cb8edcb35f496c2ec91dab35b34942b48cfc977b314c5de83c716a166ae15e821eb35306b407686f4b34f0aec139592d8d1e085cc96423d89c61162118c23d334e08c491a822923d1669ecd38241045e473acd3d19b046a460a11ec23d0496091411c9180847b08c4115823d23ad669612495a4846346948c782312359480e20d85bca1a73bec90492b10bb64b3277dcefb240617549054efb8bb2175c9594ee59dca066c0cb8efa9dcb3b940ce90d2b33f667c75b599db33a3aaacd1c01d00fd3e4675e8f9103323eaacd0cf8903323e8accfcfa503323e2accecf8103323e62770cef7032e3b82ccacfaf1d8206647c95993b32a664accdc19d03364372cccc1d706c1290e0f981f5163d28be5178ab103e6290a517c1f703ea28baccbc3c71dc5665630386110c2a3522cc9d9931aa218146a559938c0218346ad59918c263542aa7d54f01b5663e1198f28b31b0c7c1fb586585821912725c31f0fd9370e7258dc302b6056472d4dc39c9636dc0b98dc29c9705c40b798649b6b36d40b88157211936d67258db4a0db66340b8906c9c97056c725598d9c1e056c6d7598b844a08841a481e8b3131b1c4bf59878d821b1c515426b83d609aa9eed3dd13c566160ab8f7ab30366047bd4f7382ae3dcacc1c15b1b11660681c8537204141160d69044b2ff03ec289597d87261acab0bc48b2c2d65ee1ff84d5087565e606180d70a2565be00c996eb2ef0be41d35975a80a5944a6a8398b27307140a555c582ca5712c85d93932163652ae2cf9f2b8965ce65f813b16e565c6b9780a316ea04ec660596f805e) (ReplayFast.packedGroup 6 0x24401380931e4243c48c3819b26163f42099c09b01420e7c06580c90122024c23881331e363b741d0947f1e3d04ce1ff84d50c36097c12d825d00be032404380270126037c01b817f21f243a486f8181101602a437187730da264ec099852f028e41020c0c0970126130487790f53412171cc81948c82ff05fc0c0937c8143017c04b8091010e025404991e11e3a43ac8ef91c501be00dc0bf818109aa0ffc12e825f26f9026e05f801725fe02840c4809b10460de44a587891146255401480cb04420254471825b109222269a1809c86f3009c00b83789047062401480cb04420284013801711121a5ca2b97070d5a0e3c0958895122a208a44ac9490c2e2362449c89904b6249a437c25b113212bc44a4789819a0254049974b317a19623c1c5d91d11026e0c480a1004e005c04d8379abb21a5ca2b97e1024a0de4419886f116a047444d4379802e009c09280290196088448a97071045094644e86092e0e224a04dc09b017e032c050818904a21e0c171955f073a026c4aa80a1031209443c188c3017e032c171955f10e60de43c4894b005208840668097122e49cc30d864924f5245e06680cb0baa176432491ea922b02440498d6f2b6a12c2445c19b1de11e260c4894b0052032c11080bf012a238c98e8f8310711e0e0c4894b12aa00a40658221014202fc00b809501265b7c9a188a31092096c97f88e284a3032c05f82eb2bb222220c4c0a10136032c05f80930b5a640c109818905861e0c17382eb2abe5764b6f95e910e6228c0f8837f04a24f149d74783813602840c482c3019602fc00b8029012655d4af4841503e21e0c17182092bb25b7c1c682fb12aa212445183232b82046439994e10f421454295890a8f07026c050818928ae4d0c04e955f2c4e19542d699030d36174c04b8091010e009c00b809501261ab41a0812b10c236646b48d931b3a367c6c58da103660a9426a83ff10ed0626a2b8091012a57a41498017012a00a410497e3340a2554451884904b638b4164824b11860e3471740a18136028406680cb0192007c05f954f2b3e038c34987890f050286050809b0312222a471ce350bb2385a44dc1cd1b19222e06580bf002e0254014809305c640fcd0283b9041263720c4c0a128ae02540498189207e2e1c1dc83ed111619cc356894a8313026caaf9457019a032c44398450312192444599fc910f024404a888f12960e5c439977111861a3c10b888705e22e1c1de8295066607c45354889aaca257a443c0cb01920f640148227111e230c43988a312960d9c1df99ae8143515c050480d92be1b0c4b644b19dce667a0c3c091012a0a4a050c1870142026c0668091012662f444599fd096208d44198d771ba606646f541878142032c014821f01c7032c06480950126215cb0940a1812e0244043809501263804a2b8887101a223c4aa88c3170e5194451889b077e375c7188d7b1cce39146dc825d04b6097c07184d507fe06c408193cf017a4df425793850142061a443c09b28ae38044448887111622d2444c09b28ae033406588870c92222c32c88889117032c06686490052089c4459a029113032c06686491292253c44489450c560f0c73748878196221a44dc095012638d4d008dd89117176425848878b5a1a4c2fb964b2bd1208e4198609104521e68ec85d92491027604e88c290af19ccb1b4789812a024c1dd962d2e991e0e4b680cb01920f8c70099088eef3aa42dd8eb48137515c04d409d8d8a25b204dc09d0136032c06487770f06252c4a7889d2bb20f7c45a83c10d2e032c00b80292fc2088410787879c3a08bc70347838eee027404d88870bb2180406580c9005224fc4a1889b2bb20f7c45883c1044238723bbc09d0e570254049945088db380c6ff409d8136221c0648027002e00a425885d91296222431b8945013a68140a2820f08da04ec1178dae813b032c06483e3013918de06580cd0c9112c606580cd0c9212c2305c3a1112221e41e188a48963032c0148227012e388404a842d1c5617544a2446d8bb224dc04b802b002e025448b942511b210bc231860b1c6639cc73e82a309aa0ffc30d8636831319cc0658029044e032404a80932c260eec04e888b128a256444f85d9078e387204ed465019600a411380cd012a192404e8189085a1764444894f078e2272216ce170c3638aa0c4ce310c3639ba04ec0cb0052089c04b8e671b7e388477d832f1111026e06580c9012a024c04d809d0ce61a6cb09409d813a062404d80cb0052670c9fc842c831303340658914813b062404e81310136221c06580c9012a024c23686750cee1584b0984b12bb20ee41ef44b1812e24bc4aa891b0a6e3a3c25788f288db026c06580290bee670c2fb809b27f2681c356893f0c26238a216c6ad1c15027604e8189910e0334064802b002e166425a81890aee167c21795eb11c50626485893f110e00ac00b843111e6129420f88e308da39da09ac0cd0192166204ec09b012e0254049809d1ba238dc6d98e3d0b02062204ec09d013603240138135028a025c1a183531cae08e47104135813604d40c4c0c9004e051434d83430d5a24ba09ac5d3110e03240138093026a1ddc38e8189028904d61ff84d50ba60324013813483130cac1a98de91b9e16047134135a88e110204ec5d3110e025c0158017012636ac6e28dbf0b02))) (q (ReplayFast.packedGroup 6 0x1a742ad4915922a25dc090896e922b047408f8a309227146c2c14903a9ea404a47fc8ff2046130c75d48ff898a12fc75c48ef91de464c14f919491df0a6c152919c91d313c432448e387f6537a46dc4f1324a17b4018845a91b3133c233850091a7007422a48cb803602ba464c05b086122fe25f88b50c3622e63c98781096522d625f8a6e9163548ca908294915f22bc8d691e9045a397a457c8af047608bc70248afa306091c70d42438486463c1278dfe8487090c1228e2891530ee40df83b2913f27dc0908994913b227444f8d77046a35ca44fc23b049a3c6a44ecf3d331e361a124c2493106602244dc1c103212266a7695b31bf92256090811f1339224ebd7820a912352040504889845e08ec70a4887910e216e42d911504763792443d0612b7244ba42dc247045e379a236d5ab08da369c1198fd8896b044c1ee446d896a08d46c840a1a1aa216c050846c910b08841b1487790ee27c42b889d690ef15ac2b489d490e305ac6b7486f87862cca435cb7f17b60efc614486197c22e341df8c3690b743541208247045e3862423cae90d8a2b0a421c183269921063449798907f3e7c6f695c51b1a054c6d6483588d6117c73d4833905a197a417c475256920b607b8082904b5334214481f8ad2635a40ac5ab2a89122e24585c8901f1a149f6480d81463cb23c4c6c712c9183e28b85670a4d007ea9c801f0c1e205200fd539101a007c40787889037146408f8526901f6514305480d803e203440d9a050d9220b4412882f101e207a417c0170052182c1069942901f22e445788a9101e2242416c01f268618444584825803e1844421480f84b6203a40dc60f004e005c0928814901f025c04880950126028c7988edf095e060c44f480d8c1e009c00b8127102a6814aaf880d105a21044498f82901b183c00b8027024e2054d0280bf012e0254406881b104a20d440784af04b63f8c898816325fe38da406da050122024c7c1880d105e240c477889f108e047c05181831d4920bed02886f095e28fa40ac86b102a216c43884af101920ae7768f90901b025c0488093284220cc86b819d1dd1183e00f882b0c1e1844417460f905620fc1868017004e04ac04888611066183c015843110ee142c44294f51019221604880931f523e3c0cc8eba90ef236c46584af11a5183e00f860f127223a42578920905720ac351801e9057007c303882a9067025c048809328423e32415c30d002e009c0958861107e007c05f838125fe20ac00f830d002e00a441988ff2bd208249a188c89067007c1c0830d0122005c014809310ee20cc36488b5333a4d0c117823b0412363a419c0cb005221dc110482b906620ac43bd5752e3a57a241fc01f0d8e20fa42ac45b093d20fe4b2801e90471f74b8d480d803e184447447ef8122025414a47898d921b1c45f460bb40a40fa2c1c4af2f9a160a25ac23b049a3f2a1bcc6932e05097e13d82791f6d007e00f80cd0056097c19c8453304e116a12fc8f304a2212404a8955012e024441c80a3125e12bc798825b114668144398839012e02440138017121604b40918eb884a3222440641338a164f92071c6730cee17c204ed14102ae424a04dc4712bcd007e04d8091004e005c04a8029013a04cc00f86970476091c127872b01c65f8c0c382950d5a1aac107812504be567c128837910c23f247cc83a11f9e055c1a18f6886f3024c86481631f01097e00b8027024a158c05f80cb05d61cac04b8091010e00a40498221067a0d1c1a085d32c4e55d432a841510c2097c25a83791d4a3e347c38f8f1f163d8c26a83ff036e0a9443b4379896a0e841bc44b5812a3e6c0ab8f6a86f33e840ab8f7084bf1fbcb31885481c7007c34b81332fc202fc06582e3049e091c126805f012e02440438017012a00a4049820901c6466c8d090e3233e3c2c8c98221068e0d0426a83ff08e2037c2e99067233a10ec0d882a5271d097641f8f7e83133bbc863819b1f2d06062d0865e81c7032c05f80170052038a00fc0c9019604cc1f08b87003d038e17180e2803f12d4099801f0192033405f80cb2a9e08ec0c083e1012e0254049818921ce47248e38581113222bc1df8884831304cc00f80c9019a02fc065954f04760604a32809307c2412402f80970122021c0c490f321e23b7482090ed09ae11c406f8537054a4e3cc9d4189a8ca04cc06580c907c208ec00f80cd017e553c04b860b23e241dc8f785810a6e11c446994251225060606580c907c2025404991cb23ee182c87b4133abb240fc00f80c9019a02fc06595d92a9e005c04a8029012668145c396130ce61ab41f6818701c70824050c23b049a091c8c0409d813a228c395809b0476091c127809d1146681405080cd0196032400f80bf2a9e0e5cbbc82e3110e038c5c340a1b40a21cc04996df170e223c1de896d05e21a2c9c4409d92aa026c1278247049a08ec06580290142088410f81332c4e189c04e81811092096cae087330e5e1d0c3a987d7275e187c4398669071a0e941de83f08303033406593430c8904ce04d806f341502861cf88390136017c06580c90122021c04980a10302062426a83ff06f2097412f8133111e20641ec88c3077e3c7c87680df006e05fa1bcc091004e025404990e71e3245fc0cd930b1f91062604b8091004e024c8c48f2321e6066c9858fd28303) (q (ReplayFast.packedGroup 6 0x98413282750c363ae41068ea9261a07d475f86bd17d11bb6045800f0e4e1bb426e84d916663ada1f3c3b504e500ee0868ea501160444087800f00760cac1a983471d663ac40d98dcd1d6e019414c80b71d861c1cb2c84dd1d5a364c379875f285a0f9c7534d938032037497f8d931ad1373601d810f02220d5c33d802d0bce08822f7c5e70bde19ea6d5cebb01f2380214cc02d044100ee016821e801f00ec14c802d043e00ec0078ec3055a3acc6e68ea68177375c09e400f80760a6407f802d001e139c27884f309da3aec75b8ebf1d7202ec113832b1ad636ac7518537285e375e98c993a9b5700b401d82990176089c086811106ae0d4c75999271f3d35ae2358b3d1ad11c1e183810d06a60ed205dc00f09e23adc2768eb907fe13cc75f84e71d7600ec05d80ff005e006401080270ba63b04234843b0ee21c1c6b5839f2eea062c05b81151d4935ae00785d309da3ae42798ebf09e23adc01d829901fe00b470682731d5a0a9475983e327fe0caca4a8ea2801f00ec14c8021004e00b470680db001e09cc756829b054a3abc7598dcf1ad2385c7548dd726dd003e0138299004200ec0178019005a5dd400780b9844202de2f29906801f00bc1cf803b053203fc7068111022a147c75184bd1d4a3ae432485d30bda3adc723800e80770a640108027005a383475582ab053a0a8c7618eaf1d5a00ec13694030c8900ee75582a31d5a0a64016827305563b0c2768eb909e23adc1ff84f31d7e00846d58ebb05463ab414e8eaf05523acc05d80b9016e03fc0178019004e0e7cbba83b11d4a062c38487732bf23aa40e986d1007635a459e8d6a9b570aac7618e0d09ce36aa45cc4d309ee3ae447f8f910c360ff445c4de1835e37827e8cdcf1c013f2615585370bb638727cfc2a51d59395e75b8e570baa3b0272bceb707f6133c22e843b0ee61e5472b8802835b3ad475b83fb099e019404b845d1e3638342758f9f1d863a9c7e4806701ee373c9fd940505663aac7568eb30bb606b43f88db29f9313dc2514f9f89d613dc70682b51b9e128a7cdcbbd1d813e4678d84f71d7223fc7c6c4cd09f50b061608f879c1a3e0e1f683e09f030ad49d14f7f854e63227b5c0f901053d8e70682990542373c7574f2d845e08d475492f91d5d3c8636588029e3703b47534f0b83be0a1c1364efb9ad23bbe11d8ec09dcf117ca244e0d9c1a3aac7778ee69de308d47554eef9d82383411d8eaa9ddb07ac1394e3d9c163a9a706ceed1d46030c06a8e0d1ad24bfc00d804d043e3aa41a38e3d1d6138367768ea31d4e03540b78eb11c1a0d1cb254eed9c02030c0988ec1006a3abc12093131d5138367068ea89dcf35a406192ff009a3aa41178ec09dc314dc21f4edf801a3ab422085d32a453a3e14382e69cf30cac10f4e3189e2116a6ebc35306823a8c0ae8eb08ed3079473c803480f713ac75f403581ee4bfc7518ec1003a00d4026804f0eee375c75a8ec11d7611d407b80831c62125475b84cf07f601ec3b88769084612ec47f4dd79d4e52046eb4e799d820d1c7588e79009a09147544e7981f64bfa737c3510cf61024733c1110a41395e3268ec09c7b09147604e3787fe10ea3dfc49333464bc23b0c01d2ecd18e62e987611d760adc75682b11d5e0afc76180610532547c3df8e370c72193c7604e378d7a3afc2cf8e319bae3a9a3b0c2b71d5a02341588eaf057e3b0c030829901b2035407784d30ca21bd43b086390d7a003e2cc8ebe801706dc030832f00121bbc39d8719001e0862004c00900164b6a717c52f0ba611742258eb700ca4fa2716c29905620acc7558eb303ae0cbc70ec2190df6563a165c4d9059538660d581ad1d460d4c7594e179d82031c06180c5017e38346b48dcf17c138361238ec09c17055c7514e05821e62ca701c1571ad138066b481571d4d37fe0ab81451d4537e62388ec09bc3134497a4ddb9d7603e42488ea71ad205c475e4dd99d4e12546ebc15b1d79374e2eb8ec09ba320b47574dcf80ce03dc06d4dcd86820d4ccb68ea29b67023415286ee9b570a741518eaf28123ab26c9c24f1d8135ee20494e680f710eca6f85d30bb23b0c755807b313d35de077845f0f2a22d43298ec09adb07140a34b3d88be3ad40278b3c9ad710ec2ec8ec099873aa45f0c2411d5d2f3e07b8eaf04823b025dec0ef0ca614025ddc4eb318d2d5e11a8ec0967b11740404b3b81d63a9a599d3231d711cf6267806508d2092c11a82411d623aac75493d51d4e3acc0d6873d29be0034af1473d8e7a2ccc1208ea904963ac475382351d564f5475981ad0ca203bc15082d304ea133c03287730dde023499b8eac9667092c11a82411d623aac75493d51d4e0fa4759473d88d2194407784cf28be1cf2569cec1045e504c7544a6f8bb60fec26e844094d74d5c9db4a4bab1e4f9ca754a3f947e39dc23592a8947f117c2328e92947b0c849af8a3b80ae049a518c9e9198632c46099351179d213e770884e92ef59cc625496f977a2fb41df8ba492cb2e7462683bf17d1257e4af8b4f078e2eea4afc3c307822cea4accbbd07860f0459e494f8a92150433d4949929228f452583c714b5252651d8a49077e293a4a1c9431bf2452c0ae905c9287570c0af817520a524fe5ab98b89273057c0b581711ec924de06192fe924f309c4e7812315a52486c5194bc922f) (ReplayFast.packedGroup 6 0xb0c06380d91d8208d41208eab1d5202d422486f084333b0400f80670012086475782350482092c7558ea91d6201340ee8033080610342079967063217bc33d82230d3a5ee210ccec1003e383407b93fb15a63aaa0ecc4ed056a373a0e9cea7035e06a475f96551d49062e0268080817b133c22f93ea8173133c59e8f9a816b3abc11081dd04823aa201dc0091c1a3a9c6ff816f1d620d1c7054035835e546a008c0fb1f01002601787851d6e002426586ec801300ec751801900123abc7538157264e35a2004c009001f2d5c75540099d4e004400482b71d5a023400782b11d5e2cec01d8ea3057a3acc0db801902ae18e46b48e2f010100260048ebf00220adc756808d001e0ac47578b3b00763a8c15e8eb3036e036407f802d1c1a502c2c74011816a00ec75180111d8600d4700401180223a9408a8113005a02e201ac7851d6e00ec76080350e7a3aba05ac0091d7e00ec7518021004e383475d84e51d4e036c07c8e02801300b40048eab016a0af473c80091d5602d415e803b1d4606e43c28eb70a6e0044752800f01fe02f439d808d1d5a0ec4b2c40bd805a062a05ac0091d5600b475980b5017a2cec75782b10317062c2e98220817b3acc0e987851d6e03fc01d8ea3016a50bc37f87790df2002475581b90a6e0044752811300c2003c016873b1b6600347568441056e174c05e82271d8652f435e891c83a71e1475b80ff00763a8c05a942f0dfe1de437c80091d5606e429b8061001e074c39d8db31dbd074e0088ea5022a2cec75782b13316174c0c540b580123aac3af8eaf16760cac01d8ea303721e142c480111d4a04540168223043e580431c400980763a8c004832f03b23aca004cb571d5e1e1475b80b51d86176c0e9803b1d4606e429b800f01fe062c004873a83b32d5c75787851d6e02d476185db03a600ec7518e0d06560cb47c18eb083a71e1475b803b1d4603fc15782b31d5a3acc19786fb285d02d605e80b51d4d02f6017808f2a963ae205acb571d5e0ad4132803b1d4606e43c28eb70a6e003c07f873b32da0cac19782c11d65004605e8eab016a0044761803b1d46009c70682b504ca3f440088ec300763a8c0d8808b0f0a3adc030800f099613b427984e70dea3ae475f8ebb0ef20ffc29b8d6b0871004605e8eab016a074c3c28eb7017a3aac2ed803b1d460abc1598ead1d66075c716832f1f9214d40088ebf1d7a3c6c2cf8eba83a71e1475b80bd1d56176c01d8ea301fe00840138e0d03b2074c06e8f1b1676062c06d8ebb1d5e0cbc19684e509c23acc7588ebf1d720fb49f88e4683a702f475580b500763a8c05e8eab00220cb4758832f1d6607647c340118f0a3adc26e803b1d4606c4007808b00c21bd43bc86f30e3a02f475585db04322d5c00881d31d5e10ec754845d00f24be46b441d98f0a3adc26e80bd1d56176c01d817d321e3a8c0d8808b00c2003c07f8021004e3834195830706be045c1b2851503161bcc37a873b0e3a1de429b853916ae086475f8eaf0022074c0ec939308761c7c75d807908d2095a0c5c7851d6e00ec75180ff0042009c70680dd1e36036c75d84e509c23afca4a8eb8817b00b405e818b167657cc757418b82fa02f43f9802d05320adc15e82b11d5a3acc757818b0e0d0a6605e82988fe71e1475b803b0042009c0168e0d0996137426d8ec31d7e0afc11380db060e045c28f98228e0f00ec751808b00c20e841e48ea6817b05f43c28eb700763a8c01080271c1a1fcc15f80bd0996133c6d580da817b00ec3c2817d0fe60afc1328ea30362022c75b8061001e03fc70680bd262e1c1ca17958f1d7e14bc3fdc4f30b311fcec8780e30be219d408b478580763a8c00c87851ad2376404047bd892a168a3c2c03b1c791bee37d8de88ebf0ac4383c02d1cf1163e39d818b8656088a05acb571d5d00ee01d80b51d5e0ac47558ad31df502d605a8d69049a3b0205ac03b018a516201dc027016a00ec3838eaa816b031c05a8eb300763aac7778d6928b63ac411c8ec0816b0434752810f01fe00b41de80b50b1e4e143af84f309da062c75f475f80763aac013870787763b02376c4d5097a3ae21ddce0d046a08ec7578dcf1ad1062e75c818b07420eea2c7c0b504ca043475281b300763aac031808b0222043c007802f0042009c70680bd0996036c2c78ebf0dda133c2668eb71d721554a3d99528ddb00bc0878111016a043475281b30116003c01d8eab00c6099405e80270042383426580db0b1e3afc75d939301f23abc1198d688b1f134426d8eb728f6376cac842658042009c70680dd1e36036c2738eba816b043475281b3077a043c0108027005a3834761826501ba3c6c06d8ebb09c613942708eb71d7e3ae435e8581016a1e143fd83bb87ce3ab205acf1b1d76139475f84e11d72160405a858e84cb3b0c0868ea5036600ec75580630116003c13283bb017a1bbc3de87730dda14bc3838eb714de547475a845d31e237e46b447078a5e043475285551d7e1fcc2c08b328ddb0434752808b001e06cc01d8eab00c60eec379871d1ba60ef401d8eab021e04340168e0d07ce3ab46f4832b02950eee087810d09be137426c8ebf1d6e3ae4994995284cb383413286990d36052a132cec3021a3a940d983bd00763aac0318111021e003c0178019005a19ec2d683e71d5a0eec0eb83a10dda))))) (q (q (q (ReplayFast.packedGroup 6 0x5aca243c67d0cfe1a0c68a86811a7a1e1469c87c103e21fcc30885f5086a112c6a08c912a8e15d403c88b90f961dfc24347f38cfe19f449886831a2a1a145ca86811a7a24d41c58d390c2207c4109821d0fe619d46a095470f9a1c9412a806f00f232442bb97910bce621c97147f38cfe1a145ca86811a7a086c17d89350d06345449886a1315a00cc10099512d651f062d998108f0b19fc3408d3d0d0a2e543418d150f0a2c6449a89310f811e163c2867f0d0a2e543408d3d0b5a24d43418d15126219f41c085f10896324430c80790d8e3514af4957509ca236472f47858cfe1a0469e85ad0d0661cc68a43a18cfe1e1445f86811a7a18f431d8d4111a657a4aba805b0b5a24d43428b950d063454498867d07421fcc46c9949314651ca46cc33d043623623f9c44b0aee142ca07959f2f220d1c6e785970ab10e8633f87850d0234f46a088d32bd255d402d85ad126a1a145ca86831a2a24c433e83a10c32324422584252b3e623cc51821b0a3e35ea1d0c67f0f0a2c643408d3d1a82234c1c095e92aea016c2d689350d0a2e543418d15126219f43f9821b0bda0e8446cd8ad1af50e8633c8303060e0d34c438be5334e0f7493192210742441a3f9c67f126a1a0469e8685172a1a0c68a89310cfa567cca498a30fe5234e33f8b191a720e04332861103ee558a45fc67f282122e620e8cf08fe719fc3418d150d0234f42258c910d0a2e5433e835f0a960e0c2ba92848fe3112cacf47858f0a19fc49a86811a7a1a145ca86831a2a24c430887c11a711e16342867f172a1a843c2838d2d651f0617d85ad318257a23c2c67f19e219fc33e86831a2a1a145ca86811a7a1b1c6a2863d0c760bec2b9838b0fe21f0449a8931260e518c1af85ed0f0a15642bb8c908f8319fc49a89310d421f04b5947f185f652f41ad85e5250a150cac147c18186604a3dfd943262a50e23c2c45d010601e472f4777a66e673a3b4c44b0aee15623afc75f023e04844cc475f93f6047458042e985d227cc08e8af885d3047c090899084ef0ba479e8f1704ee3cd239ec37f16211c7ec8b816d0e3e3dbc0b58db68e3f057c0aa8d968e0f426c383905f02ba37ea383c16f02b2371237dd6f10b561f0237cc0d504411bd616e83ee8de73a6474e86bd1cd11bb651f84771d0518e603580108b1f370c4a14539824656a429644eb84b666ca274c2f12e21139603e94130cbd138633b866f06b505b6adf816102ea05b2265c1291bd91106083818e8777410c0cc8ecc85d30ba490f827b23490ba613e827923310b0615a865505d10a9e076946685330ac49b781dd2a420b8cca8957500b665141044265850e0b920e9c2fd064d00460ee8d7a801300246b4801100123bea0d6c40308a502e63b980bc816b0abc747407b855e56ba01dc1e526de0a52008c03b1d55003e0f482208013074c2e98009001e0044757400f801201ec7618ec1003e019c706800f1d76139c0d6400f8012074c2e980b51d6e01ec7618ec1003e019c70684cf08d2003c15f80db09da02e475c879507fe1fc2004c1d30ba602d475b807b1d863b0400f80670012031407b80f91d5e3aec267846904ca3aac2f5824104963aa4758804d2c96077419e8033016e35ec1fc84111d6a10ec75c87731aed099676080c7018a007c1dd41d39d82007c0e98eab04ca031406383ba84cb02d475b8ec103a63aac2ec8011046a3aba008c0b51d6e01ec7618ec1003e019c706801103b23aec75c8f1b099e11a41ff843b0ee61e5427d94f50433013c97f41d380f63b0c15f989f280e006c7548bcf25fd06b606d82bf1de101ee760801f00ce002403d85d30bae17547558eb72a463ab40a68ebb1e36134c32681d31d5201340ee9407006603141fc8403081606b475a8eb908ba22fa0e9cbcf1d8201ec2e985d51d6e053475d85d71d56548c756801f1c1a06b422e848f1d6a22e427493fb17c106b603f94dd11a5053607c87be80f701ec7558b5715a63aba03dc14d106202d475b84dd1d8201ec75d807d1d6a118c1fd843b0ef2019475395231d5a0a9c0e98e190dea2cec75795210359074e76096452c72330a0a6c0b51d6e1374760807b1d7601f475a846307f610ec3b980650c4e007c7538067001238342fa81d3009a077401985b30be2053434d8ea326de07949b881ab1d5e3ab47598b3b1b65074e31380b50bea3b0403d8ebb1d5206b43b48be0835b3b0403d8ebb00fa3aa40d680b51d6e137475a846307f610ec3b8872701f2007c7068ead198607549fd82b109c2141c75c82e704ea3dfa0d6c07b1ed63aea03dc0b51d6e3b0439e8eaf105a01ec75e80b51d6e3b0439e8eaf08d2193478d8ea709363ad405e8e570ee63afc3ca81ad04c901ee03d8831016a3adc76084690c9a3c6c26e8065003e23643ca879b0ee610ec21f83ff0a6214d475c8ebf1d46074c2758f630de901ee05a8eb71d821cf475780f708d2193478d84dd0c4e007c70685f527f6086414c8eb509363af446c87950ee610ec21f83ff0a6201ec75c4299816a3adc31385f504323b0400f8e0d0e7a3abc07b93fb08d2193478d8ea7017a395c3b98ebf0f2a13ac132c8b51d710866760873d1ba102d67608219018e138c2748ebb1d7202d4757826508924be40428eb529ea5e343bb847518c9099610c8ec109c613bc2d184951e5a537475540b58432) (ReplayFast.packedGroup 6 0x6a40d99054a07b411481e524f9dce4926a4b9484a1cb4c0cc394cc981164e2a01ac4cd01da00d49c043af837e0ebc25a4cb398ce32cc20e8cc8933f267c87289bea2a34544981521f80c2018c83f432d865a42a2901c067009667128fbc1f52fcd47c60278430a3b326bc36189aaa3af4b0c90a51cb945a1b0c51451c98d8634ca8e3d1c70ad215cc5c551c796ee15b45be425f84be0022327d2d10c9e493a8d0c1451de3070c1f8937a9ddf3bc47774efd81ce037c77e519f862e466e9e28256a247448c219956ca333107cb6785bca32719cc33b85f2a1cf146c0c1885ca0bb17fc2d392028eab439c3aa905ca32321bc5e6518f8eaa0cd28c6c6c50d9225a28c3c5730aea27528c0cd9902be3dc28bfc3df05665aea891d1230b91225644a89ff023a2c128a8d8bb2b7945360848ef8a263142cb305123a96208142e850f988665e7a3adc1830a321d6ccbb50f7a9564e9a87ac06d094e229a4e6c6151399248606598a31241267e872899ea1e7022c2c084d72fd9439687290f313a1248634e9383124143ce1e389a0a1e3136439d50ef8982133440550ed8d922c0a874d5a926a92c0eced811f023a2c0a873c3bf32ed43961e083bf135d438e7d78d8d049a3e7286fcfaf3266418286bc6771d3143561c2837f1595431e7f89141029e424a753c52d21ca3a9a84dc49725e656f24b2d0e50629257e4af8964971b19cc33c8eec83d719dc339867903d65964cd385f28227044c0c9467f8d0a19fc5c6505fb05a1a445d845df8d0e177a086c30702193b8626d8ee0906b11a441a505d86de64b2001c1b300053e1e1198f869dcf133c77347c18d321f02824c28b26b1076604b81d8858303ec160504185ba0a4281fc69932913d8e3508f629fc703d48854fd185f65ea27e4c067324504e622f81389f3f0c1cc5a43c981d60f227cdc68926713e4618697f88597018c1654f87858654627c1c15531a93d8e33f96329d6f3adcc374305860a5d7a77cc05726b538b60e0844091c7118c4714b2b83761af477c4a3f8a0e18ec22496f28ddb1bb451f846f08ce118473a46ed8dda2cac23d84731d012cae95184811ce11bb637692a4965319bc33b8ad2964f0af41124b158d1e475a586c2212a42621257fc2e133a9090e16e824331b12bc634996912b3e57a415f964a95c71cd41424acf895250042534abf85f2550a4cbc997164d2ad62d397d2932f2cac55f93cd132e4f245948af11ec62b8c5678aff02522c5408f84190ae258443ce87a91c5a15e42d08b0d0d121b6c99c9721156938b6819858b28462c3255fcb2b157e265c9e48b2915e23d8c5718aff023e10642b8852d0f3a4d247168339161938b64cb85171c5a2c527c0c74b0f393d8e7b193ac9edf107c58d96c49ec7142c567857d0b452b3e9d68339159d2c6ea9687a2959f16245868f6f0ac615f457f8ae30a2e3d8c5958acf0f3a59c499a8b1b1eff1054aba4acf8d121ea429e86c502762b3caec8ab49ec73dbc2cf8f629edf50ac2ce8f638cae13cc9f24f3d883e145c08f956a8ddb1bb495a4f2d824614b278dc60513b93bee6a2818314553bc67788d5b0c623582778c62b0c5a355a777cd5f1ace18a46b2409d813a394276fd151213e055c7304ec38d3215722efc5ab0c62177a760c1f303ea2c7275fc5b504e53af6285857e9d77080cc4d4eb98ae633aa75bc5750ada15cc6374eb580b210ba759d49b29dd3ac62d697569d5f157408285569d5b085c09d833694a329440944eab8c0a5f52754c059266204aa753c2f306293a96b8b96529d4707dc3009763062d3a661ae835f057a003a747c60123f139e609d90a49caf449c83a81571c35391e1c7946a94a361045288e3d87262972717c393064219cc357485d895e217430e4e2d8b16646a70cc2fb31811c8639082549c2f0be43f5476d899e13f2210c04308421db405345bf83f21f143a099e50b7d384631898169c1b13842f9424384164f84107422b848608aa705c54731dd380e24d84289c0313cc3224dff89e662f26fcc677060e0c14bcf49c5823a04844e245fd8bfa52ba48bc9172ae20504a7d4ded9cea13047394ddb9da242b26ecc0592d5a10ba6ebc38506e62d126e9d47508a5374600d802d024d373656f8dc595ae107c56c4dc3b04e560257ec4cf100d227e44f811f023a2bf26d5c1232cc5364e15282a9224535de1df83c7181535ae26b94f09ad3107cbe44cc382165aa25f0c5950b46138c2ac43a58c3e54bc1d24bcfa82a62f41d94b5785f663e4c064b3d9e0a130c8b14b3ba2d6130c7804b3380a202ba588c38f26bd2c06aec8c4295a751d422b4a6f83ee1844ba849fb8c22326a4a1c6ad063219ea457cb391695090e4578239048508ae4578243046e08ac70945c183ee170418b49319262250c6f5822d2249250e11f82291bcd24c688c8de50466445248ec8e309ba4e3a46cc02d00320832209c41309750e861d086a69113222490c91c3045a3a82444c8891c56091c8c848d3a31a08ec70848bf883e4532086d6df29aa0f2c086952306c51b6e16e865e8acf1a4430885670c1e0dd436d48b9b14e0c9a3f9c5cd0cee0c9a2dec41f0b791e162d697968eff653cca1448785f60c84a5e8201028200ca1d0c3a10cfe199433087851a72121c58c861103ee0e04ab045c1aa4a1702243c67f0d0a2e5435084873286)) (q (ReplayFast.packedGroup 6 0x658a001ced303ba00441079413000613dc18c93d5009a03fcb2883b503ca0e3c97f80c30cfe542237fc4af2e7d19fe97080b6899b2cf48b740ffb2c61a6c10e804d25fe504c07f80c7099a17c4a0786448bcb0b241678a9e899b3b4c0ee8011041e0e3c00184f728261794a8440ff892a03fa21ec6830cfd0f9e02182b7899a130427d80a9a79602a209ec08d0112023c79840ff800613dc76981dd0022083c18c93d5009a127c2d199250bde5884aba865726f2505ccac8293056e0f9a022c3c71781000ea098045281e000a022c04d25fe03e406e80bf32c60cac9bc94131da60774008820f06324f542e9834908ba019c297844b1eca1794b0c904701fe06ac09e86ff0ef2053c809843d2035000e02692ff01f2037406380c31da60774008820f32c60e3c9bc941306324f541a48e37092a65140988061123a02dc9709635207a27348af8fa91e0245548b2913b21b201140cd8003053e44ccb5092eb167645ac13a84d5101527360a78feb205e401c7c7800907d206644e689ce923b018422e90470356053c7f5902f2026401c80d903100120a7c044891ca08f01848b9915f1e0245d48aa91652276022415081b712393d96bd299109dab35543618d509da700440ee804d00ce083c19182fb043e032c15f80e3088a629a768c2bf043d305628d8c1c88231b043638cdc870f10445cd8387169d10461ba836f18950d261a4996306a24a8c02692ff018a501c05f801103ba019c1078323020a4b0cc0080328693658c02692ff018a501c34d801103ba0d24bf0820f809a083a1a4c04d25fe0314a03801103ba0d24107c20f0b5a659a1a4c04d25fe658c06280c7280e0d2425e841131f10d26cb18349071a0c7c02692ff01f24de4a0980111bb6503c60a86c7182e27b416781cd20a1305665a8c1513d6047c0e68f649bb73b446ed8ed51da50d261a48357b2c600440ee83570cee0beccb34357809a4bfc0629407017e019c82385ad2c32041c1ab5047809a4bfccb180c5280e1a6c00881dd32ce19ec1918115024d0d26cb1804d25fe0314a03869b002207741a485e532ce0bec19185eb8212049a1a4c8e30692658c02692ff018a501c34d80112c4e505c13a85eb0b6617c276ac4c5216d17ae02692ff01f203740639379282642c485d908f1db2418482590c5216a3b5402181a909a60a84b4a4349b2c6013497f80c5280e1a6c07c80dd018e4de4a09801108ba238c2f885eb0b660d2476aced1097a42b42628ed291c7658c02692ff018a501c34d80bf0022077403385e7088a659cc51920306450d26cb1804d25fe0314a03869b01f2037406393792826004422e96270be216cc2f599f3097a0d222f5ced50112411a1a4c65d20a617ac27d87950ee6238c3298349039a27aa471d0912112238c8435047a0b642f484590b3208e42bc150806503522472829d0510496414a71bc5990b4502ee01f819d2bb50046cb1804d25fe0314a03869b0176007c03381dd1c6e0044841849b0176658c02692ff018a019c0ee801f1c6e501c34d801115aa01f40268e6f25fd420e2d6941a9cdf608c2d14e37860e0becab6820e8bd7133c26984cd25650e7e3628d3086af0774191820e869331243088c5a8177126c03e8349017640bc967816722e502ee1ab8349093601340ee80bb057e592c1cf820f26be4a8c7bd90bf02ce41821cfc0bb057e592c0ee989f0bca174c2f5941325a21174247849b06920d5c95a84cf009a019c84180952ada2b541cf8e6f1ef642e4847904b1c6e03bc3b886e125ea3b641459390a5eb00fc0cd94f2a107420c978c04d25b702fc97f5083884a02ec15f964b03ba627c2f2941325a2123c24d834906ae4ad402680672ada420c088988ea10755b4c4f85e50ba6133c032845d2172423c8418ad5073e023c71b80ef0536412c3b986ef034e1feccdc40bb809a077405d9962a5a3077420292d125b6087c06c84bca5b7077402680bb81760f22968c405009a019c0ee8097313e0afc2f5964b31465f4295ad2bf2042059c8b3514d89a64ff21e4d95f04410d5e1ab834909363ebc0aa9176873f1094049956d022a623a1abc49b06924b4205dc0bb0693126c1e4996306ae0e7c013802f021601340ee806702b2056c97f9285018a429ca03834922990e7ecb1804d25fe01340ee8067017e031496d839e86af658c03392b50fa604141a88357017e004295ad96303ba019c95a9961214e4c74a038349067a16b405f810900214ad61e4849b25694b6e34d9406a58704149e08146a56b42fc0b9909c8793123c8b3807d22e6133c24d9177009a0774033941332c64bfc9bc913d065602fc06280dd1e0a501c044869b073e03fc1838105020e042c83090dd016e14d40d8917d05421cea1cfcd7b2ada0c7410740bba56a123c24d92c30d3617c42d9867500fa0774026820f05f6505c22e832b00ce4d7ca0992ff26f24f5495180bf018e0a4cb0d965901fe0e7c25e83c922b6459c8bb906122de06dc29a80ba87934b4485d90b52152423c76c84d300ca02241e452d1829e056c81a52c3809a077410792c320764d7c8be92a3029e4312961d2d9336a45f40b9928aa56b589c2479574a5470d1ccb1514dabd216b48a65273a2fa459c2ed912ea2574b8433d50d18a22196a131c1d70546098a822c15f225540f681e81b1035606dc868503da07a) (q (ReplayFast.packedGroup 6 0x3be2780c0152245248600a89209deb005487c4df9802a37e245cc0151171121e00a8486998700546614ee9802a586276dc015301d245e00a891696af00545ab4d7b802a35ea769c01533c1386600a988e9c2f0054a584e05802a5a1a6f6c01532e9373600a977e9b6b0054c904d95802a3f42655c0151c312cee00a944e939b0054c534969802a61724b2c0153145258600a981292b70054bba493b802a5dda498c0152c3524ae00a956c92330054a02490d802a53a2483c015280523ee00a94a291ef005498348f5802a5132472c0152831238e00a933e91c3005498448dd802a4bba06dc01501b5234600a92e28067005401947d9802a4b7a3e8c7d90fa10deeb23837b24c9233620f89d2918b54ec05880f30cb5229e1a19708911b16a470b48838c4e616a43ed4c330a91d560c1875490f72594b9c486d9036047ca6946ff8306206ca5c99768a03551c28087cc874716a42578519083e1bfcb6287e90f460e8ca5048638c4e4ba21d3c3bd074d216601697ca90af060c05181a28dcf31e4c0e8c9884c3107c5fd41d587620642052c04104f6075405286e704c1214629b924e9097086cc23483b820a051a41bce05028d207e6f68d7c89d3371c0b79060878b05740ac8dfc86e3080cc55421584060a5a09bc2f1062504ae09d8dda81a30be410a83c50665033e2b9811f233103067e58d95045a3eda034c127064d019e18f98d68047047c7b440218afa4d7200ac06706ca008c06880cf002a56847c2837131c1005600a806706ca01a200ac02300420054093994480db0b0c035c0a30509019e80a806700da1b04472806712c2019c03686c10a16008c0608021002a2434093883b023e1b6c42580ad0012028c47a406780ce0dc409b406980420054095813680cf4054011839107260ce403388d1119a21ec274885880cf0ce40118393072215f4c13806900ce218c4368851042e20da034c8fb11ee20dc43e406780460e441c98339304e15f400a8021025601a4033812100d6207c441406b80d6572c7ea483780d601a409d907b00d601a4033813b2baa36c2404c39325f5034e30095c880db238403680d301a2258428586490cad1afe30095de865b15a4999406d92c22384036806b00ce17d442b89690c4e23142bb850b0ac6246448384a30d12145c20a93330f3a20243d4832d0d7e162c495432d8d1201ac03483bd0d76673c29e813b111900964988db502e2056c83682291b61008e03380c101a20094171806b00460cb405087e308da005410480691132642c0a788dd046a64ba410c85b224220466fe822d225d009641b806d00d2019c0128021002a049ca9f88e31022635c2d088210afa24ec2514821a02a208408f88cc906f229c0e68837065a01b403380250042005409396dd118a142c2be84a3073a24ee75d8430906f0cb406880c100d6019c01182eb0142273459d90a7127611b441b895b0c22226446ec06900ce053c0b18dc6906f034406082eb202a2374036806b00ce15f4ce88837167b22640ce889c96770cb480a89cd11ba01ac03380d101820bac0508203073a60c41ca49cd80d6019c06880c105d6229c03482cf11320dc4c85491d899e10e2471c06900ce24e446acdad02aa3632462c06d00ce6162196c32d231a229a196c84506590dc60108015024d0cb697d88a701a2033c1f0806d00d6405443d88e507860cb4356869311aa0dc4cd748c182b237c2196c06b00d2672c19691f8914f229c46248bb847e3892453c6c311762304453850b00ce15f487a48c18d822302421c51b108520d641a8d4b0c26328241ac6090c023262405c80b1d2e583495c45f7a39a08dc71f40e38cee19cc33c85f72f66038a417c6db09fd202eb0288351d0d1e6608f860e8ef35db4b43425d8b6207742e54189831209723b3c767033606647d447678012065c78046d38c9a194c92a467fa2c6443c0cb90188b67373457d841915dd06260c4819d032e3b6a280c7392b8113fe27f86112c46186464b44ff89fe664465544ff8c1a588a26ec6c11305136626984df09b24b1a21fc463105d0f9e95692bf08be4b3a054c0a909fd0f7e3608c8686af000c0c54349898a010c22f83fb017a1d9c21142d3a49202f2107c089011e3ba20d5ca2d1426162c50440c9819268141ef401195420b2462e4003800600440ee804d25fe0314a0381ab063e083a0d5c04d25fe03e40d5801111c6127a0d5d413281e01340ee80110006658c97f80c5280e083c18f849528261a6c1a49575282e09d42e980dd018e4de424e845d06ae10fc31385f10b6612f433f81ab05a60f9c37481592462521479b43e789a61de43cd85010c9a491ccbd924a85a744e477a83e7226d06ae26982a10ca245343cc87910da60b4c1c28061101606ac26e914690175274375808b220119fe030867f0542202c8a4927d24d23d1c0d584d92921202e0ac824b22e519fe89d8159246513768a18ef707ce452221fc3490262000c0ee8011009a4bfc0629407041e0c7ccb1869b063a1254a09835d2aea505c9bc8275018e127422e98650ba617c42d984bd087e13748b4815924f5137626a997b0ee21dcc37087950cfe056426e92708cff45d489f8bbd22f9137691b94931e9910fe8b8815925010f2626e843e800707740268003079103fe34e855d2b7a19e47b24003802207741078003328a) (ReplayFast.packedGroup 6 0xac414843518c321a84af68607193d000e00185cc821b0d44086850b0db64c6400a8351021a142c36d801f1e021a84aba869b2bd228fccde93591e6e04fc54c839d09952a66350837c821b043454c93198d82181ca8642e38c0e2882086c01506a2503c28593d915320b8c079810d003e55d434d95e90b5a109446e81090d421b0498c93a9023e5a0298cc009256b1b24bac96809ccf15dcbc84a99821a00541a8940f0586142c9ec8aff0efe6514ca1838d023207c40ff9389020a041cb6f8e67161a4ce498c92b50b92158c20a86c10c0e33fc5f68d59153214b4ae093298e6a1e8a733d9450efe650c0ff9389020a2bfc34d8a3f25be0f4c971410d802a0d44b74850b27b2503c00f8df9021a0b8c38695750d3657a421384252936082412e959f29c2112c290410d821a00541a8850b1cce4f949ec86a1294e535499493a2821b00541a88e670b964df49ad866f021a4e8e35286c10c0e33fc5f68b252b5a349a9c9d40f0a16006421397bb26f9399e57f96e9281e007c6fc95750d3657a451f92df29360f4cc7f82992b3e673c2258e66a71f181c4ee4d6f867e51ca5abc4b108e211a46b78da086a32d5c9848015297610ccaba85ad337a4cc4754935108065b04b13990106a2197c7f1829286a30054aba84032c4e18ecaf4869b2b3e0d5cb60801f120e0d441a694e286a31a6cacf94e1067a0d440c9871f0b3607225abc01516ae4c2298cc5b1270619bc33b931906c64e34c69865ea71b0fb415982e32e5a14449f24b57803e55d4af4805b271a00bc2038b5726cd4e362d69350a717031c5675137b1de44da9c4c01f26af24ac70b85c8a56b007c0178105270a4ad41ac5339b28607fc1c6877f15fe007c6fc869d26ae4ce497f88dd12564ad422184a2a70b38c4919538189e248ca9add38526b54ca6283801f1bf21a74994839d26320504780972d0cbd4ca628380c7088e48cc34e86db29364d9c994854327014e1628380d7018e007c22388e12cfd4e0e110989f2ec14e0600f81e31f9224ac251537d803e1744c42892aa653007c6fc932926324ad41f6865ea6b7007c2e885cb084e385c9f28141213513862d8822109c14d6624783572b3d4d5e1c69945020a4c62718ce310cad4d462e494450b954cd6b6d8292a653007c99485c900b6259499a8362a65319dc994514b9cb63fec0b1914aa69b062c99fd8f10ba14ce61ad822105b20fba99ac25d313e64ac10453298b620d8cc4f95210cb101f603e92f90cbd4c661af835d04ba62fa8a8c5af22a14c263608619316d4c1e364965ca5df55a49c884a8a5d715cc2b68ce2a2db12bc8b652e9a9fa62ea79bc01f1e6d4526018801d0419005600a90878c221b043038d4c97d3184430c9086802b45245f491492406005436d81291ba2650c3bf820ca5c70bec1c6835ca5bf007c47199d301b54b1e3088a1a802b00548a48be98a1627ea00ad20322921b6c3bb914917d200544fd4be993f6480c96f85a3258e651424f84490b320f4c1f883650d462fa296fc6a52406158cca28be8a5a3286c54a80a3199d4b1e8a492030db665142148015258e168cc119233089216641e983f106ca1a8c3bb8be8a58f452490186db328a158c3bb86a517d3184441386c1250234e45f490e916411dde18183cb0eed27ee36089fa8eef5b7ca6a969d0eed4ace34d92b2a56b0f4c1e892a2a5670d6c1ae821d027e561a001c00309454a8e283850f01b54a063088cf6a4fb0ae475f525580360804193805131f50f561ea83d701b5492e3088a94a4930c8c8998a3c9ccf1114733947aa46f63bcb1a48db91b6673a8b4c50b22d248ce25396bf25fd48c617d8343028e041419152038d821b243088c4ca323184468f40158a16007c2258577094e127cb5f91f1283600c481f851d002a0d4476d49b59366162c4da518d8cea153c2f849fb8c3227ea8bac5a10cad45c633a85e70ac145ae2a5835ea2d358c48b2c5110cbd3ae62b68eb8a2bf18ec22485f4a2ab138c6e9514d8d8235728a4c6112275451e0838192a287050400a505ba0b64ee289fc3cb07e1383634d82b3056a383289dc6c727a544e610d9902a26f04144155133820a0d7a7cfcf9f3185448e1e980da90f7145c091887aa21f147476d5101820e049a85ec57313a91f1e85e8b67179632bc64c89e318f2323c17c868b030614649d387570f8e16a465350f98a325fec9dc50bd87161b0485e50f5877a52b285ed0af18f6326c2b989e518f61a1485e879f1036324285ec7f70c221a9a85cc6c1216f1b2460550b5aa0e60f2857c6c116d135de3608c9a90df21bc5a2886f1aee2eca437d191077e21bc5b450ada14a39a40ab915687570be412d83aaa14f04ec1268178a1235a741b14883861e1d143ee88833255422e12d8622a1130bc42fe50878c0e324a1d5c4af0a36060c1d58586a10756142c3505b83065e827a3c7c30fae5f7a7a2c3191af53d0e8368f43223a057c8264f43a0da37926c0cddb103e0574261c4c31b02130425f8f429b03499c2628f44903f207c6c084bf098a35fa261cf4724fa130c934505386fe5f62825ce9b02ba42fa823c39907ed40f6b5b8756a063624c38d5015842e3f627f5cdd1064d3f460c7844111b2074a7c2c0c50a253d9607980b09e6f241c32f40ff8c4e5f4a00ac01501fd3cc600a8f648ef300543bc4ef9802a)))) (q (q (ReplayFast.packedGroup 6 0xdb401d807d0d421e14cde80b32bd2598466e8aa1023e028c0048127063e04147a48ecd0aee04ec69850c98ae62dea3c2c2070f090db601d836d2cd141063608a2a86db1b1c00a807d00761a841cc83831d0204a43af86c10d463fec2bb836c9e6f15b42b98ce686db34241b68d308a0f5b0c3f882bf0a0d373601d86c10c22354a4fdc2f11df5232e849815f1ca1141e273864482670bf46e6403b82ee01f401d80c3018e143c79b403b80fa05dc00a81330076141c36d93188077141c06c863b22be197410f88cb007525be99a9040826705dc4b780150d4201f4864839b06e204ccaba95e9082a07c4351978113f5373648382871151063601780191b9a24ec133818d01b504ce099807c93f71a844fd50c9803e3c04017801908660b74c9580af05265054cd392df167642060c6893a92df480c03e817712b30b74a07488b92b225ba433d99d3362222c86446078d024fe2171c67705fe0c0449585c884ff14644334177a58e01f4840827f0d82142c32f96e927ca13c49c9870d016213cc16193d9002a1a8400f916925fe158c2bb84a30d3e105421289cd25020d949c682e3064e07c4a53965102ed0b8e35080150d3e0b8c313812702160424bb785a50c0e33546ac8d271a7a439c5f652c780fa09fc28590812dd24f942789393002a1a84094850b2dd24f9427884f301ae1c341cc916925fe15dc0a5883ea5030c8cc5581270b8e0422840c27f210d3c662b98cf6875f15cc67f4069806200bc00e820d00d104be1d781bf025e0c8a702cc19077e2f4a5e2d87714b5289e01784dd8a3a155a1ddc6790602155a13fc015003e381426e827f00fa55d42138425139a57a40ff93890d420eec9968107073663821ddc07d1c0a007c360801509ba09fcaf481ff2aea55a451f98e50a16503c9e693d926f6373c35086c927364ad45e28a5b04b635d411d8f1884ff1374702807d2bd255d420a8427084a28fc25e8aff25be00540ff93cd0fe24fa43528feb03e255a41dd831f281e0b0c3518177802a1b040bb8983144e27fc4df8a0b2b824ca49994177a5024b1c08f80090a5a65c43d1879d0f4e1cd49a4870502ee0664bc380a304fe2f4c12d8cd887771a940ff8feb01aa07b403e8aff003e27349c481f1002a0c8c08c8107020a51f4285940f24660b0c2b186c10776260c4d78a2713de26fc5058a1504b604ec257908087774a041dd852d258f2f6c65c8a7f1a0a33ac1d58cf087771e8c3d387350e0a0eecb97997105090eee1dd8176a5032d0c5d58b7516fe2e540c196829657137c5954e059c0a480a8c8c321064628ee46c8a3a9c0b381436092c69fd7035413694009ea30bfc7f54e0580fa503c03e86c125021a9426e8015003e381446c828d26de457c4718f51063e047c004861125a13d461f881bf1476213a702c2e100fa1b0428592810d461a949fd84dd002a047cb748e050c764b7ca0491909c0b183c09d87a71ea21c1421a817901c601bc19384a328363812a04c44b0aee165c8b4540582763d42a01d7950fb150061e79650a7db199c2e149fb93f64ea2925c6c90d822d6226ec07d249655d4af48415084e07c410481dd0fe20054a00940306ea13743608a3889bb13743608a7e89bb137417893eca8071b04524540180fa50041ba86c10d46500c4ce8af5160a2c4ca0780a326660b0c57187a2a8075cdc3a287470e6a1e94a0189ff2666282aa01cdab197201b6036940ea803005436086a50d462dfc4d78dab15751fc634c87f0a4975004360924aa803082c00a86a10d821a943088b2103e60e6441393ff82523ee29fec40908614bbea9d92eea7f7005436086111739422e17c908aa7f31a0c3428b849db7028c76d53f18d8228829f6c6a31df7048ca99407d80fa4c22740c6c1175d39c677d8bf48137026caf58e7108ea3a0293ad8af1cb211c493a53eba4ee11c472d5351820e534207ac0f52db542be12e82089db7047c0044e0580b2049a5e6c129001101f603e86192a0d01f603e86192171299e3628c8693f75ac46d596d680fb18644fd807d33bd27ee4fd86a1002a66f41cc95dc80fb27ecaf495750d42007c2d6801500fa299c76d935103fe0bf49e6932d27d2536c31d863d294e59441e788e30ae615fccc698d694cf005430c8e05215e1b046438a67195227945e68c91075631b29f4c6572c2e17d29edc0d5079e61b243dc2f310f54f369b799d3043d38164fd95e92aea016c00f85ad002a1a649f4843305ba64ac36d863d1fc6592c149903f1c0a07b276dc69900b616b400f8edb03fe4f342048e049db7007ca4d93db2f5e3b6c1dc83b3037e4b829f4c9fb0b5a1a64af4957500b600549a893cd28e54d469b39350a7cf4cd414853d59dd217ca9e7c63b08a217d29e6c01f01c6113c4e64d6d820a35b242ad2ff01f2031c42a5339aa464ce29e2c563094a3ada9dfc5ad2b3e100cbb441179136045a8a6c6a12cc1043649585cc802b043400a86150c0e453200ac015277e4f14af4820703fe4e242d6869b021a1a84a81810932894f1608686150c0e4f148a653c9a4ca591a9e2c10d0c2a67c400a95e90b5a07c4086838b0d4259842e484150ae65ed29dfc615021a1864a8253b7821663fa9d6c6071ab94e8e06a937d81860b9a270c66f0cee19d474c8105028e03540e184e0827f0d2c09f8836a6b7031488553398442) (q (ReplayFast.packedGroup 6 0x16488043e3856665e41f1442d889a1912097c42d025e0d942bf8e890d5e163a744d16905f634b273ec2872f1d17dea3a93111ba510b6097836507ee0d94356867306420c8c02b8127020e554c31f95f906ca1ab433983212a22554c1918057024e00bcaec96390d5e60ac84c84bd046f08dc9348239085908de12782370bee486430d92089ce708dc90c4e358d862d9201cc039006e0022719ce3b1d3a186c7464e21ac5649ea216c42d1c413826719827b1c11202e9348e7308c638d204dc09b101539ce7198e7d0c3639ca73fc15d216642aa71ace7f1d12186c71a48c1918242aa859c47708ca42ca938c05900b60ca2934ce911c7e186c7505227abde57da40cc38d340a20628e4c6750ce2500a84fc0fb29053ab696292b10c36489a729c6c319bd320e9348c83090611d47294c839cbe11dc93746f39a3a34dc2c58d548d5f56040c583288c9f193c96c92530ca24b3a315d2751cbe4a0c2359278825f04bc2b18eb729ae0e4c8b486af0ce61a4cc3f83230c7e5604315968f213e057c730462b8c5649c4730462b8c565a2c31885651a4504be09790b5025e15fc6418ead071a1bcc9a791c926fa04ec97e534f829664e406180d70a26168a97ed34f25fa56043158f77023e28b29bec6c317611bce2bf8ce91a163b7c315807925fa052cb84993932aa644c37952fda1824d3ca4580829d5b320c097857f1d594a1eca28a3d0d36042284ac13b17353b7e674813b16f93ab630b92849cb7396c9354c83825e15fc5148d2f1a0e047caad87a70e0a3ab41c68c829d5b341c514811f1ff656047564c83975a04eca0c412f872657640978c832aa61ab431f962b0ce64a2c190818b2c72398411d91ea990704bc1c995d922d2554c356863f0ce60c84191818b00ae049c01784570856559c64186290c56349c09d8ba49b6f07d42804c83a13a42542319096971b047c391412fabb204bc65689e116ca320c63b953d0b163232097d5d9250e04bc503811f171a346c3098722971b57641c994148e471074b67957a825f57641c99169025e26ac09d9553145618fc50e8631213d04beaec9287072645a4aad87a30e4660ac1fb812f05663744ac0821f1cae36dcaa9863f1dbe175c03c8b8d174136de1c983f70586576428b91692e9201e46db8257027607c45cc931506e24df2943cce71a120e4c8b48b7b0276554c31f968b213d49eeb478caca4ef096c53e527188f611bc938985f24f5426606c939c825f60ac09783f69a5b0c84191805725f92e9e2f3835e973f4ec41c98b9f0ac61aca5cfc3932aae554c2be8ba726ba45a431f9099250e2e7c3168bab027634b25cfcb9f02763482427d27b23d61764945412fb1c20ca4097828d109d396e72d846524ed34a665386171ac12e9e1c9935d2a5245a45d398531a514a0693a9280a4d34a0c72c847d24d1480e9018328a85358a465454218f4e1c14a0cc07902f150561b8940d9b9e4df61fb83f1129a0acc9be540b8726554aa00c4f900f25002a04c11f233317ec2d39198a803106408f84892fe214b2774d4e31dd2386252aca55015e63ea9fdc123062d4fe6333852aa79b4d54b088119082a1fca9d6c5ab0c625f4a130c41b04c103fe2d580fe9857080caaf95a30642109421389cc8da730ac369539983f622e21bbc377271b15ccc2652f5980e1b0c60543778d920ddc9cc524b83ee5c621bbc37724950c3e18786650d4d3ab603c8e5a971b04ec6db437786ee54021c3c2952d5e0a5a1bbc6a107360e1c01d8b8d06ee4d3472f80792171373e35182fd262a63849c6975c971b1a841cd837700760e1c9428ead171a142ca07857727b24decc7b972d25ea373c8a781571cbd4e361039100971b080c5c64ead80760ddc36486850d4e1fdc3a0938d2b61294e17c8eac870f00ec52986c9070d4e4e9b881e52ca10e1e34286a1070e1a9c3fb879f1396307c40d8c3894a71b249c9868500760ddc35387f70f8a294caa35393a7261a14350839b00760ddc35387f70f8a551c0f88b8db1360c8498a82ff31f60144a254a55818a0b7c5c6829094a707d452a887d14a54e4e364803b0d0a5e0435387f70e821a841cd8129271a261c562811f1ffd4e364e28f2ea66b047418b53338ce60eea994c6c11831110e33983bb0886273298cc11f0242262297ad1692139463685f992932aa2af20f7c26903dd0636013818ca2a316b48a84e0d856238328b8c66f22e12fa634c918c906b2fa441a52df81ca4bd282fc68320bd0aa626882a8a1f703b496f41cf81da073a425c5b5109537b61b590fa83ab06fc0ea4407880e4c12107c08b041d05fe045817e9b2b2cec6f64a6f870229ba37dc6310df528f617d8a3c961b19d46ca413981ca04e22c8c2b116190a9e0d782a6855306bc2c8400b8552002a975d2eb33594b7e267994a839f06bc0e74b87970e6502963c6c125694a06937927908be4a0a901c059289545a6c94814906020c8a8afd2af2582119474f4f49a52e39b423292929b9b1b0475c4c1582a242fa064c0cb01911376017844f09b92af681a917702c63a6a3ecc3c7157d1b4e60a8c1a893f50f424f464f8da6193a352c3c7157900ee363803a800716b4bd184b9000613b42fa46a383fe3d421b6c7f11da25b0a03ec031081a1f6201dc6c1007628ac360803b002a2ebc360803b275a373436086a30d4a) (ReplayFast.packedGroup 6 0x16843b7487180762cf47c4480bb2f25d74b0990991f091dbe097881907e612049d28319040e07fc101910f07260e349b898d332f24cac5f097a30a2618fc80880c52c26063c017933128e257bcaf8880b1a52489a1a8c351167a4f721a8d41506a22d5c7c446a38d462d6a2cfc8710962219c0048fb10bb6028c633454d8ae215d44fe4481871a4e941f99371063e04bc40c8393085246340fd943d09fe50b42a6848101363a4c2a594148a9b0e4c40c83f3231a4e940fd943d09fe0e3418f812f26e250b421483190a5e03d43b7859f282a150c2a5854d290e457c33d8413113a226403c80e1035e39347148de31d220a7403190f28edf4e941c68393063e0fcc9b88819231a07eca1e942d09fe2af42b885750edd50f6a1e86daa31b4e9418f838d07e64dc41c988d9042246340c084ff282946361f993a511b20844b80838d26e20c7c18c8393231a50a699693db1fa146363e398572852635a7bacf75231a64cc23b8da6a85b541c2368c79023e278aa0ac46d113250b4a0a4b3d967a11b233fc67f08f711ec6e554298aea50a2a22c0d72e8e4262a1ec5110a1225bca17cb3b319550a62b8942d1b9627f28cbc1ff221f16b448150118c7e3884c4592571d4208cc90c4f898c12287a37dc4af0df511962588dcb08ca3b94004942903323e22481d197221e00ca47fc8ff12064042a16d42d02a2058c827823320a150b6a168f9d04663e62a16d90b02ae08cc7b454299f4611947d25415829e371aa06cd8f04523642a01ce930903120423d84731d2d120673d848125554e969d283f2a06361d481853a5871a3d44cd580a0a06315c453e4eaf8cea19dc33785af22a20c9c8188eae9eeb3a5c7ba9172a31b458cb018e7a89c316b42704e93a31a3a4c23a84771d353a4e749847d259d4e76c998dc696df4da403c92fd103e49a45b7537d831208b443350b1a17611dc8585369a37247e41168e6ca5fb371c1978e28a563388481d90c502a23a82825d04b02ea05846e35287b1de0d6271ece3d1c3536066c0842ea46f329c3608ca8a41b360466b51ff997e337c2c58cc49ce718fc04d8e2131163a84739928aa3ab4daca9083ee9bef4e9455148c19bee23040ac96071b7938d671a8b689c433884a14442f885e31b28d1ce251c3605846d85071a0e247940af9074a0e305d40ae907a9d93418c838827b1d9138ae941926f098a3d2a70fd0bb2162131476c47838f06387c2ea8e2a9e2b48148ff845f241938f68ef846b23c525ce45392368533026c3e3412f825e0a6471e804931b23d44ca186af2b02020c1b28393064e074c06182e10afe3adca44827107e620ac78a83bd130225c44bc897302ee1a14353952b157d38f614c8f51328604bc7078e3d05fa4c540e991a31d1202828d1c6db286e636271ec12f0532650c7a88e0f319a475414c8e3d3286468c09751d585324a1c2e851a39ea209c475b857f1e161f1a8c6d2ad2552120c73b4f0bb1fa184c0bb8be71a9e2a4c12d80791c753a2616c83ed04da0eca707d3c733560fca45dc8bb2ba2383c11991a29177475445d918a9c8301642f54e2fa6d2299214cc18b053110be3608c6a8533390474483930afe3adc14c83f3114e635a14cce8907263adc2bf8e41328a04bc1f682d91e16594414c801d00b6081c3e395f12ece50ec32b42999d120e4c75b857f1c82651414c85a33272635a14cce8907da04bc16c8f0b2ca20b7472082e105320a341c9857f1d6e0c6440c99451c5e10bc11e94bb0d3e19eca398e172be2635c0989137231a3a760bb89e29c5f19542fa8e2f27d250ec33785c900d13a267208e89107d3906097831f00ae0c74cc68e892bba0fc409382e12322009c6e78e410b1e15fc2d0955321324f92720c3f12fc60f4c2bf89610a1223842d1442f885e20d474e87c69c5f19548aa85f48f07175c3c14c7585460aac72046a3842e319a097c12f18ea1a8c3579581031656dc041838d07260c9c7a880e301ee15fc694822324a64704114921289d30f1427446a3825e4ac463a86a31c5e650c7a88d2921673a6c8e098fd047e4f1c92946a3825e31d4958997d1a523a6c859838d063e1a8c81a4d29807634a2958c57f072629742bf839325621ab4aec8673281a4642958c12f30fa08042bf839306e21ab4aa98673064610a4093802f0b42115c04d52098e6a01aa217d80b085d12de9b7937107dd04be25b8049025e1a8475b857f2b02062c040808303a63d4400c80c5018603dc13983dd10560a3c78a99889d3b4ab474d95f108ee08f496746a382a2463225bd2090d4604bc3508eb7007615fc25b99431d3a4a1ec8f9275b1ba0c9a74ed78d044663f225bd2090d4604bc3508eb7007615fc74d82031d3a171c25b934f217e647c93a461b8c364b6225bc12f0d4215fc75b803b071a49ec94382710c7e617c91592d91c42186c3f084b725953a769048207025e1a8475b803b0afe3a749a790b5255a3a6caf88477259e50ec017812731ad3a7609786a10afe3adc01d994505f6049c017810b29c23a72904c429241149eeca2877f22025b7a904c12f0d4215fc01d8eb7255a3a6c9049507269e57c423b90bf259e50ec017801d024e49d60a89034a41304bc350857f1d6e00ec1c690b39d12412c94250ab805e00740934e9d8c7e115c96c95f11c413a3636386c11541113617e81d32eba))) (q (ReplayFast.packedGroup 6 0x1ca409344cd80160fdc237c00b08dd121600583f089030bec8c8447985f617ac6968ba6853310a414c446f864208ac17f93c6885f113c07142ab85560a8c9164351b1164b62158d035182a3a6a0bbce8d26c501a678d89e080bb4b2c30d922a8017002c02e991f00d2045ea60820331b901a6034805d323e002c2b1835107da20641c9812f2ad2045c18c820703fe171c887894f300e4cc42d081b702ee064c2178b57056105deb1a817d02ee10be217938f13c510be9848eda82ef05dc158c6191f1105de30c8609152e334c67e8d3b014621b208bc05d323e49d4005405d8016017410185d080bb002c0348351103204bc02e8319040e07fc88781170a9251d4a3884552b22121208bc35107da002c02e81ff2a26594409788190632081c887838d26de0c7c7b280690726045c84f97730136622c0bb98070b5e12f41584177872604bc40c831903fe081c887988b063e18fc95841179eca172433a866f1c2e045ca4385a10136195cac582b102ee32bc4f18bcb332e2d9a158c42f08f223fc0b184cc822f045c2b0405d8ba2002e214806906a20fb41c9838d025e11bc005831f00ba0a1c41796510f8e026c2a581b79f0a38ea02ec00b063e0c64097806908de0e4c8a4805d013615242a0854b129e078c0db84ff167906de2db947b0cad01761a8838d07da0e4c3e390b52ca20b64a53400b825e0d441f6806908de0e4c1c682b105ba0b6c41784810136152c44e800b16663dd2005c46f071a0e4c1a883ed05620b7416d882f0902026c0058069025e152c44e82d50a8215240028f75013623ac2a5921f113a152413a831b28ea56449b48889036e0ab403c8e131bfa3a5c6c38e7b1d22011c07690ee80170e341a882b105aa04bc034846f07260fb416e82db105e120404d85410a920014228800b16660c9c3229192801704bc04d854b0a8a0fb440c844f072620bc1c682d50a821524002889d26464da402e85d3013614bc18d947b1112136403c8e291bfa3a5c076800a89031f1ca8381d32ca258d46358b6716660794a438e1f110e4da40ab92fc856304bc1a8806908de0e4c24084ff216a026c2a5889d05625dcc22a802f003a049c7ba42b186a23d942378393025e120485a809b1032113c158805d864e01744e642b188de0e341c98351025e0fb40348481216a026c2a4854105623d949918f510a9613fc18d947b2a262dba158c2b100091206097835100d211bc1c682d90902026c2a485410a961514002854d11d245d22a6c35107da206409793cf11c607247a88feb228e044c193448186a20e4c1c687c705fa3d4474444799c52207c351446f8b4201a2157c65522e901a61a883ed10320e4c1c6812f00d20abc237847906320c7c146936f040e07fc101910f0a9a1f8437d988b2f1e0ecc2cf8abd0b46251c24046fb86a2206409782e10cff168c2cb88e08b3f521c44d85588a9b100c9f78455090b195cbb9447980d20e3423c812e88df0abc034835107da20641c9838d025e14bc7f1847906320c7c9b7820703fe080c2e3910f213e4bcc32a859d0a1220942ac88e32a26521c0d3846f090a12040bb8edb13c5120624092371c5e1bec2cf90bc890b2af44158e9c88df12142a68dcb08de12c2242c82b1bbe4af424281771f11121602f9111245645dc94d92cb054a039c87944798b9657a475742af80d20d4440c8393071a04bc1578319063e081c0ff910f08f234a42d185970b2a238c2af988b1c422af481d816b1d4111e60978819071a01a4157831903fe081c887820306a2427ca4685c90a124d1c2d784552d3d0abe2e6978d1d5d01a6214835100d20fb41c9838d025e0abc69487c72ca258d414388d908f10abe1a8838d00d24dbc1f68393025e03ec24287c72ca258d414382af016a521c47291490caa4394a388558890b01a41a880fb063e04bc1c6936f051a0fb440c839310e2138c28988e305ba0b6432a8597229251c425e90e5294e521c33f880b0a9a12146e5467f901619fc2a6480b80f2377a034c35107260e340978069064e074c33982ff0776383c21487c71a5203ec271851305ba63d4a9d8f0b022642c2034c42906a20fb41c9838d025e01a469487c72c6a041c23cc5a30b2e063a034c31b06a20fb41c9838d025e50dc07d915f09c6144c16e86551ea201a470784bd1d12544c3e38f0b2062202c24284791c1235f28afc8710f8e5944b1a82af290e23942ac4edb98d631e476d8a64a1bf165c2ca88e2a163153484cd37d1b951bee6508b67195e323c34782170df538ce0cc80a49bbf38cc6ef5011ab9e08b4ae64f85a1be058ccc24e3ba73a369a6efcda31bbe389471d8d83333239a2749c7e1286a34a6a018e93090a11e423f8e7490e357c4af795ff244d202e03c85710aea49a4681476f9bb6055447f448198c215cc6354351a74a04bc18c881907260e341f993710902081c0ff8203221e1dbc32f8351290e0844bae802f2662404484c845501350d469d28481040604bc1c98319063e0fcc1c69371040e02cc40c81ff221e1dbc32f901110160d442a4947310e22cf67ba889da162371a1a8c12f274a0c642408203040e02cc40c81ff221e1dbc1c9831f07e60e349b8865f202203f4995809b2662511459d819306a1202e2d192e90fc11dbe1f993a50902080c0978319071a081c40c81ff221e4cacc69880b290e) (q (ReplayFast.packedGroup 6 0x11be193869f08de16da2a4d0cb14fd11bec54800b1ea224ac2e843ab801632d45cf868d0a9211bc1d550558ada34c24f5c2c92435216668e8d371a9e433c66641e990b207a2408c81113d541465e884af17c515262a48d029d3b02cc05880191d393b169bc94130525316e65b8edf1bb517967628ccc8257291c543812b14e50b5e2f28c5b0bca0b5a805cccd1a6e12bc6a74f479e8e551a7f1d75d1c5e4b827dad37901ea026a7aac419086e3d527c4c2fd077222a47e84f85982e315c2578c409ac318346b04f75895e340a2f0c68f042e18042f090ca9e9f1cb446483269e931d343e286be8fa312bc3e842d7859a296215cc0c505ae0ae49f347af8f5e33a2680c7b525c927c668089f10a3627ca792ccf514322e6ca9e8d1c9d930b7475ed40f00151f46ab787d11d55152667e8d070c52152270fc2232c7266fa689d7092959340628c851714011a366808b8b0d1a2e8a680c68f0d2234922c3c3650b0d33e654380a3197d33b60ff9356996b0e2c2c34a5397d62d043038bde9447484c8e098fd04524ed49294855809621524f5d12120de055c70947af883e32fa303c13b042e3b22237c46f14462602237c46f152e29345438a8d14e616ac75e446fae860b344f5825b0c0e1e8caad846f1716344c3d746078e6a1f74140977b0c0d288e50989ed141226f450f89ad144a6064257868d0f5d27ae5f58b4117c62f445f78217095e028c8e98f651e4526ee05182171e4915262a48d028feb096c8e647af8b56422a3ccc11f1c3d181e0518cd28b0f161c3638cf88b0f00ec30386a70fee1fd43cf87af0e961b1c2c387991376206c51184af13d526ee68084af1969008e10b813b0045161e30387990b0e339c40d8a068b0f146c4dd8587030626ac5298a1c8f3334446768799142116de8558dd10b6d3cdeba1852a959f61ec5674977883e0cb2373c89b0dcd251e4bb8d54890b121466d454999fa16ac2a442e7928e0b9a71dcdd11c753c2e53e8cb7014627f2772cee533420022776c23d10e13b167628dda9db7107cbdf4ec5a12a34721d5cd6119b62eb46978a9f1452350c1d58bf29d7b18a48734eaf8a32387a74ec0c307b915365999437018e15326f5d90b1f3a37ac0a890509d13097c7da4e7f8812582a739c4a31d7a12922dbc5b72d1139ae94383b497af1a1443e49bb97ae26ec2934e658e1a434271dd75d088238be06a826d115138b66538c6b095e323a59fc3c107862cfa70fc41f2d4e16f2704d48729a2070c1da4ddf9e6638b4a684abf97ce2e6c55f8d1c9b9f529c6be4d819b0205c40ad8db89b0337bc0af9054877719cc22583ba9afb0ecc45483e0903f23fc40f81511bb533e679b9878982b4034854814f22b52ee68008e6302c6454a4ddc9bb023e2f5a5dbcd3302762ec25dad515047a195a5a3cb471e9105a60b48d9902de3e820b4c16902ca37ba5d3cd7b06492dbe27893e496af1bc497c9164919b275446689da968f2d1c731847125192d1e23e84631cc905860b98160967b42ac75a4153a18e054c0b281591ee1054e7d0815320a905860b090549673402c8ac81631cd52cd659a83c707862ed259acb3507822d1a59bc5191a050b9e173914f02b642724a3c2e702c205cc83048eba44a46bc13d8f4e91d310a443848e581b25ad2417cd0324ee2f62239c4732d1633e2412c82f104a4a3423a9294905f4a5c4179298915f3d4c94c84c52525218606280c70c8d1a8e43088af078e2ce45dc44739a1259e4682446798a21b146af44618d4610fe360983487cf0f9cbad84612556119c95343e787ce10fc954846925491186239846125712296cfc82909137226c4528cf491c71b146aa48cbadae1b1452c80a3182d21ae4358bb707820f0c59b48c199361b1460048a588321074666489b8836107465b46fb9092096c45141758df605d446542e7a17e0b9c942488782b6424a417c45f252520962348463251d202e36586c519591f865d6813b1a5d1ca69488e6908fa4a6a37dd0a51cd2057492f417582c205d46dc409d813a1bec0b781591b711bee82a815d1bdd1a8e85b8cae8c37521c9b683b48b3f27f45ec8a7d196e33bc76f80a303063b122a6c45b094115264fe8cef17b232dc8738ce888df4bac23744e99a66342ca9e8a2c89b314646b444cd803e6274c5288a4890b107c6834481a2e2240a237cd3b26aa33f21f1c4e91cbe453c0ab909c863b0f3cb1a42e782b245da005c00b0d5e062cac08083071a074c06280c301ee445a14cceed051d04be2a8835e8017002c1fb8299001604bc1f883d30d3a0bec3bf9945328628f42f58d2d004e0d7ca9085ad22e212042ca8db48533002c1fb829905ce11bc103812f00160b7430583f1063a465c1f18dcf12990f8e0058323040e04bc16e8127005e647c1f18f652a9a035c2cb84bd08aa15642d08d81250239fc460431d80160b741f1831d107d0f8e6968ef106020512173c29905ba11bc00583f123220bf418e894d1de220fa14cc00b07ee002c097954d099a0b9c10184ff04020a1c21483f1090a63841f187c705323a4c641854b09d1121618e800b07e210a4097954d09fe049c696810707720f8c3e3889d078a320a173c00b07ee136400583230602121415982e70186051441f44d9899a4dbc305800b025e0c7402b9773090a0acc17380fb2322465cc8f954d1ce6) (ReplayFast.packedGroup 6 0x1d436399f10d8e410401d8685263e1d2440090e08fd3048cbfd931e8fb3085c0f980a31e0d1ebeb9b897a8e1b03dc14b45e5873256922e7cae30e8916de1ba8aa88b3f07cc789453f95d213e457a44ef9e5e0c44b4b8b7a87070e0cc35417f933a575c4ff40a981ca02a203ad8dd0b6e57a403a83210e1a557c19385e502fe14fc350859f0ac6173c78085cb0032041433788a506c6099c1eb92a30f5e031c91984ef0b451ebe5e789070cb9173e2b195e9064214fc193991f1d6e173c34e915106861ada2cfc5d100ea1c341938059114a099c190955f0b6e17940bf991f22026214acd83d72546049c082859f0cea1054af4811906ca00ec350940f2dd20b7c48c88e109e252fc7b186a70fee1e7c29693a88e1b01d42db832724aa374413998fa8bcb002cc6c8aff166509ce4528b33018a09ca2dbc6c10b6e01d42f285cf0b5a5404ca1844d2efa568c1b2803b0d4e1fdc3cf93cd28211ade84883b48bcb1794348c6c10b6d1a36c8a935b04e5179620a80752abe54040058427084a22e408c8c2b06ca650ccde977d00761a9c3fb879f0d8214b422645b78ae611322cfc059220263ac72045878aea15cc63b45678016540a1d5c5071ccd01d61d580748a7f548cbcd40758ba255a403a99430076621413886c10d924b1c5e28f348a771b0425044f3ae5a196a274c0b10e1a2312250c5750ae631ea03ac07507570eac2e8444d8d8e34221d5cf51089905fe98a86a1073501d603a86a100e101d6305837680e30e2c038807506ee002c360803b02fe0eac53a8cb903ea15dc2b991c087570ddc01d817f00161b041d589af16fe033e06785730cc221f21d5c5771ea21b0434281db0a160eac34c844b077661245138f4e87571a1411183ab075e10042b989fe8803169c20080cf14fd100610b85a703ea028c2f096431e0e10d4037956909410eae43e86a725ce15220edc6c12cc215cc29d417f8d8204ae5ce8a1b19ee03fe3428f190d4e1fdc3cf881b1a7101d61bb803b0d8e1b04038800b00ea2dd44d78a4916fe2ebca07857701463d942b98f5c80eb002caf4803b0d8e1b0403a80ff19ba335453a9885042e09c466c99cd0fe903fe03895e900163d4411180ff338204ac2e585d11256041484d93e50aee2f82095c6c70d8259846ae8aa1145615dc2b989ba81ff0b8c1934075937e2f4c5278bf517da028ca0782170b223d94794407181fe0bbc17f8301075601c403a814902fe0d94901812b06e62e2c4d68a4716e62df479e81f5083e0564835417f82fe076c0a4982d080213a427989ad148e2dcc8e381f5023e436c5d444f389e6282465f8a870f5e07d4051811f1e6e1e8c3ce87c90e6a1d2c2e28285046a0cca279c4f30f3a556c4bb89ec89e71d2caa144e993fa32dc53e8edf0fb207d4051874d20d23b1c39899ab27220a1483182331b5d100667a8d1d14322afc7c0955a83b760b435d83c71e4a2e2c5b98b7d238e145c20f87e90b522ea20bfcb4117ce2f645ef8a4d17a207d420f8149173e04ecab4906a82570dcc5cd40d1996e028c53e4075875603fc18082ff0cee04ac1ed839b312224fc171857f1d6e497a038c3ab145a337c55180a317ee03fc1778d331a16145c5d8869112ce28b45db837309d2047caad85690f3a1e9c3a587a90daa1c1438a80d1066e14fc20081790346076c26d807100ea05fa1d5c0ff07560e2c18081490d8213cc21e8eb90c22121467599c10acd121635387f70f3e12122b3cceb272206da29dc6c71a1221f420844f38d8233dc68f8a1b0a2e047c2db448590fa27bcaad8cc088df08ac9938230875703fc1bb867706020bfc095c10d001503fe23780ff003202cc1938119020a159c00583210756506c5cf868d090a161c09543ab86ca002c0828107003202cc017802d04e20eacaf485cb15fe161c11185a50a76174420a85e5305a5d042cf87e90a165ba49f284f30d6e37dc52982f9171620462c58b928d6f1adc3f0c8d3048e08bc71346b790223a7c0ab90c2875757a41d545e5945a337c5518bb73162028c76543ab823200bc016822309760eaa2b3c32731220e6c1ed8105127e424c5db80190166232c7a040ff88de0064059802f064e046408298a900160c841b280ff283632d42b38587a7824c749da80c5222d152667f854919ed03feaf4803b06ca002c08c843d0b0e2bfc2e884150a761a9c3fb87fd0f3e1f54296803b0d8233fc5bf8d0501fe5ba229dc5630a164e12237c46f064e2234ce081190292049c02580592bd22e7c3468ed900161214095ce73264610d43f08c5b0bca04ac65f8a87306634aa095d82d0a2e149c3d1879d0fba1ea429d853f0d6e6184bef850b04b604aa2f2c50b0bc9316e2858c5a8fc3158c28584a8890b1b0c6a88a9f0fc212140fa906a8fb333a43ec8b7c9db30f6c1cd893f31225cd492c909332e6107c76f488d864e11bcce081190292049c02580593152002c190878506ca32d42b3ce73086a1b0421e8eb919d6159c5ba888d1739159e76c86110ace21f46604ed9a80a347a675c9ff197233ac5bf8cf714fe028c09d86111db132d6360843d1d725984363841127a62236308887c8d1b28b466f8aa3176e1a344464b9f968226f45f38bdf149a2f4409d81f5111b028c763468d9aaa07d455145b78d8200ec21e8eb90d4e1fdc3cf852717b633dc682888d16fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc0f888cb118a34144ff954701461f3439c828304b2096c7c48bda8adf177c1c1800b019e256436081f11756551c3e68739135e236452480a30506096412d8b4305fa4f6cba3438380760e0c2db856f0706033c0f8860f05e21b04ab18cd88c1f1b045ba456f87061b0457a438380760ddc36083830d8215bc06781f10c1e2dfcce38d048adf1b04067820b0d42599cb1d8b0510fa2564574856f1609033e4dd817f019e4c1a139c273070d294e2c58912819f0e2c0674a4f883e14aa067c0cf1376289e3649328819f1a84513801513765a0406793a8944f26ec1bb45b7870216da4dfc41b18e526ee1c5807086f704841bd45e18b4e17824d4c6011569260e00d939892f70da4925497785f64cca308c1c30c2125c6297905e92df0c1c9594967817e3b4a469c0c327cd1ebe7e88190836b06d487942ad855a2caa331c0ed1bc104ced0281328c2b0b744b74611a4625c22242c6c1112901c601d80710d82121430889ef1972336409185a914dd18460fb830d0c1e34142d4889514dd183e186841f0b8a1f343a4896680e31b04242830d00e205fc35086150c1d1216331800b0d8201c40bf87af12b2184424247af80e2198c3d78ec93286076e35086c730ce076a3d7c6c102fe183c3318ec900e1198e03886a12cce185616e98d92bba52b49bc839906820282095c3ad12d101c603899430c2a1b043318015025632e44f785730f5d04ae00a8f9111a6259c3a287c90255259e44a831682575564aa4812a91a729fc4c1841f024657ea331c015160a28e457a841f2ab21f2c3d28573083e198c43e47518aea4c8230ac17f00e2650c3608a1b1642005467b8f190f5d01c601d8070890b18546a9440183ee28d21d7d5252bc904ae20f8d0480e305fc36083af0d421004005860b00e21d440e999c10256232c0fa88d316ea32e42b98685090a61440ed48d3a376107c4ff80a31e2d232e5248a7514fe23162b98bd688031b040bf86a1073204a420091f7112a3ee245cc41f083631ea400c41f0b89164e2c984388a9326740518af488032c8454a8a1b25a204740f98fb933823c321d7c17f210e152436088010c16002c35080711ea24c540e98223075e142c2868505263a02849d18d94875f088c1d7817f1e32158c2b989ff197210045bf460f8d8e354a2a4c8010016182c360817f2efa1a9c3fb87c50a921e7c35080711ea2074c11181190c1e22e42bb8a229173121468f480182fe20040bf90870d4205fc1cc8129117259148d68fff23d228bc10b889e9173673411848b18ade5982446cb27014120063638e810d822a845978d531aba3b0484447f5904e07d448a475182fe1a8403882fd03a642ac7a746b7b04658c215bc1411d31039607282b68d23054482c44ef873a4a12139c05104e505fe03a817f153213ba2f2c6c1185113be277817f271913be01d807502fe1a84b5893a90f5e5a0216cc0d90ea109ee10d836284df19d486b417f83da05fc34885630fe905fe0bf807510020b7416c417f900207b427780751eca09bc094827b07960f4c35b95e90ba2621420a849b27061b040c8817e84f71adc0f6826f0aee20047b284ef2bd2172c2e898850cee19bc20a849b27060d8c1ad98ef06ca1792137c8011eca07b4277807500762234458826f04f522c6a6a96df2a2600b49d1818e911b172cb74933b04f520060f6940f0d6f01d416cc03b05b107b629d95e903d90b661c587d884e30c0c1e594d5266e39aa0f6c27109de0b6416a8801052a22c42e581ed0cee19bc1e586b684f704a491591c11eba40d413d891485b30b642e845e580ea04a445c42d98bca0b64138888d04de01d47b2803b0d42599c746838128810b66998978300ea3aa4446827105c20b640428221082a3d940c986c102ff0e2c0bf45e5a6625e0c03a8ea9082a2234138803b0d420d94c7885e51eca0b640c9822111731b040bfc075007605fa446c27109de5354a8997830b621732138d5e904e12006c6885d08d1b0f2cc6542718ba25e0c277868d100255a4bc184ef0076223413882771d191a36148868d111b0f2c1f94801af0639940429383014105fe40086810d4e1fdc3cf817e9003227c67f8801164905fe84c817e8fb31a842f2c6c72cce59843af88008bbf1b1c74044ef8716177c27786c116fd13be1bb84ef0fb263649bc82dd2bd2621411180750bc91f6627795e9310a088c2ef888d0d8213a465c89ff14fe1f6467f488d80ea177cb7145e58d421792332c21719fd177e332856f0ac6177c27783770d821fd45b4466589de57a4c42822306ee01d435088b90cc91ebe09188008ccb1ebc2ef95e90076199420a85d0900355dcb4d86a68ccb20043fb86a70cca1a0477d89a890031d043cf8f2d0a4a60544b847af8bbe01d43608aba8bbf1ebc277888d00ea57a44ca82170d0a0ddc01d899710021a9c3fe87d50bbe2672446c07506ee13bc3d798852bd2088c350888d11730b74c6c93790bc9223635084e90d822bd451c8b250146085c1cc8f1c900301d42b1856f0fea67d23d7c4ef06ee01d401d85730f5e1b0434286a70fee1d0498f879f13ca27bc20c817e8f5f00ec34286a70fee1d0498f879f0a16174436d84152c221eba3fad5e90a162bfc9ec96e90c92142c9c044ef80ea00ec36387f516f62adc4d5812330ce432435387f70e821e7c27747f5a29a) (ReplayFast.packedGroup 6 0x9ba036c16d328a002c3bf994300420bec1b289bb043a01b43b28ced15fe28fc891896e80db00841b2816d328a1a6c03684e10bd501b61c5824506ca0084aa98ed480430e2c1a8816d0042141c0f8835502322eac1b28325089e13cc5f0806d070a3392036d741196a316c29387a3070a1cd403689ce89e73414227c35106aa05b42838021040e0d9467691d5020a67cc1f18239049e379c0ac8db086a30d940b68021064a141cb808bab00160d4400a856709e61b043648431089d13ceb80985f0d821b24279435182da141c5d58355001642ac75b857f0316115c1c2835118a2647461a450782da0d94a3544f38a0e314a227cc2918a630dc4e88c0b2eb23d5460c4431847a1164a8a84f286ab33540b6435187163022192c20328d500860b68021048a0d9411b826f87160e1462542378d2e0c92010c16d328a002c3bf994305f609141b2802123aa0fc4cf9861107a20f4c1e588d12322374485584312bba128c31f98cb32a6116c06396db22760d9411b920c82df19bc137416d831205bc0b6802106ca57745eb416d848a0d941a8954d0cfe05bc0b695e9040a0df4aee84330b5a2a6428e844f207e1f0410e83551c0255c21aac3652a9a0df42cd83f1168652fa1a8c24506ca211433f816d0d3605bc2d685c9277e57a4102837d28e60d341f8416d82de0d945b7816d2a9a0df421987fd0e7a166415b80330b921474201869d07e20d542b0859b0ab905b60b78b6f06ca4d34243884506fa577439e8eb70afe05b44388b2b0c7e0d420b6d34d319e52ec2e3812906ca21142bf837d07e20d540b64b6f848a4354aec867e9683109c21286f912551d9e77284b108be1d9c86c87671dd63e3a595c38b1ddd2a664b28f30856f19d42d782b692c3121458147fda3aa4ce239ec433040a17442e5933900aa19bc3fe8386856f1a744b282b700651be60a085991242088233fc38b1531166634e8b2a8a0f1b2485c92b5186e10dc7ab416f871605bc0c44251a6f65cb42cc418986ca21141be416f82de35740c482510aee19fc28585068cff1fc410d844b30065afc8a1892a84a305bcc748d5c831305bc34d8d5d06ca57a45349575293637e4c62892a82df05bc0c482510aee142c57f867e84a30d940c4913f2bb2094406180c712c109460948365010620fc0ca80b10df20dfc03c8dcb133506261b281292bb22c0c89f8b4082df576460683651aba2c0c0948d95227e0fdc1708f6502de142cb74859116de48cc6d783f107a606440c4849b33e617420c4c73d06ca20fc12881470b16526c0c48b169b5f23dcc4688e082df3adc2bf80831f5605bc6d14d95981a1b0c5e24d5d9aba091486a4d5d848a576454c4b41a39635740048e9d1dde18fcc1d8b411f2935769b180a31aa7394c66d4b4183062d02661ceef0c7e40da606c37f166129a634d95752bd24efc02d8a6883132a340c48a1290f729f4543898110f629325f6d34526a92b8e1bf8af295330dfc58f44879652617c2e4418983e60622128cae31f59091612285b9090e00a400b836507162eaca358251041929269d4939b15325b2a243cbed090e09141b28a49090351ac100935f03f6330c17d8d2d2e2a1a6c23c84810b363b0a5f6c48717560e2c5f68a49181a0e2c5d58cb506ca091417d869b26be42aca35820103e226ec1ab81190b7211e44648c5b278a436a5f6c4870d36091417d85b906ca650c3bf800b328a67cc4dd821d1a5a4b8c1e988d121561a6c23c88c9094517ae3bf85eb3289121e1b2824517da0bec2dc84872321336634e82fb328647549244cb5870a309a5f6ccb517560e2c66c8bed17560e2c08c9741181a316c6b493a89493091417d85b9149134165d5950299d7012c1154cd9848a335617d8365064532d61b2824505f6650c1f8861133e6002c5d5838b0b7246444ac99930c7e3bbc750815d2189316e1c28c1697db18045f64c0d870a315a5f6c38518a12f861c28a58958318fc56049bb8d3626ea560ceef24ad1d96aee99508e670dfc43945018d725f7a125ca250246340a122cbab07160d941be8be106fe1404aee8245049628dc138899715825704399876533d653e2280cbab06fa2f841b295dd17560dfc1be8365227e0e2c5d58a3703ea0df41b28ac1132e14041fb4be197562f5e1bf966697a7384c41691a4978b0dfc59646f986fe2b9a192c2fb064a4d7c37c81fb28d52e7eb9195de946b0b3c1648a34880307d4200432585f62e7c19288d931864daca03835d01aa051a5d5c6972e052e7e6e886f98df262fc89998c28df30d741ad86f91075097e004825f04fa3f725a1c54306a909c6b89869d04e12d065fb86c317e52cae18392d695c705bc0b28da4957f0a4c14b81df0d192aee0908722956b10745754aa18f8a5f1a54cd7f3149d29fecec8c3494eb337c20f8d0a94df22e4bf249bf8b7232cc20f89be8a030b0c2804a4986ca46424ddd715020a630a465c8950d861d7a243c69d05f60c840fd935f215634b4243936b06bd09861308bf8918b107420d8c0c90fb035406b86488ffb0f2cb244739892e4a12033c0670b1d183e01896aa8bbf082c03845b79e52176c7ab456facc215cc3ec41db8b72076a1c1c7130345076e01d838b03b6033c0f886c116ea1a1466c95470f921ff435385731971076e1bb803b07160e0c2b78ec903b515be06783830d82)) (q (ReplayFast.packedGroup 6 0x168459e90ab1ea2560427980a11da21972279c56300164f1c2f5976904ea0b7c33a91750b362ccca3d84f30a3a27944d189d713a6276436c89de89e713cc42d906122c645cc8b388511e0914760e68b4518162ff45fc8bff0db23012270c5a1167a158c0c090ab1ea21a4c9e39769001621bc1ed8f5127b209cc2278ebf27ae294447586c50e79136e005839b2856008a218cddf0b450f6606c93f4815b002c034c80b25e9008e01180170102009c0a4801f002e049c0db4023815a0c64005839b08621aa4569818b09b610a433f84db00d202b4218800b07361aa41ec8973063e0c64005851d0852062c2d0963900161384011451da0925b6c0628d7c89c35f3c06c80c709da35f403d865c886302b41ec8973063e062c00584e087b302b418f831900d2136c005839b07b21aa4a7b8ad30316002c218818b2c72002c43783db0a3a45d42d08181051a1a8c77181151286562ca4380228d4723345dc451d80160f6c437818b2c72052428e970117721204466937b07ba3b8a28ec149031658e40fd82010b4200cc0c0958d051a008a1ecc4db085202b418f818b0016136c28e886f07b60f64a43814b01865b6c3518ee310ed0f6643783db07b11a8e9488f03119910c61ed8b47111621ac351895f086e10742ff92a6815b02b40348431010603e4adb98f10ece0f9a218c6bd015a01a426d87c1001610a42d0843101351f0605684db04c223a235ec0ad00d21e1c03484db085214742d08bb501350986a6c823d0b4502b603480ad04c2074c193878700160c040a482ef09b60f6c43786bd07b11e1e9bc808305be0a5a35ec86f0ac6113c3628c9b195231ec6518c870e7a16a4bd6444f968a2ecc5fd89c10dfe2ffa1ecc44f31290986855930500160e6c22b8f510446560418d84db07b21e1c13083bd10de58d46ef844110fa222435e990d0fc20f0c8eb8b6287b31aa4a3c4261801656047a882233252136c13088e5317a22241ec8787993661fc651860121650986ac08d81202239a2056c0ad04c1113e8c0816b02aa36e21ecc6c53219098603483d904c21d9c1938f5103ce13a42274767905a020ca408f3a889f0c040a481d3001602849bd98f52912113a130c00b0736136c034831b04c11cf664d88b918d9098652884e91ba2088c0059581014217ac43783db31ea23ac46687c1039a098460045ebaa2615866be82b32ca10f662f5800b325256047a88223063602849bd86b7088251b4a68886f1b021e1a158c2b102aa05ac6e3419183ca5914147406980d202b626d842880d3136c005839b0e7a1aa40348e4b03160c6456980ad01360644cbc814a8323062c2b081b6815b0c640c58e4b00160e6c35480ad12e6521cc9c81490296229c4378019018602bc7718b3913b227942c589d6815b062cb1c800b07b21d9c1ed8481051a02b42d081910046035cbe747678016062cb1c8481050e0ecc1598d7c87b3062cb1c82e5090101a639e800b0ffa074c034948132aa4de404195b701020314061801907b20f7405688250ece267a2b0c6170c12184c6a440ad90de3b8c4f08f1b182901a639e87fd03a6002c1cd86a900d22264056995d03ce2b4c2b0489983a6002c1938679060205242b0845908ae0364063801d05d602bc14c456187b62d1c0db8609111502b600582e5014101a60e9800b10de0f6c2b0995d044a088c06280d5003600b401883dd130602b40db8ee300d11ff6005839b0d520c6cac08dd115a6088c33f85608f83216c8ad473d8e7a17ac0c5800b269e1382386d3790e1a020a2f5c00b0bd60e6a3c3c00b0a3a1e1a39ec31f2b0242ac22b88710e791e1e1ed886f253646d41238e688e7b374411195810ac318fc710888889e7447c6fd824722f5136e2b084db09e6647c08b800b0df51cce1ed9099133e01e43c381b68bd7610c193456189b6647c08b84db09e6002c1cd86a90ac2081c18c94728ac3002c17298f12f06088c05044f389e6136cc78800b2662052427045079c5e063cbae44f3b23e136e28384f300160e6c2b086a909b61fcc18c85eb0df7168432b98e70cbd17ae56985eb0cff168404d4607933e2d1a2f5c5a11c4218fc00584f305ca1fccb1c85eb07b621bc95091fb046a490a2f5c4f30fe65c040ff9639001638246e780d90bd616bc25e80228bd73f8c4a1456180160e6ca6485c88a3b3bb46944507863e1742279d4c10406248a270d8d7310224e443b81cd11a9136eac0818b31e21fca240cdeb036e11b444c824d046a053c6d84023903e2d6c4e98c6118ce008c631444fa132268c4ee89d70c0e25d2203c45908ae031ccd14355a03a396a1a8c05f00ca3952137c019060e510a092d6ad024a259489940e781ce38ca122d987239506268ef84db23cd05b63af88950c5a227a036d8f7012a230c4b688a3109201b41e089ea80db1bec4aa4021804205b4036818882db009c1b28a3c80db00840138365147a0084aec838b0e650086036802102da0d9412285ad195651aa122c24506aa0d44137435580da008434e816d32861dfc005844b06aa50c4ca895f486ab05b4036802106ca1202036c36502da01b4010946b064b4d7c02b832486a30d94010869d0d590c960ff82b7195501b603680210d3a09141b286ad04dd01b6010816d06ca3362010c02100da05b417d957506ca5384203832280db09140b6806d2fc6) (q (ReplayFast.packedGroup 6 0x504c97f8327003205943b6831b28ba25dc1dd814d0b45059602582d307324ed41cd941301ee4bfc027959d001665a40a7817302ca46bc21dc22f23d9059602582d307360e6400593b52b3a504ca408327092a038c07b92ff009e1fcccb4814f02e64de40b291b1045e47ba0b9d0a90aee0c6a0b2c3fb02ca17648c28f1f32d647ca0b2c16503b616ec787819d143d05966a686c11a95012e169843b004205cc0b285cd07ea03dc97f804b096a40222e6c0210716624225ac4b5092a4dd4a40937902a6400400490072006521c18d8ee30a5e50fca4b8ee6896b560404180810ffa054a21dd3791e82038425a948126ea497492c8043098a10ec0a98ff12c121b8c37487730ed61e6c2e680830102062c06180f7003263b447445cd88ba1254931925b07f617ea21dd48124ba4de47a0937524b21314ac0804b08ba125497f926324b6031407b84cf07f648bc32984db0f2a1dcc3b5843b12fa174ccd79407235112d69bc925f02ce056c7f890932b024f04082871b25861f4c34e80c5018e03dc07c922f24ba173425a9263046a476c1ab8887a8d663fa2e6c45d08961554a8b9263001e22e2169c2d30b9a235406188bb110e497c0b38ff12b02555c96148bb85a6173446a80f924ba4de445d80f731da3d048d4937524b2521426286e30ed623acac0849524c6496c1fd897c91d70b4c0a98845103d23a60a395950a5e493c92d48d585a64de42e68f41117646a404192ff009e012c92c8ff102ce497ca40849524ba498c92d83fb32d51736169802102e605942e692ff0096054c40f90088b9b008416980c30b9a207c0a9857d2b0122ee16992fb031522e69178f4123b64984329808911d1221e2e6888724bd1736010815902e60594852871b201112d692f8f4124ba4964a59925a85a712d42e682d2904b4a6cc01816702b6403496190a88b9b609c0c542d3a6f20b4c45c948126ea173441288bb105a5604040801911aa46cc787919d235e2264044865308ea0d1c9f19185236e23a6031829d0cc523562dd8241247122eec1384b4904b12d4c1385cd071e12d416988b926ea5e34a40882d0102006404180c32b020ce40a395b7113220946388adf048204847f445cd896a0b4c45c881f11762264c1380830102031400d821f045e1732461d0a1029e400245dcdc3096922e6a1584b489c346d4270815b068e41a2459d1f502ce3f3a169c4b50ba64de47a991b91166490413e822923f21d9c1699297092a56dcac0854b18291d9e94d876702b60d1c85442d3a6f23d4ca40937525320b4c94948b3896a03dcc1380828bf702f421185fb09b517367e7814f20ed12d625a9413009a062c97f857d01f2168c1f9957f283a1db4a129938896b4de445986a929024dd42be85792b02020c0408407018a030c00d8019104a08840a38c1511720d8c33b8303096a173477189db0c02277245cc08300464f0c1ca48b38d560ce434b831b0eda4c749e080c701f238da451d1b502ce3eea44ccfbb029e41a243bd1b3232a46c47879069235e23bc832813889c313848da4851a536059c806481f863615ec04180810ffb030c00c81448f831f0445990088f83059c0b88d988edb1db40a7815b20111db67b8816721491d9e94d817102ce056c736900d32ca42a23b0d135046a44a2182ca7903e62bea0f7c305043607ba39ec9ad143e282410b813b20f91cceb6b80a32d951af671884a28d471b0464c4607ab2251c432b45f59d566724797451d898a4bdc05e44e182b6059c0b890691f76659470344db88be1db2227c08d2aa90c6e0a4814b003224da15fc4091e9d02c606a80b0855f635c49c81331f06059c6d641339272660c6c641139b0242b2058c0c305d5009601288ba80fb01f48dc9241047e39b203ec4e11c8a091c8ce402380160e6c01180b100fa16b4089407d86321a4c4a1807d2392592c06c8dd2822702c418c800b0736008c34994f709b602c418c818b00160e6c18d80230d26044c6e994752ece036406b964b029645d41ec84808227008c005839b0d260c6c26d80b1063204cc8e4818b022625cc9c985f532266014b28976f050e1202089c113015904ce00582af272617d431d863d1b9e04cc0c042af83e2002c15781138316002c0898fb508ca521c35e42af8ac621bc22786c5193632a463d873d2fde3242089c3db0c0d02c618d8023016256dc07183268163002c1cd80230636136c15f84290636147418084db0046002c1cd80e302920bfc15f86a302260abc00581d3261e158c17280a1043e031406c80b10a2606dc40f861314610abe005839b09b6008c18d82bf0d4614740e981eb114a0a4400e82ae8bd767dc050411383a60c040718113029217ac00581d322ea06042f68f650e651af61ed8b47036e184c4af42bf8d261fcc9df9783043e0afc06c94992d211a8e26d831b00461474214800b03a621bc2b1844f1016002c0e9886f01c6044c1ed86a31dc617ac059915d016117ae17f8a550ec245d228ec31b064d13ce694915510e10abe15785ea89c309041268e0680fb19ec03e9768857b07946be82bd2ca10c6ec94831f0636002c1cd802309b613cc59e95812156138428e85eb0b4242ac7a895810136114c06c821f014117ae00583d908a619fa28ed0ab167a56040c082af855e026cbb3865689e70c7cc8f978c89c3002c034869309c2) (ReplayFast.packedGroup 6 0x514a259c633096513f632684fc8a3706647a5450189c2290c0fb8a3689c3290c549442f805610bc481442d84260b56005802120a5084e0108dd681c742d44f0880b180e002c57295d916ca0bc4071851b1bda1cfc3a595430875038e4f080e314c632b42a48b650786301c0058ae5078e2f241de8213192e31a4051836b023a4d04b9497dc81c71384656854916ca0f1c5e483c3180e0ef41d983090426325c0058ae512f61d143ea86b91352327c1f98e0f05aa19dc33985490672038c8c9842d2ed113861098c97195a15245b283c3180e002c572897b0e8a1f7412c85011949084e10984e115c9084e109851b80420dac5b2421398ee084caa68285195a146c5b28549abb260fa28dc2f1027656ec3a695432f160ef41f88c068427084c1c8983e8427084c21dc3390509084e5b2813b0426327c656868b09c22b9417883650876085c19b443b8426327c6568b650d16138457282f10dba32942d5866d0a363232109cb6509c22b941b2869308765e3419c8285277e084c656868b05e204ec19b874d2b7631da21dc1f10d261aac2d684e115ca55d4578841500b6100c2a4843b2ed11526355856311be150463b877902423a9c5e444e1801660fa03ac20300e912d6005843e850b0a1456d800b14ce2ff2210c38f00450fee061896684a71814166821704a65cda1efc3c716290a161fd8a6103e6275c5338bfd30e20a141868c7f07be3214aec8b5f339a085c08e8a6113ae0a1463184e9014600247598f0687f7321c2108a6717fa61c44eb8285190e210425a8c7f2bb22d7c17882171bda1cfc3a590f506650e961e383a4850b0a1463e83fb15b613845af82f1096a320463188bf18dd13862708c8688471a4cbf18422850b321c14284e18d82138464245338d360c0ca394285b0e20a1431e9575190e1524219821f0a664efa2a4cb5f190e57a40f88c812aea29842a48bc709d61d6439a95c105861b0432f8c852c2e2bc22a4c2852bd255d402d863d0856100c9b380e30016373a299c69308410a1664386c1190a0a1464384e1abb21382142c3fb30e20a14aba95e9190e016c270992b215e4fa2142c3fb30e2321c14284e18d8a2ff2142cc7d16be2b6c0fb84b532562984be287450e6a275c27082850146318a270c2c30cb112d6010836916bd10eeb2580d929310fee25a843b07f512d6bf183fa88771a4c211c0230d5910863608c8487f70f7c64243498d8a326a13dc6790ce209ea169c6cb18310b1e1ca869707390a764d68a472e562dca0b9c549147105968ad8def047644a20a6d6a30cae04e6276958b0dca172208dce830a6636f2075d2050a6641e205ccca1195e18c4653404b897e22d41fe94b4808f046c02380eb029a012c9bc80b925263d4c0b29581263a03e494c88af053a05cc8dc834923f209f4afe8495068e1ba494b90a90f3604e416384da853b4de408d80b90096059498e80f9115e4a6406380bf2b023d4c9498047029a0d5c18f91f900c60a741699297092a4a6c412815b21520d2c08294772a2e3f22169c043099e201c886810732ad059608d80b925264de47a980430112011c0a6804b10a230548069481068e067494c88af23f250fc031829d02e61b7c153818b253e1254705929715fa443205cc11b008e03ac0a6804b26f2090411a80b902ca0d5c8f688b31f9e3c7c0ce818b092a47bca4083fb0ca61314a1f93cb09b505968c28347113102e602382350482046c07582c3029a012c16993792b024c7407c83fb0ca610849cb8f0f235e05948c284c5092a0d1c8d8887709b6548c3ca85d3017110869de804687f746cc1ab91f28237011c0a6804b26ea046c3b68851068e08d4459411ba6ea011c025811b07f6090411a816487f74dd4023804b237208a41a44173845205ca1a4c76723f1059627091848237013c97f80bf26ea011c0a6804b06ae0c7c9db811b23ea056c4d89076823708d494d815b21520cfc1a5810508123be2023c14d0096011c08d804f25fe03dc25a923f24820d1c0b391d11fd20414117930b2339046e023814d0096046c9da94130eda0d1c45988a3045e214208dc04726f23ce491c84b5247e059c7f4931d258603e491e94b3247602f62aa85a2808f4de4a4093750236117424a804728260d5c91e8f392472490491d91d101da133c2ec851c808f046c24a9375009652040a69379008e46e48d98f0f233a46c48d793b5098a22647dd9609068e1b8c8c287730bb202f208dd37529024de441695810106020491e8f3924723fa40618019098a053cb0490850dc6051caca87730a5e3b9c91d4047809652040a68047253248f49da9007029e428c1a3822f23e5011e24a845d26ea012ca40814d26f203b402380150876046c9da8f39247248ec02085bb098a0fec1a484230ba617643b591d10dc60d1ca9181652909046e02582d33375011e949929724823d4c457804707f64ed4044900d182a0674b04834708421b7c8fc811b0d9910ee0a6804b071a03b424a845d26ea5204169937908764a4c94b92411ea622bc1fd93b515e64034090811d084110ee9ba814d00960b4c2e883f3276a1fcc2fd88c3068e10ea3f9c14d00964de4004814f1d9e08bc1a38f1e829b012c169839b029a0fca2fdc5bb098a333225ad23f02b642120b9c235237105968328f0910ed053602582d307320e6c00593b501ee)))) (q (q (ReplayFast.packedGroup 6 0x3207ec0dd0186582436b80a681e70034078806081cb151c0ab907480c3449c4128e1a806b00d478e80f101e6092201ac0c7001a47a4b2791dd0a8a0eb442091e301ba131401a91cf01ee386c03080fd23d60394ca991e1116a192c2af40fd89a613f2072d1dd1082478c262800d075a0374a3d8bbb1f1a4782030d1270f261b8423f87fc806b003442091e30132031c8f48545075a0b0c3298035092a03f201ad4d91ba6038c2f4865c801b479c03091df001a3c74893808900ca21048f184d1075a03740d780350cc61bbc0828e1b01ee09f48e74035806a21048f184d1075a075470d80f7239e0a7c14d91db238a03943ca87930ee61e04370828b23c20ffc260993b1ad614dc875907507620652145c84123c60374062828b2bfa460c0ef94a7334e09d41d885e301550a2e262954b080a47720eac84123c613441d680dd018e04143ca84fb098213141e491e0820b01bc1d6884123c6030c05f877302e2395c0b187f323ca3f34082883b0a5e1a742a18ee7123a47741fc8ef9110d00d6032884123c613441d680dd23d607548e780f7224e386c14591e107fe130427d80350f2a1e4c150878109650a2e8f581d5239e03dc70d912700ca0eb442091e301860a2c20588030f2a1e4415087b90c6a0aa472b81630a5e201a205c84123c613441d680dd018e18bc28e83c98dca4772150c3ad01861dcc1e48ee10a5e41d40b188068517449c8f580891082478c1d686630c9a47a20eac08900ca21048f183ad054219443319126801b01848ef91e7001a479c8f0808f224e03cc8e780651082478c1d681d5238a0a6c331827d8ca647a20eac0f301e20314cd2828b294d003607991cf1082478c26883ad04fa449c07880651082478c26883ad01ba1e543c8877303aa0a9c664800d1cae43ac21c852f31dd075607991cf01e2386c42091e3018e0a8414d91eb238a12f401883f9334e1f9c2e98bce80c3479c03081d523c2102c43b8e1b01ee473c150954b23d521de893847f02c63f323dec17123c9178e0cc90ea88ff449c03780c30bc5075642091e309a2030c23f87930f021b840ea91cf01e603dc78e91271c361304b048fcd0bc705c472b91e50a9620ea0eac84123c60a7c150829b23b647ac8e287bd1e3a1304afe918303be07548ee805b1f0e386c2f187fd224d0756b0a858103aa43aa2f1c0c7017e100c247803308aa4c6c2f181088f7b47140788e1b23d2091c8c1828b265511fe1d6884123c6037427d84c11e3a03cc13e91ce80c321048f191e709a20eb40308f1d01e203cc8e7827d1c36017c893884123c6134406e8791199205c472b90eb2b2e4792072c3ad108209f48f140619082478c8f384d1075a037404480e520ea01840dc887681cb0394893427d977a47a2072c0891082478c8f384d1075a031423f852f11320a9c02f80011c3603dc8e787bd23c2039413a827d04f2460ca5391c48f7b017c70d88410f7a4c3a44cc3ad1082478c06e80c70f2213ec26284c123ba4784a4c930f23ca123c0b88e1a88ff479c0d780891082478c26883ad01ba11fc43bc6eb0f22228c27d447f875a210402f8e1b0f7a233c2a585a2875b21048f183ad23ca11fc8f446d790c63f321d6c45d1082478c06380bf10ee47a424184751c36477407b80f1009e100ca4c964f239e3c7489384550a9615048f38653035e41d403086d7053e0a8414d91db23d647142f1947b075a386444c46d79082478c268808901ba1b5c451c4c12646478244cc29f26e6476a43bc45d1082478c71e91df08be63c48ee4863833211048754851907641d2420c0f91c3603ec7c391ce904b395c0b185471ada3f32403c83b1f991ff6b048fcc8fe7449c70d8e5702c61c6c7e647d784ba3b423bcd63f2195139e34986990afd119e7e38da7045a3f6208bc203319e045c02c85d0863b119c3bc831d0fae1b6cc9584e731791f5e403831c8dff4de405045cf859a5cdc0f985ce89d3170c1d3c7a527f10c7650f831d1646047454b8cd30146357c3618d5b025213a4004431d9a7633f454b8a1f19a6028c08f831d02fa068c38793492f0a355a18ec00b0fae34941d382fd0aee357c4a59635063a0f3446885a3079a1654361890d15fe356a1d3ccfd074e2e8c6af868b143e2fac17c83c706e6047c69d86ff03061fcc9d3815b231d1fce0c190f726c11f5e1d38ba30a5e357c6ab8cd325d61b6469d472f85f213ac1e387570e9e550a1d3c7790ffa2fac3978b2305e6334c50f8021023a4ee439f87470ea61c4c1d381831a750e9e1d387d68e5f357c3f9872f10170e34aee472f9abe1ff45f5994303e21b0c6ad872f1aad201ea5687788ffb00841e596df29aa357c4038b230fe6334c0be8a1f023a1f5c38887430ffa0c5a3ebc1a301461f5a403c38d328639f41fa47fd83e61f5ea568a968e5f119c54b825b0016287c66980a305061cbcb7487d710c634ea3f9c6c31ab51de66ad86c31abd1db641381db16051d9e00598368ac30bf42b047599e964a0c72f92891c5600dc26880a88dc70e747fd44ed89da562c25e85c90c1d1b7e36f8989023e2b6236fd319023a275236eccef198a106464746cd95e607cc5394671802e009c41c88f310e6242c096812311fd19b6941950f24fe03947a5463389a2135c96445fb91220c7c24045bba2ce40840b18e8684bf097c7444549811a) (q (ReplayFast.packedGroup 6 0x2222055d425017605fc05e80ab012a024414a801f01220254a938277109102ae0788125084e126c24780bb284a03f41cc81bd015503f605d9379024a086407b8297084a031c25e849b091e126405e817f284a522cb6180fd05ae650c4bb832732ca56f42e540fd9dde0c745608f3f24a2493426080fc824b02ec2e840f18176174407880bb084e172caf4825d056e088a078c0bb01e208642e840f181ee08c205ec0bb0ba2109c07892fe8177013496d80bb009a02f457f92fe817b02ec05e80f181ee675205ec0bb017a013470b85c909323bd407894550cbd03c605d80bd009a4bc470b85c90932195a05dc0bd009a4bfc05f8e170b9202f402692ff017e031c061941306ae1fc4a12845d091e109449588dd03be63fc07888610dca02ec18e803b113e40a40c7889f20763f947f78faf1fb23e4c0d482ca81774bfc43080f901864de429790d3024a073c1cc94d507ba02ec01d856e81773bbc58180bb1f620752092c38b031103c6a12804d25fe02fc05e842511ba0e742e698ff1256077c0e8848f018e504c9bc83570fe2218437281cf063a03c400a914f1ffe3d2c8849221272a48d205ed425024a02f4a8140f186ee0c7205ec0bd091e126c092849906ae1fc4a12845d01e2542c18e40f18b8e03c20ecc373175907563028a2881e3013497f8861018e030c062941326f206f40178027005a0d5c29784bd03aa434c4e6820304da03c20dec027005a450a078c0f1219a062401d81bd017616dc260841083133bbc05d80fd031221e426082351e5502ee93981bd258a40ec05d8f6083ab504c56a9046839f059400041bda41e4b542ed92b8831348442ec92ba82cb64fc427412589ca02f207ec60519b502f61ab80bd0b3200bc3f8804d284a4bfc06384bd009a4bfca09835701f20fdc9bc83770b9a0c7400084c3042e2dca078c32307ea041cb0940bd8aee02f206ecd03023e289205ec51f005e009c01683570fe20134a1280dd092602f434e814112ca245c1b18dff26f2504c07894132a1103c6016838d0d1a0a4ca4d40bd81ba124c05e80dd0926111c1ab87f127ca50940788203073103ce3328b7e81e30d5c3f8851f01e2156c06e8493005e00b4a1287e3261a03cc777831d0c7e4de407e8cc322f2053c86040fd81fa18143b78cda820b181468340fda076059c8be40f3805e147c2ad804d005a4c3431f803b25fe504c062826d0d8211342b9864f00ba358a078c0dd0926154c2d140e5a07643140aa92d881bb013424f40ab8ba2172c2138219017e385a053c7c102c901863b0915a809f031415a99e88087152cb0b404180b6129c21540358252049c02b9314801b30bc3008c2c8003000489340078e0205ea000c001000e386c0069075029e4c747e6400da3d200340038e1b008200d4a4091e28083001c70d800123ca059c3e98fcc806b03b4c77852f037a565c9ba8e0b23be47748f3818908c63b9c3b98795177a200c27d91cf0c9a12fc8f581d923c100360038e1b000200347e6816723ca51649ba91dd21d63f3408081970352022c9f191e70082117424e849523c647a48ef818901da019401a8f1d0086051c0e191db2bc64dfc8e782892389010e22e81970a5e3b9c3ba87730e2e1e5479081ce80830004041400d800e386c00087d2800f001c03781631f9a395c6968128800f058c7e6806f264a08aa000c0bf0186001c339912700023c740788e1b02c61fcc7e682fb00a20492000c00d23ce449c42091e309a20eb406e8089008613ec3c987910f2e1b8438b804f039e029c0008041006e0a9c8c18e1b2826473c16280aa809f013c7e691270186218a021c84123c6131402191dc809f21048f1800d23ce449c26883ad01ba00fc0ce803523ba010cbff80a6808721048f180c709821b948f04035898a5ffca1f400db04600d4893800d23be15142aa91e502b641d2006c00d23ba03c478e80431082478c262852f1dce1dc437080f2806b00348ee884123c6386c01a91df1cae151c8f294b300c23c7201ac5450aaa41c2006c84123c6003426791df2c9e15540728359006a476c2018007075a02fc07b804f091e0fd44ad886e81cb21048f1800d099e477c2aa964f23ca03f401ad0711c35003600691e526ea386c0729126801b00d400680fd8ac6001c3398679017e013c07e855d0806256c4b2937281fb001c3398679069e043c2aa8556806b449c8ed80351c36013c07e937523c903f601a8e1b01ee473c14f80611e3a02242978007075a21048f180c3017e059c0ad8fcd20ea155438d91df12ca01941fc859280c303c470d9127006b03943de400d9c3605c48934007a24e001c70d80350f79001e06180f11e3a449c003819d0dad001e0788f1d1082478c00391dd098a03dc8e783ad01ba50fc374879b04fa140a003c00723be03dc8e7800d075a21048f180c70806123cc5d84530a9e47a4a3d865303a9001e0788f1d006a4794006884123c601848ee800709825cec8f040079082478c267912701e23c7401a91e5075a030c87d87950f261dcc37096091f9a03cc00384390a5e14d442840f381e23c7407e912680c3449c0788f1d1082478c26290fb0f2a1dcc3b582d10a4641d4b0f8fcc806b21048f180dd006a477c0798f1d00c203dc8e79127020a4774262804323d2194c26d87930dc203f20eac65d01c504169ba806180c2) (ReplayFast.packedGroup 6 0x3ca4319880301da06ec031844f0f2101fe01d856300fe174caba8a3f082a123406d81a7027a06748ad91731b2645bc8b388051bf904f64f8852533c501fe08c81e110fa1a7c2e38837036d013ea0783ed029a010422e850b02b2168c2b1857d0aee03847b2864b00fe05fc73e831f027a013a03fc04108ba503c28581590b46158c2be857701c2206417196e9071a1f5c0a682e11eca01fc18f931d1c7664a4af49147038264dc0e2885b02ae35c41178d72838b3c5c794822d1b0d070605587e10e7a444c0cc917a80ff3d941938009282601fc0558da504763f5a070cf650b72192c094839d29520fb44b080090112013c0558fad205a409c07084c115e629cc36689ed196e027c0259662815706ac6fb80a323fd01fe81c902f205213048ff404f82fe00ec73e94131f5e369c81c902f1fca403402f82a50cc50106027807f0156078c020804f00fe030c06b81c1038e0714a5681ed0b3a195c9f295e92aea66f4102828d050e0edc128869b0b3608249ac8df911b6129a128c37d06ee0e5c49f90fd2d9908263788ea91d260a2a0f1c041009e01fc05580d703c621f49a341e3abd255d4a158693304e554c0f18205277e0cf4a394041809e010412881ed8b3a197a020d347009e1fec43e95e90b3a197ca09804f0ff621f403f982311ee1674af49575038a166c1f88041063e0aba020c89329364d9c290947b008102aec1193f711c1013e03f80ab009e16542ce93e4809f16542cb85ad0d3207b447d863d009e19620f6d5752bd2165c470865f01ee399c09ac05b0b5a10aca5d978326ce560c21740ab8b2a165c48391650b2a165c48380db27ce0aec2ce865a80ff5e9c0148017004e00ac04880bf026a0ce4055807f03da557c2ce859b085655d433895930d821bb447341edaf4e04d419c80ab03da63dc10486370cb108260158017085655d20f6c0bf012a18540f640abadd2142c0558e670c6d07b604880170052002c10481ed125e23cc4aa88731072167c42442a18016569a14fc36917510a768bf833b068a44ac1dc429b87660edc185818e852b12bc7e9429398ae310461a8a53182d0a2e36f83891d6e1b8a08dc0eb045a046a13ec3cf07e509e65268aa307822962029c05100a6074a127c1df2cb508e68fb8a9503e62c82109c11f1d5d00d698a98e1265a041c01a41d996062f320acc15906720764010838b31c507660ac83390b9a002c2bb802106ca0e2c1b9888f03b2084c19086790ce60eecc9e829a8427056419c85cd001615dc010838b06e6223c0ec836533e612dc9928213049e412a109c3651a590766005802106ca0c8c194830108860eeccf9963904021c7c8d0824882b300841b28213052645a40ac815d865267cc41f415984f209f41c5802106e62e2c5be955b0f3a1ea40ec856304260d946e8828b02ba056414a829b33e60f1411c8de6853733aca25429580420d949e399ab07dd0a2e0108b7d0a2e25c41458bb083b3084c1b28021052645a4005838b04f20dcc14a95dd185607645cd860d05cd0a5613c827d071600841b98b8b16fa556c3d38715023e471c149821306ca45a4005827d0042291c9778b73053a028c0ac8ed6849f08e412791a285270dcc1c5827900422ae2145c8110a790a267bd85d91ed109f61b98021071626b213cc21300420d9497d800b06e609e41bf898484f300841b2821325f6002c1b982772aa60b54094837f15662ab4304843700f240842038da684ef047c08e8aaa84db1b0c587421386ca173497d86ad0d2619f41b9802104260e145a58b4913422d645a8826d2ab61e8c3ea85dd16a509b63048b5084bb1b145974231842e00020f1c5ad0b92526457841e18cbe504c2e497bd081e1af20ead72d26f624620e8c0c900d906f617d832680f701ec2b041b586ca1acc2e641a983161c320c4d5752bd22bc402d943482cb55d42468af081fb16ac31880fc825f41146f3412583ea28ca07ec25b05f20e92078c12501e2008400094250fe2005418e85d90bae03f4055869d0176092411d8e551cc204bc5a0948d1bf245ac254412f8d3a078409781e2824b03c405580211cbe1fc405d80fd064a1664a77914f02c63ffa07ec0f10042000419580ab0a5e024c04a80870122025c00f8f4b1cbe488493f910701be0a8c07e8125213a4a2c0d8810321e103f605580f10fe2008407e8001012a007c91082a31cbe02447a580df0126441c04b927f00c614bc09281650aaa06d49444125819a032c07887f10c9103f604b801f24fe02447a58095128a0924884948d11da130494140f1817602ac297845d03ba03c42e9844b06da0cac010835101fa024c04a8091012e007c7a58e5f244249fc93c910701be65ec26a87750ee64c5cac7909d06a6498c082c1b31b6503f607885ad017607741b680ab15aa24acc2740f1817658e4a0380cb03ba2d042e480bb2c720084a0380cb064a0774a919521284a0adc0298057040a03c407e8015063a18140828b2d153e04840048fdf04f23f9a07ec0211ffe557448a40f1b13e196205dc0bb0ba2109caf484250156142c17696e933ae4f9205dc0bb01560eaa002ce19000902ee0bf94251dde02ac05d863f017902ee05d80ab2ee6157c2c88888817b02f40788ea1047e470a078c24d0482385205ed2571c9e091c8d340bba84a02ac21985cb0b5a4ce40bf8eef0c7e))) (q (ReplayFast.packedGroup 6 0x1fe0218339006e19bc356842100e619dca3993310b5e64642d68b290b8e16c4bb2804f0082192c04d807f036d026e02a948f0672051cc7782110292083c1a3887d21a6227c8138d9f200a40ac02f82ac80ff01fc11d82472706462203fcdf51b3e053c6df40738086172433780730b421aaa039c043067200dc2e4866f0d5a10842099575176a17440f88159009e197c04d828d02521b7c14288ff15ae4f246304043809e00dc05b804300e638b403f95750b92026c2d7860680ff02dc020804300e6038403f8b030252168c2b180370cbe0564027841526625e0c08b80d115e6331465b90e91b563bec07a9050822f2c0c09489971a7e340c8748dab1df62fbc07ac1f105de141caf482dd267266ec11540d1895e2c5c6778efb0a720bbc5f1850705ba5aca039c07f0086195c32f8117008202dc58181290b46158c3138037009e03d464789e318d62b9c068841500e6329a08bd8db2eca13b207ad0292046120c6cf40d18ba213b414688fe80e72c0c094815900e603d418887450f1a1f74264861d01a2169416e94cd073a3fda07ac6690cd60bc4179885d16fa2f640be96df275101ce40d87a310463bea021c0b7022e038403f8159009e00dc0208129160604d409e80430afe3eac8a582af039a5a744538f85105652b4a9d4043808200dc05b811700fe04a45818135027a038407a81590a5e04fc0e58157029a323c36e807308e2405c8198f790086407a0a6c14d095e01e4635414d80f2329a039c4d700be023c6628d3f162e323c36e8cef0b1a12b40398efb0f760bd4baa413f960604a42d08faa827b04f449c81712d3a3eb42c08f7c826b02dc03f8b030252045c0278037008236942d08da3055e04f4b4e85811b15045eb5180b700fe013c08b81291606367a08bd6a3016e01fc08b812916063e9a08bc07f2d46058c0b881290b42409207ad6a301ea45bc0278e9100fe058c094902881eb013c07a80b700fe038408b81291b4d045e6fe8119032e06dcb4e8de281eb02dc03f804f008203d408c8163036e45ecb4e80e121ba0474cf740f581ea3ebc03f812881eb01fc0b885a1025240d2070ca25142612bc4f640b780fe0564027817f007602dc070839d1cbe03d40948ffe81eb058c8a740e1abba1b6ca5682dd073203d455f40b782fe01fc75980b701c25df401b804f007601fc0ac81170a762af208bc17f2e0207c401d85630d4e1fdc3a084850d82002418b817281c316b4054957502fe00dc03f9364816f00dc0bf807f01c200dc03f80b702fe093ca6a804f02b214ec75994bb02fe5c0401d81f129364d9c44981930c0e045c34e867b0b8e04d423286df332904d601d93f10d021a9c3fb87410d82225418b899c822f15fc55e40b786ee05fc03f8037016e0386aba813514d102de01b807f007614ec37d815909dd01fe01b800b016e05fc01d837700ea5c0417d94bb29c201fc37d853b1eb901fe05b817f007600dc00580752e02081c0ac807f063e5b5c02780e11f5e666cb4e81b681c3013c0ce81991b4e3e4cb4e998480ff002c01d914f2dae01fc0ce91011ffd02de01b804f0082002c08b80b70ac65b5cb6596b32752047c40d87a30f4e4e6cc1c87330f1a1c5425781a50992073420c8c08816f168c27b96a32a7602dc07b813d01c231ac2b88cb6827b33bc2b88c8e81ef278c2b889fc81c3038481880a300f215c47ba8d7e81c329946538c09039a028c2578efe816f5b5c05b8c8f194e31ac60481cd22d902de07096cb083202dcb5940e181a201e46c140b78a3214943d1921d273502ae9cd96cb095e5aca054d8df0b9501fe883851b229d013e01b8b57267d00de020940f0a16168c01b941326ea174201bc64b00821174a07850b2dd20ad40ac804f0b4615f401b8f6500fe15dc05480ab1cba091c11d8707235600047788147021e044405b95208157010428581590b4615f42bb804f281e00dc7b2864b08ba5ba415a807f015203840558d7881c3007c325804108ba503c28596e9056a056402785a30afa00dc7b2807f01c2076477b82e31a5a055c76640e18c96010422e940f0a165ba415a8159009e168c2be803700fe15dc05540a99e9602ac944407f82fe00ec73e94132506397c910914f251203b4401805f011a13440d787910dd6113c152800124c60f8c1a9964a806f1174325827505be30ac094803702fe00ec14694130cda5d943ac4037985604a413a864b16063ff47fc8fff09a2007c7808019005e02bc97f84bb03b2365c7fb8037098202a2027c0410a16168c2bb857d281e5ba4313804f0db60b7c1ce8ebb337a01d4101931d0b22172c2d2807f104207340d58a251412284c48989ec80ff0a4c62f404f8082142c2d185770afa158c0ac940f05865ba422e8f6501c2013c1cd98f728aa4decc7382fb01ee57a42d695750f0a53840f88e7d03fe0c7c676813f053a105428a8fe325c201fc01d81b680ff5b3477193a904f21494b6592090f45013e020850b0b4615f422e940f02b2158c2bb80e11eca5ba415a82e107da0e3440c814d0fae0b8c0278119064e39f4a0983b300fe037409e80ab225a06745048a13145a26b436c89ec827b04f40dd81ab034e047c4178ef283773c9c11d8d84834f06ac08f8163105e35d209ecf0502c6361a03fc56308ba192c01d843d0d4e1fdc3cf807f1ebe3d6c7a98f051e6a) (q (ReplayFast.packedGroup 6 0xac4c788083080e0c6c7b580c5044a3c540b38155209d0ac608c935d05ae088c016814905610b5e71281671bcd079e556811d134d06be14282e105aa1acc1c9935d05ae2ab410b828500f206bc1718d911b324b740f38b1307661a92171c6b3072604a216bc28505ae0b86c7884071ed60f9a16bc28500f20b54359839306ca4d740948da30ae22ddc3478217035e00a46c892dd03ce61fc1d983c717a90b56359839306ca4d745c28b0b140a04741428ce30ae254d468742d183ee107c18987450e8e1f2427442cba74609f2162c6c31a4d098e0fb826284ab40d47bd815b1f5d04de10b82f10d1e169c0fb88970f861f343a587250e920cdc12a8151026d0ade30788c927410ad606280c70a1e0b84c5042ad854e349a09bc369026d0aa6166806a854f1b0c69142a5883e5edc527426d84da2c4a151c6c31331090e9bc804d04850a7e3628c2e851f1b1cb2b426383e62a0211fc037276108c6ca18b1281830304a06823f04663eca0e5c38f2e0e072a114c1e5051d08561b982308367080c19041b1842a080c37f4185842e0a52097c12f209d05ae0b8815b1b75040e8b08df102be415a080d11d1bca05ac7cb40df81be04048928241225d040611782292279037e88c9115046a448205fc38f2e0e15e40114097827636ea043ce8b0f4500fe4cb803b2a8d00a617896d8804f0084942852f0656024c04a8091012e44449158f5d004e42fc1a3834324264a6cc4e81d7036600a481a810103360d840c2805d0e121c6431b85d31bd100a601092850a5e009c85f83471362288a013c0911eba025491580932222009c01092850656563c37b8727007e40d401483412536627415294e526164702014c0932222563c37b86e10e4e06c40818097259602447ae8095245602fc043802924260a8c51187e3263a09d474d826301be1f94255873a807f0cac04991112b1e1bf438e86f70dc2040c04b92cb01223d7404a922b00424a140cd803f25be292c967989d0682484c3678de907fe0ff42e992bf25e64ab214ec5a712f607dc3009530852b180416481f50ef10a4e70f800085171b1444a428982460a1e0fb83170b820e9c3a342798406391a138c3390841094e0f09552846f0e3c11b4251864a16b465542098c2e0822127c36904a50646b1c819081cf043c073422d8b6a44e2115c0291305084604984cc841f01bc80842098ae25002001d3230005081e1038cec83db15c45c641e387264bec00541e1871e609c0e5c3390045071671a8037038307040108b61038a0da456f41c5838200845b0800b06de30020e0cc71069230046bb8c9913b6002c64a8adf03822d8464d931f02461d143a387dd0f4a319464484af2de24d54b7f8c928383230464d95d90d4506ee36180e2836f062c3c341af964e379c712816702b636449ef8db08357673471441a78c02432c46b93ac833b0f2c37a827083330bcc0fc93af0e8a1cfc3ee875311021ae4c79417387b265fa0a6c2cd03e6466cbb5413f8e961f0a09ec1f7154104d62348fa4822f21ec51b40f799f2282207ac0370a2503469328528816f27144c340a5858e4bea04dd6712d4a417203fc1e526e20a42039d70907e5013e4c98a03136e56b44fa404380420a7c4cb4041a30e03da01bc037008601cc03f80a901a2010c03f8073006e5e0c9c180b72eca02a407a811701360ce40278041014a04d409e813f08e232746458c6704760a5209fcda50a6e362209ec5d905123e640ab8d90826b0a142388d9f1b22176409a40b7806e010c039807f01525e0c0689383006e010c039807f0152013c19c80f5027a034408b809b050a11c4bc1813f0bb2175405b814f1bcd04f604d813d086e04fe01b804300e601fc05480d102320ce4027883f0842227a09ec0370086046419c804f107e108436f411780fe02a40398043009e00dc06880a5036e03d699883390292211434b8d6e81cf0cfc0a440e182920aba04dc07f015201cc0218339009e00dc04d80d1176a02942dd40d18672554c34993bf28e60cf40c4409b80fe02a40218073067200dc00f809b2aa61a4c9df94bb03124cc419e8ee88137010c19c8037176a029404d80d108420382068c04f02b245140b18e54814b010c03f85cb067200dc094800b0842080c37d86b28137013c0218339006e2ed403f807302b236747d28ff529764cc404d81491ee5026e7d286970cf60cfc7b9407f80e65d940218339009e00dc33b866f0b5e16c42d685c7165251cc356991926620154210807f028e63bc108814901aa566c1a3887d013612c406880e1001236747df8f8b20063f8477e80a481c31b7c304889e81a33ab44fc80d08137026c068889f13f249cc0b1926881a300246d38faf1f8e3e4c80680e71fc9026e04d85d9113e038408b8d8e8137219c04d889f13ba11c46c8409b8baa1e0c7ed84710dbd01fe03f8073008600dc2d799190b5a0ce459485c70b62013c02081b7013603440708da51b1214dc09a85d901e904d66908d0f095e32ea08bc22f01eb4e0c6c840e1848e08ec9c18fb281a336747b98fa48137013c02183390b5a00dc594809b1be6058c348409b806e013c03985c70b5e64640db809b02c60544123904c813700dc02785b10b5a01cc2d79919036e026c2ec85d5016e053c9c18de6816f3724c4f8db08137010c19c80370cde1ab421085ad113d) (ReplayFast.packedGroup 6 0x20c43499827337a16b4a5d960f308909b610c86c51039095636288b6849f022c04688a1075222f2121c6c51099086611280170afa002c2b182430432204c08f94b710d1090e11280170afa002c045808910be20a4aec934110fd086600b85630af215f4005821904861e9c3a497eb2bb2205a121c0170ac60484a5b85792a82244210cc2190e221d0c3d082430246149c33581590621090eaad88648433022c0448218844b090c127893d006e25744a9808f011a1f7c112424f92a652943ef82439212022c04787b5293e24b2112c62112d5086608f81a2841f3734942420585fa0af20f4c01500421a9c18786612a61067e0cf87ad2679079e1e891228323483c8fe847d1c4505b69f0829682ab1c0c0bc4137a55e4b4c23b8e9e8237100454840e5805e039475a40eb8a3e0c1c2f7859881cb006428f8141060e00bc34e80e512421664758800e81cb04a41c780370acd02d6213842512ca112c2d6822d1205013e34c84dc805360b44b88d32802f005c014852f0d660e4c9ae8129009e229ca6d8149029664e418d802d003200bc99880d50186035c2d1821f015e114c28983f3006e344c150909910e2190436f82d4814f2b8463997f516c5013e3598017009e3dac176404f8d660e4c09482af002e00a42978e6f0105005e05a94cb26ba00a429786b3014e0c6c9bc806f072604a4c138365002e16242ce982304324bfc00e9469261a0644094804f03ee039447f81551bb503964c58aeb2a7a2aa2027c129104e23fc5b689e92a7a32c200bc0b529964d74014852f0d66029c18d806f072604a4c138365002e035411285a30a16124c32181370322013c413889f02da1804072404fb30208bc7ea853101d5005e3558673016a532c9ae80290a5e1acc053831b26f201bc1c98129304e0d942d1850b0a0a143424992ff0036005c00c8223031e06440278b3b076902d605380290a5e4c4c06180c70a1a38da053d827005214bc0f380a7304e1acc9ae85a30a16141405a83ed111902d63598393025200a4297935d016a0b9c22d40b587e6157c9ae86b32c8a0e4c09480290a5e02f412194cb094a05b405a941b029102d6ac4811b0a6e14c47bb40a78d660e4c014852f03d24d7410283f30a5e1adc14698270b46142c28280b50abe0adc2d1850b304e58e40f881290a5e1aac339866f0766122c2e4841505c6536c0a480a70486083c127825504ee22541e389b484ab04a4158821723b1093e44f89f7132a26e42b48ea6848704a4903889f1b4a485c7eb420f8a5e44dc29884b0840b1acc1c98129005214bc45382ae83d3609c0f3c59d159d013e29781e7009e07dc151899c83cf18fc4158867096215a4117853508e6431205ec8892c8a02f20d7c22f32990646ac48277113e209c10b826282ab04ec13b413791964c02097c1e91c1d0496b22829081c30ebcbe240558b7a199c5274029a85601549ae86b306ca0e4c17082050052038410581f100de090c0928aad03ce2e0c7528b88824b085c1318b091406346c68c811d0be90156359820507260b841b2935d140a2c2c5c28cbb1a2e047417882d119c500a6102805505c20554359839306ca4d741278137023200a45028b0b170a32ec68b8f2f03ee1d1c38981250c1a348cc6c82b515064c74051906d03490496359836526ba0b840148b8507262c2c09b81191e5e1d143e482051a2e07dcb56815500aa093c2e2841510aa3d0a014c1370232081417086b306ca4d7409280291d462e0a014c1250d6604dc08c83650d1e085c09793b507e60ef4014412f842e1acc9ae8393026e518411182e100aa0814127812f032238940ad8db0824b0b84359839300aa4d741b28205049e04dca308223155a085c09298d904d90646ae9820e824b2c24092830b2b8e462a09bd35d0d660e4c1708055040a093c09b8a051616345c08e81f7035d04de9ae86b306ca0e4c1708055040a093c157806f026e2ab44c78aed16120c2c10b98d903222c3c57b811f281209547cc42638c02590209bd35d0d660d941c982e100aa081412782af00de098c0f3811d042e280cb21860112f204dcc6c8a0684c706bc13181f703222e0c10b8f991faa09560ad8f68849f0e4c45394db3252052418d802d003200bc111893b213226cc4c789a7140a280c505821703ee0f1c8c242058d5619bc2e586b3072604a402a82e126ba0814a4d8149006e09b4156824f023a0c4c12a86051979093e4d38979049e281a189c11d0012095405186051509081601b81550d5619bc2e48425082a081421986b326ba58e41c9812905c20d9418982af114e052c5c380d501ae116c32386e5064a079c3af889f02da181410b9218864b0ac41928b0b19c6343c87c8bdc864b434c10b8b6a862719bc18d8ec5282602541f98ef52756643a185caad161628ccbeb8b0880ab0b840aa935d26f20c2c02a8223044a006c06280ae86171aacce8866f0b96122c9c596da80ab1acc9bc82e107264d7402a80e18fda58f407042ed87260b8e09482ae80ab4de417180550bd50b8e359937905c205541c9935d05c64e84173c02f01c10b8eb56854c85c350940aa42d783ee07cc53642d59b1e3f0c0b88f96856336447ea81711f310556a11815484ef09dc4d28121130906be7cb8fc302b63d9a0b3cee508f620aa0aac28505aa1824359839326ba01e40d781e7042e))))) (q (q (q (ReplayFast.packedGroup 6 0x114c2a285410a5e11542e980eb06860d04012838f05f60cac4a7957528f649f402e806d05664fca036c65d09fe491473d82332401017623b8475113a38a474f921f0372134475082ab1c7e37a40eb87191c3a15246f180ef27a23932007d62f05f6003cadb84f3001e03ac1c7857e801f58bc17d80410a9615041b1805108aa03640074041804a03ac1c7800b1a52009e0c5958133750096075838f05f650eca38802500820144013821d339e1544a3d86590acd014617d854b129e179cce7402781d650eca3882a10016138c012804100a20e3c02e80db003e6814013857500d90176075943b28e20a84012804100a20bec0a199cf0bce17bc56a854f05f6673c0e4979d03250146271838f05f6002c0c380db0286673c10d85e71206080414b80513375010600580eb1ed650ec1c7805d0126024400f98f70fde0c7c2d0802702ce010202ec00b004a03aca388f6b28760a841c782fb02065bac0ea82c1043a55d4ba799cf2d8e15542a581951eca01740208167063e033c10c405d8e520a8c02e98a5313a2fc2081c02501d651c47b5943b071e0bec0b9958315aa253c2a8827b00660804bc680cf1136040c0b580791ced05ce00594712876138c17d85e7339e050c4838172804b002c075947128760a8406483410686009415982eb0caa23d4c3985a126050096075834306823dac154802506822242154c0eb06820d0c7b5831f0bf60d0c157420d920616b410642a3802a184c4a342a181d60e3c288856681d70a84a38943b01d628f2150d62f0542020c063845508a609540c587be84ab0beca5e825506b50a860108c82852b107c0fb815905a219a433585c32d4a293a022c04518b90a466e2841b15690a363628bae850f39f4b28427583e60aa2136c6c30279095e362809a83cb491c4168e86836f15c4bd841b182b255f20d5c7c90341068e2be8016827b068c6a381ab002e310c09e8c9119e20ac41518d388357026c58c810d172a068c6a3813d192215ecbfb8d14821b068c6a38697027a5c1c648409b8346351cbf1813d192224d45ca837304da310c0d58d3d0136085c33c86730cee0c0417f82fd052664f45f283db06320efc0868e8f1a7106ae0d182531a8d026e0db8a8f013604960f296390249026e5ca8d3d042e0dcc1368c4301362f941ed83bf0d9635148fc86010355026e5ca837304da310c70481b1013634e20d8c1b7151e2e5469e82170346351c09e8c912982509410181b11a2a4ed409d8db120fe091c83141b7972a0dcc1368c430346351c15082531a7a085c14a81ab806e34e20d1c1ab16321a8436396b3051a351469c81db00420e34ca199450efe068c5f281b72bba2a3a0dbca1504ea5874ce08d4104b6203466341ab80760a440fb838103561fdc1d0857319e106ae3e28286827b0ab409e8d470c3206ac1d087f70f8a095c69c81b7163207dc143d5471a81095e09e828d1a8d06de09e8d4708ba002c3648c42835704f46a3802106ea2e5209ec159027a06ac1298b19055a33c409083391a2a145caf481f12aea105406841ab9a72184c09e845d2aa6026c621800b07222c645ca99c71a81026e04d8cf0827b01e415b8d391a7a06ac0db8b95027a06ac22e800b054106deaec82a0827b2c641b4813c8357095c5478d3d0c1211741438b95042e06dc0d5413d842e182409e81f70e410a1ebf18b19056e34e4aec8c43050e33c212bc2b71a7234f430481f521961f3439282bd172a008412b82c916010af61b997d6856f01e422e934d067234f4304845d1a2a121caf042b582425a62156c5750ad6351c19c8d14854700dcc10409b85620a8c1568c91198e0ce468a8423013634f2158c2b705620ad215bc2a30c0260a215ac2a3284a345428b82b70a4a1e8c3e482b52bbe34f215bc2a3284a15a468a42b5a84a345428b942b0ac6214c6a042b1883e331a156cb19050e0a8e1f296b2850f0a8c1568c91083a184c0908286855b07dca12837b1a290a8e010836717290a86c108c4284db0cac1508d47281609b410b8d3c85430cac0ed82919a720a3601b941084db0e4ca05829284ab15442f7424f80422e4c1b48b16848733d469b8b1f2a6a2e6a10cd8370ae24ea20f0c41f298e5e120d0c6012d91023e17d838d0d3a1d94924405380a602ca046caf31336028c51b408b863e04a2044c0890d92022410c808f011200ec045808d0d82255a045c219011206840f8808b01121b04ca181e103ee21d210cc0370431089619e979c83c3086401b81e08433022436086c712c50786047808883475354b6f877f2c3a39f4824964c8343076c047c6c112810236aa394cf2949022e04486c1118d022604682191156023410c82250116022408f81a30e1e023c9a4949f115902360f0824301120234164824f03420a02127c1cd0449068611287370e26022c04481a0844b086440e86c51079078610c808b011e02240f08933107a231c4878519039a420a0f0c26d0116023c0f087df0f6a0894a4f86c5043222aa112c2190d8a22b20f0c08b011e02340f0824f0c42089401b8929293e2412127c08b011e2494a4f8900844b022c04794a5123e527c47c41e1844a022c0478089011a1edc38a824f04aa529431288312aa6068c0f0882684ab086412a424f8f6e1d7410c8037049e22dc3658950849f00dc1128219011e02343108625049e) (ReplayFast.packedGroup 6 0x5d4a025c18b237900f6360823880671b146844027804e005401080330d921b040284033804e4e34364801500421b0401386a70d02314c0198037189a1a84026869d006e003c17d850b0aee614422596bf27f900cea808027804e1b1c00a80210d82012c02c80270f12016c019994305f609448c840338d821b1c0138033004e1b1cb34801500421b04353803d1a11016601386c7002a008402d83f107a60f443c4805911a2003c2c387d880b3009c02d83f10f120fdc16d81e70d8e005401086a100b21654b3085a30ae615dc00787d880b7009c00a80210d420e34b349661024215ccabb86a680b361a46e686a6809761a482a86a6804f009c9a186db0a2214240f394ac804f009c06780370042023c2ef40279b9a01640108015004e1b0435386831016012c58940598042005401380370d823734353867d0d062a2402c823116260bec1c6995111b2630a02cc1f903d1009e01b86c1004e347a028c027186d0136b58804b83ee07a2020c2bf30a100f60909576806715cc684402ba95a4cda013c6830ada1a9a009c0890025007e04486d0800b16b42e48425000a007c21389650d3616b4013822d2bd24d64a7093890222042441f40278d3657a49ac8425000a007c213896529c202d42d6848d007a18e47cf4005abd203c40108027000a55d424b87390d6200ac48d8569121500ae010802b2aea109c21285ad32060d5c72f822d0d3624ac0208e18800b16b4015990306ae008493c8005094e012c251402b8b5a00ac019848f000a17b422480370492383432240338d6200840138005264649fc01992830bda112c22285ad0d365e3493784a9097e013447989651f3d00ce2d6848a800b009c01085ad0d3617ccb13884b043a122c22293232aea123424785ad0be61ac4254842700660014495803d8222042438f4033812a44244aa4027804e5b0c0194027804e16b40bf8021320649e401e92850b92012e01083571cbe125c941804b027249fa025c0e9099e03c4032845d0ba60084cbd877300960c0c6fc81eb069a024c9109263020a441a025c5ad0d36538473f804180420444084909d02a23ffa01ec0f11b99009e07880210892111401392831b9a11742dc8021250a123424a926f1cbe12f401e80e924fe1b1c02540338b5a0084b138dcd250a00ae24685c8804f1244107401180220b341678a5a804b003c01286c103ee2ba2012c00f00421b045748c7b09420ad43fb81e8801f003c00597e308c1003e0138033004a003c33f402780560e3c0058026806700ac1c7800b004e0094007887080570094010800f00560d542d092808057062ca354025804a5f8c2b34025804a00dc59e4025806e009417d935f06961024b998326804b647c0de8025063e63c41578025071e00ac34e857e80570bec01985c70cf600cc005802b019263c4012838f161a15fc75b8066805763c4012802b071e00cc2e3831f05f60d8ca0380cb195615fc157403385f653da015c4290b8e003cc81821d0be200ac06680370c8900ae0ff82fb266235ea012c2fb0016009434d971506ba032419088450d360084c78800f05f618e4cb782511d6e15fc9f59284804b63c400782fb004200ac1ae835933f6016ca03862b018a036401280f5282d00ae42282fb06420bec9b5835f0d3a63c42bf858e804b06cc214400f80ba003c201962f05f6002c0368025019235ec0198059064d0096007840300160becb17802b00ba0104012806308aa01b41b1835d00a264942f7838f17d201dc7a294f7012a0844cde857503a101de201800b08560164cdd402580da100c015962f05f6002c0d685f705b2016c02c802506b901b620180190855018e06c82d908a22212020c00f080658bc17d8063316601042a8958280c7003c031985f008216b4cb740638cea017400784032c5e0bec00581410286152c031845500da03241a1893100b22e9a036c54b001e01740a0814300c6100c22a85ad2c5e0954a6b82fb00163ad4a7b99ba80c700ac201962f05f6002c06680d905b211449888d7b04420164a6b99bb0e150176bc1800e808306b406b81468057100cb1782fb00160104bc1802b1c5e5d7408a81070cf62c4419199bb0b8e1eba020c4032c5e0174063845508a601040fd81ee80830bec005802b00823ac4137405d880658bc005805d01ae0f5cb5e818d04d200aa02ec40300c66814b1782fb00160174036832333763aec115996f1e8901b617d84410771018e588827916790176201962f05f6002c134802b0032010433d805d071e2c44696847902dd0176201962f05f609a4005802b00ba2cf407281b3011657a4243405d80163aeccb740418016042c1378b111d7500aed0282fb006635ec9388059004b391ccdd400f801e00c401782fb0056103400e8ee9081e3cc422c80c7010608f4a3a86970afe34a2007c00b001e00940c580832b02074ca1c4025808203ac17d8025018e1154229854128f60172012c00f0016032401283d509e20104075805d871e45d42b34025808203ac0078343068200941c782fb00160cac16c845508a6174c29785410a8a0174ac1947b1d62064493e806d00c642ec23e8dc080c701dc23e8063037204da03bc00b1d2e31d471c84ff03ae197470e93d11bb9018e031847d026e4b5491484df1bd21c6403b854880db4aac11d8e7480bb0104005800f05b2)) (q (ReplayFast.packedGroup 6 0x15403c80b5015a15c4053804c816b01bc0948091023a026c22e805500f202b42b8981a815b368c0248081010620ac00c80c3031d026e04880550ac6026c05681cd00a2029461c8037187e082460840ad80aa507a053c6c50279026e03c806f0af204a404880a71b1a11747b595b71f5e04d47d4409180de01544c88ac9039a0ce45838af92ab61e9c382807902b22be4174857102f5015602a809101350156aec8054814f047409089f2813760ec01b8d3700de2c5c0fb80550042026c5f18a13023a4ee43a287c905e602d4064409b80aa043404d8055305e0f2ca56409b942601bc58b805500422a34053831d0136535469f8259027a38440f987db0e864cd204dc09b1a862f8c05680371a6d02b6053831d151a01bc58b8055004207e49d781ab0e89029e04d8d43151a01bc58b805500421ddc09e8be3006e34dc0cc8d3e81370154361810c80ab09b404d80ad00aa350c0ed8d3480ab02b4053809b012234dc04d8cef17260bc405a80548193551c69f40558136284c0918b9300de093c98f87450e8e1f243d28055198902d605a80b98c26009205aca1319de048c4ac8a8d03f20c543a287470f921e9466280af883e4fb452740ad8136024405a40a780de026c0488b16813701bc00b8563034600942bc809b13222abc57c8b0705d2556c09d81592841026e13680170af2068c012856301362e045008ce11a220bc40ac80371df61074686409b813609b400b81a3004a158cbfa8b91006e2e3c052c1f70361026e00b81a3004a158c03789f316f20ba40ac813b1bda1d1c381941880df02b406480a700de0e4c8c886732fd101be05c80c9304e02b404d80a50196029c06480b902b2095c5a68c3b14ae5f0405782170bc2098c21a806f0afa6162057c0cb014e02bc5458b91030a30fa065d7e30191029e06480b90afa005c05380cb019202e4a12857d0a16503c2d182df159e4e1400e932681970324c1380b88193024405c80c90586032c54682cd281e350a065c091013660bc04882571882256405c40c98122095c62080b901922564c17809a8193024450980ad1a6e2a340fa8d3f0b52331405197db083e33ba05cc00b015a026c05280b90016009412b89c900a207b461e40b980160094056809b0c26029205ac0371a8502b6048809b006e60bc05680371012029a057c6c3013502b601b800b014f026c12b981e814b1b1461c40918d8204f2047d379052d022e0908d0880d31b14028402b807a1402012c02501165534034800b0056108c047408b80d209c4012407f8d120f1c9a94069815a06ec052802500d2005c2bc82850056576405380af0d2604bc0c485a10dbe04a4048865f041601fc416846680d301a405a89c080d302940458069015e4cd405a87470f4a02e40128339009a556c14240b9837602b205ac6c5015902be0f881f72bd20702045c0ad0056022a056c02b194602b40128189014a02b45b482f10382056463d812105a231b2056c02b015a328caa98024815b009419c802b19460a140128391014a02b460581c103ee0a141bd8c7a815b009401080a52bd255d4a1581f1082a158c63d81210a2e0342052cae9004a10ec56c80a5154e2b74b468988814b009436295d91585022609096f480d30de4012402b804a01a4aec802500d2005c2bc8285014a00ac01b80e30d8616e40444069805600dc03440a5805600dc056402b838218042d3802b18da04f44f2821318f500ae0e0802b0c02002c2d386c517f2002c5ff805104262702015c1c10b4e0294300802b004a029400b81c10af20a1401281a1053a1f2c3d296472bb22d72052c1c1108e02bc36280a502b206843e68749062e04744e040a5814a211a057c847038207dc0ac81c103421f343a48317023a2792052c1f70381024e0ac95ac81230b740c08016811f328c045c6c5180500ae01280170af200ac142408998f660940e2407f838205642b180250af20a1421486df02523ef44668291062e1d143a387350e061e94b238c6116ba297c853806a8057009400b856300162b5c7b78ad8804b01fc0e0802b03b601fc0158025038101fe01b90b4805732bc0dd807f011260dcb6f969d00fe0224c1b94d504b2329c1e5800f15ce0c0c01b802b0382673c0fb80b9106a3d1a044ccaf011212d45734089806e07040fb8b6705e232bc3458c8f194e31ac63c85a90a324dda03fc089006e32bc0e08bcb001e2b9c179802100fe299421f8ca71c5a07dc441407f97961d9c573842d006e01fc0e04089806e1f1a03fccaf0332329a03bc3cb00fd01b6365805080cf262c08f8aea80cb07d46aa4063a7ce669c00d80af02d90176693829f00c6345c162805c80c7019403180170afa184c14240659a42019458580631a4e005c2b1857d19c60a1409087231a2e00dc153406583c6018e18e86c11a4d017601b8d2280a33094026c051184e013402dc1f1019d01360288c2700b62d2401387f70f8a00dc60f804d326a308202dc051184e00dc60f832b03b5014601b8c1f009a308430083391836014411b8c29183a2d24ce6858b042e04ec90a993920fd014619c8037183e2b140fb805100b30294b834051983600dc60f804d184218045fd8bb500f210dc8df8b571d0d013602685e5184d0136a1595530d2602fc5629707006e307cc2281f718465f8c562815917f600dc60f88c5138a) (q (ReplayFast.packedGroup 6 0x1aec59b8584808700040218071847e01c403ad9430efe651446c812680e3000401a8bef17520be45128159001635940388d2b00fe1d343cf955b1a0501c600080a5175228945f785771a06012c9d8875b0a1616242d14035847e01c40008cd701d2340c20f8a9b144a028c02981f505fa037401a800921560c7c3968f1080e308fc00080e9132e335c02dc0011a06092c14a403d8bfe009201dc02f040e4522018c2c916a9009e1c68004802b0db40ee87f0800700b400c802f0df1000600a817f03e200dc350804b000201d40fe8003004e0a3c00a80750d82005401b803b02b21a8436393b12cc2030c5d78519004a203c1b685ab2a15009e0ac803b1b9a01d401b87d8800700540bf800103e2005401387f70e8201d4360803702b21a8436396672cc24fec51540018d8200540bf81f1006e1a8400080270fee1b1c2088e8d2762540c3988a2b01460a0c12c825b29aa2fd2000c6c1009600540bf9701006e05643508e8d0d8e10449d88a2b175e12bc05180032a1658e410b80011e4612e425d80d901ae00bc9b394a7031e0c6476e83b91ce1000e3608015006e00ec0bf8e8d00961b1c515841101461a849d884af2e02000c01884bb1eb1000e02586c1002a00dc01d86a10d8e10449d88a2b175e12bc051803d0f165bb420a809b00063d6201ed867002a00ec0ac86a10e861fe4b9b86a72cae37341b680ac802b1b0402d80270fee1e7c00a8cf714363c6401e405b8d82005467b8a1b0076056407f8b9c807b206c0254015802a00840ed401583b601c401387f70f8a005401e805b100100f601e841080e3453401ec03d0d424ea400a80270fee1f1406781f1007a2004513403fa76a023a01ec071004e1fdc3e2801503e2551cb7281f1007a202c01387f70f8a00fc09085f8807b1b0401e8a9d007a041408181db004e1fdc3e280150b72041c0569943328a07c4ca888fd0b8a10546ac98510191041e0ed803d002a008401387f70b7e265a01ec10303b6009c3fb87c5002a16e4aa381f1328600f2082ce8d03b6005401387f70f8a1b0436395491ac5040e0ed80270fee1f1400a86c90d82296caa48c5881eb0cac59a8e0481e3106401240eb8aca0092074c0f101d62f9c6aa8a1919ea048c02581830a32056407486bb20b503c6078804b163e05644718c4b001603ac5f38d551432060c2bb80f517361a2c1e382f932ee1d5c3a783df066a0c740988cf5089615642c4875a81eb0becca2838d3286451c88199f31baa057c696904281e32c7c0ac80eb17ce238c6258d1d0de603c45cd9945071a1dfc50c81190096060c8a39105033e608c6b692ff2086055c6ea40f181d62f9c17c8d55078e1bcc68e804b10862862075c0eb01e22c7c50c80f511c6312c54999dd1aa233340818b9b1bda1d1439a810505861384035410581e22c7c50c811d1526238c62599dd1aa2333405180f502062e6c6f687470e26069439f874b05e23554345815907e60ef419a815b0485040e0ce96df06060f2c34e979d212103d60788b1f0de603ac6a788e31896355442c900b0f621ecc3a187dd2de20c7450c87771bda2e6a078c0eb1f120bf407881d311b2077c28340f185fa38ea077c11f2ab615a4b8540eb99ea355436286c318963544a5683cb173635543618d510d8a312c16e967d201603ac75e8b1e81d70cac50c811f061a0dac09483991fed03a60918a6a81c707ec7a840a597522fbc1e38d6480f301e4012408b8a32012a043c57d004a15e42b18159010e038c05280371a62022cbfa8079175e5c3caec8c5d039a28aa052c5630afa009404380e3014a05642be80250af2158c68f807902425fd428b970f01a22e74aec8c4d039a679a071c025014e106466e8037199d021e2be80250af2021c20c80e31981039616681f3233d038ebfa8b752bb20b4a043c1590ac6021c090866b05e214a43d1877d024215f401285630c2e01e4244970f01c613e40e68b752bb23062043c08702b215f40128563160a32e430b807909f212243bd8741112a0c42043c1590afa00942bc8563036e021a071c57d004a158c30b8079091213e44f74087804a2bd4589853f0c2e01e4043979281a749b4933858121fd032e365800c815316b4aba80a90a6650d4578400d981e038c0698ac704a601740658c2d0b4e00344e380510da61e62069c0cb185a034c071942b304e30c42b1802501722aec02840ad801e02b2071d9ed1869034e61681f702b201740698c350bfa0bc45a580270fee1f140d040d3809630b4028805d03ee056428c80d316961a5cb93970700490336c13805c819700dc61986c3186d032617d838d137502d60fb8304813702d401280ad0716026c01d81f10d421b04363966730ce2ebc3a896f8813705fc04d40c38d4222c43ec40b5806e026a056c6c10136002c01b94fe814f29bc012409b86ee00940ed809b071615d43608b9d19ee1a1415a87f700761a9a04dc00b03b65b9a048c0372a0501be023914080b3056493c823b1ca9015634982533089008e0078022809b1074012404b80960094026806f00aa0162025c04b009b0154b59404b867201340538a0f00aa272404d845d1402098421b804b141a00dc508860300f20b3c0f2404b81360134500856b08ba029c1308a0f086e02442ff807903ee012c74340a7813650aa026c06f0252024408e809b08ba) (ReplayFast.packedGroup 6 0x637445441a7830203643f7803f00b6064c0dd80350b56012c01d82590c3e172c3ed86770f423ccc2d1856326aa598206cc03b0302080c0e481f102b20c5c0258193006a06ec3a287dd036500fe0c0803b038e069c0639313040604a406c9407032618fc7ed8da9047600fa0e3c1bb006a16ac2c485950096061c0c985830371069e0cb8505030218fc2e585af097613d40d385d0836720540dc41a7891a168a0cbc1bb03f600fa05ec197205500fe0c0803b032618fc81d804b034e07241b88203071a00fc05e41a7a07600d418696ad09764b340cbc4af037106060dc80013326012c0dd85a700763abcb30415d8c16437c32f4139862e1d1c052838281b700dc00040a582ee028c0dc408583d203c429640739ffe01cc7f9985f1fea07f41078d971ff203e4042407383de07b47fc823d1fe900ee0ae8073034600ec08c8961328a0fcc06d80a50365036e0ae80730346258401d81390aee05fc2b180db0232651409b81050086012c2c59159032e1eaa0aec073034600ec08c8961027215dc308815d07da503cb30413981b601cc0d1803b2262168a06dc073034600ec08c8961328a04dc0c0859b01b60fccb30803712b2437c00081351eca07140bf993903ea04ec15794131d8d036e03981a30076167408c89612cc2071c32f9945129a0fb4c7040a5850e074a01dc073034600ec4b0405b81b60f34bc4829a807708c403981a30232651408f809b00b604e401d80a50d8604f401b8001028e07d420f803500e340f4275403b80e6068c08f81470232074c0f882fd00e6068c118811f0272651402d809b0c1608b401b803b000200d47a7841f034e53e40dd87cb30a21e941968070845b01cc0d1822c846301cc0d18063045b047c122422b84fe00d2039c22d00c6002c116803704161fd44138961002e15e41188073058608aa039c3f7072201ca118c00b04161fd441380b920de053c890422d8016232a115c0b900f22f4a110c00103ee0724015421d8d8a003210dd9932e0e1a5c10d8ba10c1a2e5a10dc6050c022e6210cc2092505084e2bf84e70d59068601b81a10001084622e8502804b117c012420f88d20092104c46b0049081e23b80248403120c01241fd88e200920fdc609004907be23a802483db118c01241eb88fa00920f4c5710049079e2b5802483cb10dc01241dd8c2e009204ac095285d02fe35480be83b705641ef41d982b22c520ebc4e328dd075606383fa83a30564265414d82b205320e4d66700c65ac20dfd71f03923cba0d9c105026e0f1c06e419b8d2e5204355412b88360092074cd8f04763eca055c5190b52160c31393470b45026601a804b033a02ac9d4812b013253e43e585a92ae61e94c8280e903365b5a095c12b004a10749d44133ada264142e187a70cd25b8204cd50303e207d40d9809903ee5ac204cc04b275214640958025083a00d430997c902320c9c0e982ff033a02acc7d80992e0904ae9d4812b009604cc08f96d682674ea428c81b08257540c09581f5036504ae0f887ef0a1615dc2d1940f0b2e0b7c47040e98a323b6a067c10d019e0a5408240d381a603a415c96d50256197a074c0d3009600dc000806311a6096401a865f09ee142c0cf86590c4e5f7c3ef878f098e0672069c04b006e018c0e880d707ae070c0df81c703aa0df41cb81330b4612e407480d3283663fc701883e81d3000407481a0826700dc28585a1033e10a4935882d0eda04a409941d583a20f5c16f806300f65ff20e8c2b900c60f8401b82df0e56036c18189690096000401a81d12dae4ea40ce811f09b1074601b80010cae18ec30081ba81d307dc01a96d727525d140ce4063a6860b7436d992b2daa142428882bb01b609f40314035806a4e6a000c00101d101960008064811b000404641c980022b8a055c001015507160008f0a838300045e24029800200a207bc00101ed045e0008116837b00040ec41bb80020c720dcc0011aa506de0008a7483670004c1c41b1800229220d6c00114fd0696000966c83430004cf5419f80021b9a0cec0012d9506560008bb68327000477741918002249a0c6c0013161061e0009818830b000443941818002242a0bfc00119d105ee0008d2e82e700045c5416f80022f7a0b6c001178505ae0008cb682cf00045b9415f800232fa0abc00119b5054600088f0828f00044f6413d800228a209cc001130104de0008b7c826b000453e413180022a7a097c00114b104760008aa2822b000462f41118002359a086c00119bd042e0008bf682130004699410780022ec2082c0011a15040e0008bd081ff00045f940dd80022f62067c001166103260008a46818700045d640ad8002273a052c0011379026e0008a2c811f0004543407f800228da038c0011411016e00089ac808700044fe4035a76200d44ac8001006a4ec4005899700862fbc0258a2502b204740c190f514d5010e0008043132e335c02d823f01d1010e00080350086080c07481f10016012c66b8d030a3201c406e82a480e3000401a89591ac1010e0008d65008600dc9dd40438002012c00581d31a0614648558a2519ae650c5d482fd0c3604640748f4f083e293c3d187c90d7e0c74021953d1a5661449d84043800235942c4858b0ed234aa01ac04b000201c44cb8a9b047e03a40fc803517de010c9d7873f269228946b28183273e)))) (q (q (ReplayFast.packedGroup 6 0x7e0018037005201940318041041600ec0098f6501660fcc060801b270d00260018037000216a402f802900ca018c020820b00a6013c285802b00763f04067804306ca00e400481c5011a03dc14a83172ea6145c34482110e7e105c36a879505ee007a009c00300ca00ec01480370002010402980cf009e142c0318043041600ac1b2937902523e5c7e0800901da071404680f7052a0c5c28b868902a2651c0a382110e7e00d404f879b0b525c9436a841705ee0bd40094053805204a4029800300ca00ec014803700020104031802b0416033c1b28071037a07140468295006a651c0cc810280e33f0c9c88d8f02e20402029c003006e00a403280630082082c015803b0002033c02983ed1f761aec2cd8fc480a7000c01480650076018c01b802b0416013c2b18577022e014c6c78003006e00a40328063041600ec0158fb7049a3f1a029c50b26f2097c976865c809f000c01b802900ca018c105802b0076067c21481291f79010601480650006018c020820b006e000a020c159005201940018037007608849ff40298082019400180630052002c2bb850b006e464417d804e8053000c0208053006e0004032806300ee01d48c882ef011e107c01a832b005216a403885692f55023e0ac815f021a651c047810280eb000c0208077006e0004032803b00c601d4083817323225504177879d012a028a03ac0650006018c01b807480ef019401b806302fe01dc03a813680ef05640328063026a041401a80530e5e0372029c03700ca018c17e919080830194005800300c60d941c68077020a04d409b8037007600040fa804102fe04ec04780dd12e6014c0e28009219a3b1a047c72f0069010601b8001026e01940318135020a010c02080dd0376432c09f81da80ef000c04c803500ee030a038c109011e05bc0fa807080ef00dc00080650076002c03196e90096189c03b81b7083e02aa03bc0010b5264143d187c90fba53e430e8077095e02ae055815e8187019401a8037000200ec1c68063019207d48e390db02cd02f602580ab8ad22fb47cd409980ca002c1c685770a16013e0ae85a2808315dc285803730a2013c8f88e6680075984032803b0082000caa0817a8007019404c80ab017a010c07f80d3037604c40888003018603f401a400380ca65141c6877f0006049a069c09901a60106020804a81a75984032808b00763dfc295404180ca02ac04c9661017a0c340ab81110f3a1e9c9a48715008208aa05ed9bd007d02ae04c806500765984b2b80ab007e0704056c04b0a3257a4aba81f1082a5a12055d65700ca00ecb308157026202ac33481592e220c440bd874700861c4c07f804b10ae0912055c1312cae07ccb2b8065007602ac17982f101fe030c01096df027a05f409c40ab82ae5984b2b80650076044418a873f2692028c0bd8043009603fc28c99310d6a08aa051c5170d121b52020c1310076162c0bd813d0082215c07f409980ca000401d811102ae59840458a4f0f461e743ee9349009600d42d484af2dfa09fa032c0652a0501fe7a481d880cb019403f93a9014659ec01a804b033a12bc01b8001083e02f40d685172dae060c04c97bf2e620782051c0652752067405e81ad00fe04540b68035006e0004344804b0746162c2b180eb0a1602aa032c065006e000403480a3025e02b40fa80bd035a145c08f81b081471b14032c11d013604340518115059200dc0008065036e0254bed401f85ea007a057c0af03fa083c72c40af8432397a048d413064d01fe025807f02fa00d4a8180d301220004057965104b2067404cc5a92a6e02643ef81871a0102be03f817d0122000401a9503015e02f40c393a9033a293c9a592e4815f43b40c8407faa06034c1db8259076a0bbcacc8091000200d42d480990052061c0ce84af0c45016e704810f0289010e02d80bd00b600dc000807f00820c3401d804b0086059c0b5810d037e0bc428c868b0e7e025436a4043807600dc0008043052a04d2021c03b000207e402182f1026e107c0994043800207e401d830d015e0c5402187450e6a01ac1619046815f107c18a96d10e8e1e9405740958b5200d202dc07f00b6030c088868b2cc2012c28c804105e204f40d2830d006a070479787e90e7e105436a85ab0b5206ec00081b901e20054bc6407f8d3a0c0c03f96df2e260f2c11283630282050c0c7407f817a540a02dc05b06061a7432595032dbe53541e5933706c60b2c0a0818e80b70104361811d0c961b0c08382450c9602942e7404180fe036c02d80bd001600dc34c82fd0081016e06d807f05fa016ca8182cb01b24cb404a820d0032063a06dc07f01b6540c1228159007602940298009032618fc06c831f1e99036e03f82fd017a00dca1480d985fa074c7a8975d1fd6110205ec09901b501fe03f96f72cbe5ac4b33803b00965c7c0d099050f461e34b7684af006902560168309265e077c454818e80ef019408e405bb40a061201fc03f0302016c101804b006a12e401d863f032604a405e405b832e016c2868181007e17443f78427084a442c4528433052e0e1c4958095210236d202dc03f01b2016c025803b0c7e06e401a84b9032612bc8158273003600b4071812c80b7036401f804b006a12e431f819300b60b6c0ea829700ee4de40dc84af1c92482a02dc03f030203643f7805b034e) (q (ReplayFast.packedGroup 6 0x60c401b801f004200a402880410516009458281f70bf2079c03c80068083005c02886c519ed00a6014803b002e01443628cf7006e3422014c01700520144b3a8017000200541c780510af2012c3628017000201445bf94252856002467f875517b500a60008029008215e40128b05112a07dc18b942b0e8a06ac67f4041802e59da014c017000201441b28021002a5534014403f802e0d9400a802100a22dfc1b38b048077005c0364039853a33fa014cb7706ce2bda012c069002f00040d18039002e018c01f40178072018c000805300ae005c01c934d007600a4012875f02520e441b280490ac60194092804103e236ac0788b7119a207ec80a4057800200ec012805306ca012400b856300ae0bc477d80f1009a332a02bc00100520094029875f07220164024403b800200940298017072201242b189ab0076285c0fb804d011100ee012807900521d7c094934d1b4e07ec0328a1c8073000401280530722012400b8563007200dc01d803f00ae25fc4d581f30111015e000802500a60e441b28049002e158c77d8dab05e207cc522403f80d6000201dc0790002005c014802500a600e401b875f007604a41c8833900ae01d46d39367031207b422b8d9c807700e401b8025009207cc53d80f114e100e6024803f007201bc07882d68073000401f8029041604a400b803b007207bc0f58d8f29023f0201dc029041604a401d8fc6807f00040148053041604a41c8801706ca0124038807726ea50cc01f8fc704ee209c0708914807f000403a8053005204a41c88039007e09349e38fb680ef00a40948fbd007246ea03ac0290252363c01c8e1280e30004029839106ca012400b8563005228bc03789fb0c8101ae01d801700a60ce4012839106ca01242b18b7b19ce01e4797813b02aa1d1a012c001034600ec014806b035204a4012406b8002068c01d806b00a60e441b2804903ba01e403880e5148101c6000803b034601e40ee801700a60ce403583650092158c1788f2f029a1d1c53b87032f8501be0248029016901ae0008017009200a4361808680cb0004029839103120004029839102ca005a012c1dd00f2369a00ed8f12902020c0408ff31ff2031c00e802508aa3fd2029c0010346014a02fc6ad000101665b882951731012600081a30091013e14885b2809300040248029007604a40298391009e63c42149331006e052403c8da71b120774587813b156d013e0008017005204a4024803b00f2013c80c8d9b2b6e5204807820f2025013e000802900f2005c02983910d5204a4024803b00ae369c0f681ef1b3a36840eb915501ce06240274057ab6e520402b902103de406a02bc1ed004a40ba029c001005204a40248017007605640298ff300f2365cadb94811fea00947fc4053805204a401d815931e201e46cb404f809200a405c807915de2c2457d8ab101e2025a024c0010af2005a021d54d00010106233803f835e03a201cc1dd01721d7c01b8826806b40341268d988063048415a80068057617c11e802b24b1002e005800907b500ae103925c8037554c000401580024bec00a8029003e0024007815900f2006c4af80b91cbd006e0008015003e00a4004807902b2003c00d80370406015417289492c72222c7218215059a00c200ac0150053078c00040158002007c00a83db25f60022013c001001215f417e801f0861005600a801fafc6000200ac0012a9a00540a9831b02d2625a00ad929002a15f4007809c802b00540ba816100dd006e52e8000802b06d492f400f8d5e0004024800f001600241ed8023031656040408083105a1a5400d80c5043e0c9c33c829904d600540238060802b21ac4cf8949023e097a009c3390001002600080150d2a1084c7095810002056400780150d2a1084349829300260024005820500b2092405780fb00f500560008013002a072cc70401580020c7c3564013800209c498a4009800209c4000954d00020bf419098e100ae002c0078205340a0024349845908ae035c017818f29a10026a3a8ad31ba65d9c06b935127a90016300895e80071acc000c0650006007c004800b0026047408282cd02b20014302860d03760004086803b004e005408481952a8215a43d187a70e6a1c140bc824700d6026a013c027001500160048013020a001408485690006007c08e82cd00ca192c01d95410f461cd4025809b014a21b4140817d03060964a62810a800b004c0028107000600a40dd810d006a1f44025402980ca000c004801f00260474021810b000a0b34005801500560002002c0090026000c00f811d059a0194ca1877f005200e40048065071a002c001864b000a064a014c06500120e34ca1801302b2002c00f80030c9600a4bb9803f000a07fc93d855f31ea0634911403f803e000c032800932861dfc009811d059a00e6000961d29aa042c015cdb7006900a60328009071a004c0ac8003003e04741669234802b005405d400980125994001401f80061b0c00f8105021a019400481c9337a0004001860d0076022c6b48034803f000c325803f00c9004e36180028013000c361810d02b2000c325800902ee0914032803b03e6509c13a400980061b0c032803b061a192c01f80cf2cc200040ac80ac800700a409480650006018c01480370056082c01d8f97009e142c7e080ed0026363c00f80090069) (ReplayFast.packedGroup 6 0xd201fc01b0016009c01f801f01a601ac58e403f8026006c04a800b0086012409880e104360234009806d0019006e005803f00fa007c04a801301c201d400d80550436021c046c13b01d615a47f699292119021e302806e80ab3fbc9299929211e056c89e403f800601f2005c07d0006025401f800b00e2021c028800d0ad20234008805501c2020c3029252811b1b0c00540878d96002a040d0731eda423c02f822f20cd01f60138028807f009c00f8028806b025401980471f42017c88d91350482456a019c07d00be00d47f4402f807e02da005c00b00f600ba005c027001600ac14680270016004c0198049005100ce015801301c2039406b809500d20354036813b008a15a4019406d80260e7a022d0bf211a08d483d402b80260144057800d003e0124098806901aa15a404b80e10ffe027a005c013005e0384072807500f602ec06b802b00a2022c04b800d013e002c02282170ad24a74b9e91f4805700bc03d802b007f2cfcc44402b805e01ec072809501ae02ec01f806d00be00ac7f4406d805e038403d80e5012a035c05d803f00be40247f482c9024900fe070812c805f009c0098049165e1b140574027804e01b404380d301ca0144009800d0ad2145c01f808d016a4d340178093010100be06980db01ca004c18180a90b42166c0258ad30b1600ba046c05103ee0134068406d8d8600fa013c03f010e01b401340878d8a00fa018c1cd006100fe0368087011a034c01f408781d601b418686cb175e034c043403f807e0142043c08701b501b6178806d00a2023c08e406d81d659bc3a387a52c8e043cb3787470f4a591c03680dd021f1b2c1cf40e783d63eba017c0e7005e4adc1008e8481cf4b4c74f8209258102de02280968007000c08640ab946a02ba02dc0f103d2048405b403b803e3764c788da68017002c2e9801f01cd002e31686c5021e016c01d80bf001502968fc96452c7201f2005c037001e0cac005800900a20cac2e98217014a04dc03c81e91cee049c71240a58072014201dc00f0656002c00481fb008a00ea02dc6c50c6218b4052810f0d8a0cac318803700e20034064813b0b4e085c300805b05fa01a4084907e80b70cac055812f05f2016a087c10f0c62265a093d4330445049601b856903d201c4542403980f200e208ec0130019045e2b180da80b71a1c02d874d0fd601c4006851700a1043e18680238656010a001c023000500c60ac803081df0564077410d824e000a05fc0bf000503660ac828881a3056406840d7823a000a06ac973000502de0ac9532811f0564b88407381b2000a02fc31f0005016e0ac833280af007c0054043811e000a017c20f03fa3a52016c037005100ae02882c9336d00767d790e31f3a0d5c11a8f9880371b0c00840198266000a00ac00713fd000e02b8043000600dc00a801d029258f400c801b32b611ba001c043003a0524087802f005a052c06b80d52e1264a4a6d800300be0334113864708b60ed40ac81cf0202625a001c01d022e000a012c1c300b602ea00ec00301c2010c109815900e6010c00180e1003a101c22c810d0056394200ec003002a007444a804301c2009484b814f2289009644f81e50049007600a80030252038400e801503a101ce00a80030252010c07080b702b201ca05bc89504ee0f0c05b811f00a1046e760811a821702c409240f5851a025a067c0f502162dd2011c0cf0046047209bc0fd009a040a09ac051009a03c40624133823a0392013c6c3012d005e00b8026800b005c00240b7802e02da000c19b0001016e00b805a815302a400040f5802e03d2043c087000104c6129800080ab005c02a8000825f005c9d94045802e0112096d4cb0001049e0e580008023005c00840bf817e0002092c0173095047600b82c6822f207c0004115802e0f62058c0170161044600b8560821b005c472410b802e2cd2084c0171c11041e00b89c4820b005c4cf4103802e257a080c017111503fe00b962481fb005c43540f7802e5a4a079c01730c503b60008017308903ae00b8c2481d3005cb6940e7802e6262072d7070001038e00b96fa81c315f400040dd8af2000206dc6ab00010366354800081a71a5c00040cf8d2a0002066c6930001032e00b89a08193005c623400d802e0032028c01700a1031e00b89c2818b005c60940c3802e261a060c017139502ee00b83da816b005c62440b3802e2b32057c01715a102b600b8aca8157005c5df40a5802e3152051c0171889027e00b8c4e813b005c5a8409b802e2a9204cc017169d025e00b8b54812b005c172408f802e0e52046c01716b1022e00b8c5c8113005c6264083802e314a040c017178101eec18800080ef0004a128ace80eb609c0004071a84a0002037c00106720332036d423000101ae0009707017101a600b801f0409019600b826480c7001c4c64059802e032a02bc8450001014ea1580008093008c00a403f80020c3404386aa807701e4736403983d239a2014c0172cd5009600b821c800f000400b8007004a2dfc0148b050076342401b8055007233da014c0170002001c0128b7f007e00a42978051002a008cc1381cd027603cc02483310e9e1d8c36583eb1a120b0ca074049802e000400a8023304e03cc435820512e6413a010c001002a008c101857d2995001e00b8c25002e01440e680170002))) (q (ReplayFast.packedGroup 5 0x26409180d3025203940fd81350852406200bc01b002e004c00cc6c51435005e003800b01ae045c00b80308027004c02886c50026005200bc0e500f1004e00580d701ca00f402681e9173d002e00b800b002600dc12e401380265bbc00b40138052004c00c80b9003a2c14592804d0b4e07a458d8b052e1a267200ec6c5002d004e03a80b900f203340768013132e16a40298563002e00046fe81cd00c604a44c78da71ede019a000c0011065006e01b8002802f00b40568997003202e4028804d2af21f2c3d2801700a602cc074801a802f005c028401b815a02e4028804d2af21f2c3d287c30f9e16a4be9809b01a6036c00bc5632e1a030a008c079085239ea005c64b0051000e00181190022007c005810b003e02ec0348021003a1202005c017000603ac08f8011003e0464012800905fa01a40e981090036032c00980e1001a002c09d8044804b00940018011003e03ac08f8104804b005c0018011002604340058073004a39a40b19156804b002c02391568043007c012401d803e02ec079802e802f1b2c00b401b803e01940884017800603ac08f86c5145500460148003024203aa005c0510ad20032001c0110d86005c008802700062c9430289970c7e18a4094903a8007007400b800b0006004400f800905fa01a4084801301c2008468f8d4d173a181400d401d802e0044013801d01ae2c9458280e503d2466457a401d8022005c0018013003e0bf408480690012038402c860d00362e945bf8b750ad2466200dc13b217e41fc2b48664802f000c008802700ea0024021807903ba02a401d804f2032560473d400380fa000c03e801f0022002c00981310042005c009801b003a15a402c401d817603f431f84732541006e3068605010e15a4679401780fa002c009802101c204c400f80bb0022005c804929b3252086c73c8086802f03f408081032332033a008c0270052002c00f801100360bf4034810900560ef41d98267006603fc00b81d3003a0fa40408fcb065e03d200bd31d01f2005a019c00b00360bf401583bd0766099c034803300ca03dc01a402b8036007c034802b0066045405881111232019407d8035802e074a019c46d00be0282015c06905fa007c01580f3263a00be98981d28057002c1d9804704ce03fc030401b803e002c05d802f003600cc9bc80471f42017c11480de8037007c01780bb003656749da941332d1006e0588003003e00bc05d801301c2052c08940118026007c04b808b00a202f4006400b804e006c00580ab006a00ac00586c50021002e00d800b012a00fc7f78a3b234a046c00f8035001203840098054806b007c00d80bb005e) (q (ReplayFast.packedGroup 4 0xa003c00119fe020c00f8ba514420734077807100b9001600080e10002014c28580770b45000600b80070006014400c8015006e0004004800f003e040400281370021001e00380198262000200ac00100ae003c05f8038800f001c00a80eb006e0004004801f01fa1b1467b8b7f17b6029c03f4015800e000c0008009001e007c01b8429002a001409b80791cf5005601b84290002015c0fd8015009a4a4a00ac1fb0002015c007801f002a085c05240158852000402b800f003e2db403c80f11cc5001e000801f0012040402b800f000e33ec01b807919e610a44df8e62800f000400f80090202015c0078003006e10a400380791cc5001e0788cb28003006c00c8429001600340948001000e0134003812300410006001801908520034000801501c6002c02d86c505e226ba00ac6c50029000600e89e7025602e403c80011cf50076094804d0016048405c90188033003400c8129104e010400e8129104e10a40068021839a3e8a00ec00d001607a40e680e70061005e3258002801b005c0288013001601d4038807b001a5fd404e4017802e0144026800b003a031c05c80d8803b005c028800b020e0a5200bc089018a004c05180c900a20334029800b0242039406e8085001a1e749a496b90095004e011801700a2004c005801b0182) (ReplayFast.packedGroup 1 0x180050002006c0064001800201d400380130006001600080e5281e19cc00293b50121001e362800119fe001c005807b00de5fd45d24005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37779 : (runProg 6 (evenMask 217) (s37779,get4 s37779 0) p37779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s37779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,Z7137,(R u1 Z3 1)⟩,⟨Z907,(R (R Z5021 u78 78) u109 109),(R Z7610 u116 116),Z907⟩,⟨(R u1 Z1675 1),Z5592,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2670 20),Z6794,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4332 u106 106),Z7232,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5279,Z7758,(R (R Z1100 u30 30) u54 54)⟩,⟨Z1836,(R Z5676 u117 117),Z1836,Z1836⟩,⟨(R u57 Z3020 57),Z6864,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4575 u106 106) u117 117),Z7356,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5379 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u48 48),(R (R Z5783 u106 106) u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3433,(R Z6941 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z605,(R Z4935 u78 78),Z7490,Z605⟩,⟨(R u20 Z1409 20),(R Z5473 u109 109),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2310,Z6726,Z2310,Z2310⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4074 u78 78),(R Z7156 u116 116),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5050 u78 78) u127 127),(R Z7650 u116 116),(R Z966 u84 84)⟩,⟨Z1734,(R Z5612 u106 106),Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),Z6812,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z265,Z4411,Z7257,Z265⟩,⟨(R u7 Z1139 7),(R Z5311 u127 127),(R Z7796 u116 116),(R u7 Z1139 7)⟩,⟨Z1866,Z5700,Z1866,Z1866⟩,⟨Z3071,(R Z6883 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),(R Z4628 u109 109),(R (R Z7409 u80 80) u116 116),(R u12 Z456 12)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5407 u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5807 u117 117),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3509,Z6964,Z3509,Z3509⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4953 u78 78),Z7516,(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6743,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3710,(R Z7073 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u109 109),Z7175,(R u1 Z41 1)⟩,⟨(R u20 Z983 20),(R Z5212 u106 106),(R Z7703 u116 116),(R u20 Z983 20)⟩,⟨Z1791,(R Z5630 u109 109),Z1791,Z1791⟩,⟨(R (R Z2873 u117 117) u127 127),Z6828,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,Z7289,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5338,(R Z7830 u116 116),(R u71 Z1175 71)⟩,⟨Z1928,(R (R Z5724 u102 102) u127 127),Z1928,Z1928⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6899 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z535,(R Z4691 u127 127),(R Z7444 u80 80),Z535⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨Z2217,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2217,Z2217⟩,⟨Z3564,Z6992,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),(R Z4979 u78 78),(R Z7562 u116 116),(R u71 Z746 71)⟩,⟨Z1557,Z5518,Z1557,Z1557⟩,⟨(R Z2584 u58 58),Z6759,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,Z7090,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4276 u106 106),(R (R Z7200 u80 80) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5249,Z7738,Z1044⟩,⟨Z1820,(R (R Z5653 u102 102) u106 106),Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z6847,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4506,Z7308,(R u7 Z336 7)⟩,⟨Z1228,Z5358,Z1228,Z1228⟩,⟨(R u71 Z2007 71),(R (R Z5753 u106 106) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z556 12),(R Z4726 u127 127),(R Z7464 u80 80),(R u12 Z556 12)⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨Z2241,(R Z5869 u117 117),Z2241,Z2241⟩,⟨Z3613,(R Z7036 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z4999 u78 78),Z7591,(R u65 Z845 65)⟩,⟨(R Z1604 u127 127),(R Z5558 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2637,Z6776,Z2637,Z2637⟩,⟨Z3823,Z7111,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7141,(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R Z5027 u78 78),(R Z7621 u116 116),(R Z911 u84 84)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2676 20),Z6798,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4352,Z7241,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5284 u127 127),(R Z7766 u116 116),Z1105⟩,⟨Z1844,(R Z5681 u109 109),Z1844,Z1844⟩,⟨(R u57 Z3030 57),Z6868,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4583 u106 106),Z7366,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5384,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2064 112),(R (R Z5787 u106 106) u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3445,Z6947,Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z4940 u78 78),Z7495,Z623⟩,⟨(R u12 Z1413 12),Z5478,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3670,Z7060,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4083 u78 78) u106 106),(R Z7161 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5054 u78 78),(R Z7680 u116 116),(R u20 Z971 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5616 u106 106) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2826,(R Z6816 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4428 u102 102),(R Z7263 u116 116),Z270⟩,⟨(R u7 Z1146 7),(R Z5316 u102 102),Z7808,(R u7 Z1146 7)⟩,⟨(R Z1870 u116 116),(R (R Z5704 u117 117) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3107,Z6887,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z4639 u109 109),(R Z7414 u80 80),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5413 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2160 u58 58),(R Z5811 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3522,(R Z6969 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R Z4961 u78 78),Z7522,(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5504 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6747,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,(R Z7077 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,Z7185,(R u65 Z62 65)⟩,⟨(R u20 Z987 20),(R Z5221 u127 127),Z7717,(R u20 Z987 20)⟩,⟨Z1797,Z5640,Z1797,Z1797⟩,⟨(R (R Z2877 u117 117) u127 127),Z6833,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4468 u127 127),(R Z7294 u80 80),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R Z5344 u109 109),(R Z7835 u116 116),(R u20 Z1193 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5738 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6904,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4700,(R Z7448 u80 80),(R Z543 u76 76)⟩,⟨Z1376,(R Z5433 u106 106),Z1376,Z1376⟩,⟨Z2223,Z5854,Z2223,Z2223⟩,⟨Z3570,Z6997,Z3570,Z3570⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4983 u78 78) u109 109),Z7572,(R Z754 u80 80)⟩,⟨Z1574,Z5529,Z1574,Z1574⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6763,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3780,Z7095,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4283 u109 109),Z7206,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5258 u102 102) u106 106),Z7743,Z1054⟩,⟨Z1824,(R Z5660 u102 102),Z1824,Z1824⟩,⟨(R u57 Z2946 57),Z6852,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4532 u102 102),Z7321,(R u7 Z341 7)⟩,⟨Z1232,(R Z5362 u127 127),Z1232,Z1232⟩,⟨(R u71 Z2016 71),(R Z5759 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z560 12),(R Z4730 u127 127),(R Z7473 u80 80),(R u12 Z560 12)⟩,⟨(R u20 Z1396 20),(R Z5453 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u12 Z2246 12),Z6713,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3633,Z7040,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5006 u78 78) u102 102),(R Z7595 u116 116),(R u65 Z853 65)⟩,⟨Z1614,(R Z5576 u127 127),Z1614,Z1614⟩,⟨Z2656,(R Z6781 u80 80),Z2656,Z2656⟩,⟨Z3833,Z7119,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4058 u78 78),Z7146,(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R (R Z5033 u78 78) u109 109),Z7626,(R Z916 u84 84)⟩,⟨(R u65 Z1703 65),(R (R Z5600 u102 102) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2681 20),Z6803,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4372,Z7247,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5300,Z7772,(R (R Z1124 u94 94) u118 118)⟩,⟨Z1849,(R (R Z5686 u109 109) u127 127),Z1849,Z1849⟩,⟨(R u57 Z3034 57),(R Z6872 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4591 u109 109),(R Z7393 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5388,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2076 112),(R Z5793 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3454,Z6951,Z3454,Z3454⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4944 u78 78) u109 109),Z7500,(R (R Z649 u78 78) u109 109)⟩,⟨Z1427,(R Z5485 u109 109),Z1427,Z1427⟩,⟨(R Z2426 u48 48),Z6735,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3689,Z7064,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4103 u78 78),Z7166,(R u65 Z33 65)⟩,⟨(R u20 Z975 20),(R Z5198 u106 106),Z7689,(R u20 Z975 20)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5621 u117 117),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2836,Z6820,Z2836,Z2836⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4448,(R Z7270 u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1161 71),Z5321,(R Z7821 u116 116),(R u71 Z1161 71)⟩,⟨Z1893,(R (R Z5711 u102 102) u106 106),Z1893,Z1893⟩,⟨(R (R Z3121 u116 116) u122 122),Z6891,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z493,(R (R Z4646 u109 109) u127 127),(R Z7428 u80 80),Z493⟩,⟨Z1362,(R Z5417 u127 127),Z1362,Z1362⟩,⟨Z2194,(R Z5815 u127 127),Z2194,Z2194⟩,⟨Z3528,Z6976,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z4966 u78 78),Z7532,(R u7 Z716 7)⟩,⟨Z1487,(R Z5508 u127 127),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R Z7081 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4254,(R Z7191 u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z991 20),Z5235,Z7726,(R u20 Z991 20)⟩,⟨Z1808,Z5645,Z1808,Z1808⟩,⟨Z2888,Z6839,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4478,(R Z7298 u80 80),(R u71 Z328 71)⟩,⟨(R u20 Z1201 20),Z5349,Z7845,(R u20 Z1201 20)⟩,⟨(R u7 Z1986 7),(R Z5744 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z548 12),(R Z4711 u117 117),(R Z7452 u80 80),(R u12 Z548 12)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨Z3579,Z7005,Z3579,Z3579⟩⟩,⟨⟨Z811,(R (R Z4990 u78 78) u127 127),Z7579,Z811⟩,⟨Z1584,(R Z5540 u102 102),Z1584,Z1584⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6767,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3786,Z7100,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4300 u117 117),Z7215,(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z1074 u117 117),(R Z5265 u102 102),Z7747,(R Z1074 u117 117)⟩,⟨Z1828,(R Z5666 u106 106),Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4545 u102 102),Z7325,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5369 u102 102) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,(R Z6933 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R Z4922 u78 78),(R Z7478 u80 80),(R u12 Z564 12)⟩,⟨(R u12 Z1400 12),(R Z5461 u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2257 12),Z6717,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3644,Z7044,Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z5012 u78 78) u106 106),Z7599,Z864⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5583 u117 117) u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2660 u116 116),(R Z6785 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3841,Z7128,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4064 u78 78),(R Z7150 u116 116),(R u65 Z21 65)⟩,⟨Z943,(R Z5045 u78 78),(R Z7632 u116 116),Z943⟩,⟨Z1723,(R (R Z5607 u102 102) u127 127),Z1723,Z1723⟩,⟨(R u20 Z2686 20),Z6807,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z247,(R Z4392 u109 109),Z7253,Z247⟩,⟨Z1129,(R Z5306 u127 127),(R Z7789 u116 116),Z1129⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R u121 Z3058 121),Z6878,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4614,(R Z7400 u80 80),Z440⟩,⟨Z1316,(R (R Z5396 u109 109) u127 127),Z1316,Z1316⟩,⟨(R u57 Z2089 57),(R Z5803 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3501,Z6959,Z3501,Z3501⟩⟩,⟨⟨Z654,(R Z4949 u78 78),(R Z7510 u116 116),Z654⟩,⟨(R (R Z1444 u76 76) u84 84),Z5496,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6739,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3694,(R Z7069 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u78 78),(R Z7170 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z979 20),(R Z5207 u127 127),Z7697,(R u20 Z979 20)⟩,⟨Z1787,(R Z5626 u109 109),Z1787,Z1787⟩,⟨Z2850,Z6824,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z312 7),(R Z4456 u117 117),(R Z7281 u116 116),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),Z5325,(R Z7825 u116 116),(R u71 Z1169 71)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5716 u102 102) u106 106) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u64 Z3220 64),Z6895,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4680 u117 117),(R Z7438 u80 80),(R u12 Z500 12)⟩,⟨Z1366,Z5422,Z1366,Z1366⟩,⟨Z2209,(R (R Z5827 u109 109) u127 127),Z2209,Z2209⟩,⟨Z3534,Z6983,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R Z4974 u78 78),(R Z7537 u116 116),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5512,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2560,Z6755,Z2560,Z2560⟩,⟨Z3750,Z7085,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R Z7195 u80 80),(R u65 Z70 65)⟩,⟨Z1023,Z5245,Z7733,Z1023⟩,⟨Z1816,(R (R Z5649 u117 117) u127 127),Z1816,Z1816⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6843,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4496,(R Z7302 u80 80),(R u71 Z332 71)⟩,⟨Z1217,(R Z5353 u106 106),(R Z7851 u116 116),Z1217⟩,⟨(R u7 Z1993 7),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3333,(R Z6915 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4720 u117 117) u127 127),(R Z7458 u80 80),(R u12 Z552 12)⟩,⟨Z1388,(R Z5442 u127 127),Z1388,Z1388⟩,⟨Z2237,(R (R Z5865 u117 117) u127 127),Z2237,Z2237⟩,⟨Z3594,(R Z7025 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4994 u78 78) u109 109),Z7587,(R u1 Z825 1)⟩,⟨Z1600,(R Z5549 u106 106),Z1600,Z1600⟩,⟨Z2623,Z6772,Z2623,Z2623⟩,⟨Z3803,(R Z7105 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4316,Z7220,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1079,(R Z5271 u106 106),(R Z7752 u116 116),Z1079⟩,⟨Z1832,(R Z5670 u106 106),Z1832,Z1832⟩,⟨(R u121 Z2963 121),Z6860,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4567 u106 106),Z7331,(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5374 u106 106) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,(R (R Z5779 u106 106) u117 117),Z2042,Z2042⟩,⟨Z3425,(R Z6937 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z570 12),(R Z4928 u78 78),(R Z7485 u80 80),(R u12 Z570 12)⟩,⟨(R u20 Z1405 20),(R (R Z5465 u106 106) u109 109),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u112 Z2274 112),Z6721,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3651,Z7050,Z3651,Z3651⟩⟩,⟨⟨Z882,(R (R (R Z5017 u78 78) u106 106) u117 117),(R Z7603 u116 116),Z882⟩,⟨Z1659,(R Z5587 u102 102),Z1659,Z1659⟩,⟨(R Z2664 u116 116),(R Z6789 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3860,Z7132,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7138,(R u1 Z5 1)⟩,⟨Z908,(R Z5023 u78 78),Z7612,Z908⟩,⟨(R u65 Z1689 65),Z5593,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,Z6795,Z2672,Z2672⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4334,(R Z7236 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5280,(R Z7761 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1837,Z5677,Z1837,Z1837⟩,⟨(R u57 Z3021 57),Z6865,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4576 u106 106) u117 117),Z7358,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5380 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),(R (R Z5784 u106 106) u117 117),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3437,(R Z6942 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z609,(R (R Z4936 u78 78) u127 127),Z7491,Z609⟩,⟨(R u12 Z1410 12),Z5475,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4076 u78 78),Z7158,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z5051 u78 78) u117 117),Z7651,(R Z967 u84 84)⟩,⟨Z1735,(R (R Z5613 u106 106) u117 117),Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),Z6813,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4416,Z7260,Z267⟩,⟨(R u7 Z1141 7),(R Z5312 u127 127),Z7798,(R u7 Z1141 7)⟩,⟨(R Z1867 u116 116),(R Z5701 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u64 Z3088 64),Z6884,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z459,(R Z4631 u109 109),(R Z7411 u80 80),Z459⟩,⟨(R (R Z1337 u94 94) u122 122),Z5410,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2151,Z5808,Z2151,Z2151⟩,⟨Z3512,Z6965,Z3512,Z3512⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4954 u78 78),Z7518,(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6744,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3712,(R Z7074 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,Z7178,(R u1 Z42 1)⟩,⟨(R u20 Z984 20),Z5216,Z7704,(R u20 Z984 20)⟩,⟨Z1793,(R (R Z5631 u109 109) u127 127),Z1793,Z1793⟩,⟨(R Z2874 u117 117),Z6829,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R Z7290 u116 116),(R u71 Z320 71)⟩,⟨Z1182,Z5340,Z7831,Z1182⟩,⟨Z1931,(R (R Z5726 u102 102) u109 109),Z1931,Z1931⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6900,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z538,(R Z4692 u127 127),(R Z7445 u80 80),Z538⟩,⟨Z1373,(R Z5430 u127 127),Z1373,Z1373⟩,⟨Z2219,(R Z5835 u109 109),Z2219,Z2219⟩,⟨Z3566,Z6993,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4980 u78 78) u102 102),(R Z7566 u116 116),(R u71 Z748 71)⟩,⟨Z1560,Z5519,Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),Z6760,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z7091,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4278,Z7202,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5255,(R Z7739 u116 116),Z1046⟩,⟨Z1821,(R Z5654 u102 102),Z1821,Z1821⟩,⟨(R u57 Z2940 57),Z6848,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4508,Z7309,(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z5359 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5756 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z557 12),(R Z4727 u127 127),(R (R Z7466 u80 80) u116 116),(R u12 Z557 12)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2242,(R (R Z5870 u117 117) u127 127),Z2242,Z2242⟩,⟨Z3616,Z7037,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),(R Z5000 u78 78),Z7592,(R u65 Z847 65)⟩,⟨(R Z1605 u127 127),(R Z5564 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2651,(R Z6777 u116 116),Z2651,Z2651⟩,⟨Z3824,Z7112,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7142,(R u1 Z13 1)⟩,⟨(R Z912 u84 84),(R (R Z5028 u78 78) u127 127),Z7622,(R Z912 u84 84)⟩,⟨(R u65 Z1698 65),(R Z5597 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,Z6799,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),Z7243,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5289 u109 109),(R Z7768 u116 116),Z1108⟩,⟨Z1845,(R Z5682 u109 109),Z1845,Z1845⟩,⟨(R u57 Z3031 57),Z6869,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4584 u106 106),Z7367,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5385,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2073 112),(R (R Z5788 u106 106) u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3446,Z6948,Z3446,Z3446⟩⟩,⟨⟨Z625,(R (R Z4941 u78 78) u102 102),Z7497,Z625⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5479,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨Z3674,Z7061,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4084 u78 78) u106 106),Z7162,(R u65 Z30 65)⟩,⟨(R u20 Z972 20),(R (R Z5055 u78 78) u127 127),(R Z7683 u116 116),(R u20 Z972 20)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5617 u109 109),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2827,Z6817,Z2827,Z2827⟩⟩,⟨⟨Z271,(R Z4431 u106 106),Z7265,Z271⟩,⟨(R u7 Z1148 7),(R Z5317 u106 106),(R Z7810 u116 116),(R u7 Z1148 7)⟩,⟨Z1874,Z5705,Z1874,Z1874⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6888,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4642 u109 109),(R Z7419 u80 80),(R (R Z490 u76 76) u106 106)⟩,⟨Z1341,(R (R Z5414 u117 117) u127 127),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5812 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3524,Z6970,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R Z4963 u78 78),Z7528,(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5505 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6748,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R Z7078 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4250 u127 127),(R Z7186 u116 116),(R u65 Z63 65)⟩,⟨(R u20 Z988 20),Z5222,(R Z7721 u116 116),(R u20 Z988 20)⟩,⟨Z1799,Z5641,Z1799,Z1799⟩,⟨Z2878,Z6835,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),(R Z4472 u102 102),(R Z7295 u80 80),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),Z5346,(R Z7838 u116 116),(R u20 Z1194 20)⟩,⟨Z1977,(R Z5740 u102 102),Z1977,Z1977⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6905,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4704,(R Z7449 u80 80),(R Z544 u76 76)⟩,⟨Z1377,Z5434,Z1377,Z1377⟩,⟨Z2224,Z5855,Z2224,Z2224⟩,⟨Z3572,(R Z6999 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z759 12),(R Z4985 u78 78),Z7575,(R u12 Z759 12)⟩,⟨Z1580,Z5530,Z1580,Z1580⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6764 u80 80),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3782,Z7096,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4284 u109 109),Z7207,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z5259 u102 102),Z7744,Z1070⟩,⟨Z1825,(R Z5661 u102 102),Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z6853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4535 u102 102),Z7322,(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),(R (R Z5363 u102 102) u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5760 u106 106) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,Z6927,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z561 12),(R Z4731 u127 127),(R Z7474 u80 80),(R u12 Z561 12)⟩,⟨(R u12 Z1397 12),(R Z5455 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2251 12),Z6714,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3635,Z7041,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5009 u78 78) u102 102),Z7596,(R u65 Z854 65)⟩,⟨(R Z1627 u30 30),Z5579,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2657,(R Z6782 u80 80),Z2657,Z2657⟩,⟨Z3835,Z7123,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4059 u78 78),Z7147,(R u1 Z18 1)⟩,⟨Z917,(R (R Z5034 u78 78) u109 109),(R Z7628 u116 116),Z917⟩,⟨(R u65 Z1704 65),(R Z5602 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2682 20),(R Z6804 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4376,Z7248,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5301,(R Z7774 u116 116),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨(R u121 Z3046 121),Z6874,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u109 109),(R Z7395 u116 116),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R Z5389 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2079 u102 102),(R Z5794 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3456,Z6953,Z3456,Z3456⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4946 u78 78),Z7501,(R (R Z650 u78 78) u109 109)⟩,⟨Z1433,(R Z5486 u109 109),Z1433,Z1433⟩,⟨Z2427,Z6736,Z2427,Z2427⟩,⟨Z3690,(R Z7066 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4104 u78 78),Z7167,(R u65 Z34 65)⟩,⟨(R u20 Z976 20),Z5199,Z7692,(R u20 Z976 20)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5622,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2838,Z6821,Z2838,Z2838⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4451,Z7273,(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1163 71),Z5322,Z7822,(R u71 Z1163 71)⟩,⟨Z1894,(R (R Z5712 u102 102) u106 106),Z1894,Z1894⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6892,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z494 12),(R (R Z4647 u109 109) u127 127),(R Z7429 u80 80),(R u12 Z494 12)⟩,⟨Z1363,Z5419,Z1363,Z1363⟩,⟨Z2196,(R Z5816 u127 127),Z2196,Z2196⟩,⟨Z3530,Z6978,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R Z4970 u78 78),Z7534,(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5509,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,Z7082,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4256,(R Z7192 u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z992 20),(R Z5236 u102 102),(R Z7728 u116 116),(R u20 Z992 20)⟩,⟨Z1813,(R Z5646 u127 127),Z1813,Z1813⟩,⟨Z2897,Z6840,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),(R Z4484 u109 109),(R Z7299 u80 80),(R u71 Z329 71)⟩,⟨Z1206,Z5350,(R Z7846 u116 116),Z1206⟩,⟨(R u7 Z1987 7),(R Z5745 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z549 12),(R Z4715 u117 117),(R Z7453 u80 80),(R u12 Z549 12)⟩,⟨Z1384,(R Z5439 u117 117),Z1384,Z1384⟩,⟨Z2232,(R Z5861 u127 127),Z2232,Z2232⟩,⟨Z3589,(R Z7007 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4991 u78 78) u102 102),Z7582,(R u1 Z814 1)⟩,⟨Z1585,(R (R Z5541 u102 102) u127 127),Z1585,Z1585⟩,⟨Z2613,Z6768,Z2613,Z2613⟩,⟨Z3787,Z7101,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4308,Z7216,(R u12 Z156 12)⟩,⟨(R Z1075 u117 117),(R Z5266 u102 102),Z7748,(R Z1075 u117 117)⟩,⟨Z1829,(R Z5667 u106 106),Z1829,Z1829⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4548 u102 102),Z7326,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5371 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),(R Z5774 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,(R Z6934 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z565 12),(R Z4923 u78 78),(R (R Z7481 u80 80) u116 116),(R u12 Z565 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5462 u102 102),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u12 Z2258 12),Z6718,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3645,Z7046,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5013 u78 78) u106 106) u109 109),Z7600,(R u20 Z875 20)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5584,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z6786 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3854,Z7129,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u78 78),Z7153,(R u65 Z22 65)⟩,⟨Z958,(R (R Z5046 u78 78) u127 127),Z7634,Z958⟩,⟨Z1724,(R Z5608 u106 106),Z1724,Z1724⟩,⟨Z2735,Z6808,Z2735,Z2735⟩⟩,⟨⟨Z261,Z4400,Z7254,Z261⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R Z7792 u116 116),(R u7 Z1132 7)⟩,⟨Z1859,(R Z5697 u127 127),Z1859,Z1859⟩,⟨(R u121 Z3059 121),(R Z6879 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4616,(R Z7402 u80 80),(R u12 Z444 12)⟩,⟨Z1317,(R Z5404 u117 117),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z5804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3503,Z6960,Z3503,Z3503⟩⟩,⟨⟨Z657,(R Z4950 u78 78),Z7512,Z657⟩,⟨(R (R Z1445 u76 76) u84 84),Z5497,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6740,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3696,(R Z7070 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4118 u78 78) u127 127),(R Z7172 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),Z5208,Z7698,(R u20 Z980 20)⟩,⟨Z1788,(R Z5627 u109 109),Z1788,Z1788⟩,⟨Z2857,Z6825,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4458,(R Z7285 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5326 u127 127),Z7826,(R u71 Z1171 71)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5720 u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u64 Z3221 64),Z6896,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4682,(R Z7439 u80 80),(R u12 Z503 12)⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨Z2210,(R Z5830 u109 109),Z2210,Z2210⟩,⟨Z3550,Z6988,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R Z4976 u78 78),(R Z7544 u116 116),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),Z5515,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,Z6756,Z2576,Z2576⟩,⟨Z3753,Z7086,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4272 u102 102),(R Z7197 u80 80),(R u65 Z71 65)⟩,⟨Z1032,(R Z5246 u127 127),Z7734,Z1032⟩,⟨Z1817,Z5650,Z1817,Z1817⟩,⟨(R (R Z2928 u118 118) u128 128),Z6844,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4500 u117 117),(R Z7303 u80 80),(R u71 Z333 71)⟩,⟨Z1222,Z5354,(R Z7852 u116 116),Z1222⟩,⟨(R u7 Z1995 7),(R Z5750 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3337,Z6918,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z553 12),Z4722,(R (R Z7459 u80 80) u116 116),(R u12 Z553 12)⟩,⟨Z1389,(R Z5443 u102 102),Z1389,Z1389⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨Z3595,(R Z7029 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z827 1),(R Z4996 u78 78),Z7588,(R u1 Z827 1)⟩,⟨(R Z1601 u127 127),(R (R Z5550 u106 106) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨Z3805,Z7106,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4322,Z7223,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R Z5274 u106 106),Z7753,Z1082⟩,⟨Z1833,(R (R Z5671 u106 106) u127 127),Z1833,Z1833⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6861 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4570 u106 106),(R Z7341 u116 116),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z5376 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u48 48),(R Z5780 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3427,(R Z6938 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z4929 u78 78) u109 109),(R (R Z7486 u80 80) u116 116),(R u12 Z572 12)⟩,⟨(R u12 Z1406 12),(R Z5470 u106 106),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2276,Z6722,Z2276,Z2276⟩,⟨Z3653,(R Z7051 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z895,(R (R Z5018 u78 78) u106 106),Z7604,Z895⟩,⟨(R u1 Z1663 1),(R Z5588 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6790 u80 80),Z2667,Z2667⟩,⟨Z3861,Z7133,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7139,(R u1 Z6 1)⟩,⟨Z909,(R Z5024 u78 78),Z7614,Z909⟩,⟨(R u65 Z1692 65),(R Z5594 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2673 20),Z6796,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4340 u109 109),Z7239,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5282,(R Z7764 u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1838,Z5678,Z1838,Z1838⟩,⟨(R u57 Z3022 57),Z6866,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4579 u106 106),Z7359,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5381 u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2061 112),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3439,(R (R Z6944 u80 80) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z620,(R Z4937 u78 78),Z7492,Z620⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5476,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6728,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3666,Z7058,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4080 u78 78) u102 102),Z7159,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5052 u78 78) u117 117),Z7652,(R Z968 u84 84)⟩,⟨Z1741,(R Z5614 u106 106),Z1741,Z1741⟩,⟨(R Z2745 u61 61),Z6814,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z268,(R Z4420 u127 127),Z7261,Z268⟩,⟨(R u7 Z1143 7),Z5314,Z7799,(R u7 Z1143 7)⟩,⟨(R Z1868 u116 116),(R Z5702 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u64 Z3089 64),Z6885,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4635 u109 109) u117 117),(R Z7412 u80 80),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1338 u122 122),(R Z5411 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5809,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3515,Z6967,Z3515,Z3515⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4956 u78 78) u106 106),(R Z7520 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6745,Z2507,Z2507⟩,⟨Z3713,(R Z7075 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,Z7179,(R u1 Z44 1)⟩,⟨(R u20 Z985 20),Z5219,(R Z7710 u116 116),(R u20 Z985 20)⟩,⟨Z1794,Z5638,Z1794,Z1794⟩,⟨(R (R Z2875 u117 117) u127 127),Z6830,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4466 u127 127),(R Z7292 u116 116),(R u71 Z321 71)⟩,⟨Z1184,(R Z5342 u106 106),(R Z7832 u116 116),Z1184⟩,⟨Z1937,(R (R Z5730 u102 102) u109 109),Z1937,Z1937⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6901,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4696 u117 117),(R Z7446 u80 80),(R Z540 u76 76)⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨Z2220,(R (R Z5836 u109 109) u127 127),Z2220,Z2220⟩,⟨Z3568,Z6995,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4981 u78 78) u106 106),Z7568,(R u71 Z749 71)⟩,⟨Z1564,(R Z5520 u127 127),Z1564,Z1564⟩,⟨(R (R Z2586 u54 54) u58 58),Z6761,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3776,Z7092,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4279,Z7203,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5256,Z7741,Z1049⟩,⟨Z1822,(R Z5657 u102 102),Z1822,Z1822⟩,⟨(R u57 Z2941 57),Z6849,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4510 u127 127),Z7311,(R u7 Z338 7)⟩,⟨(R Z1230 u84 84),Z5360,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5757 u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z558 12),(R Z4728 u127 127),(R Z7469 u80 80),(R u12 Z558 12)⟩,⟨Z1394,Z5451,Z1394,Z1394⟩,⟨Z2244,(R (R Z5871 u117 117) u127 127),Z2244,Z2244⟩,⟨Z3620,(R Z7038 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5001 u78 78) u127 127),Z7593,(R u65 Z849 65)⟩,⟨Z1606,(R (R Z5565 u109 109) u127 127),Z1606,Z1606⟩,⟨Z2652,(R Z6779 u80 80),Z2652,Z2652⟩,⟨Z3825,(R Z7116 u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R Z7143 u116 116),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5030 u78 78) u109 109),Z7623,(R Z913 u84 84)⟩,⟨(R u65 Z1700 65),(R (R Z5598 u102 102) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2679 20),Z6800,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4362,Z7244,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5290 u109 109),Z7769,Z1114⟩,⟨Z1846,(R Z5684 u109 109),Z1846,Z1846⟩,⟨(R u57 Z3032 57),Z6870,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4586 u106 106) u127 127),(R Z7368 u116 116),(R u65 Z424 65)⟩,⟨Z1288,(R Z5386 u117 117),Z1288,Z1288⟩,⟨(R u112 Z2074 112),(R Z5790 u109 109),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3447,Z6949,Z3447,Z3447⟩⟩,⟨⟨Z637,(R (R Z4942 u78 78) u106 106),Z7498,Z637⟩,⟨Z1421,(R Z5480 u127 127),Z1421,Z1421⟩,⟨(R Z2423 u48 48),(R Z6733 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3675,Z7062,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4092 u78 78) u109 109),Z7164,(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R (R Z5056 u78 78) u127 127),(R Z7687 u116 116),(R u20 Z973 20)⟩,⟨(R Z1761 u102 102),Z5619,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2830,Z6818,Z2830,Z2830⟩⟩,⟨⟨(R Z294 u78 78),(R Z4439 u109 109),Z7266,(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),Z5318,(R Z7813 u116 116),(R u7 Z1149 7)⟩,⟨Z1877,(R Z5706 u127 127),Z1877,Z1877⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6889,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4643 u109 109),(R Z7420 u80 80),(R (R Z491 u78 78) u106 106)⟩,⟨Z1349,Z5415,Z1349,Z1349⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5813 u117 117) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3525,Z6972,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z713 7),(R Z4964 u78 78),(R Z7529 u116 116),(R u7 Z713 7)⟩,⟨Z1484,Z5506,Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z6749 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R Z7079 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4251 u127 127),(R Z7188 u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z989 20),Z5233,Z7722,(R u20 Z989 20)⟩,⟨Z1803,(R Z5642 u127 127),Z1803,Z1803⟩,⟨Z2884,(R Z6837 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z326 71),(R Z4474 u106 106),(R Z7296 u80 80),(R u71 Z326 71)⟩,⟨(R u20 Z1195 20),Z5347,(R Z7842 u116 116),(R u20 Z1195 20)⟩,⟨(R u7 Z1981 7),(R Z5741 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,Z6907,Z3317,Z3317⟩⟩,⟨⟨Z545,(R Z4707 u127 127),(R Z7450 u80 80),Z545⟩,⟨Z1378,(R Z5435 u109 109),Z1378,Z1378⟩,⟨Z2225,(R Z5856 u127 127),Z2225,Z2225⟩,⟨Z3574,Z7000,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z770 12),(R Z4988 u78 78),(R Z7576 u116 116),(R u12 Z770 12)⟩,⟨Z1581,(R Z5531 u127 127),Z1581,Z1581⟩,⟨(R (R Z2610 u116 116) u122 122),Z6765,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3783,Z7097,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4294,Z7211,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5262 u102 102),Z7745,(R Z1072 u117 117)⟩,⟨Z1826,(R (R Z5662 u102 102) u127 127),Z1826,Z1826⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6854 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4536 u102 102),Z7323,(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),(R Z5364 u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5765 u106 106) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,Z6928,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z562 12),(R Z4732 u127 127),(R Z7475 u80 80),(R u12 Z562 12)⟩,⟨Z1398,(R Z5458 u102 102),Z1398,Z1398⟩,⟨(R u12 Z2252 12),Z6715,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3641,Z7042,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5010 u78 78) u102 102),Z7597,(R u65 Z856 65)⟩,⟨Z1637,(R Z5580 u127 127),Z1637,Z1637⟩,⟨Z2658,(R Z6783 u80 80),Z2658,Z2658⟩,⟨Z3837,Z7124,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4060 u78 78),Z7148,(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5035 u78 78) u109 109) u127 127),(R Z7630 u116 116),(R u20 Z922 20)⟩,⟨Z1712,(R Z5605 u102 102),Z1712,Z1712⟩,⟨(R u20 Z2684 20),Z6805,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4380 u102 102),Z7249,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5302 u127 127),Z7777,(R (R Z1127 u94 94) u118 118)⟩,⟨Z1853,(R Z5694 u117 117),Z1853,Z1853⟩,⟨(R u121 Z3047 121),Z6875,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R Z7398 u80 80),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5393 u109 109) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2083,(R (R Z5795 u109 109) u127 127),Z2083,Z2083⟩,⟨Z3458,Z6955,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u109 109),(R Z4947 u78 78),Z7503,(R Z651 u109 109)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5487 u109 109) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u112 Z2432 112),Z6737,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3691,Z7067,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u78 78) u117 117),(R Z7168 u116 116),Z35⟩,⟨(R u20 Z977 20),Z5205,(R Z7695 u116 116),(R u20 Z977 20)⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨Z2843,Z6822,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z306 7),Z4452,(R Z7276 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5323 u117 117),Z7823,(R u71 Z1165 71)⟩,⟨Z1897,(R (R Z5714 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u64 Z3217 64),Z6893,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4648 u109 109) u127 127),(R Z7435 u80 80),(R u12 Z496 12)⟩,⟨Z1364,(R Z5420 u102 102),Z1364,Z1364⟩,⟨Z2198,(R Z5825 u109 109),Z2198,Z2198⟩,⟨Z3531,(R Z6980 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4971 u78 78) u109 109),Z7535,(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5510 u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,Z7083,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4260,(R Z7193 u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z994 20),(R Z5237 u106 106),Z7729,(R u20 Z994 20)⟩,⟨Z1814,(R Z5647 u117 117),Z1814,Z1814⟩,⟨Z2914,Z6841,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),Z4494,(R Z7300 u80 80),(R u71 Z330 71)⟩,⟨Z1210,(R Z5351 u127 127),(R Z7848 u116 116),Z1210⟩,⟨(R u7 Z1990 7),(R (R Z5746 u102 102) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3327,Z6912,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z550 12),(R Z4716 u117 117),(R Z7456 u80 80),(R u12 Z550 12)⟩,⟨Z1386,Z5440,Z1386,Z1386⟩,⟨Z2233,(R Z5862 u127 127),Z2233,Z2233⟩,⟨Z3591,Z7009,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4992 u78 78) u106 106),Z7584,(R u1 Z817 1)⟩,⟨Z1590,(R Z5542 u106 106),Z1590,Z1590⟩,⟨Z2619,Z6769,Z2619,Z2619⟩,⟨Z3789,Z7103,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4311 u127 127),Z7217,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1076,(R (R Z5267 u102 102) u127 127),Z7749,Z1076⟩,⟨Z1830,(R (R Z5668 u106 106) u117 117),Z1830,Z1830⟩,⟨(R u121 Z2961 121),Z6858,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4550 u102 102) u127 127),Z7327,(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R (R Z5372 u102 102) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2024,(R Z5777 u106 106),Z2024,Z2024⟩,⟨Z3390,(R Z6935 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z566 12),(R Z4925 u78 78),(R Z7482 u80 80),(R u12 Z566 12)⟩,⟨(R u20 Z1403 20),(R (R Z5463 u102 102) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2262 12),Z6719,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3647,Z7048,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5015 u78 78) u106 106),Z7601,(R u20 Z877 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5585 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2662 u116 116),(R Z6787 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3858,Z7130,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u78 78),Z7154,(R u65 Z23 65)⟩,⟨Z961,(R Z5048 u78 78),Z7639,Z961⟩,⟨Z1726,(R (R Z5609 u106 106) u109 109),Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),Z6809,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z262,Z4404,(R Z7255 u116 116),Z262⟩,⟨(R u7 Z1135 7),(R (R Z5309 u117 117) u127 127),Z7793,(R u7 Z1135 7)⟩,⟨Z1862,(R Z5698 u117 117),Z1862,Z1862⟩,⟨(R u121 Z3060 121),Z6880,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4619 u127 127),(R Z7407 u80 80),(R u12 Z452 12)⟩,⟨Z1322,Z5405,Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3505,Z6961,Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4951 u78 78) u127 127),Z7513,Z663⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5498 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6741,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3707,(R Z7071 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u78 78) u127 127),(R Z7173 u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z981 20),Z5209,Z7700,(R u20 Z981 20)⟩,⟨Z1789,(R (R Z5628 u109 109) u117 117),Z1789,Z1789⟩,⟨Z2858,Z6826,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),Z4459,Z7286,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5331,Z7827,(R u71 Z1172 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5722 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3231,Z6897,Z3231,Z3231⟩⟩,⟨⟨Z519,Z4687,(R (R Z7442 u80 80) u116 116),Z519⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2212,(R (R Z5831 u109 109) u127 127),Z2212,Z2212⟩,⟨Z3551,(R Z6990 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),(R Z4977 u78 78),Z7548,(R u71 Z742 71)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R (R Z2581 u54 54) u58 58),Z6757,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3754,Z7087,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z87,(R Z4274 u106 106),(R Z7198 u80 80),Z87⟩,⟨Z1038,(R Z5247 u102 102),Z7736,Z1038⟩,⟨Z1818,(R Z5651 u127 127),Z1818,Z1818⟩,⟨(R (R Z2929 u116 116) u128 128),Z6845,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z334,Z4502,(R (R Z7305 u80 80) u116 116),Z334⟩,⟨Z1223,(R Z5355 u109 109),Z1223,Z1223⟩,⟨(R u7 Z1996 7),(R (R Z5751 u102 102) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z554 12),Z4723,(R Z7461 u80 80),(R u12 Z554 12)⟩,⟨Z1390,(R Z5444 u106 106),Z1390,Z1390⟩,⟨Z2239,(R Z5867 u127 127),Z2239,Z2239⟩,⟨Z3596,(R Z7032 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4997 u78 78),Z7589,(R u65 Z840 65)⟩,⟨(R Z1602 u127 127),Z5554,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2634,Z6774,Z2634,Z2634⟩,⟨Z3806,Z7107,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4330 u106 106),Z7224,(R Z189 u76 76)⟩,⟨Z1088,(R Z5275 u106 106),Z7754,Z1088⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨Z3018,Z6862,Z3018,Z3018⟩⟩,⟨⟨(R Z386 u80 80),(R Z4571 u106 106),Z7353,(R Z386 u80 80)⟩,⟨(R u121 Z1268 121),(R Z5377 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z5781 u106 106),Z2053,Z2053⟩,⟨Z3428,(R Z6939 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z4931 u78 78),(R (R Z7488 u80 80) u116 116),Z599⟩,⟨Z1407,(R Z5471 u106 106),Z1407,Z1407⟩,⟨(R u112 Z2285 112),Z6723,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3656,(R Z7053 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z897,(R (R Z5019 u78 78) u106 106),Z7607,Z897⟩,⟨(R u1 Z1666 1),Z5589,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R (R Z6791 u80 80) u116 116),Z2668,Z2668⟩,⟨Z3862,Z7134,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7140,(R u1 Z7 1)⟩,⟨Z910,(R Z5026 u78 78),Z7615,Z910⟩,⟨(R u65 Z1694 65),Z5595,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2675 20),Z6797,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z194,Z4348,Z7240,Z194⟩,⟨Z1103,Z5283,Z7765,Z1103⟩,⟨Z1842,(R Z5679 u127 127),Z1842,Z1842⟩,⟨(R u57 Z3029 57),(R Z6867 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4582 u106 106),(R Z7360 u116 116),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5382 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,(R Z5786 u106 106),Z2062,Z2062⟩,⟨Z3443,Z6946,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z4939 u78 78),Z7494,Z621⟩,⟨(R u20 Z1412 20),(R Z5477 u117 117),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6729 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3668,Z7059,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4082 u78 78) u106 106),Z7160,(R u65 Z28 65)⟩,⟨Z969,(R (R (R Z5053 u78 78) u117 117) u127 127),(R Z7671 u116 116),Z969⟩,⟨Z1754,(R Z5615 u106 106),Z1754,Z1754⟩,⟨Z2825,Z6815,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4422,Z7262,Z269⟩,⟨(R u7 Z1145 7),Z5315,(R Z7801 u116 116),(R u7 Z1145 7)⟩,⟨(R Z1869 u116 116),(R Z5703 u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z3095 u58 58),(R Z6886 u80 80),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z4636 u109 109) u117 117),(R Z7413 u80 80),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5412 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5810 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3519,Z6968,Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z4957 u78 78),Z7521,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5503 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,(R Z7076 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),Z7183,(R u1 Z45 1)⟩,⟨(R u20 Z986 20),Z5220,(R Z7716 u116 116),(R u20 Z986 20)⟩,⟨Z1796,(R Z5639 u117 117),Z1796,Z1796⟩,⟨(R Z2876 u127 127),Z6832,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4467 u127 127),(R Z7293 u80 80),(R u71 Z322 71)⟩,⟨(R u20 Z1189 20),Z5343,Z7834,(R u20 Z1189 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6903,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4699,(R Z7447 u80 80),(R Z541 u76 76)⟩,⟨Z1375,(R Z5432 u102 102),Z1375,Z1375⟩,⟨Z2222,(R (R Z5837 u109 109) u127 127),Z2222,Z2222⟩,⟨Z3569,Z6996,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),(R Z4982 u78 78),Z7569,(R u71 Z751 71)⟩,⟨Z1566,Z5523,Z1566,Z1566⟩,⟨Z2596,(R Z6762 u116 116),Z2596,Z2596⟩,⟨Z3778,(R Z7093 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4280,Z7204,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5257 u127 127),Z7742,Z1051⟩,⟨Z1823,(R Z5658 u102 102),Z1823,Z1823⟩,⟨(R u57 Z2945 57),Z6850,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4512 u127 127),Z7320,(R u7 Z339 7)⟩,⟨(R Z1231 u84 84),Z5361,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5758 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z559 12),(R Z4729 u127 127),(R (R Z7472 u80 80) u116 116),(R u12 Z559 12)⟩,⟨Z1395,Z5452,Z1395,Z1395⟩,⟨Z2245,(R Z5872 u127 127),Z2245,Z2245⟩,⟨Z3632,Z7039,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5002 u78 78) u102 102) u106 106),Z7594,(R u65 Z851 65)⟩,⟨Z1612,Z5575,Z1612,Z1612⟩,⟨Z2655,(R Z6780 u80 80),Z2655,Z2655⟩,⟨Z3830,Z7118,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4056 u78 78),Z7145,(R u1 Z15 1)⟩,⟨(R Z914 u84 84),(R (R Z5031 u78 78) u109 109),(R Z7625 u116 116),(R Z914 u84 84)⟩,⟨(R u65 Z1701 65),(R Z5599 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6802,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R Z7246 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5291 u109 109) u127 127),Z7771,(R Z1123 u94 94)⟩,⟨Z1848,(R Z5685 u109 109),Z1848,Z1848⟩,⟨(R u57 Z3033 57),Z6871,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4587 u106 106) u127 127),(R Z7375 u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5387,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2075,(R Z5791 u109 109),Z2075,Z2075⟩,⟨Z3451,Z6950,Z3451,Z3451⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4943 u78 78),(R Z7499 u116 116),(R (R Z647 u78 78) u109 109)⟩,⟨Z1424,(R Z5482 u109 109),Z1424,Z1424⟩,⟨(R Z2425 u48 48),Z6734,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3677,Z7063,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4100 u78 78),(R Z7165 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z5193,Z7688,(R u20 Z974 20)⟩,⟨(R Z1762 u106 106),Z5620,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2832,Z6819,Z2832,Z2832⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4440 u109 109),Z7267,(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1158 71),(R Z5319 u109 109),(R Z7815 u116 116),(R u71 Z1158 71)⟩,⟨Z1879,(R Z5707 u127 127),Z1879,Z1879⟩,⟨(R (R Z3120 u122 122) u128 128),Z6890,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z4644 u109 109),(R (R Z7421 u80 80) u116 116),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1358,(R Z5416 u127 127),Z1358,Z1358⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z3527,Z6973,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4965 u78 78) u127 127),Z7531,(R u7 Z714 7)⟩,⟨Z1485,(R Z5507 u127 127),Z1485,Z1485⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z7080 u80 80) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4252 u127 127),(R Z7189 u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z5234 u127 127),Z7723,(R u20 Z990 20)⟩,⟨Z1805,Z5644,Z1805,Z1805⟩,⟨Z2885,Z6838,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z327 71),Z4477,(R Z7297 u80 80),(R u71 Z327 71)⟩,⟨(R u20 Z1200 20),(R Z5348 u117 117),(R Z7844 u116 116),(R u20 Z1200 20)⟩,⟨(R u7 Z1984 7),(R (R Z5742 u102 102) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z6908,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z547 12),(R Z4708 u127 127),(R (R Z7451 u80 80) u116 116),(R u12 Z547 12)⟩,⟨Z1379,Z5437,Z1379,Z1379⟩,⟨Z2226,(R Z5858 u117 117),Z2226,Z2226⟩,⟨Z3575,Z7001,Z3575,Z3575⟩⟩,⟨⟨(R Z782 u48 48),(R Z4989 u78 78),Z7578,(R Z782 u48 48)⟩,⟨Z1582,(R Z5536 u102 102),Z1582,Z1582⟩,⟨(R (R Z2611 u118 118) u122 122),Z6766,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3784,Z7098,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,Z4296,(R Z7213 u116 116),Z141⟩,⟨(R Z1073 u117 117),(R Z5263 u102 102),(R Z7746 u116 116),(R Z1073 u117 117)⟩,⟨Z1827,(R Z5663 u106 106),Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z6855,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4540 u102 102) u117 117),Z7324,(R u7 Z344 7)⟩,⟨Z1235,(R Z5367 u102 102),Z1235,Z1235⟩,⟨(R u71 Z2021 71),(R (R Z5766 u106 106) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,(R Z6932 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z563 12),(R Z4921 u78 78),(R (R Z7477 u80 80) u116 116),(R u12 Z563 12)⟩,⟨(R u20 Z1399 20),(R (R Z5460 u102 102) u117 117),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2256,(R Z6716 u80 80),Z2256,Z2256⟩,⟨Z3642,Z7043,Z3642,Z3642⟩⟩,⟨⟨Z859,(R (R (R Z5011 u78 78) u102 102) u127 127),Z7598,Z859⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5582 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2659,(R Z6784 u80 80),Z2659,Z2659⟩,⟨Z3840,(R Z7126 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4063 u78 78),Z7149,(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z5044 u78 78),Z7631,(R u20 Z926 20)⟩,⟨Z1720,(R Z5606 u102 102),Z1720,Z1720⟩,⟨(R u20 Z2685 20),Z6806,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u106 106),Z7250,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5305,(R Z7780 u116 116),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1855,Z5695,Z1855,Z1855⟩,⟨(R u121 Z3048 121),(R Z6876 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4604,(R Z7399 u80 80),Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5395 u109 109),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3472,(R Z6957 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z653,(R (R Z4948 u78 78) u117 117),Z7508,Z653⟩,⟨(R Z1442 u84 84),Z5494,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 Z2434 112),Z6738,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3692,(R Z7068 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4110 u78 78),Z7169,(R u1 Z36 1)⟩,⟨(R u20 Z978 20),Z5206,Z7696,(R u20 Z978 20)⟩,⟨Z1773,(R Z5624 u127 127),Z1773,Z1773⟩,⟨Z2848,Z6823,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),(R Z4455 u117 117),Z7278,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5324,Z7824,(R u71 Z1167 71)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5715 u102 102) u106 106),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u64 Z3219 64),Z6894,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4676,(R Z7436 u80 80),(R u12 Z499 12)⟩,⟨Z1365,(R Z5421 u106 106),Z1365,Z1365⟩,⟨Z2207,(R Z5826 u109 109),Z2207,Z2207⟩,⟨Z3533,Z6982,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),(R Z4973 u78 78),Z7536,(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5511 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),Z6754,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,Z7084,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4264,(R Z7194 u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z996 20),(R Z5239 u109 109),(R Z7732 u116 116),(R u20 Z996 20)⟩,⟨Z1815,(R Z5648 u117 117),Z1815,Z1815⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6842,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4495,(R Z7301 u80 80),(R u71 Z331 71)⟩,⟨Z1212,(R Z5352 u102 102),(R Z7849 u116 116),Z1212⟩,⟨(R u7 Z1992 7),(R (R Z5748 u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,Z6913,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4719 u117 117) u127 127),(R Z7457 u80 80),(R u12 Z551 12)⟩,⟨Z1387,Z5441,Z1387,Z1387⟩,⟨Z2236,(R Z5864 u117 117),Z2236,Z2236⟩,⟨Z3593,(R Z7020 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R Z4993 u78 78),(R Z7586 u116 116),(R u1 Z823 1)⟩,⟨Z1591,(R Z5548 u106 106),Z1591,Z1591⟩,⟨Z2620,Z6770,Z2620,Z2620⟩,⟨Z3801,Z7104,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4312 u127 127),Z7218,(R u12 Z159 12)⟩,⟨Z1077,(R Z5268 u106 106),Z7750,Z1077⟩,⟨Z1831,(R Z5669 u106 106),Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6859,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4554 u106 106),Z7329,(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5373 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,(R (R Z5778 u106 106) u127 127),Z2030,Z2030⟩,⟨Z3424,(R Z6936 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4927 u78 78) u106 106),(R (R Z7484 u80 80) u116 116),(R u12 Z569 12)⟩,⟨(R u12 Z1404 12),(R Z5464 u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u112 Z2273 112),Z6720,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5016 u78 78) u106 106),Z7602,(R u20 Z879 20)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5586 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z6788 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3859,Z7131,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u78 78),Z7155,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z5049 u78 78),(R Z7641 u116 116),(R Z964 u84 84)⟩,⟨Z1729,(R Z5611 u106 106),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z6811,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z264,(R Z4408 u117 117),Z7256,Z264⟩,⟨(R u7 Z1137 7),Z5310,(R Z7794 u116 116),(R u7 Z1137 7)⟩,⟨(R Z1865 u116 116),Z5699,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z3069 u127 127),(R Z6881 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4627 u109 109),(R Z7408 u80 80),(R u12 Z453 12)⟩,⟨Z1328,Z5406,Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z5806 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3508,Z6962,Z3508,Z3508⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4952 u78 78),Z7515,(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,(R Z5499 u117 117),Z1447,Z1447⟩,⟨(R u112 Z2485 112),Z6742,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,(R Z7072 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4120 u78 78) u127 127),Z7174,(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R Z5211 u102 102),Z7701,(R u20 Z982 20)⟩,⟨Z1790,(R Z5629 u109 109),Z1790,Z1790⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6827 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4460,(R Z7288 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5336 u117 117),(R Z7828 u116 116),(R u71 Z1174 71)⟩,⟨Z1925,(R Z5723 u102 102),Z1925,Z1925⟩,⟨(R Z3237 u61 61),Z6898,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z531,Z4688,(R Z7443 u80 80),Z531⟩,⟨Z1370,Z5428,Z1370,Z1370⟩,⟨Z2213,(R (R Z5833 u109 109) u117 117),Z2213,Z2213⟩,⟨Z3563,Z6991,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4978 u78 78) u127 127),(R Z7550 u116 116),(R u71 Z745 71)⟩,⟨Z1554,(R Z5517 u117 117),Z1554,Z1554⟩,⟨(R (R Z2582 u54 54) u58 58),Z6758,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,Z7088,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4275 u106 106),(R Z7199 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z5248 u106 106),Z7737,Z1041⟩,⟨Z1819,(R Z5652 u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6846 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4504,Z7307,(R u7 Z335 7)⟩,⟨Z1224,Z5357,Z1224,Z1224⟩,⟨(R u7 Z1997 7),(R (R Z5752 u102 102) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z555 12),Z4724,(R Z7463 u80 80),(R u12 Z555 12)⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨Z2240,(R Z5868 u127 127),Z2240,Z2240⟩,⟨Z3611,(R Z7034 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4998 u78 78) u117 117),Z7590,(R u65 Z843 65)⟩,⟨(R Z1603 u127 127),Z5557,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2635,Z6775,Z2635,Z2635⟩,⟨Z3808,Z7108,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4331 u106 106),(R Z7225 u116 116),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5276 u106 106) u127 127),(R Z7757 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1835,Z5675,Z1835,Z1835⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4572 u106 106),Z7354,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5378 u106 106) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u48 48),(R (R Z5782 u106 106) u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3430,(R Z6940 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z602,(R Z4934 u78 78),Z7489,Z602⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z5472 u106 106) u127 127),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6725,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3658,Z7054,Z3658,Z3658⟩⟩,⟨⟨Z899,(R (R (R Z5020 u78 78) u106 106) u127 127),Z7608,Z899⟩,⟨(R u1 Z1672 1),(R Z5590 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6793,Z2669,Z2669⟩,⟨Z3863,(R Z7135 u116 116),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37779 ok37779)
