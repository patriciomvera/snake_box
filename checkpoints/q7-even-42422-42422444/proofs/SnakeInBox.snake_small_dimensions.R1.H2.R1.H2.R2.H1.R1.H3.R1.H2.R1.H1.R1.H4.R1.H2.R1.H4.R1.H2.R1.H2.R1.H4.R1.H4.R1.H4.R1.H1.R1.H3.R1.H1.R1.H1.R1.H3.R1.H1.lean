import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 7010483408616565243930) (lf 57349)) (node (lf 87045020344130017658339344) (lf 524312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911309471) (lf 9150611980239078457396) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489179290) (lf 828744803935518742) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 3359067) (lf 855774096133701668) (lf 1269899)) (node (lf 57728186064937) (lf 6863008536317934354460) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486466157489704943750) (lf 139650460008506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273269289) (lf 882806691161735224) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 126453166161944) (lf 8781623053369664536624) (lf 1812111379)) (node (lf 11745452199) (lf 100059853537320) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 125357748158536) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762365821102) (lf 675616916899020812) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 102814874558611) (lf 1144042957541720170) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 1531272257522401300) (lf 125358956118106) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 6789149498030877360148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597573) (lf 3391803) (lf 7010510433512864399392) (lf 1597573)) (node (lf 11476983971) (lf 1117009263874179096) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1026920777310011446) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 936833394015862810) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 7526974222789667537028) (lf 3506533) (lf 7969822193439333613606) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 1053928081825726492) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 1053954470104891456) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098570) (lf 891820487486259268) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283283) (lf 1035927979182309430) (lf 909828286778523704) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 128649974513704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449747535) (lf 8634031101774372962380) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 7305631306099873546252) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143888187405) (lf 100059182333976) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279119897) (lf 9150503889449974857772) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232641372183) (lf 139653412798566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 8191237155624174780436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 7674737335355692335136) (lf 4630683653)) (node (lf 125906229436549) (lf 1117019159478976536) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 117659958689846) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 792723703497883684) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433745) (lf 3244399) (lf 8781559997477323096102) (lf 1433745)) (node (lf 97318390292621) (lf 9371900838335818137628) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 1117012562409111616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 999913475613114448) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 1117002668079775816) (lf 8781541996272953114686) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 1117009263874179112) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 9371909876321398472788) (lf 16040845519) (lf 16040845519)) (node (lf 1144050660230742198) (lf 792710507210866700) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 103914386137229) (lf 819749693805658136) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629418) (lf 9150666019036560490540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882073) (lf 693631317556019212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 7969741119849947774998) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122439) (lf 3211601) (lf 765702103586127908) (lf 1122439)) (node (lf 127005875298467) (lf 774704902110019612) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 12482773050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208364209916567371814) (lf 972868788104658982) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 3288604689) (lf 3473785) (lf 7305739412282139934768) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 819749693805658152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 1117021358502264896) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 6789068428839538032652) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 48930482233367) (lf 15436177510) (lf 7969930297422576746566) (lf 48930482233367)) (node (lf 34638441930775) (lf 1117018059967332392) (lf 34638441930775) (lf 34638441930775)) (node (lf 941365585509941392) (lf 9372062998708729348180) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 6789095454835348815892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 100059853537304) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 7896161325630509187124) (lf 12685058221) (lf 12685058221)) (node (lf 1117012018962530504) (lf 792714907404861460) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 7969714100451206758426) (lf 548871)) (node (lf 88521290514576) (lf 139646432968728) (lf 88521290514576) (lf 88521290514576)) (node (lf 860289795624386718) (lf 7379535399074901999670) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 909809597228335126) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3162463) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 1400875) (lf 8633895967397272535068) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9150639005135377612858) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 972878683709308984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 1105960) (lf 7969849224932702535736) (lf 10403111059)) (node (lf 16040452263) (lf 1026920777309929512) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 136352864600136) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 6789095450437302304780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120407194820755) (lf 837755296490422296) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 918828887084367916) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330671253) (lf 139652607492186) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3522875) (lf 7010591498306157215776) (lf 1204363)) (node (lf 29140078370853) (lf 1035945568885194776) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 7822320307239519846454) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 792721504474628128) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 139275) (lf 3424615) (lf 7231979452087373643814) (lf 139275)) (node (lf 8633913991695816810634) (lf 7896107269240841109532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502109321) (lf 14227767360) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355938164155175485482) (lf 999906878543347780) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 972878681561825336) (lf 117110136283269)) (node (lf 132503030849709) (lf 954873077803057192) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7010501415318493364236) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 112155286634520) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524279021593) (lf 9371900847131911159852) (lf 66524279021593) (lf 66524279021593)) (node (lf 119311441649815) (lf 139654083887216) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 7674755343157132083220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 7969930276531855818784) (lf 11074084997)) (node (lf 1026919682161262724) (lf 774704900767809564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 126456051843126) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 972867688593031204) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695883) (lf 3342703) (lf 999890383721447462) (lf 1695883)) (node (lf 103915460059277) (lf 125354795368476) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314784459) (lf 16107044928) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 118756383457368) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 1035944471588290644) (lf 8191327250706466537534) (lf 118208171532435)) (node (lf 1387139475112755220) (lf 1117010363385823272) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901283135817486237712) (lf 128657088397396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66527500640313) (lf 7231979437793722482700) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939724) (lf 1026915279751708696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559979) (lf 8412535051706494795828) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426767385) (lf 765688911594078220) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 6789194535126662774806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79174032212100) (lf 3342673) (lf 792723701350400036) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 8633850931400998748188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 1080966172667019322) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 792727002032767018) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3383707) (lf 7231979457584931782704) (lf 10805715085)) (node (lf 4228259887) (lf 11543085096) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 1144050653250650176) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090831) (lf 7453151215494289850380) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48932092846101) (lf 16644137080) (lf 8781623065464292442182) (lf 48932092846101)) (node (lf 11437260579666835947542) (lf 1117024657037197352) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1080978823225868432) (lf 126458199326806) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203773386943) (lf 7674539170375017906196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 12214255640) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 8634031088580233429044) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 891794099207192596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 7674728322658879438870) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7010591495007622332442) (lf 286739)) (node (lf 10805821584) (lf 1144024264971190296) (lf 10805821584) (lf 10805821584)) (node (lf 1144019320927797406) (lf 8412553067204515938358) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 82472499740694) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3293535) (lf 6789194543922755797030) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 9371783744745506291740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 13422362688) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 882809989696618558) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 131948911853579) (lf 882806689014251576) (lf 29139004497941)) (node (lf 62125695688745) (lf 963872580610506792) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 8634112164368642523208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 7674539165976971395084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043492070650799079562) (lf 10469212184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 31339772715033) (lf 1026915279751872556) (lf 31339772715033) (lf 31339772715033)) (node (lf 120960574849172) (lf 126459138850916) (lf 120960574849172) (lf 120960574849172)) (node (lf 3244301) (lf 7969822183543728963604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8191183119025716002848) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 15301640216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 8855355989767643299894) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144036915530023070) (lf 891800696276959264) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 385035) (lf 3342697) (lf 855775195645329446) (lf 385035)) (node (lf 26941055131685) (lf 9150503880653881835548) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 1117009263874179136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1071986469458493610) (lf 936857583271673926) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087049461892) (lf 524299) (lf 7305793463174249873470) (lf 954862087049461892)) (node (lf 1080961229026328720) (lf 1117002666804314152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448519) (lf 136353133035596) (lf 14027448519) (lf 14027448519)) (node (lf 2040023) (lf 7010510422517748121612) (lf 2040023) (lf 2040023))) (node (node (lf 86322065875085) (lf 327704) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416630964) (lf 126455380754476) (lf 12416630964) (lf 12416630964)) (node (lf 14430036119) (lf 9150639028225121796196) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 7010483406417541988374) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 30239321546787) (lf 900805692213231644) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907571875973) (lf 139650191573046) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741613220) (lf 765703205245239334) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1433759) (lf 3424627) (lf 7969786166841337839658) (lf 1433759)) (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1053967664244621376) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 130851011412072) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963857191810515078) (lf 1026938372113596502) (lf 1071961172301643838) (lf 963857191810515078)) (node (lf 103915996881045) (lf 1117012562409111592) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858317001) (lf 8634103163766457532500) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941725) (lf 8781532961585907662860) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 98960341893144) (lf 2214846491) (lf 2214846491)) (node (lf 104466222637226) (lf 1026919677798383668) (lf 104466222637226) (lf 104466222637226)) (node (lf 12691900403601361141784) (lf 891789701160681484) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244321) (lf 7010591492808599076886) (lf 3244321) (lf 3244321)))) (node (node (node (lf 109960827576454) (lf 3473749) (lf 7453313358275015016484) (lf 109960827576454)) (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768226848774) (lf 116560715481146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 936842190108885034) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 100064886702104) (lf 855780693203468336) (lf 11879456905)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301387) (lf 116561655005256) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203907735759) (lf 666609717644263436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 1035953267949748324) (lf 972891875701358672) (lf 1269787)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 139652339056726) (lf 6107586627) (lf 6107586627)) (node (lf 1040449) (lf 6789122476433113088020) (lf 1040449) (lf 1040449))) (node (node (lf 14966579355) (lf 102258876825624) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 117659824472116) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 999880490264281108) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244331) (lf 891795196571336726) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 7969885237237047148570) (lf 1106053)) (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 918834384642506806) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 828747002958774298) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 112710479126669) (lf 3375461) (lf 7231952430489609371686) (lf 112710479126669)) (node (lf 102815948431523) (lf 963856087936139292) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 954875276826345536) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 972881982244192318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83417800140907063963435012) (lf 1035926879402246196) (lf 891813888269008952) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 116553870213160) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 8855491107652069310536) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 6272613637970259607564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 1116978477548142616) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 1116987273641459756) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232775721031) (lf 139653278580836) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 855771897110446112) (lf 1409392645)) (node (lf 125906229436579) (lf 16643981336) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 8486457137089800208438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 87970057879584) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 7453376409769309945894) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 8486457122796149047324) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1053959967663112256) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 1071965572093034566) (lf 15906726117) (lf 15906726117))) (node (node (lf 47830836387863) (lf 954873077803057159) (lf 7674737351848366751806) (lf 47830836387863)) (node (lf 3691421747) (lf 1117004865827602472) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 9150639015030982262860) (lf 14966972619) (lf 14966972619)) (node (lf 2089143) (lf 765688909446594572) (lf 2089143) (lf 2089143))) (node (node (lf 121506572230797) (lf 131948911853592) (lf 121506572230797) (lf 121506572230797)) (node (lf 16644513972) (lf 9150611975841031946284) (lf 16644513972) (lf 16644513972)) (node (lf 66526426882133) (lf 9150666053121420951658) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408153) (lf 7010501420816051503126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3457357) (lf 6494019616045590200356) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1116978477548240924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 9150666024534118629430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 882796795557085222) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 3252619) (lf 7453340383171314171946) (lf 1187857)) (node (lf 8707709976289488486564) (lf 8634112140179386712092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058123378647646346) (lf 1053968763756265536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 18143619768341) (lf 1144031961552699403) (lf 7969930296323065118788) (lf 18143619768341)) (node (lf 103366241058964) (lf 16643981352) (lf 103366241058964) (lf 103366241058964)) (node (lf 114912724066449) (lf 9150621005030519259220) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089087) (lf 7010438369321756573716) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1080962874132037656) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 7822320306140008218676) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762026697) (lf 675621317093015572) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227941) (lf 828744801788035094) (lf 3227941) (lf 3227941)))) (node (node (node (lf 221195) (lf 3211609) (lf 7231979450987862016036) (lf 221195)) (node (lf 57728185999399) (lf 8633886960198017777692) (lf 57728185999399) (lf 57728185999399)) (node (lf 7896134315035445444742) (lf 9371909862027747311674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 972874285662797872) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 196615) (lf 8191246178216592326704) (lf 14027202705)) (node (lf 11879702699) (lf 954862082686615592) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 9371900862525073948744) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 7010438364923710062604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85232590957989897477251082) (lf 1117019160485757030) (lf 1071978764487688286) (lf 85232590957989897477251082)) (node (lf 12819292327) (lf 819749694476828716) (lf 12819292327) (lf 12819292327)) (node (lf 48933972254741) (lf 9150621006130030886998) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104918) (lf 1144016568389681176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856891422) (lf 131953475846196) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 122060556427466) (lf 738672811387944982) (lf 122060556427466) (lf 122060556427466)) (node (lf 3457325) (lf 999881587628425238) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 7231844337501482516506) (lf 155653)) (node (lf 10625473221738958618640) (lf 128649974513688) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866551) (lf 8634112153373526245428) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 855766401699790870) (lf 14832853205) (lf 14832853205))) (node (node (lf 1400971) (lf 3440987) (lf 8781505953182282924068) (lf 1400971)) (node (lf 89464347826477860678582308) (lf 819740898383806492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 9371972912422530613306) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 891813890416492600) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 10470088732) (lf 7231979461982978293816) (lf 1812127763)) (node (lf 12819226795) (lf 954863182198259752) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 126457259802696) (lf 130306155323589) (lf 130306155323589)) (node (lf 9372026984762097385646) (lf 5903651734897633214476) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120407060603027) (lf 85764591550488) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558581) (lf 837764092986343468) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 126458467762266) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 7010510426915794632724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3440955) (lf 6789194540624220913696) (lf 1204359)) (node (lf 1351717) (lf 1144030862041055256) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1035927976698970166) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 84671522996250) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 8191183122324250886182) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 1116978477548437532) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125705) (lf 1117004865827602496) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545429098538) (lf 909834885995774020) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339626117) (lf 1053942377691824182) (lf 7969930289725995352120) (lf 99516339626117)) (node (lf 91882494582086001678942224) (lf 136347495432232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 132506990543024) (lf 7674566187574735667212) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1279039888305635348) (lf 102258474024984) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35737953443865) (lf 116559775957036) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881991) (lf 136355146301546) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178773) (lf 7969885233938512265236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 7969885240535582031904) (lf 4630814725)) (node (lf 810742502000967812) (lf 1117021358502264856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311491) (lf 8634040096878999814198) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 828752500516913188) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1695889) (lf 3260783) (lf 7969930279830390702118) (lf 1695889)) (node (lf 103915460059301) (lf 117658213859356) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 15301640256) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 114358336946256) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546408279848181766) (lf 1035940073810214988) (lf 909831585313407038) (lf 84023517546408279848181766)) (node (lf 1387139475112869924) (lf 14362001448) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1712209) (lf 9150566961834990714964) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7010591487311040937996) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 94562295316504) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814629402) (lf 819754092523339828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 720652915320291340) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3244369) (lf 6789194542823244169252) (lf 1237127)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1026922976333267002) (lf 1630279) (lf 1630279)) (node (lf 13208337187768711561254) (lf 999890385868931110) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 5436088337) (lf 3187075) (lf 7674674293757002055728) (lf 5436088337)) (node (lf 1433647) (lf 94562295316520) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1144042956669141056) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 7010429357724455305228) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48932092846103) (lf 16643981319) (lf 936857581124190278) (lf 48932092846103)) (node (lf 31339772698647) (lf 1080990361923141672) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855378520966094717072) (lf 8855419057754612645974) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718431) (lf 7010456383720266088468) (lf 17114718431) (lf 17114718431))) (node (node (lf 6375858207) (lf 918834384642424856) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 136354006221000) (lf 828743704423890964) (lf 136354006221000) (lf 136354006221000)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 720660609754202138) (lf 155659)) (node (lf 88521290514576) (lf 918844280247222296) (lf 88521290514576) (lf 88521290514576)) (node (lf 1144019321196298414) (lf 7822257256844736544822) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14832803997) (lf 936831194992607254) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3211615) (lf 891802893152731172) (lf 42334217805837)) (node (lf 58826892337187) (lf 9150404801462079504412) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933703852103) (lf 9150666026733141884986) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738601) (lf 999900281473581112) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 84672462880915) (lf 126452897726504) (lf 8191210153817619808312) (lf 84672462880915)) (node (lf 16040583343) (lf 1080963973643681832) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 139651399532616) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 7010456379322219577356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073901723) (lf 85766202163224) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558569) (lf 954857684640202796) (lf 35737953558569) (lf 35737953558569)) (node (lf 120960776315076) (lf 9150612001129799385178) (lf 120960776315076) (lf 120960776315076)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3244351) (lf 7231952427191074488352) (lf 1335435)) (node (lf 55528357437477) (lf 1117010363385823256) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 828750301493657632) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 139271) (lf 3457383) (lf 7305766428382346068006) (lf 139271)) (node (lf 8633913990596238000266) (lf 8633977032190565351452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 1026937269984591936) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411765419) (lf 107761267179588) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810733704834072708) (lf 1116994971498381370) (lf 8781623057767711047736) (lf 810733704834072708)) (node (lf 132503030833297) (lf 13422362664) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 203416228479026) (lf 7969732107153134878732) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 88521223397517) (lf 116553870016536) (lf 88521223397517) (lf 88521223397517)) (node (lf 94298575369917379513745432) (lf 9371909854331165917228) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14967038151) (lf 139654620758136) (lf 14967038151) (lf 14967038151)) (node (lf 3326229) (lf 972858890352525332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 936836690403262496) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 810733698323644444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 128655075131446) (lf 112713432342661) (lf 112713432342661)) (node (lf 15839568068) (lf 999889286357303332) (lf 15839568068) (lf 15839568068))) (node (node (lf 1302663) (lf 3482023) (lf 8781650069469870669862) (lf 1302663)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416439491) (lf 16643981376) (lf 120410416439491) (lf 120410416439491)) (node (lf 8855504637150434525356) (lf 1071975467697684568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 972881980096708670) (lf 118209782145171)) (node (lf 103916265447589) (lf 1144031961552699432) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226540220432) (lf 131955623329876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1693419987324829752) (lf 7305766414088694906892) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 8117414155484147122316) (lf 1080958476085461016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 102266661453876) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691760790363645214744) (lf 792710509358350348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522845) (lf 7010555464011580047382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900799099506311300) (lf 3375445) (lf 7010591500505180471332) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 9150359765465805717532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98530627489893313900199942) (lf 1116994970222854202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 828755799051796522) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 85771235328007) (lf 7305766433879904206896) (lf 11879456909)) (node (lf 7449485359) (lf 1026915279751708712) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 8412634141893413404744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 7674512144379207122956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092911641) (lf 17046757502) (lf 999907975907491910) (lf 48932092911641)) (node (lf 11437233557518980268054) (lf 6715425585324827770924) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 5839167571) (lf 128657222615126) (lf 5839167571) (lf 5839167571)) (node (lf 140203706269886) (lf 7969687075554907602964) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966595743) (lf 1080963973643681816) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 8855392017465150701620) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 909808497716707348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 882787997316579350) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 7674674281662374150170) (lf 548883)) (node (lf 10805805200) (lf 13690830872) (lf 10805805200) (lf 10805805200)) (node (lf 9371806279240076607646) (lf 8486340043499488362550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909938767) (lf 1071939183813967894) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 7010555472807673069606) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 900805692213428252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 1035937872303685696) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 891817188951375934) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46731190542357) (lf 136348770959400) (lf 7674737348549831868472) (lf 46731190542357)) (node (lf 62126769446959) (lf 12482723880) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 8855473093253559795784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 7969687071156861091852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043618172539944263818) (lf 1026906483658555416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524279136297) (lf 1035922479140831276) (lf 66524279136297) (lf 66524279136297)) (node (lf 990910679573102740) (lf 128658162139236) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 828743702276407316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3547567) (lf 828750299346173984) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 15435874328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915261587614) (lf 936836692550746144) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 385055) (lf 3359083) (lf 8781505954281794551846) (lf 385055)) (node (lf 26941055131661) (lf 7896161312436369653788) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819656) (lf 1144030862041055296) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129758144315562) (lf 972886380290703430) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 7822230220957683957892) (lf 1138752) (lf 7674728344649111994430) (lf 7822230220957683957892)) (node (lf 1080961229026328720) (lf 954875276826345512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966989007) (lf 139651667968076) (lf 14966989007) (lf 14966989007)) (node (lf 2039991) (lf 6789167508031340363788) (lf 2039991) (lf 2039991))) (node (node (lf 103914386186389) (lf 125351036780568) (lf 103914386186389) (lf 103914386186389)) (node (lf 136351858475188) (lf 128654404042796) (lf 136351858475188) (lf 136351858475188)) (node (lf 999917878962077846) (lf 9150666049822886068324) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277079) (lf 720658410730946582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 56627600613411) (lf 954848888546983964) (lf 56627600613411) (lf 56627600613411)) (node (lf 125908377247941) (lf 9371972910223507357750) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757741613220) (lf 792724803009511462) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1695903) (lf 3473779) (lf 792726999885283370) (lf 1695903)) (node (lf 103915460010125) (lf 139648446742556) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 1080989262411497536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 5534689831825006821388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963870385950048390) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 963870385950048390)) (node (lf 103366442524836) (lf 15301640232) (lf 103366442524836) (lf 103366442524836)) (node (lf 132505178595533) (lf 9150611997831264501844) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941693) (lf 891789699013197836) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 12080021528) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637210) (lf 1035926877187342388) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441764553) (lf 972854494453497868) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277089) (lf 7231952421693516349462) (lf 3277089) (lf 3277089)))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 7674674287159932289060) (lf 109960827576452)) (node (lf 57727112241189) (lf 98966515908636) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 9371900854828492554298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 828759097586679856) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 102263909990424) (lf 8781505959779352690736) (lf 14026940553)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 8412670170690432434248) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735727) (lf 8781316788803793485836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 8781623070961850581072) (lf 50031738724379)) (node (lf 12416639143) (lf 8633886968994110799916) (lf 12416639143) (lf 12416639143)) (node (lf 6107586579) (lf 9371972927815693402198) (lf 6107586579) (lf 6107586579)) (node (lf 991345) (lf 7010483405318030360596) (lf 991345) (lf 991345))) (node (node (lf 12819095703) (lf 12482723864) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956063) (lf 125356405981236) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 81372988112916) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 8781541974282720559126) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 972862188887408666) (lf 1138821)) (node (lf 2886000675) (lf 1035944469373550616) (lf 2886000675) (lf 2886000675)) (node (lf 35737953509409) (lf 954863182198341686) (lf 35737953509409) (lf 35737953509409)) (node (lf 12913148743045081579550) (lf 855768600723046426) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112711552835717) (lf 3391845) (lf 7305739406784581795878) (lf 112711552835717)) (node (lf 129204227498147) (lf 10469507100) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502125765) (lf 13690830912) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205353373736) (lf 999903580008464446) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980732527781374738436) (lf 1116991672695062580) (lf 8781541992974418231352) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 117653516058664) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465227) (lf 9150639012831959007304) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990160) (lf 6789122472035066576908) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143888236565) (lf 1144000075715018776) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524816023605) (lf 1144008871808335916) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775720983) (lf 128658296356966) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 7305793446681575456800) (lf 2483134469)) (node (lf 99517413499013) (lf 17046683672) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904068) (lf 8634031089679745056822) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 1071944681372106784) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 3506539) (lf 7969885243834116915238) (lf 1187979)) (node (lf 1351106279510409228) (lf 8634031075386093895708) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1117010363385823296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 936859782294929482) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447000599) (lf 954873081225707592) (lf 7969885257028256448574) (lf 47832447000599)) (node (lf 3959857203) (lf 14227767336) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 9150666036628746534988) (lf 16040714443) (lf 16040714443)) (node (lf 1892567) (lf 6789194529629104635916) (lf 1892567) (lf 1892567))) (node (node (lf 103914654638229) (lf 136347495235608) (lf 103914654638229) (lf 103914654638229)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 9372063014101892137072) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490073) (lf 6789149499130388987926) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3490125) (lf 6789167521225479897124) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1144000075715117084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 900822184887844922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 891803994811842598) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3375481) (lf 8781505956480817807402) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 9150620974244193681436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 1117019159478976576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567834670) (lf 6124985642184786214924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31337759301653) (lf 1117012563684425818) (lf 936856481612562500) (lf 31337759301653)) (node (lf 846777897163456660) (lf 17046683688) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 132505178579089) (lf 8855491114249139077204) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735135) (lf 675621314945531924) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228112411) (lf 1116991671687872536) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 109963242962996) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962530504) (lf 693635715602530324) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 7231979443291280621590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3227993) (lf 7305766427282834440228) (lf 352267)) (node (lf 31339370061861) (lf 8855247889082935050268) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 125356808634426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 96766150901808) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252833928) (lf 1105944) (lf 891809490222497840) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 12080021544) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017742) (lf 7231799293808627335180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590957989897410068490) (lf 1117019160754192486) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292311) (lf 7896026213243641315372) (lf 12819292311) (lf 12819292311)) (node (lf 1531272257522516036) (lf 8855491115348650704982) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 7969714097152671875092) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 109955995140120) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 136351522422836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060556427418) (lf 747680010642702358) (lf 122060556427418) (lf 122060556427418)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 7305631313796454940698) (lf 548869)) (node (lf 10625612834976808796176) (lf 131948912050200) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551866543) (lf 9150639001836842729524) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 882787999464062998) (lf 14832853197) (lf 14832853197))) (node (node (lf 1663115) (lf 3473755) (lf 7305793448880598712356) (lf 1663115)) (node (lf 10920940896786848227366) (lf 7822239228152575868956) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 44535120453701) (lf 9150620990736868098106) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 909828288926007352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 1035913685262712860) (lf 7305766438277950718008) (lf 10134659219)) (node (lf 16040452267) (lf 963870381587218472) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 128656283091016) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372022478413690945710) (lf 6125012663782550487052) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120409073885339) (lf 810733698323546136) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 9150422824656682041388) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237781) (lf 131956025983066) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 7010555462912068419604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3473723) (lf 7010555469509138186272) (lf 1335431)) (node (lf 29140078338083) (lf 14362001432) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 1053942375476887606) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 738678308946083872) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7527046286980976582794) (lf 3359079) (lf 828753597881057318) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 1144000075715313692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013061) (lf 963886874261880896) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545428901930) (lf 936856483760046148) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117108525670533) (lf 1116992772475125814) (lf 8191291218610912624696) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 139646432968744) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6375989323) (lf 9371900864724097204300) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7969714092754625363980) (lf 811091) (lf 811091))) (node (node (lf 1279039888305635340) (lf 4295295000) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 66524816023593) (lf 8634031084182186917932) (lf 66524816023593) (lf 66524816023593)) (node (lf 14967054551) (lf 139653681234026) (lf 14967054551) (lf 14967054551)) (node (lf 3195157) (lf 8191246162823429537812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 891800694129475616) (lf 9463472261)) (node (lf 1026919682631049378) (lf 1117024657037197336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 855774098281185316) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302667) (lf 3285391) (lf 8191327237512327004198) (lf 1302667)) (node (lf 95119232770189) (lf 9150548916650155622428) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 15435874368) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1071971069651173456) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 1117004867103031372) (lf 7969930293024530235454) (lf 84023517546408279781031942)) (node (lf 1387139475112869908) (lf 1026938369496236072) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62127843418185) (lf 125358553464916) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121032793) (lf 7969822179145682452492) (lf 8121032793) (lf 8121032793))) (node (node (lf 8117288054694580748428) (lf 963864884028997656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814563866) (lf 7822239241346715402292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48933972287513) (lf 738667313829806092) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326235) (lf 747680008495218710) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3260753) (lf 7010555471708161441828) (lf 1368199)) (node (lf 819750800901554310) (lf 94568469331996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687899719) (lf 1035930175722225722) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 91268592762918) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 3219847) (lf 7969822198936891752496) (lf 5436219409)) (node (lf 3288719403) (lf 900814488306286632) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 1117024657037197376) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 7231790286609372577804) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 31338296188949) (lf 16644104312) (lf 8191327255104513048646) (lf 31338296188949)) (node (lf 34638307581975) (lf 1117019159478976552) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360118928) (lf 9150566962934502342742) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114718399) (lf 7231817312605183361044) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805829787) (lf 954863182198259736) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 8412670159695316156468) (lf 12684992669) (lf 12684992669)) (node (lf 136354006204616) (lf 855765302188163092) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326247) (lf 855766399552307222) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 6789149501329412243482) (lf 286731)) (node (lf 10805821596) (lf 954873077803057176) (lf 10805821596) (lf 10805821596)) (node (lf 1144019321196298398) (lf 7896044233139708969014) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832738461) (lf 972859992011636758) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 6789167522324991524902) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 9371765730346996776988) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874311) (lf 954873077803057216) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 101164197412920) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1220629) (lf 126453166161960) (lf 855785091249979448) (lf 1220629)) (node (lf 8781505959783715651750) (lf 1116992771199516712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 8486529204579442917448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 7231817308207136849932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073868947) (lf 900805692213133336) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558553) (lf 963864884029161516) (lf 35737953558553) (lf 35737953558553)) (node (lf 120960776315028) (lf 9150639022727563657306) (lf 120960776315028) (lf 120960776315028)) (node (lf 3178765) (lf 7453313349478921994260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3277119) (lf 7674674284960909033504) (lf 1597579)) (node (lf 55528894308389) (lf 1144031961552699416) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 855771899257929760) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 253969) (lf 3228009) (lf 7674701309857208188966) (lf 253969)) (node (lf 8633913991695749628042) (lf 112160655638556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 972891882211819716) (lf 1035944469373550656) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857723322570) (lf 1071964472581406788) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 954848892909928580) (lf 116557292929088) (lf 999900279326097464) (lf 954848892909928580)) (node (lf 97318457409680) (lf 1026930672914726952) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 2089209) (lf 738667311682322444) (lf 2089209) (lf 2089209))) (node (node (lf 103914654638235) (lf 117653515862040) (lf 103914654638235) (lf 103914654638235)) (node (lf 94300641436780481776779288) (lf 9150566939844758159404) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 122609976533143) (lf 8855473108646722584676) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 972865487422292000) (lf 10000375941)) (node (lf 1026919682631049348) (lf 819740897712603164) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377215173) (lf 131953610063926) (lf 125908377215173) (lf 125908377215173)) (node (lf 15839568036) (lf 90169081135140) (lf 15839568036) (lf 15839568036))) (node (node (lf 1433735) (lf 3359091) (lf 6789194546121779052586) (lf 1433735)) (node (lf 103915728511141) (lf 128653330300956) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509461699) (lf 17046683712) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 122054918340702) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 14362001415) (lf 8781623061066245931070) (lf 118209782210711)) (node (lf 103916265447573) (lf 1035947767908483112) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226540187664) (lf 136353669906516) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16711884985) (lf 8191210129628363997196) (lf 16711884985) (lf 16711884985))) (node (node (lf 8117414157133615890572) (lf 1116987273641295896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 918833285130879028) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048106303450790821912) (lf 828739306377379852) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785)))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 7231952429390097743908) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 9371846811632964010042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857387475110) (lf 855777396816068650) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14026940557) (lf 85770966892568) (lf 7674701315354766327856) (lf 14026940557)) (node (lf 3154468903) (lf 1035922479140667432) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920055308) (lf 8855355999663247949896) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 7969660049559096819724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252200188107210772) (lf 17046683659) (lf 8781650087062056714310) (lf 84628054252200188107210772)) (node (lf 105015777091751) (lf 810742495222071340) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 131955757547606) (lf 6107603027) (lf 6107603027)) (node (lf 1040505) (lf 6125039689778361270292) (lf 1040505) (lf 1040505))) (node (node (lf 10671579287) (lf 1116992771199516696) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956091) (lf 9150539922645040398388) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 936830095480979476) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 8781532967083465801750) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 7969822186842263846938) (lf 548899)) (node (lf 1335331) (lf 1117004865827602456) (lf 1335331) (lf 1335331)) (node (lf 35738356228145) (lf 9150422830154240180278) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 720660611901685786) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000834017453136196747268) (lf 3342687) (lf 792724800862027814) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 918820090991345692) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 1053952271081603136) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 909831587460890686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801155093) (lf 1035922481624170540) (lf 7969885253729721565240) (lf 46732801155093)) (node (lf 35737416605737) (lf 1116994970222805032) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 9150620998433449492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 6051252709085342334988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043618171440365453450) (lf 1035913683047514136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 1053936877918748716) (lf 66524279136281) (lf 66524279136281)) (node (lf 1761367) (lf 131956697071716) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 7231979442191768993812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7305766425083811184672) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 15704342552) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 7896161326730020814902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371950412022486253726) (lf 972865489569775648) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 647199) (lf 3391851) (lf 7305793449980110340134) (lf 647199)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 14362001472) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130857655943338) (lf 999907978054975558) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 954862087519248516) (lf 126453166161984) (lf 7969876249829001691198) (lf 954862087519248516)) (node (lf 131953275027600) (lf 13690830888) (lf 131953275027600) (lf 131953275027600)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 2089191) (lf 7010528436916257636364) (lf 2089191) (lf 2089191))) (node (node (lf 121506572230805) (lf 126450682626072) (lf 121506572230805) (lf 121506572230805)) (node (lf 136351858475188) (lf 136350985551916) (lf 136351858475188) (lf 136351858475188)) (node (lf 1777753) (lf 9150639029324633423974) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 6125057705276382412822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 7010510435711887654948) (lf 13221666949)) (node (lf 56628540153895) (lf 10469310492) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311429) (lf 9371981917422762115126) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 828753600028540966) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3506547) (lf 7010591503803715354666) (lf 1695919)) (node (lf 130303739076749) (lf 8634103132980131954716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 1117018059967332416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963870386419851398) (lf 1035945571368353878) (lf 7969885260326791331908) (lf 963870386419851398)) (node (lf 103366442524820) (lf 15435874344) (lf 103366442524820) (lf 103366442524820)) (node (lf 132505178595529) (lf 8634112170965712289876) (lf 132505178595529) (lf 132505178595529)) (node (lf 1810621) (lf 972854492306014220) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 1026919677798285336) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 1053941275965259828) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136903762043093) (lf 76974941601804) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326241) (lf 7674674279463350894614) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138699) (lf 3539285) (lf 828752498369429540) (lf 1138699)) (node (lf 31339370061863) (lf 8412526031313100505116) (lf 31339370061863) (lf 31339370061863)) (node (lf 127007486189767) (lf 8634040099078023069754) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 855780695350951984) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 116557292929048) (lf 7305793455477668479024) (lf 11879587985)) (node (lf 7449468967) (lf 819754091852234792) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 8634031099575349706824) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 5682272791614206427148) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85231410240267290920763402) (lf 1053968765970890854) (lf 1071971067906293840) (lf 85231410240267290920763402)) (node (lf 12416639127) (lf 9150395803058917769260) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 8634112172065223917654) (lf 1744981) (lf 1744981)) (node (lf 991297) (lf 7231844334202947633172) (lf 991297) (lf 991297))) (node (node (lf 14966579351) (lf 1035930175722176536) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 126455917625396) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 693636815114158102) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 972859989864153110) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 6789140497428692369440) (lf 1204357)) (node (lf 11208532131) (lf 1053958868151468056) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 963870381587300406) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 882790198487318554) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 112711552966797) (lf 3424613) (lf 7453313359374526644262) (lf 112711552966797)) (node (lf 129205167038635) (lf 1026906483658850332) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 1026932871938015296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 104462732296254) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 7674755362948341383224) (lf 99516339626131)) (node (lf 62126769446953) (lf 524328) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465223) (lf 9371999941716876279880) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990128) (lf 7010483400919983849484) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236557) (lf 94560953106456) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 131956831289446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 855765300040679444) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 7674728328156437577760) (lf 4630618117)) (node (lf 125906229502117) (lf 1035953265466703896) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 9150539923744552026166) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 747687707224096804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187975) (lf 3539307) (lf 8191246172719034187814) (lf 1187975)) (node (lf 97318390292645) (lf 8855392004271011168284) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 1144031961552699456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 111059802062922) (lf 15906726061) (lf 15906726061))) (node (node (lf 84022336846697872777953286) (lf 13422878792) (lf 8191246185913173721150) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 1026937269984591912) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 117661971955796) (lf 14966972615) (lf 14966972615)) (node (lf 1892535) (lf 7010555458514021908492) (lf 1892535) (lf 1892535))) (node (node (lf 103914654638221) (lf 139646432772120) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 666609719791747084) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 7010510428015306260502) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3539277) (lf 7010528450110397169700) (lf 319495)) (node (lf 88859811120685952419553286) (lf 6641602571436743295004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 954865381221597242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 909818393321357350) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3408249) (lf 8781532978078582079530) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 9150638988642703196188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1144040757645852736) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48929945346069) (lf 15436144742) (lf 972885278631592004) (lf 48929945346069)) (node (lf 1499191) (lf 1035953265466703912) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 9150639019429028773972) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523735103) (lf 6125012668180596998164) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375596059) (lf 1144013269854748696) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 112162266251316) (lf 12685107373) (lf 12685107373)) (node (lf 119311374647496) (lf 720657313366802452) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211559) (lf 7305766419586253045782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3277145) (lf 7674701308757696561188) (lf 614411)) (node (lf 57727649128485) (lf 9150395794262824747036) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 128655343566906) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1071953477465129008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 125353386082328) (lf 7969930285327948841008) (lf 1204243)) (node (lf 12819243183) (lf 1116991671687872552) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 9371909869724328706120) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372026984762366017710) (lf 7674521151578461880332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 102815008792731) (lf 1144040758518464614) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282290327) (lf 8412535047308448284716) (lf 12282290327) (lf 12282290327)) (node (lf 1531272257522515988) (lf 9150639020528540401750) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 7010501419716539875348) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 116553870213144) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251522628260181950494) (lf 139650057355316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999920078253801626) (lf 765694409152217110) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 6272613645666841002010) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 7674566195271317061658) (lf 155655)) (node (lf 10625612834976808763408) (lf 136347495432216) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200551866527) (lf 9150666023434607001652) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853149) (lf 891795198718820374) (lf 14832853149) (lf 14832853149))) (node (node (lf 1155085) (lf 3490139) (lf 882795693897973796) (lf 1155085)) (node (lf 10920940896786848227364) (lf 100066027552796) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 48933166964805) (lf 9371981919621785370682) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227497) (lf 936849886690279480) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 94567328481320) (lf 7674701319752812838968) (lf 10403094675)) (node (lf 12819226791) (lf 12214255656) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 131954818023496) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 6272586616372495335436) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776339) (lf 819740897712504856) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 9371783753541599313964) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307415701) (lf 136354072559706) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7010591491709087449108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3506491) (lf 7969786161343779700768) (lf 1597575)) (node (lf 55528894275619) (lf 1026938369496236056) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1116992771199598646) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 747685508200841248) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 7527046286980775231620) (lf 3408231) (lf 8781478932684030279718) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 7822320292945868685340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 981901273039798336) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 972885280779075652) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117110136348821) (lf 1035930178205564986) (lf 936849884542795832) (lf 117110136348821)) (node (lf 91882494649641645491159056) (lf 918844280247222312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7449731147) (lf 8855401037858544992332) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 6789140486433576091660) (lf 811059) (lf 811059))) (node (node (lf 1279038238836817932) (lf 109955994943512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023577) (lf 9150539918246993887276) (lf 66524816023577) (lf 66524816023577)) (node (lf 122610110881943) (lf 136355548954736) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227925) (lf 891794097059708948) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 909815092638990368) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1144046255204073496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 9371909859828724056118) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727093284) (lf 891802895300214820) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433739) (lf 3309935) (lf 972868785957175334) (lf 1433739)) (node (lf 130303739125925) (lf 9371909845535072895004) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206375243971) (lf 15704342592) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 999917873659625560) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 14228185172) (lf 936853183077679166) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 1053959967663112232) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396576851988690042896) (lf 126458065109076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8120901689) (lf 828739304229896204) (lf 8120901689) (lf 8120901689))) (node (node (lf 8117414157133615939732) (lf 11543085080) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414162721943142426) (lf 100067638165556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865689) (lf 747674513084563468) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 7453250300183650320406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3293521) (lf 7969786163542802956324) (lf 1630343)) (node (lf 1035923583015338118) (lf 8486276978811053899804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687883331) (lf 1053944574500143162) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911015) (lf 1071947979906990118) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3416479) (lf 828759095439196208) (lf 9731940489)) (node (lf 3288719399) (lf 963864884028997672) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 1144046255204073536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735787) (lf 7305577262904345001996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48930482233365) (lf 16643981323) (lf 972886378143219782) (lf 48930482233365)) (node (lf 11437260579666835947558) (lf 1144040757645852712) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1080978823360086160) (lf 125358687682646) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114587327) (lf 7305604288900155785236) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805829783) (lf 963870381587218456) (lf 10805829783) (lf 10805829783)) (node (lf 851282596235411612) (lf 8486457135990288580660) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1794139) (lf 882786899952435220) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 7305793441184017317910) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 6789194537325686030362) (lf 548875)) (node (lf 88521290514576) (lf 13422362648) (lf 88521290514576) (lf 88521290514576)) (node (lf 1144019321196232862) (lf 102266795671606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 995415378645057692) (lf 999881589775908886) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 7453250308979743342630) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 837755296893321244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 963880277192015936) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 1071957875511640120) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46730922074131) (lf 131948911853575) (lf 7674728341350577111096) (lf 46730922074131)) (node (lf 1450033) (lf 102258876825640) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9150611991234194735176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 7305604284502109274124) (lf 7584161873) (lf 7584161873))) (node (node (lf 6862900449933387776138) (lf 963856087935844376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524816023607) (lf 11543248940) (lf 66524816023607) (lf 66524816023607)) (node (lf 118761551593620) (lf 9150666044325327929434) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195149) (lf 7674674278363839266836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3309887) (lf 7969822190140798730272) (lf 1335443)) (node (lf 55528894341157) (lf 14630469656) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 112162400469046) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144036915530088606) (lf 882793497022201888) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 647185) (lf 3309929) (lf 7969849215037097885734) (lf 647185)) (node (lf 1417261) (lf 8633995046589074866204) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1053958868151468096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857723322538) (lf 909835985507401798) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 954862087519248530) (lf 1105984) (lf 1071957873766760504) (lf 954862087519248530)) (node (lf 131953275027628) (lf 1035937872303685672) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027448523) (lf 128656551526476) (lf 14027448523) (lf 14027448523)) (node (lf 2040039) (lf 6789149493632830849036) (lf 2040039) (lf 2040039))) (node (node (lf 121506840682651) (lf 119852807553048) (lf 121506840682651) (lf 121506840682651)) (node (lf 136901614297269) (lf 125355869110316) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038103) (lf 9150621013826612281444) (lf 14967038103) (lf 14967038103)) (node (lf 3211543) (lf 6789122477532624715798) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 999887085186564128) (lf 11074117765)) (node (lf 1368103) (lf 85766202261532) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 136351656640566) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369535652) (lf 1071946880395362340) (lf 15369535652) (lf 15369535652))) (node (node (lf 1695879) (lf 3391859) (lf 7010555475006696325162) (lf 1695879)) (node (lf 97318390243469) (lf 131951865233436) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 1035953265466703936) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1071978766232567902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 819742003734659206) (lf 14362402902) (lf 999903577860980798) (lf 819742003734659206)) (node (lf 101716973625493) (lf 1053962166686400552) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226405969936) (lf 139652204838996) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16711876792) (lf 855760901994168332) (lf 16711876792) (lf 16711876792))) (node (node (lf 1302559) (lf 819754091852234776) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 12080119860) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601495359512) (lf 855760904141651980) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211553) (lf 8191147084731138834454) (lf 3211553) (lf 3211553)))) (node (node (node (lf 109960357789828) (lf 3424597) (lf 7305739405685070168100) (lf 109960357789828)) (node (lf 26940786663461) (lf 810733699129049116) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 9150503897146556252218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 891806193835098154) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715081) (lf 85771235328024) (lf 7969849220534656024624) (lf 10805715081)) (node (lf 4228243499) (lf 1080958476085461032) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 9150503904843137646664) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 8191020978444014092300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573028833030774804) (lf 1035953267681312868) (lf 8191327260602071187536) (lf 10330573028833030774804)) (node (lf 105015777091735) (lf 7822230229749414133804) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 136353804124246) (lf 6107619411) (lf 6107619411)) (node (lf 1040497) (lf 6272613642368306118676) (lf 1040497) (lf 1040497))) (node (node (lf 12819095707) (lf 1144014369366392856) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 9371900851529957670964) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558295504352788506) (lf 972858892500008980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 855768598575562778) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 14227767320) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228129) (lf 900819985864589366) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364418639) (lf 747682209665957914) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 95118293082253) (lf 3514795) (lf 7010591501604692099110) (lf 95118293082253)) (node (lf 129204361732267) (lf 954848888547180572) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333810761) (lf 1144024264971190336) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751456828358694338600) (lf 936853185225162814) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801187861) (lf 1116987274916986924) (lf 8191246182614638837816) (lf 46732801187861)) (node (lf 26941055115281) (lf 112155286831144) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 9371981927318366765128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 6125039685380314759180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618172539877081226) (lf 1080949679992307736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953542185) (lf 1080958476085624876) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 136354743648356) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 7305766418486741418004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7674701306558673305632) (lf 1089541)) (node (lf 125905692565667) (lf 16107044888) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 116560447045686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 999887087334047776) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 3441003) (lf 7969876236634862157862) (lf 647215)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1035945568885194816) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 108860778807366) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 136348770959424) (lf 882809987549134910) (lf 1237015)) (node (lf 131953275011216) (lf 1026932871938015272) (lf 131953275011216) (lf 131953275011216)) (node (lf 13893198023) (lf 8855473095452583051340) (lf 13893198023) (lf 13893198023)) (node (lf 2089175) (lf 7969759128750899150860) (lf 2089175) (lf 2089175))) (node (node (lf 103914386186381) (lf 128649974317080) (lf 103914386186381) (lf 103914386186381)) (node (lf 16644513974) (lf 139649520484396) (lf 16644513974) (lf 16644513974)) (node (lf 48934106603593) (lf 9150666050922397696102) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 6789140491931134230550) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 747687705076613156) (lf 13221798021)) (node (lf 30239724199971) (lf 1035913683047612444) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172896167502018) (lf 9150639002936354357302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 855775197792813094) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 3539315) (lf 828755796904312874) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 9150611967044938924060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478226456714) (lf 1144039658134208576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7896026205551422750854) (lf 1117010364661170262) (lf 891820485338775620) (lf 7896026205551422750854)) (node (lf 101167217803412) (lf 16107044904) (lf 101167217803412) (lf 101167217803412)) (node (lf 132505178579145) (lf 8855473099850629562452) (lf 132505178579145) (lf 132505178579145)) (node (lf 15839494332) (lf 5682272796012252938260) (lf 15839494332) (lf 15839494332))) (node (node (lf 6375612447) (lf 1035926877187244056) (lf 6375612447) (lf 6375612447)) (node (lf 103366643761306) (lf 1116991671687970868) (lf 103366643761306) (lf 103366643761306)) (node (lf 136903762043081) (lf 1071933686255829004) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106507) (lf 3178841) (lf 8781478931584518651940) (lf 106507)) (node (lf 57727649128487) (lf 8486313007608072929308) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023060679) (lf 9150548933142830039098) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 882802293115224112) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 117656804573208) (lf 7969885249331675054128) (lf 14027071633)) (node (lf 7449600047) (lf 98960341893160) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485263) (lf 5903633720499123699724) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85232590831888008332066826) (lf 1080990363735162982) (lf 999917871512141912) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 6863008545114027376684) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 8855473100950141190230) (lf 46734814781461) (lf 46734814781461)) (node (lf 925761) (lf 7305631310497920057364) (lf 925761) (lf 925761))) (node (node (lf 14966841503) (lf 1116994970222805016) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 128654940913716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 720658412878430230) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 8781623039076013375510) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 6789149504627947126816) (lf 1335429)) (node (lf 11476967587) (lf 1080980466318344216) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 12214337590) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382309134366) (lf 891797397742075930) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 7674674288259443916838) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 1035913683047809052) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311039013063) (lf 1035940071326974016) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 1071961174046523454) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670547) (lf 12214919222) (lf 7969903268128231079992) (lf 117108525670547)) (node (lf 62125695639569) (lf 126450682822696) (lf 62125695639569) (lf 62125695639569)) (node (lf 6376005711) (lf 9372026963314640552008) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 7231844329804901122060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944730714125) (lf 98959536488472) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119913) (lf 112161729380396) (lf 66524279119913) (lf 66524279119913)) (node (lf 47834326425623) (lf 136354877866086) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 7969876226739257507860) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 882793494874718240) (lf 2483200005)) (node (lf 125905692565637) (lf 1117018059967332376) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 9371900852629469298742) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339076) (lf 765702105733611556) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302673) (lf 3162479) (lf 891803992664358950) (lf 1302673)) (node (lf 103915728511147) (lf 9150539909450900865052) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291233317385855918090) (lf 14630469696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177957) (lf 972891877848842320) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517438318590189256710) (lf 13422911560) (lf 891817186803892286) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1053958868151468072) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 9150548947436481200212) (lf 16040714439) (lf 16040714439)) (node (lf 1761463) (lf 7969786150348663422988) (lf 1761463) (lf 1761463))) (node (node (lf 121506840682637) (lf 810742494416699416) (lf 121506840682637) (lf 121506840682637)) (node (lf 32439015923739) (lf 9371999926323713490988) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106505241) (lf 675616919046504460) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 7305658333195195957270) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3178833) (lf 7969759141945038684196) (lf 581639)) (node (lf 88859811120685952352403462) (lf 6715389547731715719196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 963872580610555962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208364209916567371846) (lf 936839991085629478) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 5435957261) (lf 3449251) (lf 7010591507102250238000) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 9150666010240467468316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 1080992560946430016) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 6493920523659648335884) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 31338296188951) (lf 15435874315) (lf 8781560015069509140550) (lf 31338296188951)) (node (lf 34638441930791) (lf 1080989262411497512) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 9150666041026793046100) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523604031) (lf 6272586620770541846548) (lf 8523604031) (lf 8523604031))) (node (node (lf 4228112407) (lf 837769590141796376) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 8633995059783214399540) (lf 12685107357) (lf 12685107357)) (node (lf 136354006221012) (lf 747678911131074580) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 7674701301061115166742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3342681) (lf 7969849213937586257956) (lf 1155211)) (node (lf 57728185999397) (lf 9371756723147742019612) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466157489772093574) (lf 136351925076026) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 855785093397463096) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 126452897726488) (lf 972874283515314224) (lf 1543675923)) (node (lf 16040468655) (lf 837769590141796392) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 119860189937736) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855513644349823500462) (lf 7969669056758351577100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120407194837147) (lf 1117021359777448042) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552431766) (lf 9150404810258172526636) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1531270608053633044) (lf 9150666042126304673878) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 8191093040436098662420) (lf 3227907) (lf 3227907))) (node (node (lf 35736342700049) (lf 117653516058648) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015911309487) (lf 8634103146174271488052) (lf 105015911309487) (lf 105015911309487)) (node (lf 120960977551514) (lf 792716006916489238) (lf 120960977551514) (lf 120960977551514)) (node (lf 3211569) (lf 6789122479731647971354) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbe2a092c2a5db36243b88cbe8fdf1fbc149518981064622975c3050e094ba6030804900d94b9e0778210a5cb07ac10852e381d208423cec1e7042102e63ce80b8a4df146c9375231808a018491852e1809246c296fc04923c94b7607c853101ad4b6e07c925d8a66035a034c025003e01a2547d25d01212a0654083f1151d4b660a7801d242d01ce02580728f5323143d452d78e1a152296ac41904014b4e03d9270a5334a6410352d188464962923d24701714b3e1769222a59b03e496452cb90822136472884ca593020c17c80d689af021426b432b8656035a963c7610c414b160618210a49302e4924813e89b7021426d52c380ca0bec06b52bf83b601e495f52c18186035419652bf82064af61b29270a577030c19a52b990be152295bc55b01ad1e863d080b8a56b1d841fe52b38b0e1792958c0bf01a20cb292cc69f0981239e92c84708f2f1e5c05c424d849a096a467c8e7119e1caa57fc3ed15fd471602991c4a55f0ef41fb52ad8a0a1582955c419064d491e923825c905b231441652a98f621f0291cc017017248e43be52a785fe1c12952c06303ea169c0a8483991b220e2951c21f05b921264188848a4bb497405c52a1843e090a3ccc799017148ee1de80b9247605d28cfc0b90a9a467c3cb529f85fe1c6a94ec43f2321490610e9240851f0ef4147521d80ca487294dc07b051d2efe5df8771172920864738820a5331ec43e847f3918a1fca94bc061008e485a940c06125014a5643488310f294a4e1a783b8a5232a843ba8adca4cb01fc07582cf24c94a3e07a82108f0f1e1c434478391261e0a946c2fb04c94a2e40687e991961fa2944c0bf0196494290ec2fb24394a1e3b88da48fe31ec43f8479f8f3e02e2436c8e710d94a1619d8344a5070cec1e1528181e2494293fc33b068549f629a80d6a4f71504318525b81ce496a913c06303e6489a93cc34f048549de07782088fdf02e491c87ee8fdb238c3f6527591b21f7a939c19b040149c602d80b924920512937c0e50171207e474881ea4db03dc108526b83d208423ffc7ef0ffe0c8a3c7c8e50f1d49a69108322a4cf1904915c72b24562262932c04f013d495603d805d0436495414887dd24c723943f75247a48e1f7a930c05d24a9497e0e8819d0172023c92ec79711c61e3292dc07f008a027a92cc8490f0f02e43c387a08f371e6c05c484391b2210a92bc7e31126211a92ac21b04b5494e21185a108e5200e40180b88fff23943ff5251808e01a2927c04700d54936042852f01ad492e92480b8a48b491405c47b191b21ec2924c7b1248f23643cd52458f3a474409e48038f3e0c943c2c78510051eb647187aca487016c9195241860e01941b68264a47f23143e147bf91ca1efa90dc0bf243520fe471883ea47b02e491dc7bf247323943cc52378f86231442841938102064a91ac0bf065948ce05c877b8f2e1dec3e68202a463039c034522f820a053a3d9c7b3118a1f82916c7cf0f4b23943d2522b91d223328e4c085239148a63c287e2916b239c45a522786de053a126c7e301721e143cf4245848a007c1265225895201ba0cbc081032d488e10d8258832f04240cb522181721ff44718796a43f0194183921d843a0992037c06100dd2bce577876f15e5486e060840ea43300840198242a32f012c8cb521781de01a2206c081032d102e20680d108154856223881b8c12162a3c5c78b10354826904881e8133026428b521382e6068a404c8e71011484606a8632a41f013c123520d8baa482e093858c902723a4409520991d2201a903c6050ead481609d8368a4070ce4468c25506cd2206468872a90df237c43747bb910223a43e347898f121eea900c887112e209a8ffc86b11d222028fec0f5065917b62f691fb8e56220c46f88d09017237c40551f986060a928fbc301054d15ce2b68573086a005c41a88e30ef115a635d8605099214322afc55f018615a28fac64b0ea2162a8f9c5b723e315ac2bd51ef803a00c422c51ed843e0f5a8f5c3d307ae020c10f8303054d47a610f82c30549479e2d6810aa3cb01840788068a33b10a48ce51e3810a14dc21484daa3c3478475f848d1d6547868ec8ec3091e3ac28efc3230fb71f6c47187fca3bb0f741eb51db8186034c10551d9892e122c75b51d780ce11ec39d847880d70184077806aa3ab001400180010a3a122c2ce846b027e474e42291d1918a1eca8e7c3db06a546de0f591b70e6e18c28e6c0c9019e00d28e5c0670a6e11e28e4c53909b5471e39687310c5547161a7812aa387019c3978731090147065e083dd191546fe03080f7095601aa8dec71b0e460bfc8ddc54101ad46e629991b783d618b28dacdab0e6e35ba8d9c0ef03ce082a8d8c0ef235f018403451ad81de46ae03084a900d546a61a781349113238c4444213820a04b2106c213017e08328d3c0d1041d469603080f100d9468e2a391a1907e467e471885ea33b021429b84d2a33707ac1055195810a109c8ca462f8a62019c24c842508f518ae31780d30c5546660308531094211ea8cbc06101e6129c035519589de14bc26951938a62128423c5191848208e401a518f8c1a46361f28756a31718343ab5189860a0aa28c3c8dd1137239c44d5185897217ba8c1cd4b0b7235b28c0c221060209b28bfc56f0bd545f665a85bd192145ee12a838b0505) (ReplayFast.packedGroup 6 0x211c42192290f36003412d53b980fa149c3cb53b780fe03a406b53b5803a090a9d9c7530eaa14329d8c6050bfd4ebe212849b08f14eb602880a0a7570d3c0298248a7531e3c42053a783d603dc92e53a580b6168446591d302894e8e0d0808ca7430ba420c83f6a73f0114050539d85fe1c5c29a86fea73707b4084818ea7331c2432b86dca66b023499a8202a72f07b40a7539583be0d9409e5393820e07940d4818ea72309141f1835504894c9e21285ad264d4e3e06f803d09ca02429c6c4970e921a629c5c6b90d654e260e980ff0b3a04fc2e6887f0f6d1ffe15882190ffd4e1e2558070a70b166c0a253838e2e159a9c0c3db07614dfe3a9871aa6fb0344108537b8c161d5a91dc07b05de48ea9bcc3e306a51fbe03d82ef077a1fba9bbc53108f50b6e098860b03910b4616882daa6eb220c2f55373808a469416780a30aae0cda9b8c2fd06594dbe29e8480a6db147c3cb536b8052053a9b4c02f02554d9e0fa814ea6cb1aec3595363a44e4d8600e91aea6bf006c8d7535d8d6e4d6e37386b0a6b3103c9abc3df07ad4d5617f832ca5e3018c97847198e321d5a9a9c1e9251d4d4606a8560a69f179c0bd534d877a076c0ba534b87ca1b0c16f534985fa07dc96d534783ee46ea9a2c5d324294d0e20f846aa6831ba406b533f8b2a054299ec6c10ead4cee0828156a673195423d53378406023c99ac78f0f9d4cce12d801508d94c462a09310a6630b9c32c870b0db946ee18591baa65f14f42d6847ea65b1e9c3c8532b8d6e1aca994c4a70ac14c9e29e8478a6231da4988532583d24b9a991c33b07814c86272808ea63f18242c6531d8ad64c0298dc53108f1005e09f91d1002d4c662988560a62f109422c53158066116a8efc2e70cb21c2c8ef825a8d2f096c3ee87e5106e2124458843908de16e434b53138b42051295cc79725714c461858702a61f15e408d530da3da090a985c13f255205da984c42509014c1e2ca865509014c163048756a60714fc212847aa6031e0440352dd8cb64b4620f846c8a1314c424042db8a12028a16bc2db0ea60b5a963c5570e451ffe17287ff05214afe42f8546a5571da41858410a4f31e2c395526f81da141405143218d7a0b7216ac3230eee0c820dec1bd037e1d5a169c2d505a5497e0ee8796a4b3204c4035257808e46ba92ac73f02a1494e07b8560a4a301248d75247a4ae11b2921c1dd24852a3e03b8a8e849b017412651a980ba491a2b9c0db24bd15c62b885728f870bbc3e148e980ba49ba147c07b051d239628f854c91c70ba495548df80fa496246cc07d25a1235e29692c691ab0bcc95f48cb8a4a494a464c06725b9231e1769254918b014c93c48bf80a646a20bac07902e9096602e8258812301dc048409580ee0252148c07b052105de03c817682f701e40bd446f80be11ba236c05f08d9023603b808c897b01f425e446b80be11aa239c05f08e511c602f847082f301e40bc425f80ba097a12dc05d04b5097602e825c828b016c0a2413f80b604fa0a0c05b0281050e02d8142827b016c09e44bb80fa12ea25fc07d097d023e03b808e812701dc049429380f60a4a260c07d098122b603192509103237c44048a991be22a240bc8df102d227646f889c8eff23643bf489791b222b243dc8d910f51f6646c87d88f4f23643d3479791c61e5a3bcc8e30ef1212e47188be9067238c4254829906620a2408c83310211fee41987fa8fd720cc3f547cb90661f2a443c897110d21ce44b887290b7225c42d47c9912e1f2245cc8cb117122ae46588aa90b3232c42c489f9196227a3c0c8e90f0122ce47488b2914b23a4452483190622322458c83111612256418889490ff20c443f4869906221a241ec8311079224e44988c6915f224c457481d91262072447c8c5111d21f6462887c8fa723143e9477d91ca1df241bc8e5106d1f5e47287d68e57235c39548d391aa1caa466c8d30e551e06466872a802f1e0400b477f8efe005a3bec77d002d1de63bc8016a59f017496752ff83a24bfa946c06525194836305920ca3ef020c8fb51f9810647e28f4c08323d1464e033919289a7021426940a780fe029a051c07f01450996032826489ab021426a44d9810a1362136c06504d909a6032826884cf0194133426b80ca09aa156c08305590a9604182a4854f020c15342a981060aa2155c083055511ee033847a829f018c0a7415580c605520abc06302ad01c60308070814301fc050409f80fe027a052c07f0149054e031815282a3018c0a8406d80c201b20c8c0810321063e040818e832b02040ca447d80ce11f223fc06708fd11e60338478a39710a48e551a5809246928d6c04b23594606032918085a70b4c3ab521780c6485a917c063245d4bfe03c8101033605d297ec6bb0ead1fe646587f8a5f71adc39141c580c6079c0a741c3838a1d540e152d985d2038420c83208f8701ec0ed83bd0f8605d2957c06303ce4b6290bc045242d1206033848090571ec441547c38f860a4a911c5ff0c611fce373876a8f871fcc3e1456381ee158a417c893105d1f7e179805d03b64abc3ef9222a4df0bcc0ed83bd24460ff43efc7df11b220aa429c83110a51f8e2ab850c8f7b238c3de4783802e1e0c3f1477b81c201f43bd926ea5f30d3c1d852f78eee081a97ac10700694bce03281e706e2053a978c1e701ad)) (q (ReplayFast.packedGroup 6 0x3f0aa73c72d0c65538e6fb81631c55432e86594e329cb378c0af8dd8a9c7018c030816529c3056470050cb80c601846fb8ddd02b638aa2d2c72d0b4a432a48cc25f0f660512482c919299a2412a6ece0b02b237b22d2c0cf0196169431954d9819e02f42b094df240d432e47d90cb29ba019c03091791d6a3b34a6c85871d52122449e54df819e02f42b386c10ac1537686588fb00c2033c05e8023003245e476094d90ace1584096813129b71b04a6654d980c6018471bce0f1c6e05646f850cb81961cb406785d70c66432c399872f29af25744848255123d45e606580bd0421432e03280611cc543268bc90c9217a195c8655179a2f245ac32c916ca2f3196c32e9178a9ab09bc73d540387ca500aa69c5010ead534613b8e40a99f0f6c3ab54cd87c6462aa65ce2704ee38a2a64c2bd0659531e3038756a50b0454942880f10e6423aa62d1af2987007c13253a183aa4e82a60c2e7049952fe15682a7297b0f741e954bb83da52e62d48150a96f107c243846aa96b085ca59c2f504b552c6305858a8637011418d522580964892a57c839109d52b629f847aa58b034c96254ab89f652a621384d2a94f04040cf8176a94b0f7c8c554a38bd205ea95ac1e305ee4ad2a50c1d902060512a4fc0bd0176109c02a8034a8c70bb412f530b80aa116c22f858709651fd60ef8144863f0764081819b02b24c2a18dc0e700d90c5e02f865d00fa1a7c10d8317049a096c46387e5063620c436e4317862e0a443fa926310621e6418f86dc862f0c6418b94630db952761d1839915f9526e0d98134a93322e4350549791722212a4ac8b3100d524e3b987751991524608881171431523e03181510052035a4e0c06504ce00ac06b47bb9382022c4c345ed867e05cc2f641a58f760692284c4b10a1212d2a46c04700dd522e2ec9214a91310c4a43c6390c7d52160f4941aa9071d4c3a881c9038e0134051548190b622829f8c64d0c96015c9f8547f852e1aba9f5c80b113a4fac1a2547d8c72226445986a088a30f94364809d05b910fe21f8451006951ee02880a6a8f3423484e869f214d51de31c94758c824fbe9f788a2a8e701fc04186c7047a0b7a86bd0d71e8e0acc8734fe986c2415277ec0c9018e0214041872f0e5a1ad277dcfe91dfa137c77d4fe989c2138c7f4535b8d6e4d6aa38c43328df234c439857aa8db1afc3ab546b8c1a144a35ac6b30d6a1adc3814f638dca1c727b0cf711ec206747704f1d8d6e1ac2783cf63101d3bd67838f1d077a3bd2a34c64128cf227c4065465867204441a250cf86720d1279ad0cf056e3cd2a31c8930f3d4d7e05d935e9deb01fc0408ef51e39518615a82b11e793dbe79482b320c93c6631c86409e0f020c7838f19033a067c7b74f199e0e01fc0418edd03363c62a2fc6870c81436604280810c0617fa847c56b0b7615f27e3c28d097243647e38365211d517631c828d1f5b12e43534f57868a204443a42db80fe00a400d808105b6070a77ad45d06ca3d5c7d681a11de94dae062936aa8bb01fc0408ffb1eba0684782545b917220927fec89f0c7d3d7e11593fe9e0f01fc04180811e0e3ff40d08f5ea6b70214041935aa8af515c8084f1d80fe0204785cf0b28b63dcc0cf8f1ca003208440a4f0b9e1640027b1c8730af93c460d0819b1e213c2e7b181a11e15516e0cd819d1dc551660cf8f24a8af3d0c0ce9028a8ab0c041108266a8a718f45964b3d85f6513a599c05101452ca659e8b33085e2ca2a28c07b05ca1e7aa27c21d04cd4fce9f983e50141513631980bf0ac9512e291842308e64b2c260544981f21592a23c05d042e1de2a22c5270846197423954438cba11c2a20c103249150fe26a84db287b18142fd543b81d60b04051543983de0f3c0c7543781ea50d60f480d6a86703d40f580d6a86314fc23f542f85f20af4a16c21f05490efe1df88ce9b7739ec14082751cc933a6a168ce90ede1dc46724ce99b761ddc674542d8ee61db43ba8ce6a847018ca11542b8c721912a14c4e109be3b92a13c86f116d50964f7877113c1508e03385b2a84303dc0748eea9fe73fc47f986591f7d1ffe34f87fea83f17a425d530f80824c3aa0ec69f0dbd506e041830301ad50668f1919d0d761abaa0bc0ff02063b52924c05b24914aa60ec8175255204faa0ac52b0cae11b2a09c0d50186099c00f806ca8231c34193540f83da04240ab540d8b46502e29e847ea7f314dc9fc524b83a6492c0a1540983de0f3ca03c303081150161e791f8866f03ac051432f866e030419754038c1a02740e65401a1420d847e053ff8c6e1902452c8a51131499e31b9266826b041c0c7412f826a007409753fd860610429fdc6b70ead4fe6214847aa7ef227445b53f58d7e1c8a9ecc2370c9911869ec84ea88af115c0108460a7e703b405153f1884e11629f7c81106854fb6301858ca7d71c9c31f53e990da226c31f87250af54f9e11e8358a7cb114c2c847f791661fda9f1c4530ca148269049284a7c30a748ee53df8da21a929eec605099217e29edc60727ad4f664598854a7af06142fd51f5889a47d2195c83710c10ca6194832aa7ab0f743ab53d38de6035a9e8c12706b14f3e08b81a6a79b0f2c3ab53cb903e1f1a9e4c29d0d5d4f1e14e83d0a78b0cec1e353c3843e0a9a9e0c76707a54efe31c86a6a77b15b42f753bb80ba) (q (ReplayFast.packedGroup 6 0x1844030815922f238d212bc2570c2204348bc90ca84af018412b94ff1d0d095e03088cb29d2184403080631c0203fc0328e551196120c06780bd00b24ab46e680392a46137427785011d0a148c211856704ae38ac73587af272a46e473f81e103b23a2c70c89530e323a349658e730cb609dc4854e6b80ee01940308e55019a0164012884d0f1e1df475684bd042e39ac34e8e43054e0abc15e809101ba39ca8dcc06100b218440328e5500c6380424192ad1b9a548c26e88cb09de3a14291842304ae38ac07f9395027e39fc2ca85a11d1646e49d8895329b1095e01c807701fe074c73d80db0f221e343d8877f0f2e095c09e55238906033c05e8560a55b033c05e92acaa3713bc2b048f78b4223daa8bc1e12a23168409f550b89de4654a66d3ed08b14016a8d892e9cf7068473d4ead80f6086c3be4e7b81b6023a73bc60b0b19379e08d895d8f4e1f024a9c0cb004606b41e5818e928f068499b493d8072036c49e48cb8c22019c03080631c0e45e4718861382b223ea308c483019e033405e806700ca018c03080590046006401289470c22232ca95856129be1374a9189531d42381c72d8de903c245e4718895d0b2a17742c28757069a4014a66812b1ba206641ef81b300ee036c01e808f054a387c3c68e6f02061ef417681770c2615ca4aed5110b0a1d5ca8585d5129d254e24194df019e02f42b3856100ce019403180610a5225746f38e591c0a3aac8bc81e10b42196c7178e7b1cee1c5ca88866d1d5a254c2ea95169cf7196c13b82e701c24eec239800f002a53024aec4830a52033c05e856109ba537c2b3806500c201640118019091237cc8bc8e391cca257438b8e7b2a220b9c2c28757069a40140958dd5036601dc01e85731c452576033806500c219b4756865d12b954b63048590aa47232c03380612a4554ae465806700c254a6a2095291d415106a208eab090a3b0aa94ceb109263adaa91d4e91d054016a669004aa2b018c0308e05090a382aa20c48d2a2943167028fa5891238426f5c2b70121376e30d88950f6d232e30888cb00c2120c013801908b2161c06780bd218a15846f648cbaa461844241802700460064465858728821174098834f0c99232ea9489471f4a018426e8529019601940318059004637b46ec8ddf0a0213bc2828deb084637cc32d88cb1082213425d85e70bd2376ca93819122f20732a94cfa500c212346f947878f0e152a7d2c06700c237a430884830b0e3e92a93c0cb004610341ef8190aa47184403095230b0e378aa91c48300c2548aa92c7b7112a187aa91cfa51bc5508e24784951d4118464a386112846548ca928599129d5496308942300c6018470685a1129d548e308942300ce018c0308eb31c0e166c4a754cd804600641f094ccaa43086c126526185da4982a8fceb7090e3aaaa8ec01308e5401605e80192009541ea838eb2aa1f09bca60550382c2074c10354cd87ca04aaa20c5872567009c00c845d0d8a11627d2c027003251026f8c6c52999251e6f889471f4a16944b2848300c24acca7485e50bc61614a818eab090a543c76154e99d1a12247404fa58b4a259403094e912ba19f47d28ec8a9d3033c065873b129e53a439a8632aa0f3a9c2448ec8a883117422c86c52a21251e2d2896500ce0184a8389470b863acc2d29440aa371dd44b255079be2169403380611d0623ec033806122f238c449783b903fa049c48155038cfa1cec4ae52b389064aca7d2c5a512ca16f44a787370eda25aa6f8cdf100ce3e9406780cb1f4e16944b2867d2a0e25726f8c5a500c237c40309503091e37caa81c0611bde540c8628decaa33211442191d10f36002c09f55038906033c05e856109ba01842f286092a0616442778deb00c201946ef80671bd237cc965865b12de25e2a8bc6cd00ce019432b866d12f21a44485551589123a92a87c5a529be543a756ced109123ab2a89c7590b2a18ca4b7c67d0d1225baa6ad4d51cc95446011801902625334096550faa161d5aa86c0790ae5542e1a683b8aa1321343ee55078e6a541639d8632a597108c29180cf0196195439a86330c6216542f392cb08e540160e0809e927b068449e4f0f9e1e40140cf8f209e1f06840cd8f0eaa0718249f2550189921ab2a7ec6c9013a145aa7cd17929f14b2e96584baa9d7033c0138908a883120c2f2532d884612ea70ac1d92881383e116927e9b8737046ee8dbd033a376a6e0cdc11b86067c70a4dc18342066c6e0493d811e4cb408d49098d821adc26a45a5a9d6169447d8e0f0bae175449e8733019602f410894f929f6057c0ac90c529fe53f448454ff80ce0184741848d1d1953f60118019025a033405e806700ca018401383b1069e53f475b8e651c9a12141378eab1cf61164a6d8334a9fb019c0328061091a391c1398e5aa18b019c0308df3091a37a2707c06300c253f48628e0ea9fb23eca7e813b129d53f6399891ea9f7019c03180611c22123470354f980ce018471c848d1c6153de4058342a9eb1afc32554f38c6e18fa865c06300c2432aa75d4eb218a018476354eb8b4a150c03380610e6212cca7554f1a6020d0aa77c26f1cf153b69f793fe8b4b43142d254eb91f6253c2df893ca18b033c065873129cd169686285a529d3019c03180611d8e383c2ce8eb4a18b018c2d280670b66253a7e1d0c50b3a) (ReplayFast.packedGroup 6 0x22e49ef8bf910531c8c27786528d4b0214261955d2aa605c430284c5051212dc5e38f9f0d4a2c4c2778c7d291220a4ab04c7d851205c45e3955f2ab6155c63e88291b321db46cb48298c721a9c45e8829278a32043b68c7e98fb35245668da51b2631f46828cc7022e10c41f68f9496270a240b88bc72abe145c215845d1ad6522458995619b321dbc6ca4b138c721a9c45b88bd113a20a4a15822d278a2c4aa44cda50eda368a6b5d2c7057e1d5a352d55f2ab612dc1448171010a130caae9553178e3e7c302876b2ac21b3439a87370eae0afc39184ef0aae176c3528c7b9a9a1dd465446a59ad61a9445b88bd113a21bc414957518f610c4a4491f30ce635a2abacd090eea3242ab9cda32ae31dd46634f9f8e5a181426195570eae0afc39792eb0e3905a60b48a0f0b6e28926b5cacd1b2634146b58117086216dc7cf5557aaae1dbcab7c7771999555e6d4877119912f1e5e58bf317ee18e435388bd10520f1c19f8bc70e721cccaab524b80b6492aab6c115022e2642ab5c38907420e7c4d055698eda32c2ab3c7310bb95596182871caac7088418082acaac31dac39a86feaabf007c00e82ad01a2063aaaec0c1017e0ab4017818eaab7041c09955598c0a4f52164c605059131ee9e28c7aaaaf2fec3b68bfcaaab25ac3b6896485930b243ab5553860650e40f7802301ad1c061828700aaa30794105431785ca0c5a99ac0db26694e260b39388a477076c91d47ef83b61fba9b9c0eb26e5252629d8948928f036c4a3546181de01c27b7d4611edd50460729410a89b14cca26554f8a3e187a9d2c1e127494e662959398a3bf09dc8ef51b980fe46e2465c6bd119537ae01d8deaaa9b0beca6254a383ba528aa4ec3a729394e160f09384a88714aca21532181be4c82a1bc2fd286d552e0f58632a553040c95453a380724e8a963c6c1258d0a3e177828e91cb038c47248e381c2238a46cc52311b1235e0f188d6aa93180c9eb496f8a3625ba47fc1f111fd551e0f88e849cf700e473d54fd8c1a53f2a3fc6bd28fd55160f38150a9770424a5d55438cde4ffa955c1f725554fce07693f2a72f04249cb55418d7e1932168c0ed05a154fe35c86ac9cd70c0c735547387c251caa9ec0a100a254ba052c6c30d6e1b04a9e80c3014a028ca99802109b154f636186b70d82135c26a95330042029aa9ad52b2a6a028aa9dc0530b2154e62138590aa6f135c26a803327ae0aaaa9ac01f00420a9c06a84d4aa671d449eb5531aa5e028c05380c327ae135aa97c04d0b2154ae06080c3054e00cc26a55278a82548e18280d6aa2b0a9c18183d2aa1f14f42d193aea9ff0874132508f822a423aa2fc22d28bd53ee1ed83d09ebf19d47af54f985f609aaa74c02f003a0922a6fc21d04d1536635c864ca9670f6c1e95463883e11baa2cc0ed01494b6615892d88dff14ec18286ab0dfd4e7e10b827104b14b2e2a081f70ed218c2959c21b28c54ab60298132a01310cca15495392a6516480451f79d1238340ad8dee82d347dc70081691bb147de0b181611c55345e6888d170d9e3472688c6d30da234428ecc3d7057a47aa8ddcec323b23b22593c43308622c9a8dcc06101ce46ea8bcc0b7016a0964862c7b302853e96255831a9c0b085c17982589beb039c9cf4dc1808e084a547c21f048d25e6212931a92df108426f84ba92931aaca1f490b844247da482c2f306be46a2481c043092618f421b48ff8a7217dc31848fd8212489a47dc32d0d860cd247bc66d06fa1cec0ab48ed995216e466546fd843a09b237dc6fb01aa1bf2465c29d05b11f6617480e50e22467a308c051013d15ce2dd85c11a9904e620f851d09ca00f49c78a8f0f2204e4421846a84af01c403780c3017b008423c40598cba52ca00cc8cb04ae006403180611c1a123c708401980c6018412b801922f237da00cc1fb00b2095c4658611021a120c06780bd00c6018401380190ae636fc0d087d90ac2545422c89030b0607323ecc61104ae018c03085731b7e06840fd8059021a240c309c60d039915ce030825700c6232c3ec806100c6120c95690c480b3095c465806300c23e948bc806300c2095c46586110906033c06680bd00ca01640128dfb1bee184c70288ed1c16158495684dd09de36fc70480390342148c2118e7b0f1a1ef441984bb097a179c34e95271bea04040e8857302ea0bb41dd82ad1bf923b612b94fa8fb353ec70542338f221f641194613819a018c030802500f601dc03c8dfd1b7e37d416483cd0549095e12b86111196184c0ac88ec91eb06ac05048ed80c245e496584891c5d184e12b890b11961844241861311da23d42f248ed821a032c05e8061004600642c8860b0c12180c10588ed032202846e048f5890601842ea94410e7623d4a6f88ff0c9623f421886731d55184e47b85e28bc315b42bd4257a372120c48582571196184406780bd00ca018430988fb259617843a6890522f2389c719865b12f225bc2298560920b120c3a6873b0bc51786013801908b24acc482873b0e9a1782482c06500c24b2c482865b22f2389a482c949022a044c48252cb80c245e471c48f791ee1692309c6130c2146e6308861329f1251e01c8946a197085ca874f138bce18b2756c6e50cd93a162fb81909cd70f248f44e19848619424a9c1a103363c4a485c6111216057447d490b91f6)))) (q (q (ReplayFast.packedGroup 6 0x334466c8433045e022c31b8b7b89d652043224857896e1ce408b8d931a5e10cc5d9808b09d6215c625880b10492176219808b10b91ca68c6875f10aa045c39c84b716e62e245bd8bdf0866139c40688710afe1ca42b58737068e08bc5c64bdf8e5a328a5c8d49910192dee39c84b7172210cc273880d10e215fc394856b0e6e0d141a38383045e2dea273c63910b222e42734bd3aab21a825e8c6cd0e352e463968d3097131d7c39c918d10aa045c5b98b891722022c0cc95ad09aa00cc01880210496029c0998ed9179b08a45a94b918e5a2ee25c4c72d1a692dce39a95a296db327c60c8b890ce2208c11794688f93045c6108b91193a208c045880f0f924f3a42ac735096e215448dcbdf16e62ffc6018433011618dc2758857113a18fc338872d1809215639a8085096e2db45f9863917ba10cc5b8808b09d6215445986a10d9a1dac38d871d080a101c396852f01f2246c06b4b6d8eea2f345e88b6d17a6022c219867109d656a6a409486a7d756b426a4aad809e029a3afcbc727b61d7c566918d2b7a46349ed875f14e612dc5328aad159218e411784332012226445088b310b6139e350955909cd3dfe117833907124fbc8044b9f86720e241a1475f93e64634ade95af2b5221bcae08b9f096e045c0cc93eb0ee232741179593231a56b43ab84d500660084099824b0bf63dfc1e5875f1ef957065cf84b710de34cc9f5c08b27d62f2a5cfd5af173e56a63aa95a8ab7f08b45744fa1870a2ba25cfd18d10de2e7c08b81992b7e1dc45c884332b264634ad6875709aa008421381330bf63e841e5875f1f2956fe8c68bb690bb13ac42e87cb279f4f3c0b885faa7d708bc21993eaab7b386426a95bb8a5e56e629d871a9c3300cc0108e18ab5b035406195acab6f18ec36b86a0ab6b03e419655b3861e150c39155b1845e0ce41a355afa31a54acad784d500662fe65fc82a6ab5f0354ad6c32d18e138662138e18ab57013c050518d87ba46343ab95a98bea0f5aad3cad12b4b1dd454d50cf822e1d646cf8c4f0c760ce41c190cf100e1e042b591b4ab47045c3ba8c1f198a0ce4411863b100e1e042b58737196956861a387290afd565607680a0aab31b342a1871a8b0321cc2c053eba0125204275518daad20a64aac93db07ba4fac3ab872d0bea56544f9886f231a567e56987711535463608b84b705122f2c9df88b710164634a4a8c1f219e56761c28b1ca92b1dc44128c50a31b0a6414a94bf080246329f5d3eb2ab20a64aca53eb851255649ed84b70d521cd439c95732ac24faca4a811715a152566658c4f1b2e0ce41c193bf292a0d129f5c7752ac2330c54d8c1f198a326c9df8433022e0e2433893eb116d566e32c8366ab330214acbc43f0c955656aca864d00620af463884d4ab2b1934325823f084e473426a4c718a5e31c2ac9c18d0bf5564611693feab1f14bc26a558d886647c2ac5c4290a6e1352ac3c4ad009612caaacc60527ae068e0d193d509ee192a0d1c1a32ab256241ee93d509fa0b7ca74958695272a742188a92ab130f741e85587ab0e034c0f784db23da556aac3c19107ad56161e881ef0321560605f95808d231824277858a8cfb1a4433e8b5c946307f45184f9f8dae3e7aa9cc085006a04aca9c558381a6104297ac0850b16163421392f4ab030644061803109b555fe010842724031644353c1070255068e0d186a6878f48041e34d4b9a961dcc6a646a78d4e55a6abf8bc69ac335843b895689ac332cc3ba8d60aaff1cb463d557daaae55ee3969577aaee1ddc3ba8da6aaef332c3b98cc88d4f0a24ab7957713e61a9c354c6a92af31dd43b68ccc8d53332c3b88daa8d4f12dc39886a90ee236242b6872f1b4218ec35388b711020ce43998c508d5332d42b58ccd197e18542f5888511721cbc3548cc4aaef0a2425b872d0e6a1cdc39c8adfaaee1dd460f8cb5198e331419c856b0c762b7aabbcda31b0e367c627856d0c760ce456f51fb867247eaab7c86f2acb1cb4ab0cbfb2abf1dd45e74bd5980a1dd45ea555d80620084098555b80420922aa9c55901ad033e01380cf09b5554643988a0a7bf14ec18293dea87b109c3255427843e19329efc2ad0066136a682c5c31a0947fe224864aa3e707b40848190a3c303dc2b3516da84e15f27cfc61522d9356e7cf8d5aa37703e419a518da97a1ccc208516d88ca45b27cfc6d31aa9344e36886d71a2535ae36886d71aad346608b8115133534468f091ba8af715b49de91ff0af5340e30a8d6898fb045c08a898a98e314ec38f41a3834618148c64bf985f255925e5ccc30ee236625e3cca90ee2353a0d1c1a328791aa631d86d70d512b7e44088b70d4d21be5fe8771179d20a66888d18904f11947d148258706433a411c389219d1a9656f81171abd0f1644088b68593079406b41a3859205c430284c3010a12dcaac939b2aba557caa9955b0d4a1d5c15f82c32aa20f144378829051227cc58993c510462094413880b11721f240d193df2add068e19d8acf1a9636a4664811707da0d140d1841b1f092c4e640877118c127ce6d28771198d21be14484b70ed61cb436687390e6a1cdc328842b0892176cab9806d076627cc9e28823104a21bc45c86a90c76351c6b491f31a0527ce63889f302d247da1e2cbcb179e0f143ba8bfa878b2fdc14484b70e5a2ff41f683c5104a) (ReplayFast.packedGroup 6 0x33324eec1990032068c274492d822627723fcc01909d356ec26b43c5ab6e2fd200cc4b700321b0c35f86c1078a1fe439a87390e5a54cc49684e914e2246c55f492d97d2246c6ae44e98e6a2f8c48d8d59187a348c5d38d53196218ec117808b152a13a4406491b8eea2e2c6558cad18362176117867106720e24a7647f9878a2f1a274c7f910b222e415d84e90d420c3c2a186cd0e41215e2d08eee8f9303c4aa643c580321b0435f86c30ea212dc1e287350e5a54cc3e48857252255c469c8db110ba2ef242bc91b14f11f2600c86c1078a54cc39687390d7e1f24ab2892d10ae2b5c5588a8b154608bc8048a61a8ce2a5242bc77510ae2a72496c6c3125a54cc535492d8d8620963ba8b8e8f930f1400c8751153e24b41f486c10e5a1ce439a86bf0d8612dcab088250f92298442e8d3094c3433c66a47c9822e1dd43e4863910ba2db2412c11714c22ee45d08b7f17762e6431c8433067220941c1880d100e227c45c8813290e566c3504a618eea1cdc534492d8d8253ac3618753010a1dac1e8853b0de654ac06b458185124efa1e2c019096e54cc1e28acd0d821d445fb8581125a2174697492d8d7e364a2c0c6c3177d0f1600c953310de0f142c0892d045e10cc80488a1114621cc408956d2b4124b600c86bf1795208e45788468b030064411858090ab15ac3c048238ee21b0464d45818d8234ca273c58111410f1600c83c50ee21b0c5c743c580321b0c5db401989ce181442a8bdf0d9a0f14411801923fe1cdc6a48735096e24b46568c8d194a18ec23286a1116e22a432f8681163124b639a8739125a351c25b863b0d4222dc4058ba3152924b625b8c39186a30a431d84650d4222dc454865f0d022c0a00cc4e70c0a215454f8823078a2f7c37986cd0986463404284b7003232ac6578b8b125a297200cc4e710aa208c1e287390e6a463400c8ba51aa2355461d822f152a203444f8f5f167d00663028a9f17be1bcc366873909861cb400c4a5da56e2a4a00cc085096e29741c18a611532155c2ad801901ad2a7e0c585fa95332a4c3ba8d52952718e411786a127ee1fda530c775174d29763ba8c3c90470f1442a84e70c0a2f7c3668735231a12dc5b78be917ce18ec35088b7113a22a44118be523fe2f6439b8be108ca197c3408af890471cd45f38f5f15f10f1642a84e70c0a4f5c52e91ff078a2f544118aa10eea1cb456e48238e6e1ce408b872d14c2309464a8cb910463382530c1170eea315c68d8d7d104a16dc2b58f06878b181439b8bdf0d9a4f5c39c8735096e55945308a9315322a7c1e28a8295271cdc5ef86cd0e721cd408b872d14ea2a246498cb719b6208e2db856b1e0e208a544c339022e18ec35088b710162204411856b197529d66138c23183a18ec2b585b9180529a608b8b9917262de45c688230c760ce498e4a618c0a1cdc5ef86cd27ae1ce439a84b714c21cb43ba8adb15162b141e2c63b067215ac1e24a618e721cd43968bfe94bb139c302885527ae1ce439a918d16e6297453c8a6915aa2a8456c8a89045e18dc54a880d113e1fe432086450ce610ac5c48aaa94bb18145ef86cd27ae1ce425b8a5d180a18e435088b71016227453a8a61045e1fdca158557152529d653a8a64980b4f5c54e87750e5a2b5a53ac22f152a2a1a52ec735096e29d452e8a770c721a8445b889d1ebe292a5b9c85509ce463425b956516e61cb4ab94b738c0a2f7c36687390e5a2dca1e2c3c50d41300e8b686a097230ce43c04b73822e1cd46018b910c721a8445b880b16e62e64ad88c26972333546678c210c762e444114c038e6a2ffe3ba90ce97bf1dac9e685fa97ab1cb45ea493b872a274200cc0191275215642a8bc697a70ce41a1485590aa4f6cacf4bb3a53e1c8a5cad2a70e452156273885523fe21bc3548117172a1cc464886a9196a1ccc2b585b7183e15f443a833910220d1c5d1c2230c992e56354886f0e621dc468581171ae21ccc2b585b71e0e525242ac4e70c0a21549eb959e9713155c9638517061e021c15d4abb989e23345da47f78c7250ac21585170e361c8c04386cd061e1a843fb82ba90ab27cc8c684e710de12dc5e58ab710aa2e3c1178117096e2abc1a38339183d21563b88bb7045e1dc431c811710aa525255bc7330d512abe31c880d11721a84366889f285610c43af8c9094e708bc31c8b5b072e0d2442ac80d113e22e4a1586a108621b3442a4a639eae423a42ac71b0aae342a3afc5570e351ca65fe86d717e9139e8c6875f0e6a1ce49ed95bd09ce1ca45318abb15722a1454b8ab714e208bc31d8a95101a227c32086710e5a2afa394d18d0ebe56f42738739096e1ca442a8ba51a4230ec6a88caf045e022c54a880d0ff2216415d95b309d1215639c84b710aa32ac5c58c99183608bc045833914e620341a183851631215639c84b70eea351442a8ba3045e022c539880d186e2a5619c8383068529ce31c885911722f4c27448cd86720e0c117834290ab1cb46914729a31a56f45f184e7a31a1d7c9ed87390e6a1ca442a84e7155e29a456c8a8915aa2a84219822f0c6e0ce41c193ef0c89139e25b873927b629cc5c48639152a10cc273872d0e6e2a2c56283390ad623325c4d3db15912a563968ab094e71dd454e8a6110af2a547bf8a8290ab4f6c53947298ebe1cd48c684b710aa1ca442b8ca1172a)) (q (ReplayFast.packedGroup 6 0xf4a274c6c529490e2620183d280330e2400c872d13e50e2600c9572868f1b0c9ea420b8a5e50f426a40cf862a408a00cc0190416033c26b852f0a760d1c3a8871a868f082c00c8389019e136401884d701a6478c398873302ae14ec397852f02d2109c39684b7153e162c36185d9115213a431c8591021a2aac3948347110622dc35095b70eb6360c8bf8d68868f0ce44058347068a08bc7d04aab9a6636846b88d0b14763144232842f02763f9a454cd991a02359c6c88f9f1b01033e06786c10c12529454f84db006600c4010953884170e2439683890e5e082a274c4e917f91f2e09d8ef689d32f6c5fa88a917e1082e00c86030bf6062caa483892afe13a426a80c30a5e14ecac58aab04162a7c361953d0e6205c425b8aaf0ee222f45c78a9b0f96326a557cbb71a6636846b88d0b199a2b4c51d8465011607f47904aab8bb24fb42598aa1a5021c8254fd3d52b5913a61c4872f0032180caa483890bf6522c25b93f90e62567c2748bcb2916083454f8771196a33144548c90953f35c46858ccd1b4228ec232867303fa411245ec7712b6e33123fbc22f2b7d1ca66248c41115230aa274c6c10c06114c32980a524010e26ab084e90fee136401884d701a61aa439c873702ae1d641c4802100660064394860b07be1d5c36186bf076a092c6cb8ccb176a313c51c91b5070622f248dcabb19951ca626c84d7006214ec29780d3019e0644394891a951308b45ac491b804200c4019891b102d1fdeab084e90712006435486c10c124f540d784b70e72365c54486c119962ed4627822f0fed2a2627480190d825294304852f232a136c2c888d180620084095485b809a03ac04f43898712558240bd51507ad0e262748019102e216c26b84d9006600c401086a90e72034c39b81572b4a182c1ef87570d861afc1da824b0eea277460f8a01196a2e3c1c488bd827608bc7db485b8d82205ca5295a4902f13a425b819910b622f426b84d901a614ec018819115121aa439a87390ed60fa48ee8289277e1dd445b8cc5183e2c7440b833907122342544c4e9117a1364018819909ae034c0c880210066006406a80cf054e0f5c48dc7552a7122f600c86090d82216c31c86a90e6a1ce49ea8775198a2e3c60f8671045e0ce41c4947490b7066427488bd09ae13640698031084e064442d86c307ba31c48ec865113b922f600c86c10c124f5442d48bb892e12542479152910f18546b3485b835e27721a3c80b113a0d1c44386448f9722f445d87cb10b6246a454c6390dae56dc2328673116e22a432f4a75a30e1d2a530c6030b164fb452ec42710bb015422d45eb976e08a45ad44e98bd60064274845329e913a600c85eb0d7e56f435f84e88bd700642f5885d2ac2298453a86030bf6062c4b28bb509861b0404284b70d522f7c36686f314b929d600c954910ba2b4442e8ccb0032180caa4959314c218e42f5885d2ac212dc5da8d31045e022c5bd842b2a6216441068a39025607f40528f1494c3365c42ec5eb2ac21dd44ee86a90e6a1ce45c78cc510ba307a48dc08b09d6069c443c42b021a16422f5c6c3003213a630193d4834736acadb8d9e814b180c02b953a8033029400c8d4882d31afc38d401980321cb40528bc68033029400c816914ea298465885eb0d7e06bc0d184e88bd7029439c8c1b06721cd4656863b0712006465586710bd6068c48d45eb994e12dc26b853b0ed61cdc1f48ca50ade234c3958781110e1e2c46d85eb06d2166c3a54a61814a2a223fbca610fed2a263ba8d4c94eb02946b0416997c60296052872d02d129c619c94f082d305a4ab947f98ad63592394c6c30e3505a605280190e5206bc0d1872d02d106be35f8a7082d3029439486bf0e72006406784b709ae1364ade80d318e200cc0188021084e0f749ea87372b3219443078157076646942ed91d9026205c40d78169199645f48fb8a0082d31dd46988d871a1205a4216857a8e53029439680a50e6e558400c80a50e52068c39c8735096e2a7c3fc86cd153a2a845688117219e29d45448cda9543568cad24a9f8d8256b254ec6c129491fe626d842700661b0406780850ed6101420382a701ae52942ad95810e3e0f5c07587550a2d0266306809883471b040d14729814a1ce400c84b709ae136406a872d00661cdcab087290ea61b0c15383d702e22a4c31c87f91532361c627856d23f64ef254cc7750b7232d23fcc7f91a6210cc2bd8d868ff31dd465f87f919352a4e6cb89dd8eea330a3fcc4330af51ca600c80a509ae1cb4ab084d90066008425b8c710e721cdc39680c301aa1cd419683dd27aa183c124872905be0a2456f472987ba06e416083d6814b02944f943c59126211a052c0190ff21b0426c84d70a761aa439786c301aa00cc15380210d7e092c21380a5096e27741e28771179633145c78c9b0dae08bc2199088878b0f1444c8bf316e22f7439484332012437415a8f5093bb1b0426c84d70a76478c39786c30066008435f824b084e2ff45e586c10d862edc1178d331b4210cc84290890cae421a3fcc9dd0ff25294acf4a79870a0d0a1e2c8b3078929ce02b845c8347463c0d14a6988664fa24eec9f313ba00645348a719c3256b426d4a698ff227744378117096e29a43b88bcb0d522e3c1178aaf068e0ce43998c1e94d31fe44ee886f096e045c5e58bb714e6) (q (ReplayFast.packedGroup 6 0x68c3948a75110618e41c487750d522e3c11787370eea32fc5de8cb50ade246a1c4c1a30e5229d444186a90e6e361c31c8d6f177a15bc1c447e38d82111c3f14729aa921ca431189f290d721ac2be49f38e521cfc4f94a75910655cc0d1888314ea55842da8b8b8c16482a53ac63903462e2c441956107be049c1ac822306aa0e043ba8b1d0d1629d43204441888216425c5c88317f62e2c3544b8d80ae116c01982469717220c1ef81a3024e2ffa4f9c3df030a27cc9ed4b898e6e1aa2538cb8b171252745eb4729830a1ca24f9c62514c51ca61ef83d32a921d9c394485590aa22620d1c88303461aa2273c43309ce40220d1c1a3004a27740d180251106365a48dcc1f171629c2476d2950a8d068e39b81a2917b039438682eb24d1068e44181a32ae631ecab086390e722e2c45e8775171e32d460f822f0ad629c245ecd6f0ad60e266278bdf1235068e44183df071255ccabb8a9d17c231ec45e87751b0e35bc0d185bb147122f66638cb511da2e9a1c4c3df110606148f58389110b0edc8e7474786720e1c3a34883804a220c3968bca91071cc44418c370e5a30ac4f98b3f25da12e439992ed110a22f43b8856f196922f631c886f25da22143b88cb5183e185460c488597fa3332441c731110a300c45e8c37171a06140b888850ee21cb46998d711b122edc5ad84b90ade17bc441889d1ebe30163978da0917b221445e8c038e5a4a1a45ec8850ee230dc1ef8c390e5a28ec6b88bc70b76300a442c731186e326c6638cb5180a2e340b88185197e15bc25c91850e5a221466688b90e5e22f2602cc37198e0f7c61c8c04987714cc3164c398e5a30aa61bc3df0c1a4cf461ac72d2aad21661d7885898571cc43944c298172223c30d4c1996e64dd2601cd891a66068c6a74bfd9b122edc31c8c511ae2300c5fe4c05995232d45d385bb1401300e11783390ade4c0454a4bdf86724c025d3ccbf0346326a5c6c60b024e2dba5b9c339110122a6306933c90b3049c1aa480b8c721a8a394c607030a0f7c9ed85ff0e522dca330c7fb114517ae115899e8bc3095433045818a7218b22a8c5512aa515ee2bf9551290d13ae0c285fe868b08bc5e941af830a2dba0d1c4b9086617842bd887102e222e42c083d6804f1c8c96f84ae804b0f7c45484e9180600940d7948910b2009c0b88ce92aaa2e341a28d6109d61db469881a31a1113ae69981a31a150d166c4876d1b0d009e1a29576804b300c27488a907be27ccaab8bc728da181c976856d0e662cfc25c802510de009c0b891851106221440588b90bd5009e0128c032aae1afc1ef84ea804b009460189f307be555ca36860725da13a459f84b90d7e22a45e38ba70e622b6c0b8857b0856192a012cc0313e60f7caab946d0c0e4bb42748b3f0e6622a45e386bf004a56f41a28171036a009a2f5c72f117a17ac6284b3f99361dc469940278ada12e48c28885117221bc55783b11f1a1cbc08a88bd147500961ef8ba7171a2f7c0c0817d004a009c59f4c0387be1cb40d7957728da0d140da8bff8e722fde1db835497c334c43ba8c9a95b72f8467d85bb141d21661ef818507ae181c3ab8adb0e52216453182110e7e2fd6061863295b7181c2fe95372a6a54ac0698ada974f52cc1ef83d7060647ac8e783af082202fc0f49483174d2fc6069856097d315043164be581a615925c6c3df171a1afc1a294f50c9a060494e4bc38a5e135a0d1c4b9085a2f0c2bd88850b8616f445c873b03452f8e3d2884097c316dc2e28a24967f1ccc1ef8b8d006a2cfc066841129f52f7e091824106b12f6eab3874e94f30ce41148a7895ab01440e54a6387ae4ff41e94747822a298a2f5c3390bd629e45ad44eb89d6192a0d7c1af0e8e55da42cc3df0e520724a4180c101860f4c9ac953524451d1e30383df28d91d1629c84d4835f55840d78d87073f1dd465f41af89d206bc3548739189e0ce45da88a907be55dc56a834502e221641cf43458d7e2e9a0d7c3450e8e1d1435495730e7213a43ba9577193606bc25c83b322410d1635495730e7213a45ed87752aee307cab58c9b0d7e0ce425c864b08560d125eec6f10aaa1c6a5edc775115232a25ecc21f15890da619c836890eb1afc329485996b2220c11494f689d7193402b930c868b0f7c2f0857b10e221d40b88859102213ac1a28343010e043411181cb0ea219321cfcd31073e361c8c28da297ab071c0e580e901452f0e2b69184977f007c0198458977b1ce43544ba7a3d619325d0cba114712e962e18ba38b8e283a49dcba3071e24ea5d1caf5074a2f0a5d0c5c51a110e7e6c3856d1a990e6e1cd839f13492e4e1cb89ba97132e2c4e789d1071e276a5b9c5390c6516f62de8b9317112cfe5b98b3e8b7b34f46a685bd19e12e4e2dc85c319f52e36040802b102d2e2eab58ad4971334242db8d6e96f705441bf4b73819a0a9a5b7c3df15b20f4c0f481c696db020404183d485b702ec062821105b52cfe1ef80350302205a58ccb190b82172467d4b19941e16f45124b03818618b256fc08100fe072a56ec3df07a52b6e10881c895b3071c97181ca95af0c746134aaf955e27a41cc8c1e95ab313c1c18cca958b0be41534abb83e21ca2454c3df0c1622a4a36957a955f0e0cace4aab823648b41014a9f884e1352454c60b07be1d5c35f95568eb714fc23c472983ee) (ReplayFast.packedGroup 6 0xbec19a4f5182123d42098c0470261527629b84290901526632c94b50fca22c434a5497a77611b4a4ac00f002a0932a44cccd15a607f451d54878916151aa41c5ff0bf6193ca40c4270e890f161e286dca8eb1ae435754118a5a1b8a9fec7530e454fde26493b0a7df04140a953e9861209aa9f1c1f302a94f7e28d8548a7b3015c1255259a4b22a529ebc3db06b14f4e29c84d2a79f186c0bb87bf11154f363048516a7930a2499153c789a217e26c4c0571b11018e03183d3021200d29e0c65d0cb244629dfc2a1052a009296bc6c10d920cba905c0e525ad0afe35593bf0e2a0c14355853b24160ab41548033057e481c26a53bfa9660062483c08300fe0b5c48353bd89be240a9dac48100660dcc13453a383c2166c6b3537d8a5252da9bac51d0b3a52da92ec0f300c207dc92e535981060c0406b53278a46108c235532189324c9a98ec10103a205da989c6ad05514c360849546a603078498952e3883e121c95bc57908691c063558700a54f1b9c38e52a18dce1aba94fc6030bf54a761b29108a5231b1c3255005907210da4b5d1d1027d25960c293db07be4f024a7c5fb0eaa0f4a0d7c607035d24be35584d4923f426c2d090a28b4b056471c40cd9caa197474140cba00a2594399892f123e40144b28731129e169406680cb00ce0194031872d0e5e25ac20894d707e242ac2d08fbca50f0cfc1f58366a4df1b9ca9f50058e86401292ac3dd278d491e2f886aca48b1af49e452438d7e11343254e058cd234023c1c2170f063812907c2eb2821462e0ac918a9e7f1adc79f44eb8c0e13aa3f1c6090fc5482e35593dea4031b149f151b983ee46e2465c3dd119537ae06e8deaa3ff036c9d141838c0e060a8fdc6c727b147de1ed8354a3d7180c2c5413980b604e28e6c05b248946d603c92428a23016ca8c450f8a221d44287518d8cba491c02c518b83a6359a70ac0791c29461e02a91ef02594616023806c8c8f226c323518387c21d5a8bfc6f127a545f617f9432972b2e5438d516d80fe021428a4ca1810201fc05d80c51941454e1ef808101060314063935916d9448607380a2a1bb111432550d182b237fa4efc3ed13bd2dbe3058b6f0069433e060937c999f07942064b9383d2070a4e8c03503020f4a1cdcb9313a20e6c667508fa10e2c04844c3951349421e1d4839313c14216a5981e914c5419e3758fa10e3d0ae614682b8a0bf38aca708de2a0b711142c84f3f8dca1aba79bc08101060f5a799d0cd20b60adc7994d89810a3622795cf2b21a23cfc15a90669e573cac15882b71e6d3cae79582b320bd2dde1f883ed16ed41de2998632a04702ec063832ca01319b439d91ca8307060c2fd4fe7a44617f27d0c2f905fe1aba7cfc6bf0c9a1b947c6d42f0d5d3dfe9f8953e9c333864aa04f6385f20a927abc04b00dd2fc605f8bf09ea307b40a84f21a1be3d0c15b906a9a8b19346c98d449e2b1afc7b14f079a424d5277bc03d2641386635f93f11a9d37be01793b49b774a846c9c0570c95362621380349acb35946f74d7d827e002c3cb4d6781fe04fa6b2ce0d1ac7056471a4d618d3e0a4253ac0bf14e930261f18c089abb0c1c13349d1873627441d48af69aab0c2c3824d518a7a11ea6a7c6bf2a7e1acc10f8d469a8749541bf47f98c0e060c3fc87450bfd1fe63038ca70bf613540c191cc8347068c3fc8d4286d32a5492c836882ff05fc2fd4c7198e2135a5b7c11f03022dba604d191023a0d52587c3ed18112bfe5878aff160133f667e8e42850708a41414d49891a3a0a6a3c6b30dd60a926a2c6b3254219326a0c1b70ead34e61db83529a5f01449374d218182030c3824cfd99fa39ca1d0c3a10d5d346e29985609a0b1c143904cab99561c8a587c3f107ea2c3a680c30904cd2e8e5d18cf09957158429a871c95b332ac56c4ba19742353267ec26f1ca933e6093835a99df1d3c66cc7330761170e6d585c31a9d30361f683f118190da61f8838306d1170e2e18d0a93f30fac4fc4a2f945e2f5e30a8a2497272f5c66c949d17253366591839d140d333ea4e83a5133d317662e8cb7996e0e2c1c689ba996f27b41d18b0c98bb309c5918391140d0e9e1d3838f074a268260dcc5d07ea306a657cdbb050209e47294cad8d7a1d5a64ccc991ce532ae0f581c6994f181c2fc4ca586760ce46074ca18422070a1d0c3e50d7a1acc29d864b084e0e841f286bd23150e863ab860709a50e6e1d0839a8fdf086c3f74c9f96b209546cf4b7b87722dea64cc2771ca9325649d8a7089d30f9435e829d0d5e13a40c286070bf60f54185876903ee4d62274c4e9191f1af414e86af0d6614eca1e84d2991b1fb43e6493baad624ea508c773230527fe4ff8a110b8a16dc51649ff9a82288c2df8cf893f732344fd85c50b6e27fa646cca5191a16fc4fe49fb93f616ec6474a1199fa16ec5084c4b85f20cc2523cc4b0eee1dc45234c4b940a1dbc5044c498a7a12ca50ecd0519ea172450e4c3989e61d5a5ebcbd7293a276a61bc0c1017e1042615c22f045a2bc2521cc571afa04ec5214c19a0b641dc34f90709807109423e4bff8c721a825fec56d0ad6358a5efc13b1fad2e9e17e8410910710cc4414a75818618d24f9d22b2a85220e2188cee834715b42b78d3e804b068c01288831525246ea4b91848e53087c90743898e2249a20d1c8832ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x248606380c90e0a25dc4be892112ea1b441f88e9e8113196c04449158d8624361ee82dc9203031c0628408911b3b6431e8ee480eb4d7c03a46b591f61c6a03ac0750d0b1ccc4b44175a9a238f203ace69128a01d4044865b12fa1dc449a4089818e032404486b50e090226063802b04da021472e852300fe371c0408e170106394402f80c52ab2399c32b89750d621af435d8915128610440ba808b011248ec72b4075818e00ac136808501061d6403a888d1ca23974aac8e670a46108c32b82f10dc625c44ba88c126ba210c4bb868508d9223632d890c80eb01d432d897112f622343988954911b196c49080c5010a01fc01480830b2a055c4468901027636fc6fe8e090a46108c2368847108648a443192610d0e09dc4bb8dff26b64e7470580df09c2152203ac075121b1cb44bd488d8d1a24320bac0811c2e03140148103029e37ea03ac0c7005609b403a936b1bf501d6063802b04da021472e84230a4601fc6e380811c2e020c728875900be03240628075020607644468e630ed2395c17783bd02ea165431685e702f61f1491f88530172130406e80df0d3a394c9ce8e5e82eb020c72880811c2e395c1de82ef03b2040c0428e5d0a4601fc6e3805f018a02ec03a892709064c9c42088430f7e1e6c0ba80db033208247134927805a006c4938673091e12244b989511cc239642ea845c924f1cb44a0488d8102385c0ec80851cba108c291802d003616842f48621111a222c421884d08d612ec241848909ba116c72c4923818e00ac13680c50052248c396873712f6055c4ab865b0cae37ec73385a10ec6398a491c0c7005609b40628083010210441ec89270d6a24a449146b58192031c04280830d6924a64ba89811252196c1fa8e56924f4dac063802b04da0324041869d0e0a3a5478695590cb624844be83f5124d5566728869f1ccd3c36736869f1d3d3a56063802b04da021474a8e091cba3c341b28920a44706741014efd819203143194e698e5e25a271fc84308d9375e39886329b93020c04083dd07a92586041808107b60f5a4adcdc91c7e0adc734494b9bae39f415b8e4e928b252c39787351289252e4b08efd12e619d4489494592e603240628085005a006c040895b244618c430290d9128a117c4a584331d41256e0408e1f010a5564300895a9dfb1cb406480c700563bf4399870504da575e75c86591cb525feae380831cde02147578eb90d3e25fc3978974abab1b1432655d38aae1d543a984490a2e194c93292c6aba31b1432555cf8d861d5a5b9c56f09722dcc45b86a0ab9b00c49d895390bf1572e01a818d07a55726018829d248a4e2c8ee853b031a134aae3c083010a4e2a465c29d07ba232cae2c2df01d60282ae1d1cf23ee014cad24bf38ee63132330c2c124b50aee15d86610c8927964e789e5022e261a5e6c0ff03c204fa5d7c0ff02812dc657d8bf304562dc23fbc7f7179a2eba393c7270685570641f8876ab7f18dc915d22b0c7d56f6173825aab771e3c73d55b7907e20d2ad9c505275956c60ef8d66957f2b4408b8d4c94fb2afc08a8a7cab5f157439152e380824b8a517ca2f147548860729220ab5b1af435755a5853a0a8c123528ba7d253e438e4283a5160a0aad1c3e526f55686183921f239e1022acec5a323954c5600f9314ab37013405355998eea2802a6ac6c70c9945f62a0917ca95f095419f8366a50f5354726515f86b20ee2890c7510ea60722860c3df07a142e63018756955703fc0e98aaaa12b1d443aa82dca0af108425e94af086d3ffe02291209e0b01542c54b5f9e0a2d7c0cf8ffe85ab0adc06e927510020b52828c6c50ca5400e08385fa9eef182c2c84f0583422d7a6bcc1a103363c126acd1050cb6425a66ecd79148216ec6ac4c6585e60972611ccdd18ca0fd46114f75860e09927b6c59d23153dae0ea80e30f413d9e18282ac9ecb09549434f5d8a6211fa13acf5d1eca09d4873826f21493d967b2827d04e642427b2d06304ee414a7aecf5d050209fc13c90509ebb09d4138827b212909d6834905704ea41d278fc6090b253c3678690b90cae4302786c65b0cb2457a784cf09033e066c78f4f099e1a06848014c0198023b9a5e4cbc91db536de010806c9b673bb47b5819d1ef536b67b2819d1ee930067bb819d1ecd2f267ae819d1ed92df67728edb1dce14ac10b841f090e46325afcf1b03363c22341c6831b662d845b4866f16c92bf65b08afd045e2bc2347c22904563002341c68f0d062d7c33b8b5c96d72dac5e4822916f92dae116822b16d51a0e338868316c51a3e33f868b0d1e36b26d9cdb71b6619ec6d74db78cea1a1c6db423380760adc1198deaab0356040b0815f1d115606700816b1c1955fe6ff81611cf137e672481611bf155ee1b9826aaad7040c09f55678d723e8496d55599d6a17a475755558a7252a2aa9c5e7032155361b28142aa87116c018812a92f312644bc553d8a5e2a7aa9ac01d2a690f0e19f83c2aa7307c40c7553783ea0552a72c16529c943468688de0a4430bac910920e9a532854694813b186554d6018845aa533074c94c813c9f6b3edc1af8fb4aa67139473d89032a6320f43ca538781e64e1a3cec0ef0f3954ae0718202aa332a1c52a951584aa2b2aa7bc22106020992a78c1052512053aa75d4ff009203048d754e184d603440aa54d781e2) (ReplayFast.packedGroup 6 0x9f476c8dbd05023b849708ed704ee3b6c9208ee303aa1c3407282eb064a0abc28e805f108e210c449879b273201ec34e890b1db9308e611828104ee09f46de8ee11db63b6497092411dae10647714c238e1a0394246851d1846218c2a64c238e1a195c24688970eea1a62402c48d0e1a039428e8805184321a42a64c1383e605542d38eed091e3bc2608d1971dc92e967788ba384e64b7c76c4ba18dc2553c44788c2919301d4384870b1dd63b7c17e88c89737197420f852b08e508c610c82b104624a6c5c3d209250517265d08ba3174a172450b4b8380a604b25afcb5f1ec12e066118c8707d631525bccc5319ae0fac6414b7796ee30841fa8c6296ef0fc41f68c109413308c1f883ed182527e64fc8b7917060fd45cd49f996ee2e041f58b8693df277c4fc8a0893bf277c4f74de1a9c638d23f8cc1f07ea3182147c28f0fe252826efc01f1bab02fc8d74ab987ba2ae2511c92d144505fe303817e9ba337447d484e31dd5374627284df1dd1372e39b87049b93372482c82e920b9372617282ef20c9371e20f94149b8b14fc7028669006612026d9c1d30b3a050a68cc51d09161532679c02108f532f602b845e9967137c64c869f195f218442684bc826701540994c9989be4f7a4cfc99f1356045c4c14c91a52a152263cc4dd263131ce178941c987f062ca594c0fa4921444600c01308d52d9e7468e5504e6390a58fce3d04fe399255cd1dd03de0f4253bc9951572045453b4b0f9baa372c13b8dc693c332bc64c8e8c93bf277c4f04a7fa99638e2496cd19125a29fa283c0ed0a0e346a56fc2731c9d2ace5b38771163d2aa64fa89b0954f38941398e26941b0fb41f88c0e93eb2c740fe8a54924318c449080d693030d2c1d8497f81ee4b924a9cde11be609dc6ef4175a50e254c0ba497d963a25ee3b88b5a92ef03cc8c245c592ee2acc2e28aa892ef16fc2dd8aa692eb15e42438a0c92e718f4679497193161dc44cd495b93fe1dc44fd495787e22c3a4aacc3f18e60fac659468598f2311c1f58cbc82f305e4396868492a74a1c13e82731ca5254635b8fa10dd61c72342c7310a66471c3198bf103e24fda0bcc1790d09250e82f94e51bba056c6fb46858e5a0c7e6858771192105e635b872312a2235406586b70e361ba45d987230dca25540bc895712a21a14a19872d12b6254c2468e3312e207dc0f88e971c42250c4b985830b0e18ac3ab85ff1bda179c355815903360c7c7388465077a26541ef89f492e71adc38d86e512aa05e44b881f712b6254c2468e970e462ecc4ab895103e238842ee89438b2a17544a18e5f0cb60bcc1b294a10f6a1edc91488492566097c73880150d5611cc2918eba92e31cc435b871b0dd2539a4adc95b0d6e1c6c372895502f225c42468e0a92e338444adc6b70e461c6c372895502f2255c374872d03ea169c319495381961adc38d87230dca25540bc895712a21a1439689531d3a4d1c3998c3692a71adc38d86e51766254c1b283611cca55ec746495381961adc38d86e917661c8c372895502f2255c4a88685286638e44ad8e8d0e66057c4a9495b8d6e1c8c38d86e512aa05e43a6895692a31adc38d86e512aa05e44a8944092af3444078806d0096255c2478489091a45624abc95722b6121c8b84957890a122c8ae49558b56502a0bcc17912a23ada342c01b005a571c342845c92a7105c4f049518d6e17cc39141798d6e1c8c2f9817891ab03c403947c3892645822f9c0f100e105e606586b70e361ba45d9872300ea50cc372872d1a223ac471884931d4205e407186310c564b2c0fa81f10b2a17547498e071c3e250c0818e5b11aa0d9428d94a11d5e1ebc35594ab0f7e39bc6e8819d269905e635b872d0e461c6c5d986e90dca032ca198e310bce05e472d8b3d1286391c2ba85d50b0e18cc6f481cf03ea07c401f8e071c3e040c0ac819b1bce05da0bcc6b70e5a1c8c38d8bb30dd21b9475880cb286638c40bc85f303e2375a2f9c69d1c3e17fc26486ab1cde086c22c85d50b0e18cc6f481f70202066c3e18e9288b34fc422b417981c61a742c1894512863abc72d851b11aa179c30386050be6115c70f94d92716074402b9265285e11646e883bb083a0674260923702f12356318862b259607d40f885951d26381c46a8e1e928b13dc2f8955492872cf4a6c873304da007c019845c9283049c1f1860b15bd24d64a98db280eb01d4499c775126524ae03f8083269501d603a896892471b0438d475f8d821d7a490c0c9018a02140408fe680eb01d4064802d2385244e06380bb065a23ec8c149018d92463a342c0c9018a43642ea862c80eb1a1403a4383810602048ee4089833e3c5a03ace691202408c03a86c728e64d7cae380c9018e0e0c39689230e0a02244bf438380fe020c492897b12260ecc48e8a71126e09541c183391b920f741f482df06ce088c92c4383818e0314204802b04da249449b891d125625ec1c183eb1ab124069af8900921b3c3c600490180ea2484480890d12c224d44a0490d80fe020c363890c926b006c0158243126a1cb448b49419242031c0628410926b01fc041892992b624a46e282b11b9524a615982b51c8124864b4935f12421cbc49a872d01112486396807526be571c06480c70e5e1c140448921124f1afc38e4089818e01d4ae380c90e0a00ac13680892bad)) (q (ReplayFast.packedGroup 6 0x14c40018e5f04631964778400380c21f743f092630fae47440a1813f06c60d940018103282e3b8c04092e903de506c76c80d71dba0bf41188ede9cbf52d49748ed89cbb16544b580f305ea197472e944517363ba4772852f2a353976422884723a248a409f801104b525ae24184a1094e3b9c772841f0a562e6c8c68845002225aa72dc0610b2a3b4c0e98cd7232e3b9472d84a109563bc477385b304ee2e6c76f88452692397272dc0f31cb601b272ed1d12a9a3b8a72dc0491db209bc72cc5f31dbd35f6431885f0f6235f2729c06101e2035a728c707065d391e0ea82e90f2d390603d82ef0f3538f6332949c9c3f0b9c1768edf259a3b726f6c4292325321e1bb8eda95d707d40a84857890a3b940258dec8edf11b4349c65b1de110562908ef280d3087476c814100d10fee76e8ed91dbe0b5c15883fa8283088411180f11dbe0b5c0a043fb84fa2baa0a0c2211dba0ac4778827d15d1019613d81411db6058c03283fb05c602dc17282e905d63b747718ef3044236f442b8eeb09164c9c2388ee90caa1aac29d826d1aaa100cab1406580ca21148e894a11b66050c76a8ed703be07840408ee31dde36f418380ef24ba4d1c77886931dd50fee0a08edb1b7a058c1fd851d09160394235800f249612b476b43fb80ca058c7758857016a14ac291852902863bcc7748eef0f6a0c240428c87105e1e149d38ee31dae10541fd876f11c5215ea5b8c108283058c173836310ae085c9cf8ef322f21f843f291d1109252846d9814102863b5476b801303be0784040846b1dc63bbc70f8dbd061649747754e0b80d2099a457c3bb0825215e175852b1bfe19741b1825d0fc21f948e888492a3a050241bc01d00d50cae20f8e1f0a3a01d434982bf0c7a3b7c07287111046196c76d8309106e11ac42b853b1dd2326419593bc90af03bc03092f101ae3b4c0f58856906f18f420f8841106e4ef44818ee909ba211c4578e1f1b7a1a4c15f853b1dbe1c4434a86571de6196c76d830900ca210c03a851d00be03947058dbd01de035c0e781e90f360ba47714823904611b215fc4ad1dda46b477292df1db2010c349806100ea45f477782ff083e03bc70f851d00be0cd494781e503ce07a476a8ed300f2040c2d0846b108220dc3be93bd04323ba415f8edc8d2712b477691ad1dca107c0778e1f0a863bcc1928657282a1c2476f884725be22bc76c888d1bfa1a4c13f82730e863b8476d82fb066a4dfc8af44ad81de118c2a185b51c7a12b40384e3d809646c271ac0e50e22153270fc48b090a36f470bceed235a3b92705c65500f23b5403e8ee900f63b74192865b1de63b6c29d86ab0dfe558c26b890b0bea0d1a704c2b104de0c8a6fec6571dca223424494151047208c34a48c1884610847738ee50db71274039461980ba1e841268853002a13021f9c07b2a410c5e079831709064ba218bc31701c24b8476b43179de21c2c17a852b0cba37fc6fe88c10dba1a74370880101e601841879497064e073c1f98ee30c321b6c777918d0a66108ca0d83171dd137fe13b8ef09bfb1974295884324ea11b400a80589bdb120c0374317862e36f2629c4ef2a790c5e2978edf1dba0bb410d865d04b649d440087e5106214ac366824f010a018407980491de21c2c37083171dc60c34471876101ae3b5c0f58eee862f212432e852b062e3bbc6118ed7237e3bb42cc848f08e1308e07081d705510c5e385852f05da07dc18b8c231dae07446298ed50bee135a611c831109214ac8df8c23091e3bb26f3c06101e64d1c66bc0751de1321e291851d1dd23bac042925c862f0b9410d865b04ee096c3f28831109207dc03d870b064a14ac18b8c831dd63ba407085331dae308c241848924a613bc77246998d323b7493087e510621b7434e869f1dd222c62fb91e28d3314f40fb8061283603bc76b81d31da616b41bd940e8c330b9c13b86590d321a7436d825b0fca21a4424870b0a5a0aa437081d70c323b5c2a684711dd63b9c25094608db71c2c32c827700ea0b9c02e8215001a005410d8edd06060a9c15682af079e0c8c76a8801108650547738dbd0db63bbc29681dd19051b6e03383030a7a07dc92e941b1dd603bc29088bd03a23b5a34cc70b0cb209dc17393310db614b43ac8eef03ee1a6410d8edd0606321c12e835d08211a66385865904ee0b9c12d87e524ea22c440086990eea0c9a643c7e511621db434c42a98e16196413b82e7190601ec03c800d1dba3b548ef825b079e0c0c15787e5055220c434e86dc99070b9c02e824d0f3e432c93482150436224c76c82af1dba1b74735940523f21a7440b41ad8e16196405a81cf05ce3bac1928ee700ce14dc2148c83190e3b8c0d6941b1dba49843f288691062482c36e84dd0d3a1352643c1e303b63bbc2fb8ed4990710a429b870b233a136c26e869d0a924cc44498866835b3bac1928ee70e16073c0d68ed503b207747698eef0b5a5274610c73d02a906b632c80b50bee3bbc0f081d71da63b5c08481ad28723b749308c210fc906b60d693db11fa486c770835518c71cb41cd4c558cca3bca629c1cf03f6074c0e88ed31daa04242fb930d081a0f7c3094c238cba510ca8986e0900b3bc4192c51d00be12344028c23241e0a0413b827d1b7a3b8476d8ed925c2490476b8ee303aa0c94a0a800f0fb10c964028c23241e) (q (ReplayFast.packedGroup 6 0xdde110836129ed0dce29c8eee86c30bec39e8266857f03c417d8e0a84ff03d497842019dca124429080e304021f5443482630a9908060718ee50922540c1008dbc84c71c24778420181c6148411182631dbe10643868ee30a9a0c1c100426384460beca6b87070a9a0806431889700d2099c7788655111a1a520d3c2631dd6069c13f8ef0834f017c0328ed703a6057c28e80e3057e3b6c1b0841706e60ddc3da87b1105e20743e88e41075a0eac1008edd0442069c03c80b905ee3bcc3338d00834f069c3e3881f278a1db41fc437780ca3b5c0e9805f028604f42d0800b282e3bbc05c808103e20ba417b8edf1de603c4977437380ca3b5c071815f03a61f4c10342bf86c2085c13882f304b21f8493a91d10f36002c09e42638956304421582231de2193c13f848928a501961b986df1dce01ac778807500c20afc77684ad1dd6465c772841f00ca4b848d8888d003e00749798ed30b3a0ddc13182671a020bec779869b1dbd098e131864f274e16cc5a243779de21b7c7738373057e3bb42568eeb232e4b84446806b29ee1f2432783fa80cb3bc436f8ee706e60afc776806b06ee3b8c770874900ca4abc769859d06c22c343988b0480cb3bc41b982bf1dda3b8436f8ee7095a3bac8cb8ee500d60ddc771807500c20d749708ed900ca0df4769406583be167475880650f6e3b7c42482fb26fa4e9c77743739de20dcc770827f1d5d0dce03583731de11b7e0358ef10dbe22441b9d2e11db209f476f83730f91224636f806b1de23b8413f82811db23b7c3358b3c8dbf1b7c035837d255d1b7e778806b00c203bc36f8eef03d601d429e80d706123bcc9618edf0e164d6476e92e100e23b6416b84a105621c8457746df9da6385c5d0865500d60ddc7718ef30ec2077c07782bf1dda166c6fe86df1122553c77588bd894236dc8cc46df80d6515476e8e171de614b41bb8ee30ec23bc444986df0a6214dc7758ee90e1231ca36fc893105e01aca2a8edd00f6385c779852d06ee3b8c3b082f703be016c778807501de01a496182691dbe0d7438592b50dbe31cc1468ee9117a10a48cc8eea9c2f01ac0348e0497433bcc296806b06ee3b8c3b082f71da6077c77882bf1dda166c6fe8e170a623bac3848ba09c2f14b403583771dc61d8417b8ef100ea03bc03092c326b23b7c38586e11186223caa78eeb0942465c98c92e9111a41441fd4dfd80d633b606880690cd6099a34bc71119310a3e1b292cf0fca21242ce946280d73b6c77880ef00d63bcc1478edf25be01c48d78ed90906012c139888d057e5264776870916fa0cae2508eea851f0cac7738ef10e1609dc077807125c2120c24e8ed9111a5262035cedb1de203bc1478edf04ee0cac773806b1dba01c4970849d09423b6444682d71dd60ac41fd87110ca61afc577432b9de209dc15f8eed095a3bac8cb8ee5083e123c32d82e701de46bc97080371db2223410b8696857f3bc4077938700e24b8477584a31db20cac773428f9de203bc147938700e23bac25182bf1dcd0a3e76d8ced06ba3bb40308ef100ea45f477782ff01de0cd48fe8717055e3bac15f8ee70a7e01aca1b8e5325e23b7477181e51da6086c76a859b051d33b677680611de201d48be8eef05fe03bc9578ed30b360cd48fe8717055e3bac15f8ee70a7e01aca1b8e531dba3b8c0f2821b06ca0a3c76a437786ee46c2195c32b095a385a34dc70b1bf90dde7788307003e09941bb8ed306ba099c32a806101de07a400d80d70a32012c77280491db233b4770869b111a09fc3278ee70656107c2448eeb08da2cb49d3884509563bbc8e88eed03c23ac2676c30706da530c8d8469b80c203bc0f48075060e035c2988eeb0a7e3bcc38485371dd214647878edf0e420a04072869b1dda46b42518ee50a1e50a42498cec8d371d2424b854d10c6225c34d938d0caa513c446849d1a0d3c3e03080ef03d201d418380d70a7e14c447d871b29ad3c3621093bc9d6316740b1814280d714fc0778061010652141828ee301ae4bc417981eb03ca3b4c7778ed506ca505c03587b524523abc10b825904e63bc2035d4a1270a165477684a300d600843ad4eafa5c23b62750c65506023b7417d8edf06123bcc02d82e328a2224c75086e10e163bc2750c0d501a21d643b08e958c663bba738c3011dba01ec17d8edf06123bcc02d82e301aa034407285210e1a1e843cc88310f7e1b74370869f0eb21d847748eef0c6a179c2fb8ed5282e28761de817a9233077c02d8365001a1e6c93892750022097a006c00b001a2462473c5950caa120c23b8ee700be239a2e1cef301aa0304290852b0a5a149c7758ee71dde3ba423b85a31dda170c79f85668b87168c23b958b23c64c7c311872f0b861b6450e8da29c7b074c0ea8ed306ee3b8a47ec5ad1c7903ee7788711061e03642a1848303f603ec72e84a31da63bb447e8ee102d60a044d848fd86de23f4a7b81551daa3b6c03c81d100ba0b9c7358e6f8b5a3bba735c51f233d39a67758e6581e636f272fc5211dd51dee1e781f7280d019e03381f70a7a506c3bd8edf01e236f272ec0f11dbe1f5c7788277050209f476d8ee124823b623ebc0ef1dae128c776816113611dee3eb877a92d71a7415647d78e7a50223bdc05b27f23544a068ee900623bb4a1c816103321dea001c59505ea03cc4b58e5d1dce) (ReplayFast.packedGroup 6 0x19c76a414d80063bac6a8852118a9050e1b290c518c902f613982771db2469476f400380ca3b5c29e84790b5a3b4c0e985951aa21954030806b01e6000c7798de71de23b8c03a836501ae050c18287b51dba02c691492b28007019476b8ed303a6396c001406b9b7a01ac241874880d736f412e8eeb00d6146c774851f1dde069c77380b11dda128cace40b1829a3b6c12e8eeb00d6147c77781f71dc607d4769836503d63b5c0f89417034e3b9c28d8ee90852148477987c902c24e5494c87b70dbe21a4383854f09ba562c8ce86e50c4a0eb2035c25d1dd61f240e7870f00d63b5c6de80bd1dc607cc0f781f71da6505c77780b10f8e3bb42cd813f0f6e21a443f88e50ee6173a3e3cdbd034e3b9c2518748816302c412e8eeb0f92069c773814d1db6073c05f81611dda128c97485f31db2432c76f40bd84ba3bac3e4870f1b7a02c40358ed7034e3b9c0a68edb00ba073c06980bf05e602e43e9882f1da607d47778e6b0e0e1b7c10387c7094616a405e46df817e034420c86de905f053476d805d04ba3bac3e480b1039e0bcc3cd9275034e3b9c1b2891904be1654008882f239a208e0b08eec8163097477587c9034e3b9c0a68edb01a601f403c80b11dd23b5421481ed03de07c47698ee31dde24642ca859b08f2128c776481d8eee23923e4c0e304c11c3e32a81a71dce053476d80d301a236f43e4849d1de23b9432c8ef30e1e069c773825d1dd6053476d805d039e2074a4e8595104602e43cb888f10be151c26e919d0bce189430d8eee9047069c7738429029a3b6c17982ed1dc63b740f781f71291207612e8eeb029a3b6c02e81cf01a23ba46e884210a8e218c430885f107221343cb93bd097a0bb41738ed90d3a3b7476f821f057a0a9a3e4c1a71dce034c05f8db708f51c3e03d807d1dba3ba4a4e86ab1b95069e6de81a70e91187e2429342834f0974775851d034e3b4c0f68ed500f2073c0a68edb00ba079c76b80e303e63b8c17980b9111e1e6c42181f51dde034c06884831cd61c1c3808eed0b32553c23894430eb219543818ef2834f0974775851d029a3b6c02e81cf034e3bb40358ed701c6187c2d08eef03ee07c47718ed505e601e43cd88431b7a1d24380c48309523bc496e8ee48c3f0974775806b1dae038c28e814d1db601740e780bf1b7a1c3c77181ef1daa01e43e4861f0f36210c238848300e1187e3e4825d1dd601ac76b870f1dc607dc777851d01c636f40d38eed029a3b6c0e780d305ea0bb41738ef31dba3b7c40e8483095211c477288451086223c431861f0a8e15343ac8dd10e0e1c0240ec5f31b791f260a686931db51c3e12e8eeb00d63b5c28e80e3029a3b6c1798693123101ae0a6806a834f05340d38ed700d701ac6de41a784ba3bac0e780e302c2069c3db87b110d21f4497b8d1884bb053476d8dbd1de2097476f8ba31b7a019476b89a51dda1f243db88231da6069c77384a11039069e0b0814d1db636cc0d3870e9047097476f8dbd112e3bc40a68edb017e07cc96f8ee31db246bc17982170042208c12d49a584ba3b7c6de84ab0be5225e3f287c9909220747788dbd029a3b6c24184ab0942129c7768ee71dca196ca3185990b3a1f24777425d9de236f40328ed7029a3b6c0e7827705ce038440e8483095612842538eed1dce3b9432d841f292e097429487e51dde21240fa846f0b3a3b4a411c6550cb64664773481d8e9236f23e4c1f51da51d2605f807084bb02dc0a68edb0cb614a412e8eef03ea07dc769870f86ca3b8a34dc2ad09b60eec9a7469581c2098676b820180ca36f20d3c1cf03e607bc0fb8ed3282e5444777414d84c202fc06881a703e6079c7718ed71b7a20740a683711dc246bc20b801f04ce269432a80bf235e012c7728071090601240b58eed270e20bc7758ee71de2147420f888d0e1e208a0d3cdbd103a08047798261017e3bc46768ee70cae377c3e4881d06ba019476b82011de63b4c0e7852b1bbe0d8476f80e105d61a6c34a8ee306da069a100c261017e0344100826704ca1d2470286551dce36f43e4cef11da601948d7836100e23b5c024804b1dbe120c0b08ee5111a3bb49c3841f1dd61c4428e8822840302fc3e441a78b2a098405f81a71dda16748d780711dce012402584a11b8a3b6477582011de5069e40e8ee10b2a03444178ee70b423bbc0fb8ee3034e3b64448c73d289d20be06980bf094602f605e806c903b02fc06894c484c320741308dbc903b02fc06882650f93007c1fc42618f9202fc1308ef106c23b7c13e92511db11f2605f80d11c151d2605f87491b7a3bc48d792250092193c44689b28e93381477380d104ce3bc4776848f04ca0d7432a80bf0e923bbc0fa81eb1da63b5c6de859d1b6646bc3db804b1092518c77247499c0a3b9c06882650a5216643a489ad029a3b4a3a4c59b039e034413382651c0a19541ae8ee71de2050c24787b710921d223e3ceed017e03446de80651dae46bc0b0816b003e3b4c77087c71db60dc413247c79b7a02fc77691af00923b640328ed702c23b4c0f68ef104e6070c554449f8a5614b429085271dce3bbc7758ee9093e56723a4c5a108e11b7e19a8ede8d37073c17b852b0d2a168477781f11daa505c03c91cc8d2b1444925807b001e3b74239865528a912b61ae826487f346bc6de43ad8a7e12021d5c1f302ad)))) (q (q (ReplayFast.packedGroup 6 0x1864771837d1db604243e488511dd614cc29786010ede3b543e48eeb0a5e3ba42998eef0bd214c4779866d1db61f2477585311dce19745a6476f9b7a4d8c77082791de10f260848ed5079213060e882608793146430c8ee306fa3b6c02e81091daa01e4059801d01721e7c3cd87a1247e224c42188530ede3bcc26085370a5e3b9c775865d097e107c77283c90d3a4e6477843c981fa00c401782ad054e0eec1e4817b0bce136436484f70ead12fe28c80c3097d13060848ed500f202cc28c837d1db6017405c923f0f42214c3b78ef30f36210c06180fd003a00bc774845b055a0eeca518eef0a7a3b9c32e8423097f11b46de848300d9116e7748ef30a3201e4059805d0f42214c3cd88430f3e224c34e953f08b617a4777853d0a663b9c775865d08461b7423685450979116e28c8031003a130425f8423084213747738ee508b612746de476f8a3203f4017853f0a8214ec7738eef1dd217a4a51842312d518661be8edb00ba042476a8079016603f401783e903b61dbc42888c3247e186428c853f0a8214ec3d08ee71dde3ba442985e92946108c1de8a0b09811866461923f0ede21440848ed503b60fa41be8edb00f202cc014802f00d61fbc32a86651dce3bc450e8aef1dba52fc482869d0d563bbc77485290bd21862577c1db016603f4018821b077a0fcc930817b0a461f742f38ee924c6136c34e8292943b01ac13b80b71dbd2416a5f86f52a091fbe014802300d6035c461923f0ede21440848ed503b60fa41be8edb01fa00c4017890515de2d1477487ef297e472476e85e714392d16018876f15de23f4773885102123b5403c80b303b60df476d805d0052008c03580d7120a1e844298423168a1d8c3824b4580d61a7426085e70ec616bc31a4aef8ede21440848ed500f202cc0ed837d1db601740188029004601ac06b89050f42214c461923f07d203f40178eef168a3ba42f494a3077a3b74a5f869d0982108c5774b459daa50fc3f7c05d0d3a1aac3f78edc920b2414777852915df3b9c2d883ac920b01ac47e8ee70a3a3bac48285231dd12416482855b0e8a1b9c2d7863291fb16b41d648c38ede21440848ed503b60df476d805d00f202cc011802900d602e428c80d711863bbc577851d0a363b9c47e8ee895df1dbc0848ed503b601e4059837d1db6017442880b90052008c03585191cd2035a482c7630e05230e28f8e6890a3008c014806b01b21f2406b85351dd51dbe0848ed503b60fa41be8edb0166008c014802f00d63bcc3b780d90f92035c77585310a6614bc7738eef1dd219743b085e9120a230c428941111b2282e34e94bf1db924163e48eeb0a663bbc2978ee90bd202bc447861c8edf3bcc0848ed503b60df476d805d00f202cc3b789a501721e6c4478843120a16545058ee71736510c77284831eae36f2505c59502123b540ed8031004600a403585ad1dde1d8446b954f0bce17a47758ee926ee15448ce490582123b5403c80b303b60df476d805d134a1e7c4499229120a3bbc118876107d20df476d8109016600bc03594110d3a52fc76e92b306ba0552482c37d1db601740848ed500f202cc0ed89a50f36210c3cf922900624dbc773865d14163b841af890504be4e7c6ff80151db23b7c6de846d09064692505c3752a6d2696084852d0a56149c7778ee71dd2479ca4e476f80d61cec610437d86fa1dba4b5c4c105eb0eec4b540b381660bd477940b385ee3b8c17180b3005e09941bc80b28edf00bc132440f90ae36f217ac2e301660bb6017866704cd02ce76d82e71dbe01ac01482e3016602de7298dbc81673b6c1798ee305c601ac059840f05ea3bcc29d8ee90a7e3b9c21185411dde008c4d28eeb05da3b741798ee3016e03f41dd83cf1daa528c3e088431b7a215c3b740b385ea3bcc29d8ee90a823bbc1768edd05e63b8c05b80b305c603f401787590dee0ab41dd83cf1daa17a4a5187c5112a18724d2c2f51de601ac29a8e1e92931cb41db48978a42150c7748dd10dbe1a7c2108cae905f075c73547c780b601746438ed284c73b9c13186571de1098e773841f0a3a120c236884310c6098c47247499dca3b9c20f851d00be021424187c900d614e43a48ef30f8e3b5c417806101e2394c96192c905fa3b6c76e8ee30cba075471f8e40905f150c25747c780d64a3a3a4c5390a8601ac17f8e53095d1bfe4248ee509061f242d58ee700be147468c841f26ea52dc383870d08da3b4c2ca85991de6195477786ff26223b74771807b03aa106472387cd040e05aca9b83751dc116ae24185ab1dde147c387ce351de116ae21484831de238d42908ef30b5619941d646df8f92150c7748dd10c4b146c2a345118a7e01ac17f8cd71ca50976185806100d603c466b833508221bc406b41cf85fe49f20d3c2f11ac10536288846a817b03cc03840039de2000c21484251dca02f4775850f1ba2124c50540bd800603cc6db40038a7a019476b8d5108f216542d185ad1dda3b4c0018edb0cd23bcc77880750286019c05e8eea80cf1484033414380d60b8c1758142817b3bc403a806100d603cc8cb92e926b24b0c327888d07f5019e0e9805b0f921c2424b8d7d0a99000e778814d00063bac29e80651dae01ac03a80bd00ce0b8c17381439ca63b7a033cd510caa14f423c85950b5a3b4c0e981431dc61f241f98e151dba) (q (ReplayFast.packedGroup 6 0x93402c8ed300d60d741b18ee112921042126c0671dce016476980fd05f20bf476e8ee306ca0934980425d87f23b7c17f825d055b05ec76a8031005e01ec03e8edd055a3ba212ec3f91dbe0bfc42880591da607840338ee70b4202cc07e927106ba0d946de825d1dc50fe602c8ed303c2019c77385a100b602cc07e801d0d2a36f40328ed708263bcc1fc92490f42058442484779dda1c0403743f9805e01ec03e8edd1dd20fe420ac6ab1ecd104e34a80591da607840338ee70b4202cc32e8dff05e90fe60bd8ed500ce3b9c02c8ed301fa0eec1e78ee306ca4c0441593a0855b14ec35582ad031a136a17ad3bb292a11ca100c0671dce016476980fd004600a403580d90f92035c77585330a5e3bbc9d28ee8816f1da453a40679b7a019c32a80b706ba0164769802f00ca3b5c0e982011dc60d9476d82f504ca11dc2508e711dd5080617a80591da6019476b81d30402019c011802900d611d42508e5d1dd63bc406b87c906160bf41838ef31dbe0aa476d42f5803a01ba100c0591da600746de83f91dc6080417a43f99b7a02d40338655016e0d7402c8ed3006200bc1b28edb0cd253dc13285c31ce2464c77542f59b7a146403380591da600c4011802900d60bd406b941b0616170c77991931cbd0bd672e80f300063bac28f8eee84030804037427f80b23b4c011802900d60fe2033c03104fe11ec03382f51dd50fe69a480f91dc64b0c1b28eda80cf36f4018827f09020fe477785a31dda11ec241859500b23b4c05980fd00ca12741008ed71de23b940e98067027e3bcc3db851110d23b7c2d586de87f31f24018827f08f6120c240859500b23b4c02d80b301fa078428f8dbd00ca080476b8ef1249235f4472873112be19dc4b3427f80b23b4c05980fd003a030c28c853d0a6e14c47778ee91dd6078403e87c9082649241fc827f1da5104e02c8ed30a7a3bbc01885950b3611f477684a31b7902de02c8ed300b602cc07e8031016e146429e85370a6214fc7778ee91dd63bcc0f0807d0f921e8493888690b2a166c776841308fa120c24d8ee51de21c2464c4413816e030c00e847507f301b46de40b7806202dc8eb437d80ca000c0b08ed6816f36f41be87b710d2120c03284a1093a128c76b8eeb1dca3bb436f86ff1dbe02dc288841486fb0164769837d0793074c130437d80b23b4c07e813d04ff36f4100c0650946208c76b40b780b23b4c02d80b301fa00c405b82fb05fa0be476d8ee31dba077c03d82010f361f24775827f05eb12846de427f88f211ec2ca86550fea09363d992b2816f00a403580b684630bec01784ac84031ec493a8145260e4aca0bdc17102f506b6938835d04d105ee02c810a8297007406083f880b336f402c80c126c101660848ed50062008c014806b06fa3b6c02c80d701b212fc1e48ef302963ba41008ee702f63b5c07b827f1dbe08c40ee8eef0b5a11e424181ad1de108c6014802300d6016406b817b1dae50841e48ef304fe3b7c3868521097e036430c8ee306fa3b6c0848ed500f208c4641417b84023b9c1e48ef30052008c035805901ae00c40bd852d0a4226947778eeb0b5a4c6c39a85510aba51320bdc1091daa0744118814b1dd20f2477984bf0052008c035805901ae03641be8edb00ba01e405980fd006200bc05c879f247e224c0bd83f30dc63b7434e869a84630f24779837d04623b6a0bdc1091daa07441be8edb07923bcc3ac823106fa3b6c02e81091daa01e40598029004601ac02c80d701b21e7c44980b9247e0804773814b1dd20f2477984bf0c323b8c07e803123520d7420983bb02f6179c26d869d0dba2324778420182963ba41e48ef3097e00a4011806b00b2035c06c86191dc60df476d805d02123b5403c80b301fa00c432e852b04023b5c0e880b90f3e1dbc8d493bb049a48fc4498eef287e0d7400a869d08e61b8c30a8759115e05ea0a5c3c91de612fc014802300d6016406b80d90c323b8c1be8edb00ba042476a8079016603f4017852702961d642608ee70cba080476b81d101721e7c3b783f3247e224c7778edd29460bd437144c18296016401884c10e6a1202260c14b0eb20f2477985270052008c035805901ae03641be8edb00ba042476a8079016616548f38eef03ba17a405c888f0c41052e1e48ef30a4e00a4011806b00b2035c06c86191dc60df476d805d02123b5403c80b301fa1304773861d0296479c2098eef0776077491e94a28c3b130477383c91de6149c25f8029004601ac02c80d701b21864771837d1db6042476a80b301fa00c424086550c3a3a52260c3c91de60df476d865d09810f26035861907923b8a260c4bf0052008c035805901ae036430c8ee306fa3b6c0848ed5016603f4291861d1dde13043b7c0792352525c1ae8c128c3b017403c81dd235202e41ae923f08260eeca5144bf805201641be8edb08b7287477843c98eca0dec208405986fa3b6c02c8dff1dbe2e946de405986fa3b6c3b783c91dba042476a80591dce14f429b853f1dde18047748ef303ba17a434f845b169d01661be8edb0ede0f2476e85190c323b8c02e81091daa01e405980fd00d6016477985410a763bbc77481dd0bd202e43cf923f111e48a4a5192cf07760d7420987590c39016610d851902123b54059801d00b219743f283f31092077425f8eef084614e4774476f8186) (ReplayFast.packedGroup 6 0x1e1c039942880b30c3c2988eeb01860354778827704fa3b6c76c80b108ea4ba2001cef10006016476f827704fa0a0476d8ed91dc2087433582690e7e4ed202cc0031de201d403580f125862e9476d40039de201d403580031db6016476f80f1258501660018edb00d2019476b80591dde07fc77181d5083208c47758521044108c607984a100e10886778870b061e1b3477587211222243c91041ff9de21c2c18786cd00ea019476b830724ba099477587211c7a0db43e3852103fd0166778870b061e01d40a186cd00ca3b5c030806b0a5a075c02c8ee3060e035c13280f306da1f1c775872103ff3b84488841b24410166296876111c61b8442587fc80073bc403a814300ca3b5c0018eef03ae07fc77182211dbe1a54385805911c508860018eef03fe3b8c3b080651dae075c2968ef100ea050c030806b01e24b2476e926107e61f943e488311dd61b8425087070acd07fe2968ef100ea019476b806b18463b7c17e8e5280073bc403a814300ca3b5c0358003016a07540e88ee31daa232434c40039de201d40a180651dae000c76f86950e16016447180ad1dc63b4c1548521093e3bac77684a106f9016602e8ef100ea018400688010ffa49d49dc825b296a3ba410a8ed90852012401a40039de201d40a1806100d603c49648e531dba0bf49308ee30fc220b4447800306ca01647694003a4c21f8441687dd109a03c4006806b0462000c474822107f9000e93087dd24c6086c0328ed707da4a6c14982af0d3a1b6434f832f07e63ba43e481ff2b163bac2ab80028463003403587df07ee088676a83bb081a179c2fb8ee90a4e230446f40ad8d2a019476b800d064e238c20d80ad1dc50806173851d091a196c71a8863108649d499941cf8a760bfc72941ad9dae01ac0eb81d11dde093476a417b809201ba0a5c51d090a4b420a2c51d10ae1c3a059cee71db60b9c3e48519100a3bcc2a08eef081e02cc34994968167075c13040b19dbe1c4434a853f0a6e3bcc7748267043a088476c8edd04fa1ffa056d2271dc10166006806b02a2053c2ca85ad06ba3bbc3b092b511ae23a41dd85e700b1019e35e82e080b3103476a402381f2073a006c0671dce05ec76a800d0a5614a42918ef31dde3ba43b188fe801b098405680b11de60ab40068eef0402008c0d68edb00ce3b9c02c8ed300b602cc07e801d03a649243cd8dbd02c2210c23b40b1803a02c476f91e51b7902c60338ee7035a3b6c32e800d1dde02b4100802300b23b4c0598dff07920bd2056c023035a3b6c0338ee700b23b4c059814b015a08c4779865d12323b8c17e83031dbe3b746ff880524c23bac3f28849288a2e6c77491951dc902b606a8023035a3b6c0068eef00ce3b9c02c8ed301fa02b43e486951dd63b7c13f82ff05f205147798edd0f6a19740584231804606b476d80591da602cc07e830b060a3b8c76e81df06ca4b4a0a5c023035a3b6c0068eef02f63b5402c8ed3016603f42fb8ee900fa052c1188ef306163b8c0ef92bc8463052c0bd8ed5001a3bbc2fb8ee90bce008c0d68edb00ce3b9c02c8ed30166197448c944b1dc61a7c1818edc82970354011800d1dde016476980fd015a1f2434a8eeb1dbe09fc17f82f9028a3bcc76e87af109a0972011c1ad1db6003477780671dce01ac2ca80230f921a541008eeb1dbe035413f82ff05f218b47798edd0cba4acca84825c8047016476983c9035a3b6c0338ee704623b8c01182fd06060c2c76f8edd1de601ec10d865d1bfe5302011c59502960ab40118ef28297016476981ad1db6052c1ae82311dc6019c773800d1dde05ec76a805b016601ac3d087991062498c349825f04a237fc76f92ab1de6502420484111dba0eec3ac929b0dc20abc728425f835a3b6c0bd8ed501660fcca048edc8297019c7738595035a3b6c006814b1ddd08c60338ee700b23b4c2ca81ad1db6003477783650297052c1188ef3055a150434980b3035a3b6c014845b235108c60a581ad1db6019c77380591da6016c059865d00461e6c8d492751bfe097c76f82171db24b7c6de402380ce3b9c0d68edb0cba0034777817b1daa008c014806b00fa257c77485390bee035c39a8a74835b08c40d683011dba01ec05982fb1dbe1a5402c8ed3060e3b8c0ef801d1d4236f4473806e835b0034777823106023b741848ef300f602cc17d8edf0d2a0164769805b060e3b8c0ef87a110a6097406a80fd005e01ac0d685950c5909760bd8ed500ce3b9c2f385f711b23ba2118c23105da3bcc0338ee7005e09947788361064a3b7a126c5390bee18b2118c00d1dde008c014806b1dd614cc73280d68403008c014806b01b21f2406b85331dd50036017800d1db608c418384ad001a3b6c118830700b23b4c0f080671dce168405980fd005e4c043db8849040249c400784730caa0de41364201805e0802118c00d1db600bc7718231049a1a5476f82fb0403080432a8266849b3b8c0338ee701fa0164769823126021edc42487b1001a3b6c0f085a100b602cc01792711c82003c76e847306021954156826d1de61cfc39c876112b108c60068edb04623b7c34a835d00b23b4c0f0802f04d2099439d8ea0801b0164769800d06ca104c771400d87f23b7c0338ee704ba3bcc32e824d00b23b4c0f085a1016603f4100800d24e1104e1fc8edf00ce3b9c12e8ef30cba))) (q (ReplayFast.packedGroup 6 0x99e2dc958c84c7178c2c64261844650aa12fd19725be1c8a12ec73504b71cbc354425183ee18ca126c6bd053a1aca118c129014a4f5a110c4c926c9086e076809e83ff0f7c9bd41e38a3e078c3cb41ad861650d20a1c0e1028505164ef89ef07e20fd44f841418282434c15a906882830adc159906081f707bc5c940b385fe1c5c19940b181c64db203dc6fb0e0614ec359406b857a0cba034c0c11121019639f814e80c3210c0a5402385f20cd2006c2f92991000e6de80230caa019400180b11dbd000e03280230caa01a477380031de63bc403a8061001a01ac03d8eeb0a6a465c06b8ee506120c141858489083e3b6c76e8ee3270e09dc9308eed0fca0a3c4248ed3267e11ba03dc065004619540348ee700063bcc778807500c201ac28e848d0e2202cc18480d70a7605147748863084638fa032c02300063bcc03286671db501960348ee71de203cc77580f11dbe030c0608075143a0802011c0691dce3bc403a807b1db6008c06080c301e203cc50e8edf04023baa011c0691dce3bc403d8edb0cb6000c779807500ca3b5c030806b01f602cc76f802305fe073c77580d71dd21474246854108463bbc23691a111c902ce76d806900063bcc778807500c201ac13b814101ae14d40598eea82833bc413b80691dce196c0018ef300ca3b5c182830b1dba3b8c93087db11c503ee0348ee71de201ec76d865b00063bcc03a8061001a01ac0588edf0e2209dc7758535232e035c77283050616122476e8ee3270e498477687e5051e2124769933f28c502c60348ee700063bcc778807500c201ac01181cf1dd63ba43e4851d091a108c236884310c6151ca1480ad809646ba03dc0031de6019476b830927d25154680944f1c7a3b7400f8ed9235e01ec0348ee700be3bc406c80f101e63b7c77582e5056209f428e838880d3000c7798069035a02b476c80b11db6050468040b19de2000c77985111dbe01a40798eeb0e2202b476c827d00ca3b5c0ff88670f0a238c771886324ea06b434a853f00d60b9c10b8e0904b23b741ae80fb186e1cdc23f40ad835a3bc40018ef30a223b7c03480f31dd61c4406080651dae0124a278edb05ce09dc0ff88670f0a238c0568ee301623b4a0ffc1ad1de2000c77985111dbe01a40798eeb0e221a5429f80651dae07fc23d83ad09061f5c4728e6f1da507fe21284291dca3ba42498c98835b000c62a40b19cba01ba034c0031de6144476f853f1de201d40328ed700c201ac06b82e306120c141858edb1dba3b8c13b821b00d2195412d927510024b644718ed90e220cac974406980ca3b5c0018ef306163b8c0ea83051dba01ec2888edf1de20c2476d827700ba0b8c34a80591dd61c4447188010ffa49d43cb92cf0a36147c1b28ee91dde3b4c21488fc80073bc403a8061001a000c32a86590cae3b6c77394551dba016477587c90a421c240588ed900920874a27803501821074212842900d23b947748483196502c677880030cb23b6c32a80b10182050413340b19de2000c32a86571dce016477587090a421f2432c8edb28aa3b74178807500d601a4241849d1dca153444b88670a6e1e149618edf04fa0ac4191406980da504c679405981e622f2001cef1000601647759197270e3bb40588edb00d23b641398b7c80d3016477580031dce14ac77891971dca122420f846d108e48a403480b11db603cc030806b062e3b7c0d68edd174a49820d6d2c905f20af42aa8330816306b44af806900063b9c2958ef100b23bac8cb8ee50912107c236884901e6017c03a80651dae01aca2a8edd05e207fc71e87a10d2a3b7c96182fb167a155413380b123f60cc20ffd4551dba3bc4a7c94df1dbe0b5c76c827d05622bb20d6c0031dce14ac77880591dd6465c7728489083e11b4421805f0d9a019476b800d00d619b40d688f70e7a3b4c90e94f7243e074c76f8edd1dc61a5472041ad8d9a000c33680691dce14ac77880591dd6465c7728489083e11b442180f300be019476b806100d63b6432780b106ee53dc9ac8edf0aaa1a54385827d122238f40a1c2eb0f3502c677880591dd6465c4468ed900d2000c773852b1dca122420f846d1082498c079807500d63b741fd821925860bec29785551dd20cc415781a680d3016405e8eea80b3000c7738ef1064a3b7c2f980591dda000c7738ef1064a3b7c24687090f92019476b84a91dca052c13188431dde218c3a4806880b301644af80031dce3bc424687090f9214ac02f807500ca34644318869108611b423884230b2a16647748eef035a14e40a187a080b3000c7738ef1064a3b7c078848d0e121f2429586cd00ea01ac33692c300b202c477284a91dda3464431884308da11c4211859906e63ba2058c0031dce1b3433680591de201d403583251dbe03c4961848d0e121f240328ed70296098c4218eef10c614e4034cc991dd1016677883251cb1000e7788003018614c429b8eeb1dd2016476f806908ea46940398ee50a1e50a4327888d092633aa034c0031de214c477587091b3a000c29880591dbe01a429b8bd10d861afc36086b7176236446968d9b045618e46e882ba80d32d5429b8ee90a623bac0618ef108ea4694039888d0a1e50a43278b3680b3000c29b8ee900fa019476b853d1dde075c2988eeb1de21c243e4851901861b3418782eb0e4201645b1890f08ea) (q (ReplayFast.packedGroup 6 0x42cc32d91408e4f226c404872728bd2bbe5778fe297d70f9404e86c905c12f9e0938f7697bf5694ac44bd18d86460a4ecc9d921612ec62d08ff6974b2bbc7f04ba385460f5a56ac05515a92cc65988ba31b5e1a3468a4ba38d0219d46874b3196622d843398b6497431dcc5ab49218aa6156c4904b9ba2ea50c48b14b938cea45ea5bec60b0b252de62ec91f496ef09a45b8c21d0c992d9e309860d0ea6145a3fbc7f716e12d8e5b1819f033a3de25b1c00303363c8a5a7c7090e224402164c08105911fee7a381a120650ae63fd82b8969b070c012840c968b0ac479347c389121f0a59bc8bd2b492ca68ae9167090a45c20a6c4e5007a121420f814b2b6e10da007cc0f001e0532048c51b09c2151c94a8090964f0fd46344323a1de167487542f586460bd258fc59d0b3643e2577caef0b42166c89d4aefa27a16748a4438f95de0e3c65d839316350e3e1c7838b16912bbe5828c45074a3072184c30904c910e62bc80410871105e577841708323f22577cfd108363f2a545cc5919ca0fac6454a8395de2a2c541839315452a2e1c583a515152bbe5268a59071e293a4c8c32313212bb60ac815d20852b6e30787569007106440145b98b722d0a566c427089251d426a4abd8a421c342a64aa5820a4a240a84069809253ac03491ae953346ec06a8a16952f034c2694a9188ca2432546c6bd05361aba190c3dd053a0c82497c53b125d2a060c6810a8d2f0394249869694fb187c9d4938e94f7020ca93491980f2497a47ec91911fa2a42321c637045a190a443c8871b3129de00c88c094eb0d8c7f44a35a0da09cc84c49d986c63f924cbc04b08bd045e1938997022e2762511d1730e1643f2463c2b3118d2876205910694370cbc8714a1781f2159a505cb191a1127c6391851301d618424acc6c712b127be14e947493bf16642cd8fdc8c23144c308850c93b714eca5446438cea190a4ebc3971c1d27461e1900111bd26960f8819293331dd4630496b92ae31b24afc1611bb124b64968a23158204445f74959a3f6565a48cca8111fb23f455283f5150524464888a7d022604445f649119442266408b89da921f1cdc482c7310d510f0e1f583c291fb0fb41f58a8c86c30e6451d433b86760d8247bd3870a2d0bce7c3902902b23f42177c2f305de423247accc7159a07f451a48e9a30209b4184947490932ddc5bc45518aa217fa3fac1d110911b8e37187f4840309dc10048e781c63462471c4c52b99237e1c58f648ff300bc3fc42db92820b6a3dbc52326591ca607c87b68c3f147430f42bb8d920aea162c2c50e51073e04281ce816703e405944418c12110246cc15d2745235e2cc937c9193066c98e48c38d6e4a82460c6030bf122f635c864a832f07b40cb48af81da56ca09cc4850271225e1ef89d091231adc6a347f9803a1fe2447c15d1ac5223635b90668d130e9c65b467d8d1219f242cc4250b21215e6ed8d6690a71ab4359853f2a4509261228249043e4252074c0e92759214624c9318909703a447a43018bee0c02424c0db2445211e095812f00aa47aa418c1d92ad520b62fb91c8905712246e34823860e09aa3e4c6370ce216e43e44805ab1617e2400c6c32b451ffe1c683eb0fbd1fd63fa80248ffb044c7bd47f58d9252923f7c6bf2b5d1f263e491f0850b19fc12a82848fcb12d498484b28fc30f94ae747df867e48121eac40507a91f7636493d48fb718dc2f047d78b822f7a3e4cffd10e11f1e3408255217d1ede29a938285ab09bc16a47b5889253d23d9c6b30d5a0c14381479f95b633c450b85bf1a791e166f792ac8edf53dc3a4c26b060e0f42387d08d077a425a380c17303fa0fac90993cb07851bfe1f188588d4312e448d86a08dc71aeca5246e18d72194236fc33f119d1b6628e85488d3700f421a9531011d1a66117889b10121c9c3204695ab6a4dfa1fec24504921b0c951427187fa09c2349d05320d60d947db46778b4e3d42334c1611ba5199e0e982028c431c543ab461d82ce4c3a30cc5a72a6d171e0888115152d170e33894ec8aa3063c0ca81f10bf114b62968551166d16b604382b31e6516ae00f802f0259160606091a68ae700cc5df95d508b91546594852d085a2cb2296cb271651149e28e950c816b29dc05a8113022e275a05aca1b02222f9a057c5cb10ee21ec41f87d108d602d405782028a3314a42cc846b2b82172a288c3eb07ea325a276c52f09a51306292861a897f059ca95922d261d12b6292941e893f014c02781ca87831a8ca2d83c088ef4bac6aa83d088eb10bc33995a909d911ce083819088e30134aca446f809a028222dc75506b1104e6068c1c881f1acc16f853b29550ff65b38279163d09c65b38b1f04e239321fdc6bb2a010db6116836d06910fe6017801d048d0fde35e829d07ba0b7a1f9c60926790f2635b8d932a810cae7688adf1ccd048e091832a87131bac9a0437d87c20d621bbc12306b10dce1f281c686db519c3214361845a51da199c3e127cd0cae11d93d6864f0c9c089811514f50c9e55e811117d50c8e2b983230b8e34f2192c52f09ea135a0a0c1411e823cb41588f38864715cc6b7431783ca49da17ac2f514710c060f8858085eb2a6450b42edab02378208ec3e1023a4f9a15dc60523050ab62238f1e85530f8c9e8428f8f4e046a140d4d9290509fe35c82a32b2d) (ReplayFast.packedGroup 6 0x2c2e69f813b18792b3e59c84b916a1288e6898d1e943f04ec62749419ada36a430a8d8484270d4c1aa80530425238688d90a70cb644ba414c7e7050d1fa64148d1c8e4b4fb45858c1c8b83326c2198ca88aff1c942bf445b88b6164a11ac23506f9110e2218d932ba90a16acc82850b821dd43a18b8919690a16142957087530ea45114689845a2f4a142c2851d4117860fe8ace80472fac0118b2c87532f9c4a0844518110a16a49877505090c9e1ed83a8850b0c9c33f828487530ea48e791f7143e205a142c6890e962c7435f88e111561fa43a186a90e6a331431d85e1050a1b34187871c943f090460b49fda39200622e3cc7d0b8e27f2344c7430d12287a5cfd21f29ee53ea511ca23024e4e42193c9dd0eea0c9c33f8a1f0e96237444d8f19171e08ac58e43278eea0c9c1f08743076e19fc50f874b11ba226c78c822306a5287e1c99088864f1dd433f893b0e96237440487432ac2277458e822d173d045e08b8327143d3b862ef91289ccb054c0aa940f27c600bc06894be812f025c06b4aab81c62aaa607c155281e4fbc05f81e7181d2cc62f19128959351cc36390dd23f63992518cac91462330a0c3c029030d17be2f78b30957b039455e4de181c637825b6c0e316d93b7e1c39464995f07bc65748e38c0a238a3fcc0310ff10b5617382d4881f103c3574cb38a3632ca3c1c05d0f053b760ee93ce8273037c09c427f810609fa2d6c30f0b5915ce00f85728983075c26040b183ae02c2465c6bd1195378628e948696db075c102406396da018a6a2c6b91a890e8635e83a099f3571c6f04c0998124de25c9d111223212148934b4f80aa117a585c4470bc5288e1f18cf893d715bc36f49b9969e288a1d4c23917250e561d48395072626e219bc2cf066d0ea658583a913d51f5e1ca87d69db7113443a41f9841a07e276cc12b006a10f42c84ed787e22bd253dc55d14f53b560c585fe9af30ca415e8ab8830f0f741e883d3052a061c06b4bc98d8601d41948ddf0e392e060c3810a941328245c04089979235e40448ffa9a07340c6c14ed3887e53d2758c18d102d2016402866c93c70edc8fb47bb8f76278a757c05300692e0e1a9835507f22e0a750c775183d393672682d88d931b249824d499a923a1a74acd651ce328bc7634e6f8eda3142735c77518d1110e22195d088df03ac237467faaf21cd433f4e47a3fa391a33fc775163a19fc6624e6988a65742311c6230bf1397e019803124321b1c72f4e67818203542b245b98b722cea732c121066530b67a88c2c9cbf01d421f864a9cbb1ba4a544e5b92a2035a72ccacb03fa28ca728c74500313936ad582dc9c8f494c9fa4d818ab6154c06b4a7b80ea29ea443c0330042091a33ec8871b0119c62c684a50b2117be33e86710cfa17ba720d3130d6138fe2a881070bfd2fd605f8bf49c7b1adc372871a9c4b113c25a80470b1d387e2aa855d01ad112e225809b0a1d385e8f2872088031d4c38e43ff87fe100406b4e159ea252ca707c4b32b0e46ba592c76d0eea2c926e8ce091ba1048609481209c1718cc0f885fe9c133c142c64d0d8ea21c7267fc1f701ad33ee083819499cb150417f80d68243048401a4c5b8ee63652616c1051269305e083812c95570564555496b89a21ab24abccff0c2a33ea288c957182e255c2888c5a92af25ac1f5895718590f1e19f828d078d3196396957492431b9c35b87370fe633941e9491b82e615bc48d45ef924234321e3c4b90ade05cc1e385ee9167200430588b2834b06942f7491b92365172459c3df18c9202e44c88b31015211e80188469c0b079c0aa4c87a2323d1c89691271fb2321c8884df99bf23892667cccf039537fe09391f69bfb55fc8134a6194c22302596c3e5165927ce2b589f2972716ac1ac4a7b8d860ca43914643a8ce190a3f5c22b1ebe0c5445187eb1725032e0658a7a8593032c164495981962562429c0cb10a509fe065827e8713032c1c44de7819649326c4c0cb1b1106b606581ac9bc3032cab34ddf819645fa6edc0cb22f9225e065889696df032c5b74c09819630226e8c0cb25e910fe065843e9b97032c9644dc78196506a194c0cb0651371606593b69b7b032c9a34db381964d226d7c0cb25b5366e06591bc9b27032c8c840d78196035a01ac0cb006935f637392449ac717d49ae4d6188665634aa88c22916b22d445343fb8dce0fea6a3c7f30e7217eca0488c29a7b0f8c9fd49f38c6e27ca1b7c36f27c534660b989d09a2b087c4614d0f8dce1b0443584f10e352cbe373871a965b1b2404e82de85733d7c11583150572228a338c68b0ce22cba490c67f165921ae35b86e70d5915a6086886a88ab032c264936505464fdc6878569079a115422195ca8ad3032c9fb818b27ba132430286b70ad2156c490838905421ac2687d3f709920f3c9954d01814e51eca97488399ee220c6874cf381964f1c01a4ced8dea4912675c60525f9339618086ac99af1adc9534ccf999e073265bc1e503520822657c3cf0325325e2d8873d0901321e2d08a7c804703d40114a75820a0542349c69314ea3ed47dc4c83883e10d2639c23d29a931b62b586de98cb4fec0124c55869e3592611c67529e5308635c8756983b180c2c84aa7954e38e2587ca7f03422c3a609c51d08d530462f384d2981f028c0e14bef9bee05746ee4beda2a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb2131c4db076e0d541ab87530eaa088cabb820d04c60fe444387e3050a31746cb86450e4a177c17a85908c8b0a1432293ed0aa2178c5ee84d48fc70fe410694df0dce0fec6a38aad0c52063c69f80a50bbe0bd448d89351505098e1aa8357041a1d543a982390482098c2ef82f50fc6353c3738d4712d654dc180810a923708347a290a11f2240bc55481a12a2a2a1a26dc4db17ed1ff64f68a3e89db2ed46b78c7f1b0e368c568891b1a6102265ac8c4f1b3e022456844db8ea60edc1ab820d09b6177c17a957709da1f8e1428c5d0b233e443fe8a0689db1b9c26683f9110e13b42c88d770aae007c6a445919f1a1c7a266c6e7047251d455884cd1aad136e1db87550ea62c2cabb8c3d050a317413183f9032a164426d85e3141617bc89444db8fc6302c37884da8b230a141068aad16be2b42131c591089a098a61ecb0b0dce13b49f28c0b0bc63904aba85ef02f630f4688919510d5302e796855724ca1c7a276cd1509d92c2e82d8886956313b46bb88c3111a50b2551c407187d28f65e895768fff313c6b78c7f0ffe332a513c993147a2a445134a21961628823ffc7ff0ad60cfc93c49f39b3e27cc6b747fd85ea177c51c8d4d141a1ff45684a41803e027a503caa3140e044c65848f398921f92322c2f50c8923c69fd95768c83119432048839816220a450cee301aa1eca380ccc30eee3652322ca2b0c8a228463d887323e235ba1e3c3c70e022ac451c48ef91e223bc77a88f2942b16ac40b49f79e1236b400149ed93da27dc19f8a14945734c42198c7a8c8b1914a1586371b69285650a8a41145628846ecc6370ad651c2651cf5d1c291f2e1068b991546309c6518cbb1e72022c3e54ab1956208345688a0d01163c0c6c3817318fd33066ee888f1bb10f1e5cc8aa3184e328c65d8c6b19820f1c6704e6b8eee336a714cc7f07d6313a4e6c121230d1c065cc8b85139a2dfc535870117592a5e2278c1c8f9347e4181840900662a5a266c4cd0dee1ab2308c8cb009a0fda2e0d0d11c51106e5098a0e8243111409042138e861dd463d8a93196a17043e48cc482c744a460b8213041a406c0b1904d033a106c4c5445d805a021405d916d0c22155c22e4e3f806a1344995496b8d5e020c4b5803489db1adc37384ed0e3e3d8c4614d778aa6230c6abd42d23f20344448c62d0fe513b6276889084cf34dc6bb82671aad2ca63b98e6a824f180c0938e3e94cb07f45324a0d83fa2b423f8cb29141a1fc277fceff15a1205e40b8f2508e53d061eb8eef08e53ce65038eff15453cb63608557088e4f32792c0d1054e3bba791d39714c607cc1e94f17a7861042787ce2d02c2380a208c3d108223bbe1e881ef07ad3b9621e81209d8b3e747f28159207137f667083f118ad30ce6198a448cd319a472482b71bf916962d28df29d7f50c47ae871a9d37255c74d4e41a7f2390401988909af723045174d179a16345a179c7711989056e179815b02ca057c7ac415b9ee6056c7d84d5b88163b926a9cd53199d058e75f816302d63eca6a9c0a3017e1032695c0d52b05190631b865f114a1902691c6590cae42aa640c5110fd2453262fcc5f1a5644c4249913898bf44fc7779146981b3d3c8a384e5226d2ca66408ccd07d63142368c0c101861c0a342c56b2b7d104e342841307ea303462f45b78da2356c2db8d750da635ea45dcec509163ae23e1c7c31176348c8ad848b22ad1f0e59487c322b212348aa4d238922121c8b14c1bab8a0b62605cd231e1e354a4aac95507db306c1f683f118150c1635d9365060a1ab2787c42d086234d2691c42f0862348a782d14b21de42bc8a2820122750d8e2fd86010ea20d8cadc943e9dff07f46654ebf9fea3afc8944ef382c23f42778c3890d5d3bbe24291369a57123424491329867316409d8d7e956330cc5584c6f828a3c2c4b84c3398de30cc695870119453bb681a815f1fb93bae8838fdf02be40da774ce7f1c5a057c7014e4188f652b49fc80d51c813b9e5f88ee691231adc44886ac9dcb05147724ee78322298a772c62b145e4522681cfe52072057c88649419a062502771c2a500f5340e681866f0cf9340e6818da09d7f057c8264ebda60634421b2cfd5220e0d9484f4eab9b2643743a8905a9d4f009456e81b51a79266e2c39186931326241fa899a9d4b17a475e4b519a224c5c586cb51161a125424b8ea49c2b541ca11951e961f2c3c4a94dd99bee37640d08dbe8f6752a43d94b51961a3aac2488ec2963300c422e4475811611d2334ceff0cd23c92586cea71d7e124c7644a238c16183422b45a58b4a38424ddc9bb16a22c32509ca370a8a284a505cb1914150e563b983948fd3288c3f44c3da3d630f458c8ec8987b319450589570c5645da58ccb19187936a630485149b0b361432c865b2235361684d8657214d35ae85d90b7090a430a6a4c6af01062a3c2218f7e9a7f2a3c357407b80f61aba1b7c36f1c290c1618282a4811309540444d1f9cc253bc7244d1d8eca1d0268bc05508b9344e8298f2f056a42321b1c4f12b1d0d7e689835f253a3f5a1afc36306be3f82689d401215d342e018802102592f6615e8bd892af255c6854ca9a8fa3c62511cd17144531f67438e8d09263a0261eca390b7e35ba5f3d48d02f60d6a5e9c4530abd2e266a48e8c8da31b446b586d70b6e35da5a8c13b1691) (ReplayFast.packedGroup 6 0x12e46d842c58bde288c2de85db11064572091c127024633b49228d1d17bd098e09381632aee009435b87c88457049c1ed81631a7208f4abb86bf0f9200920b1c381024e098cabb83db07e608ac7a083c3093e2214029834f058a0af41428b5907b63d04a7b85df05ea317487290a11e8a09dc0b1422b8456127e093957707b6098c1f98381142a55dc3f1826286d731741b543c3824e0edcae143a590163c62131c73504c50e5644281268703278c093435f8aba377a133cbbb04aa2dfa131c12707b625841db91cf23ee0d6c7a0826706be08f414a829d058e0af41428c5d0e460e041e984071c3e17bc1314381824e0edc8fb93ef08e64a244f084da86bf049c1db91cf07b647dc7a0821f00a62a3c40b86bf0dce54fc59b91950e35099e09383b723ee4fbc1ed8f4106b6473c1af823d053a0af4341828518ba439c7ec90a5137630cc1338ad686bf049c1db91cf23ee0f6c7a08053151e087c40b835f0d72258459b8ee515b50d7e10f805312c2273459b42bb893e2f5215cc6f90dee035a093c12706be0ae43038a3c85731cd4093835f0c0e0edc1d48381057655dc69e873716b20ae427642bb824e0edc1d4835f0c0e0f8ca36873705750e0609383e306be181c4788284866f013c19b435f8e6a0d7c09382852aee536c1ca83b707021cdc6a68da305ea365c31c87ff0ff90e5609383b72aee0e041af828507c625a4604803300623b4c2e485e517ce31741db8e88870320041d4436b85ea164215dc5df05ea0aea1afc737024e0f8cabb94db0d6e1b9c3928d390d5e0af466b42bb96b231746d383b7065e2ed418c90e483470e9484341278e6e049a0b9cb4f197a0d62093c7350346049c1428c4e824f049c0d1835f050a0dac15d817286d70a141158c7f072a0fac665435f824e55dc5e8860306bd0d6ea6f835284cf095473541a3824e1af41e181a304ce2f441fd835b06d60fa41c08c7f189e0e5619f8a93072a35342b48d310866337431b8c231132204ca578675099a48aa2b4c33f072a15a433a8d9e8ad30cfc1ca8d4d1a6228ac53488151b3e0cfc31b94af28de13362b5838e872b2d945a48b410b72376459c4381824e099c0d183c307f60d6c109436b8dce491c3f9435b847a5502133c12703460f0c266868304ce0d6c6cb8c4f05760cfc6a58d311b3e35bc219868486b731fc133c3c314222fcc3288b29024e0f0c0d184cd0d06352c15d874b11ba21b43b98c5b14d2099c693863718d9068e1e1812707c216ac2668683072a31fc6cb835b0b722b4462781a30c8a229c6c38d9f1ade18dc12a85ed0b32198a1adcc7f1a9a068c1b58381189e0cfc6d38d9f13e618dc11187810ad20d6a1b5cad10c8a20544538c4f0d06361c19f8b591b3e35bc12a86370cc60dac2d085ec8c8b367c31b86df189d0e562d583c31422049c1e185ab099a1a0c5948c5b072a1912328c393174119166a5874b11ba1dcc5fe86450dbe3132322c6371b3916ae1e1812717a2343c3074591876e3b82266c23d29b10f0e09386bd07c242e41afc35f02e731fc6658d8716b22b440b9891a86bf0d7c75083c707260f0c4cc833f073e1dd46628a9b196a18dc12a856f0e5617b43c5859b06d50f0e1c9868b0e96237446d88211026266426683c3198a32d431b89ea87870f0c46f81731595133665f88df1b050f1e3ba8b1c86bf049c1158a9284c70edc5058b3084570f8411e8d38824f0f1c093822b2aee0d7c276826307f628fc4484263824e08ac13183b7078e55dc1af84cd09db33545918855196113365ac89ed09990d7e14283fb042508ae09383c7076e098cabb8645050a22441af822b11c61ed423e89ed0bb616f414291152aea367c2328d6e86bf0a14665422b850a22444f682852b362244568822b062a34c40458c4f1b3e3cec12a94f91e5d0d4611c8ed284570a145da41298d722dda093c3c7076e098c09393ef041a55dc1af81291b2e31745da84cd07e60fec1a884db147e08ac79c901c89b731741068aa913763eba266cbb5041a4fbcacd8d3114721f2c5688a0d01163c6a094c263076e0f1c093957706be4fbc3018129050a1b9c4b586b71a8e34fc3b3877513ba2c745c78c1f04561a4a1afc20d27de180c35f946d06a2490c90086511336282ca46959b088a0bb49f5896b1a8e1d9c1af87bb1ba50f1eabb84db078e281c27643c789b655dc13183c7099a0a142c88cca899b1afc43584cd0dc2230c277888d0b560a921e3d577078e098a26dd577076e098c1e383f306a21b0490087e3050a317426d85571e5a48c442d871f27d233f45ac43c799f60434acd8725050a0f1a503c7e3140d28fe14282b985722ed2503c28518f62244549859110ab21545cc49ed8716313a42acc2719b632ec635833f0c6e21547af42b998fe0ae46d1496ba9ee230a2dcc5b916b124d607c85608c8b1b9ca3a89510c89246e6278d9f13a231fa448c28516b11916a1695408b230a1432244db850a55d49458ebf09b62c8c6138cdb0f8e32ea26dc4db16b22b442c888910573367c15c8d969123321460a8c770f8f11943e347e38d821f263738cd70e364b0495880f926e22242276c725050a13b46cb47258d6e1b9c46186ad0f921fcc29c93d30c5a00cc06882a48c8b2d645688c7f1b0e313c68c8d9e8b23322462b8d8d1a3236d226dcaf116fe2eec5c28a6b1a32)) (q (ReplayFast.packedGroup 6 0x1fa42888ae52106436c15890f2888731cc2e281290d72220c6018f5712920cbc324834b048208e41a78885041a110c77180c101a21f0c04f81550d8a2caa221c79f041a0cbc7ab8f2303fa22842218a810c5639c2450cf5728f6157c5a886c5134d221619781290d723d5c22993ed28f6157c10688a11a223c8c413c6c514a2269c5548cc08d8b2c3c2e0898c8c9353642e2c6c506661b144418c031eae2524442882729be0d2c324895b0b8a226468894d30abd226620586fb19011716120832f0b8a1f0c78b488d961e23f2413c94911061b14442832f18063d5c9eb840b111a209c457857304d20aac0ba85b71e5627e474c45b788161bec4ff85b715fe3a7a448c32f177e09a41558d1f1e562bca413c40b11223a6447e8145141225542098113104d224637d88bb0b6f16dc4ff488d88161bec3f485111d3d221637d8c031eae114c9f6855f0c5634443f489571d9d1b161a794d511060d344428bd3230e1b14a6948859292220c1a788852baa461a442c32f0df6300c7ab84530b1234046888b9d0fd2252a441c94929ea555a436cbf102aa042c0c9885b9e2e2166060935090af05a478393f490ab328c58645c582f63c8c78b80c10b0207f44c689a7013e2c3a0fecd6513f617140fe8bee908f269c4d689b51522260a417cd1f1aca26c2410c9950f8e263a405c80b14a9204e0bd8f570c9d17062e085a512a629fc13b81591bf5202e574808b16691ffe23f847d018636da3fec6f908f91f8e50585e31d111f6e84d852921451f5e25b8ca8874f3d7423f9431074d1d9e3b38b688f87030406a85670f8601cc68847cb93ee24342428b63200e2d8c7888f688f9351546ae83d08f77079494746a3916a1a8a3c5cc030c951e060fe8ac28497092c9ec953a8ee71ccc16e877285371adc14d47738e660e6a3b3cc070e3f0e7452243998e3e260c5258399149d0d861b08ccc8e4b1dc46b843978e4a1d9c1d1839713a51d9e5e7839d14011c964d88afb07322c7238fc71f07460e5c4c2471f93160e7453745eb8bd6267411689be8df3234442c41258c16049456a8f768c83049454b421b845e19cc320404f809e086a2f5c22f0bd5145e07985168def0a6486046f581a2034c38246bb965e1aa214dc3890e35008e04e83e50d7618340118b2d17d6500c0e48297053646ec083833528d6527c28b45bd8c0e060c2de455998aa0bb204cc55901311b7e29e853f0ed513ae26484ea8d9700ccaad45c38b86225a32ed13f0cba42c2345c29d0821170e15183d0878f20cc95f43938e860b743ba893b0112088caaf9579183e0ce42e1839281130e0404489dc87271cd466240898b561d0c1e3868b12760e4c0448e6e8d67179c8ce468b878e1a2c3a186b3068208b41d990748d671d0cabc82c52ac11a562c68e092a86162a22ad5c708a91a4e33a87da8d130e14344468581c620ba341c421196519464b08d788b7b16f467946458c06211c9f64141803605022f6cabb0c65176e26780188b7b020404285fc8b731c8497d8d208123037c0484381870216ae39c95788b231ae43598e5d28e915a636b88f489f307d4a4744f38c6641dc2a0871e89db14d497544e78dce51d226dc3e92645103e1ee829d081d13363aa82e087ef232c02883f6893f07c406b43c388ee0ca439043a7a5821c7a1cac2c516490e3e13891e504e90e06a6c828486d7392c1398e62864f078442b42dd8d520b1639c8088857702fc5f242678576333c0278d528283031404180bb018e03244e0814084c70f1c5ac4141a35e01d403f8140846324cc4b44213a44a084a115c695080105060a08175120d084e3aa8753246223da0dcd23125be0b720d1c0bf1605049e73391ba82470e9c84740898e6e0222067d3f9295a1ac2053c0470a110226093812312ca1cd406795770d86029c0938123154602242f78bdd14f62f22044c1a301120a141b541a3819e048c3018bd101120a1405383b70e6a317410686832066058e77f8a38819f029c09383db02c6033c0448285014e049c0918aa307b6221411883f9151e1cd40ab83d10ece42e41f988c125ae1a0c27984f909fe5274a96834f18ba435c64340cf814e033c09383db02c70edc5c140cf824e048c55180a7072a0fe40ab8aad110e2e7c044828507b608c41db8a8f0e6a0f4462e876721722304365890901864b048ed91af09b628e472a87cb141a033c1334089814e048c09383db01121af467581a30476058a0d1c61127ad0226091812707b633ac04486b72aed02260938123014e0e545568b9f07b6068c0b180532aee4fec49084050e6a335c8fe82130112358c1eb4089879e02220b1c12707b656940b141a387b642e20b1c3d10d5e1bd468e40a7814e1afcabb40a7824e048c1ca83db047a029c85c83b7064d029e093812307b633ac09383db02460e540b182410d7242e439a823d173e2a8c05395770dce2484a9f83cf293a278c99d834f0bbe0bd40dc838f18ba0e9c0d18b010fae26c20dcc20d214240bc7a2912b222a40540ce865d1595058e1e8876528e9048e09383db02c634e4111822b04c6048c1429577153a1b0c40081b9057a31c41db8e650bbe0bd462e911f23ee3f5c1c0810d1a52290c2738a208373058c131957710021b0c5e88127153a0f6c69c822b024625841eb81b905ba35e439a828517ba0b121c0cd351b16) (q (ReplayFast.packedGroup 6 0x396464945c586d6175c038806f017e00740a74573875e27d439785730b7217149cb92311e162b2c2c8867b0cea160451886bf0c9a097c32545738e5e0ebc4fa834f0bc253c492b92810182030c07986490b021cb42c886d1137215cc0b087091fbd19263968643a5f634122f0c3af04121cc49f745c59d32059c6f245b98b7205640b08f9a8b733d640b38fe08b23452c0b381611d3a3e74a788fe48b0317846644559a04a09dc81042b1856226c22a8c1611c7114a658693771c29144671784891c61143632189d688b7472c7ae8c030a1910261ee89ef053a0f4418587650d150fe627291a302950fce06080bf08110e9e0b081671f723df4a788e448743121436c437d8f5a20fc2d085291802545a1b5c15302aa00746ea432389e230e2158c2b10646270a1a6cb1f1f9e16647e641a381a2068a199cd650666223c0b38df68667257c6ee4323863a0c544e54307947627a41f88a0085630c6418a8a04855316ec59d42a59ae21dc465a426786463f2a104cf0f1d3107f64ef8aee835f1dc45d541a3817e0cd20caca3b02831dc45004023876e1cbc011411d9d3a39d413e8e44805753dc208830729f500a606a92ba8047008c0148ca1069e050406380bb204624ac19a4029804603144b080c7081200a40a9801b00de00ac13480750176082408e802312c200ac134801b00de06541a781a30b0a244c0a041a3869e008c06380bb03460cd40a041a3804625840158269003601bc0ca834d07e6032405d85610b2224fa0cac0bb018a082406384090052054c03a801b025a04762d288ee8047008c08e81a306960d3c0ca88a9035e20043058b8d07f230744598266835f177408e81a306960654454802308ae05ec42a81fd03460edc0ca834f02f631943cf81af12ae471c76341fd8bba04740d1834b032a22a4011845702f621540d1817b18ca1444205879f1d3106561db874d032a0dbc0d1834f02f60d2c1db811d004607f41f993ed0552300ca9a872d054a3b9c68842a983460d3c2c781fc854b08340bd8c6512ae18ac15841fd832a0dbc0d1834f02f60d2c08e8023054a300c22b933d041a14040fe83a0854b068c0bd8855034606541b7834f02f60a940fe8a0e854b31940ca81a3069604748ed8581210a0b2407b80f50b7106561db874d03460d3c0bd834b076e047401182a518060ccc1f993ed2a6a054c0ca82a90e5a08348e38d11081622bc1b58551145e211c51381450d1a453a199ca7308ae1564471872d02a608343cf81fd1ab50a960d1834f0b1e0a92154cc650a22102c2e242a5834605ec3cf885518ca14442058e9883470a9415481a284af123474941a3854a110c1db81a3291a48c403882571eae4f5c06080bf01e603bc60e84090326317c396833283470edc3a6820d054a0edc011837d27ae116c9f681a3263e0daea9a81531aca1cb46ad41a3854a0df422d861327da4f5c22183b700464c7c4578f5d2a6a4c540d18153032a09a4396820d081615440a28a2f06d6211a1bec613041a0a9422183b7023a008c9f7834d07e62fc423886490b12217498a8bd127f61c6421382690e5a05d483b8a61102e0aac20583a706fa19a457446498c263d7470a84428c27110c2c8cb0d180634422a8c40b0c2616fc209437d8b7e0df21d3c99d134626844d489af1f8e26da1bec92915cd0a96221811d00460a941f188a90b221b120d1c1a31a350a96221864927ae0df41d3923100e2095c0378f57018202fc07880f301de007c00e826b054a063c3e5879f0bba3cac6b58a5f1492095453343a786fa19249eb8443076e0474011820d0f3e17741ac87530eaa0e9c37d87b30ab2054c0fe8d1109de1cb42a88d5a8f67177442a46fb8046110c362c5dd08ae21521bec37d0c93110c011948d1a2e342c23e85dd1c29184e6f2815d1c0517163158e9a839b104417e94fa839707343dd81ca8b6f09dc73c459187c652341ac4573a10609f48794559803a2c62221cc65063d0dae1b5914e86671f2c47e4305960e04ec5a1411d986a0eda011c94911063d5c01186bf023a0f8ca6388a918e61d5c315860b0bba2efc8f7879f0c9a054c6c4834f060a2544a9f86e91c8e156473843058c1647bc42b8d2f17e22d34120d2c524a504761db874d076e008c35f928b1106300c4a4864d069608e411e834f0eae04740bc895104820ccc70c84f706090cce4a886bf2516300c7ab8f23041a07f419985010743344450743339eae08340fe879f180651ec5078d112b6a374c4058b0f1042261a120c23d1eae114c9f6947b041a1644a168f23048256d46888957056338dc5074241841a09041588aa91d2a26c42df8cc115850ac61068b0f0b8225c2120c20d104d047635f87570c9a08f442b8c530a0204748f7885b0c1e2fc40c790770c01047611e8eab27da21b2011c3b70e9a110c1f188831eae25245c582b106661ae4094879f048208f401183a1023a0a5c0a994c70f66030c9628335105d090622183b706660ac4441894929b209045c586b90f3e0f8c7ab8df1298e303c2af91c70f662d4496289571aca106c8b7433385620ccc158844317160f8c4418c031eae2524012879f11323444697855f0c264b148f042b188862e2c4418949069e31ccaea94d91eae0cbc2b9826902ea300c01282ab056234442db8d2f1121110e1db874d08850ac6205832f0df6) (ReplayFast.packedGroup 6 0x51b494f940f0366161c3a68164842f27844d841b3a53e180c6e88239253e4fb40d9864484270d3487b4201a176166c7df416b808624120b2c9e1128626c2030c061008605e4354406180c2021409cc9511c3d018629788bd295217dca6c8057128a109c34e804301a202fc4288bf1094e018449386e5125e51b49f98ab70dfa0f6409c415b82b604bc1998b0f137a26841fa89a282b704bc1998989130d04e63f8810f00d301a46e7410f9d3a39d413b8e5680d33a4c73a8e9d1cae39b432d88c680c322f4a6c80570d7e1c5c38c86af058647a4a1394b30485010e35f80430fe61b9c29c88bd0e361c74a54862919f101761d987e280871afca1e84d50e8a14ec3b5403b80be01f4291879a804f010c01d80e1082e056c9188201004e44dc7a78061291a495c0799147181a01740b5908102ca42c415b8deb09460dc43ca913f1fca21a409c8311074101769188043004e056c030925701e630348a3948d09063d3c89b803b01c2105c034834f21620174173810f227e128c8a5816106ea3f92087c047007a107c28e950d202e041c098812b0aea066434d40618086009c89b92311e9e00f403b82010076105c0ad81fb0ae63b147ce938706e206848a38c0d21623bdc02e82e702d61e34058817b229e128c33b913f0a4e405a013c201008600ec070841702b648c413e8277004e018403490a90f3e3e0c79881a102f6128c855938704261c442728ef7252a0e82030d05506e21b12013c03b040209dc13e804301c20c3c20b815b004e48c4a46925701e6084c38892931e5241e4087905509ca128c1b8907b0bc20e84a2a88630caa0182109d07d00d242b2100c02702b62d641ca83b8808700ec20b815b004e489402185b90ae60dc433f879f04ee2d62021d2250076056c0138043040219fc5ac827d04ee043a100d2250076105c1ae815b246242047a78165042e09bc16a82e704b105ae137816a82cb1bec858410f874e4152021c15b004e4a4a01dc41702b600ec021804b235e03c408740438076105c0ad802702ca4a0496f85b906e21e7c36882010ae619fc139863d0085080689a81671f29059601d841702b6043e1ba8200807748c49c39225021e120c251803b25be01a48768f3d21d243c4875909301c6147432d83f88077043c251922502b64e1c20b92310076420483e8f2920ca41ec83c928109ca1b147be8e7b06e21e4482a88430cb6052a087d225270e48c42f9948d00e201bc8768f3d21d23e1405f801d09ca056473d8fcb0f220544a5c88430b2a187c875403ba44a056c9c38417004e00ec8a3913321da19fc31e92811f3205647ef8371215a09cc021c64f16c100ee2518483244a056c9c384172462038c021810f25023cf487490eb007618f4272841f029a10dc32a865b1072424c3c8837128aa05949c7410f82b6009c1dc867f244a457c32783e3042609ec2c8404383f644dc89f90f11e9e3034021841f250201dc7ce8ec5034239ec1b8869b0f1a42c4087944684f7009c324864f04f5192620b815b004e3e543d981a106e2296413990a88b23105c0ad802724623d24001863d02b22d8477c827306e23cc220bc15b004e0eda13dc63d09ca34d2100d0ef02c23f2a0b5c277210105967b78f350bc1056e013815b02471dcc0918c5c82b748c40fd8f4301b605949c39225220e440c01e84e50402056c7c38e7b0f221e54421883910d209ec038806f02f602fc078801d1e4205aa13dc48309464434882841f0c9108069c3910724623d0c912910309ca52340238483094646bc8869105018203c428e841f21be1c441d08863108620e423689030caa3564a27906a82cb44240b381611f0e3f440afd289245e1cfc5524027804e057c0b280bf04021f2c88481671f0e1cc45524201804e057c0b280f3220e48c410080f11e423d0c835922522064e3c2728791107209eca4684a3221a441420f890284f7009c0fd87c302b505ae0a894b90b2a29f48824165804e48c40af8f43040241ac03891af0096011c8818f8702ce44249c384a3220e4434882841f2a65057e01381fb0ee605ac0b2815f235e011c0ad85c51f35057e0af87730402009c91881fb017e03c407987e9244a17147758fb91df2105c7e58fdb056e09ec2728aa915c62fac58b4201804e48c40fd92df009201a40bd91af090602fc07985910e5a1cc43998bf506d63bac3e584a30f76057c7768fcb04023ef23ddd0df1e86425c885871100ee1eea3e5c7e91de644222c8c02703f61f2c2c847e98ee6057c0b581651fc248bc7cd45918e6616423e5cd030f871ccc2e240278e5e009a3ddc05d05ce1a123d9cfdb02b23e521d3d07f074e05841b88fb88f3f42bc0b38f828df7452c2c8816106e23f9236cc21705aa09bcade40278e9a009a324c14b086e19bc1d040278e66009c91886d929e24be492b92810182030c079826b0c921cc43968bf50b221bec984949d0c9e329c4a0914902c23f8a37dcf0502c23f7c7de8fcb04023f7236cc1fb0b724e5c0e146d1a0fe059c7be46c59efa05647dc45e1a0fa417483d8f291f7241e46e48f6f02710e9e1d3907e804f009c66c4573a296059c7ce402793ea07ec1d78573270e48942e280271d8a0d3c92b928121020304878826f04d642c2013c6690bc2128c33d86750b0228c435f802710e919a672c8cc48bc3204c51886750d1a)))) (q (q (ReplayFast.packedGroup 6 0xdec0a740098e224292000c37121460c4484f851f00021e54434831f06e9000685180010012427421480bb1caa03c40779091203e0bac17290a7211a24bc35584dd23c637ac73d860520a63e04801821f1d5d03ae0ce900c80130c4484f851f00122184426878f01d60dd684880f11ca903ae188909f05d20b9484b908d06d23cbc1ba909901d639521bac96f1dee179c2f48199195e4032075c0c3084a12748eb400986320c4484f80d90a8e138479780eb00124242000c00106e33cbc1b4c0e71ca90c7e18c83110012427a000c311213e428c28f831901b2030c03b80011f76016c0f087970f42217c44a854709ba13942709099213a46742f3861b0b2a166c9d790a080030004159d01f01de3952004ce352149000603b8311213e428c28f831901820c7c2ca8369106602c400080091caa03c48488371213a138404884bd055e0adc159869d20a64f0c8464371a93a4294397867f12c50da618c8311213e036442f854709ca138484c909d23960d5624e8e54863f428c0eb80770622427c28f831901b20d543cb8c2910be179c2a384dd09c20c7a1aac5b112990c66188909f0632428424b90a4869b3e04184909c8633120c188909f01860c6485284931caa426407880e701de10949d7950f21223cbc80f847b0b2a16a4851871103ae3eec02d834d05d61994853434d8622427c28f807701b21e1c61484dd09c2179c18fd19d21390c662418311213e395484d84851eae4262188c0f31ca90c260cc819d201a041c74242d594ea3eea166d00d0cee3eea161cb7106110a6e27580248507294c57c811113550a062c08a3684ff09fc3678a8a84ff0a146708c5707d6322213dc8730afd09e6345925506164912137cebd161907f60fe8ba484b317dc9e9425781b6080a121c53319fd087600f9368841738e4718848d1c6507e638485488373179c31541b38bca17247c8418995fa06243478c2b16e906265b0868f177105ae90686ff004637fa0adc6c709d20a74370840f04420fda0a4c20d1ee1051e1d78022826b1cb416241058cf60c6412a828314f1033e1fa83c0814b16642d08ff480cb38a46654061810a1afc030943d00ca136426980c301a60a6a032c06127ea1afca1e8043020a23fc2fa954100ca1cf490e80a50dca3e7c79f90092b2609fa052c4d50a762012032c0a52a822cf408285f5008623fc35f943d00c202140678183030a05fc6c9942f026a4b0426a8fa11c321abc8fe8e530c42526c0328ab7028e1cc41d88c951286051473f41478e821f943a68943028a26c473f8147155e273a09ac23f046e00d2067d541020a17d435f80cf059a1d5a067c0a52a8204142fa80cf02924ac435f943d026a38640b541358d7e50f40c4939b031e04d40ad4189917a05ae96084d482b737bca178b3d0d7e50f402192c109aa2b347d08621039e47f41a58943028a50940a389b082934e6ca178b3d0d7e0dfca7a93f125824ac4566818f0c420d2c6f740cf814a550459e8337020a17d402188ff0d7e50f403080852b26062c6c992ad0032176c7d08e5327e247f413f8065019e03d61d887330771033e241870706fe250c07a88f9019d03d6557886e819f38ac73f8e8b1b9a3a1c17780770d090296aa081050bea010c47f86bf287a018404280a501ea564c6c9803529ea490c00c821f11aa033c0a4858d063e21bc0ad81b31711056e3b98aae8293161c688831e81eb550459e81050bea010c47f8061010a1afc0a4937f176614ec38294f524864c0c8d286bf17660b34a1780a502b638fc2de9003031204241f380d7069603d41bf8943028a283c5c48e9d0266095c554903682b7469435f8bb3059a08e48fe92b107ce526c3548e770e621ccc3a6940f12860c7c5c48aaf13a5052608285f528d9041635f864d020a1d540a485fa828f39fc4ec813384f2395a045cac11752022c692410582b61afc29d90b927e2531c0a483d3285e0cdc02180850266256411e832903f2051c0f3810503720ec40b58dc311f905ae78583991cfd04ce030815b0d7e50f429d84d51c7a2cf485c94c702920bfc19b94f507a6010c19691fd256203c4099802f1bde05ac08588c506fe567c3f88ee928ae048c398949d1c5a386c512819d1b7e3d342d08f4a82d704141aa8375076e1cc40aa4133810a364c099806580ca0542099c13302d506ce3a686a882d705ac39f873316f505ae1d8894318dd056e35f80610e3505262fb85f105021afc0308bb328da0b3491a853900862414319413787b20f9a030c043156e0182034d42f0e3901860b5855d0d7e082c92188bd094a129ca6c8057044614bca548061008602140d98069005e087c11c823728ea3bc405186eb0e2e05fc099813703ca062c0f6833302b6043c4d8413782fe02144a781f9026e4bc412c87f11e16293c52d8a4d06d2292a034c4991d5a157425284a700ae109c29794a90d3a02146c485bd115e08742fd894f12a2387c12192f1029201a438b8f8c80d30414686892f04b201a44aa8145082623f42dd8c2c84b3223408742438b66042c3a088bf0e9d08760c481388367487410e8f1511d105ae35f820b117a536429794a900c2116442c8603253e05ac10e8dd129fe1ccc39f85e282d705ac39980430d5105ae35f820b117a109c29794d92952116403091d71d5a158407c80f30c06494c021816b0e82) (ReplayFast.packedGroup 6 0xa3a0f1c00103c5105e28e82331f0200e4245819d09c2427426e80df0172239c43287d304061fd40eb900d04b2428a1fcc707213e08cc7c080391caa0fe4207909b07ee489484c43f78a3a0fda207c0df04663e0401c80b90946168c2d490a31f760fac07f87af0f1e1e9477b808f0236426426e857500964c5a1fcce550e0e427c06f82331f0200e41fc909b0946472c84e84e10a36023c3ca88690a950fe6383909f04663e0401c851d056642641fbc4e5090a06721f5c2331f0202e42ca85a9179a3eea1f3c4ef078d0f3e00080728627120c0008312859301dc1198f810172000407f81e12492359c17187af05921e3c73d901e84af08cc7c080b91f76074c12b84dd128d095e7dd83e70f4e095c1198f8101fe068405c919721324c3c85084ab00024c641e743e784ae08cc7c080010f2239ec26e84e32132129c42883cf9a36247a12bc1d304663e040d080b923161ec43e88256860708cc7c084f506063cbc3c887930f1e01dc06d87b10fa60f9c80683cf297637b47dd859523150f9e05c87f4879f08cc7c083cf03e217dc61d85950b4e462c7dd43cfa136017c1198f810172000485187db03ae0d343cc8d6705c63eec0f68de6878f14bc0008e55095615821e0c2331f02066c08080b921424c3c72a839921310c0e1198f8109ba13d473d8f2e828700046f3852f04663e043e092ff028642446e582fd0e1d050e1198f81020207443e081770bce00046f383a7214e02e41ba90970606050ca0c909a8287074403c805f0a56050a1d3c0b905fe0c2c8488375212d0e66213804b094e542a1bfc37f1ca90e562f3919486ff08cc7dd8f81020202e48cb9099261e1e8c3d68f6d1062426c2ca8dec86eb038496a437181fe1684a92951686d3235c5f1930e869b16542d08f511f750c7e2518070863312548524317825e04b402991ce829f053c853431380e63952002c4dd09f600142a3431183a6199c2ce813f0f990c3e8cb909886130b8c06b413f907e1eb42358013027d0b962548e5485ab015403642338002495c72a42059e5e0c6c72a41f38fa6080a0f3d1971ca902e605c8e54829b079c00082108173053484f93870172407c0f992971f0107ce85080b9203e05743ce8fba829b053472a4103808a040a0a6d2310002053484c81e3815a3952048c2af0121067606f8c91011d0536000814d090601c472a414d9caa3cbc272803d0206006c00e8049008e414c7c090a50c7a03640a6909104ea37ac1198791002a40120a6c4e5007a05340ce909b1072128c21d85792141067605c901f0f223bdc0a8c199033e0c5c806414d89ca00f405c901f08c6107c0a684371b0a20d46ed883f2146187c2d085952a8a3eea05cc0011caa02e47dd815924ae3e02081c001235d039e272869a8173429405c8e550206039c9c3909e8207395400090a102ce22b47c040e781c63d442ca81ed2976489433b909b2132428c3ed84890c3e210c4318e3511ca151c848870909be429c0e7909c8173395400080b91f02059c07390a081fb0004073d361244a42648068f810202066c0e88079254a428c06c84830956128c84f90a521361f6c071805f016e3cbc073815102a607cc84b87d92476424484692df0cc2414c327817f0c7a1ce433e40e78906066c2ca861f108a210c3e98863103a2db206cc00100e102e672a8001115902de27288ed1ded024e27084272139002633f85ce800b146c84e40019caa000418c8311213e036405f80e701de3cbc80f8005213213940048199034206747c0900d061211cc84e85e70a360f1c4b7400981ce3cbc188909f000a426427280f121220c6406c8ef70f2a21a4004854e800b001484d80f12122000418c8311213e109424e8d51214a1994388830e800b039c797807701de407c0789091012642840008311213e036405b9099000a1374270909d084e555412c85e7201a06740e880b902ee03f40818fbb0b5e2baa05cc51d00be1f1491f87bd10d202e43e688e706260812002c311213e1474077901f01ce3cbc04990a100020c6405f8de110c62184421884d0f1e39ec7c081e3000a11ac2ca859d05a9078e0738f2f01de407c73d8f8101b202fc04781e3033206742f38473201902de077901f01ce3cbc18c8311213e0364272803d1bc2218c430884310721e3c9ba8c8325c6023c7dd85751f0206646e0409380020c4484f80d90126426c02f851d06d23cbc72a80f101de424480f82b32132139401e82e5212e429438883a110c62184421884d0f1e187c0a581e30b2a36142f380b6861f1c8468342e581de407c078909100ee0c64188909f01b20ba40ea800925710ace9128e5483f3165430f41e381b202fc73d808f0f6e0d32049c09306e903ae29081f881270004188909f214a168c18c830f0e22024c05dc4a31ca9024ea058d070cca1c82000d0a30002426c1b48f2f056601dc02f8311213e0c6404986851caa03c40049090812702ec188909f0a3e0c6472a80f121220ba41729097211a0c7c4318861108621343c78093213a108c2709327095a12ec2d0900d0bce3eec1e7819681270c4484f80d901821aac0f18deb20a6087c9e18415055e0f3c075809283c71374272892f084e426205dd0a701760dd20a7c709214902ee03b805f0622427c28f831901b202fc1758abd10be1e5c0f1891903c2425c8068fbb0212)) (q (ReplayFast.packedGroup 6 0x187cadb92e2814701dc85190a1213616643ed82331f02002c806810100963cbc05c819906d2426448784fb1dba179c85289db1b0a19b4514409d9f76023690b901e80ef01dc0258f2f011a02741198f81214213ec84c8579008213d484f849109ba002c80681010172028c82980a9261e1eac41e90a50c7a10ea054c2331f0200040cd919b203d028e03b804b1e5e023427e82d2811b012c797807709f6426427f80010146027c0cc808d037a407a03bc04b1e5e01dc7ff8e5480ef012c79780770147011472a407780ee426429c82331f02002c806810100963cbc85080b9000202840cc930f0f461ef4046901f037e005426b87f90bce05dc0ec81db1f76425c1bd81c4811b08cc7c090a10016403408080b9261e1e9c0e884bf213e02340fa837e80ef012c797800116662514a4093ad002b0f946564013803a4f8404f400b80963cbc04280010016428c29c85f703e2035c00981992a8e064c00e8031013e20b492a8dbd28fd004e03b909f2142012c797800b214614e42fb94ab213212441198f810af201040f88001010a035c05c80131f7603fc98787a30f561fb441f883d26ea426c8ce88b109ba10d400a80a3134a06ac555901e81471a7417183bb05420a4c84640138016428c0f885f70a7202140008109032e4d9c1ff8d42801701dc84f804b1e5e428425b82331f0202e472a80a9015606ac80f81d70146038c10187d10faa1ec443488d91f7607b4084800b213213ec18988e50026021400080d7015e1352005c0e30172075c10187d510d21f443d387cd010a12dc1198f810002124430e88e5000e002c0098309016102ae054804b1e5e395485082331f0237d427d90991e3e15e455a40a980963cbc03b909f1caa428428f82331f0202e40cc8df509ba13ec84c80410af21244054854710c6210c3d8883910f6235c46c84350876174484d8fbb083a0e4c29b8c96815301dc84f90a100963cbc0cc84b71caa37d427d9099092208cc7c0804109ba496c28f8171017202ac05480e301ca407c84891b3058249947dd908d20a6166c10c83270ae2069203bc04b1e5e13d403b80938332050a03bc0930002012c797807709ea03640bf81439bea395206cc0930bea00040258f2f09ea14bc6f380d90142516400e8021031e13541ee8cac81b3024c000804b1e5e01dc85184f50a5e428404281ab0306407c0eb80a309aa3954057c69d05c601147ff8035055e0a5c10a8a8d211a0a4464683a6814708cc7c080b9083a109c2149099213615e42438599015d024e000804b1e5e01dc85184f50a5e42841198f81017252ac8ce84d32132426c20e8579090e146203bc4f5010a17dc0f88259064a00c4010840d0146491415c927a8097012c80f80772146024c80688ff0e6e0c02049c04b203e01dc85182331f02068400490a106fe07d404687a7078102363e8814280973954025808d0123128406c408d809601b484c8537214208cc7c0909f001213940cc819f201a46cc7dd808d214617dc8db408d81be147c2cd82c880db000436d404ba136023485082331f0202e4000806d009642642c78974811b426c85082331f0202e4241808d07324264852857912fe428c2cc88d7108a21f433f85cc811b426c85082331f0202e484f80090332067c80691b31f76024404690a2812317dc29c91b6811b167428e81e106fa0dc443b876d0b9d01de72a82331f0200e485080b90002036c0eb81a1266e002410184dd07321f4484c884311ae426c25085370ac1004e84e853b029d002672a80770026015c1198f81001203fc7dd8101201a07b40f1909f00720004852806d090602343848711214e42440e782ff213a0244198408da13e01dc000801300ae08cc7c0806d093a426c28e84a9214246c480f84830072105c049819c8027078c043800120a6004c1578d13056e312c8484013a13e037c1198f81007202343c88843214a01dc72a804b001204048068081002602e4000806d2362120c24e901f21364cd428e846d03aa075c6c290971b7a428a004ce5500ee000436d800881cf109ca66919c801301dc07390a103f20c4c1198f81007202e484d822709ba002408d87a30f561ef443f828f214616642e5428f884e08cc7c082592aaa40342f388c9294e407c0ed9325212d002611384dd213e426c03b804b01ce42840fc8427010a00042ba8997214a00242cc859d21463eec29c874503ea1ae406b8fa121221c4420b91b1203d002684f81f900ee109c11384dd0aea42944cb80090e121c4485390910a76135496f94d88013427c84d851d00ee039c850831301be02e42a6886310f60022113d09f2136147403b831301be08cc7c0803911da023a0fcc077000239540fc848300e507e61198f810072427c84e84e101be023c3ca88690c49039e72a922500ef078c84f80870172426472a807709061214248909b2142103c8e5850f142501de84f90991dee1e443d38843017239541198f8100720a3c85080e70aea15dc0fc811900ee426c251840f0bb901de77b87911072210c3c684e500ee017c1fb841f029610dc3bc82270cde0cf493341f984663e0407f81011f764034a5d8f5103f2426a073cef70f221e9c06f803901ce004c08d428f9dee1e443d380df0af24c3c00980e683c7427c06f82331f0200e405c83f92142078c84c84910af23bdc07387910026) (q (ReplayFast.packedGroup 6 0x427c5be84a11271028e005909d084208cc7c08041017210d441a883b10661ea425d811b0bce06640cd91f320190286271893c8023002c84e807d00ee425c0ea82f71caa08cc7c0801100f23cbc06d84e32b761e62008c00f214201dc84b8e5504663e042bc842b2146004407180db01c2427c7979091008a0b44852809d106a20fc415909b0942469428390530ca6164c4b9409d8016427421082331f0215e40208439086a18f426e833720a50046005909d00fa075417b8e55084208cc7c08579008202e43cd879927721e9c41c92630f9a10d426e84e31e5e01146fa8fff03320abc1ba930f21220044a1d81a7211901de72a82331f02003c850809d213215e4851800b213a02e40008077214e46e46de8f2f0102138c49e8101201901de1198f81013a426402090a303ee000403b85331b8e423400781fb0016427417880a11b66020403f900d03862d7c79788eb09c65432050d091211a0bc4005909d0d3e1b341198f81214242642bc90a5092a1c2c050909b0942341c68685931e3a33d2050c82b0cae0f1204ec1e700ef395400790a1213e000485180931e5e01fc6de90a700f2038c03b909b0016427421190a50e125054421886311cd01de000807f1b7a429c0fb800b213a14f403b80d71b8e0b8c17e908d21222af438688670d06224c84c86dd084a127499c407989060c6a03bc00b000246e40fb8dc728f1003e03b90a3001e426c15980a1213101de8518e5500f201dc1e7409384663e040d0800880f301dc03c80db040901e604e853300164274007909b0a46108c03b80792132024c3e787af04663e0402f807d01720004054879905c613e47dd80ff027a028c03f80d7048607c484b900d07de49ca051c00100f20274299909900164274007909b0a46108c03b80931caa017c03e80a90f320b8c27c82571e5d0276005909d001e426c291842300ee01e484c809310c20274236805f00fa427c0718c9901461e64054c1d103a60b32051c7070caa0b8c36a90a70a823194381409d80f201dc005909d001e426c21185231082024e426800b213a000404e909f0a66158426e809309750276426896f0127179c632862a80f3003c84d800b213a08cc03c8f8080ef003c84d800b213a08cc7c0848305ca01dc03cc5950b4e4c9c0738fba80ef02ac00790990016427484f84df01c6120c84d90a500ee40340f880790742218c4308843109a052c4b78d850bce2fa203cc07500021c44384909119ca429a03bc0750016427484f84df01c608cc7c080410846148c02f807d01720004080819b00123cbc03c869701d601dc84890a720a60bfc6de8f0d0c7a425c41a905724761de434e908d042a0b0415340798336074407181f310c901de005909d09be00041d0869701d61c1c84890a705fe0b3c198400f81765034397800e8097382c315400f8b46178a005c00f1e5e028c80f82331f020684004800b078e0c0c72a400f921e003c84d80770015003e051901f012613d484f82331f0202e4007900d00f207440cd80af009602a404e808500020b8c06b81f7212e0bdc17782e9214e424435582c114820a9a025c2331f02028c80f800f201a066c0e880790152027404984f5213e13f4025808501720004a7e81c707be02bc17180d703ee425c17b82ef214e1aac8c440af8a3a017c0719232801f024c27f84fd1a8202740008085015207c406b82e30bee024c27a909f00964264242851d0146407c07180b9261a551c4d28fbb003a074c007809f0b2a061c20286348153024c27a909f00964264242851d0146407c07184dd04663e0405c90a30152075c10185470336218c8068843069a187a04ec09309ea427c0259099090a1474051901f01c613741198f81017214e426190a30152075c10185470332066c42f900d06fa47cc7dd40938146407c05c80af213e038c04e853901250276057909f0146407c0259099001608cc7c080b1013a16542d185a721363eec28e84852686039e8e9918a813b002c04e8e551ffe0abc6fa8199008a02bc84f851d00be02c4051901f01c608cc7c08301201a0dcc03c810103a2181c31684d703ee425c91d908d0d5650ec853909105ee1c3440140b18146407c057909f01c602e4049d0a303ae02a404982028153002c3e680a91caa02c484d84a3239502c63e680a9016202e402590990fa2395442190a30146407c00582330c3e0d341be80d981fa3eea058c04b2132120c24291cb213502be1e3800a815712ac72a40a381463952054c59500964264005883f0f5a187c84d85a307d6428a051c0a302063cba051c00b04663e0472a938702a20022050c4892149027684d80778176472a025c00b04663e040258f2f00ee00240d0901f011b46b472a407787ce002a025ce5500a200048d5800b8466012c7978e55008a028c005909909f61274073400b813a066405184290a6e3954005900d00ee428c0ee82331f0204040258f2f214202e498787a30f5a1ef446c81771f76179c26984f5213e12fc046409d80963cbc72a804500ee428c005900d214208cc7c080b90002028427a84fb1e3e427c84c84910af202742e585d10b2a166c3a18fbb132246cc0cd901e813b08cc7c08101017221e443b87a50f5a4c3c46c819b0139028e0258f2f1caa011403b90a3214208cc7c080012136166405180a109ba13d427d909f2132) (ReplayFast.packedGroup 6 0x1460058d9e808b1cd4135404187c60dda01dc28d067e033a00bc32f13c1004616283b0801f39f4768827d1c9d002e9e088e08013356488640079cc216dc76440058ab240e2000ce55000a01b400090a1000e427c005909d04663e0405c90990082108424884df0af210d441d887d214a19fc2e84001800a000418f400781220016002901f029a426c002901f00023eec72a80070b42167485190a1233606649188f2f270e0022003ce55000e08cc7c08fbb01fe002c84e909b0846148c02f8005203e01f40089327001e1ebc426878f0f6e12f42f3869d002e428c2f4900d007606640d58f2f0072023c06e80950efa4244157821505162b14846403b800a407c0f28483106e064200bd09b001642747dd8007001e1ebc42687b70bce1e3c3df80170076011201fc5410ed2355201dc005203e07ac00080cb211a08cc7c080ff033200ec806934d2596425a01dc199000a407c1198f81010206ac6ed8f2f212200e406e808e802f426c005909d0846148c7dd80070022003c3d7884d097a1a743d2878f264e120c72a82331f0203fc02f8005203e01f405c800128f24ba4829803f0efa085401d900d008a066408c92a9044a0eec04a82ab002e3cba022c005203e07ac000820e8077017c005909d00fa08cc7c080ff084600fc3be8005203e07ac000820f04663e0401f87a50f1e001480f80b9033206ac08c8f2f044a0252007c00b213a426c7dd800700224c9c24184230a4639541198f8101fe017c03e80b900022ebca8b88312b620d74851900d212e4ba4829803f001e12f4427877f043250248464017859606f2007c001010236f4005800e802308cc7c080ff001642742118523017200044208845109a474425e8baf2a2e20c4ad8835d2146403484b80811b7a003e3bd9478800f3eec005909d21361374003909f001e42642718f2f1caa08cc7c080ff001642742918005203e02e40228df5109646fc0cc900d21420764243859d261e04fc3d1400f9f76001c0f3909e800f13741198f8101fe002c84e909b0846017c002901f00fa02e400084e109be3cbc84c805101d22ccc4258199201a076400380e51caa42448d682c1059e428484690530b3a475410c8016800f07641198f8101fe426c002901f0016427400387af0f621efc01d817705c617a485181eb1b8a150485382eb05e24244160908c800f07641198f812136001480f80b91ace167404690a0800b0014007809304090016003800f213e038c005909d0a4a08cc7c08483000a426c00890990082108426f85471caa218c2518839256e4282008c00506aa426a002c483001e024c7978007213e038c0eb800b213a02e400084230022426417290a10b32304c42288430fa6218c002952a8023002c84e8423000e003c84f80e30a4a137c2a38e5510c600444218c12801f079c84c800703ae002c84e82331f0202e4007805b1e5d003e0078fa51ca9016e2718946801f002c84e81e72132001c1198f81214215e472a8077201a003c2f3807900b647cc5be831919e101e6005909d03ce42640038e5504663e042bc84210172120c25085192135003e0f39099000e428472a82331f0215e405c807910ee0274241800f0b950276850807910ee08cc7c0800b213a001c0f3909900ee40342928e550af2108405c800100b6027426085cb1116121c426909b18f212ea04ec5950b32503c84d85310e7a11fa03cc00b213a079c84c80070a4a39542108001107e20cc44488d70976130484d84dd001e4c6203bc101033617a430e895d1191004600382330b320d342d080d92141003e25084ab2136166485040079caa428c007800b213a001c291909b0a36427c00890a104663e042509197213215e402d932f0e5e163c852867f19ed016e1198f81214215e4005909d01723eec07f831b01423cba008d0a11caa465c18c9098800f001c72a8011012601e479740119caa0c3c00790a10632001e72a8011214e01dc84b800f2142428c005909d04663e0400080ab000e027417482ef2122032c96f81f120a64034080819b00b6465c85290990c7a108430e8439107a1eaa02dc2331f02428c00890a7000201dc84b80ab000e027417780cb03e240340cd810103ea3eec0ea800f214202e484f8093097e3cbc18890990152426a003c00f2142428c005909d04663e0402d800700be3eec84d80af213e024c79780a9213215e426f80a2815f017c84d805b1f7642841198f812642128484c858f0af224e2055d0a30a82003c85082331f0202e407180db01c2427c7979091008a1c5c16890a526e6465c829865306364264a24863d055a15e450c409da1460044853854100ee425c0ea800f2142002c84e807d04663e0405c80010f321e5c3c787cd01563cbc03f809d033640340f880d705fe424420c8206813b0754005909d00fa1e643c787970f9a02ac797879b107202e41ba952b2122427c39484a7214a027484c40ab83aa08cc7c080b90342024c8ff8375055e02cc8484011802242640558f2f03ce024a055c0ab00f23952055ce550022426403b909705ee428c00080a92136017c055909f0a66141499440ab83aa002c84e807d017200040718f6b246621a4002c199000a4eb2054c49d0635004600790a1001642741198f81017210ac2bc8e550022016c003805f1f76426c0508f2f00f2028c26e84df1bea))))) (q (q (q (ReplayFast.packedGroup 6 0x339a0fccd2b04a107ce09a840b186e00320a8d1cf02a253ea0f6cc531729024e1c2839d0125079e11794691529078e1cf872d1b0d07869428a38809f1b9c02741dda9d206420edc193112d076634884d483af3ccc2d682b520c502de05b807101e2439c061831b1e8e01bc0bd802120ea11ec32a86d90cd6000205bc07101de03cc893831b1e8e446428e948d1eae3e4c8888b930ff602da0abc2c7151d011602287350e5a367c33d83850e7204d41d98177104653dc9f495892b5a443413f912e808b1cd43968d9f0e721cdc09a8b570e3e31646bf825506720ecc0bb882329ee01149f482692b1256b406880d50ed600bc0198a8b191636e4a9c815709020d9c80890d50c763f4488288150b3e0efa0d0d56f194a06820ead12d0cb6445a0e9c13518c50746299849e833b19d4ac84163825e08340b1819c839f38ec0b08e128387070c3ba893080fb01f464741c78be200620e1c1c312cd071608a956883871cb4498877112d906feab7813516b506ce08a8a3a83635374719412382460edc106903302c60e4c51841ab9b3a095462641a7a5460b820d2c1352aad06861a1956e833f278463e8b2a8113022410683b902c638aa0cec9111ee1065e76485511c21064e37b8024801f0caca7c800e831f09ac06a93b4831353dca7c82d8812327940488a85022a29b20bfc2e1009209220bbc255070a0002089c11313a505b65a587711635056e37c8478823f00bc08f8816827f083409f4151a85e570c5ec414f820e4e4c0d4831680f30e4403c414d84aa30ba0a5c5d901c5050e3bb8d9c827b04f44e3413f96562aa4105413d94ca2e3a09bc753251504ce31b8689045a19d4a34412b86b6000208dc22d06920db413d880e823308b432341098506044c08a8a4a820b083455481038a2238e203ed5c700f902c60588e5082030e1408240fd9cbe1b2a075c0f71a3503a635b8b2e807b00f41fb40e7a41a200401183a881c70ebc398802281bf39fc0998e9c81b70f7413c4043872e1cbc021404f809e5362021d56f076247ec13486c70002010c06c874f0e5a1cc4aa0864b01be038c05580db0fe25624072c2bd0e3a13b439140ab881634ac1ee84771e6e02aa071c49b0f15037e204840b0fe2013c374930901b700241798da080870a14a6c8223081202ec93f8807103e010c435932b0fe24f22021c28529b2088c45e8409017649fc403881f0d8e1d0c02184ef0d75010e03080430815036664f8c4e81af0f7434540438dce139ca9f828909b6010a03ec07d02b5033e18d80711eae145a05dcc610eea02ea066c22d063a0a1c39387e6819708b418a8699105102ee63f872d162502de06f80b68173171c53740658bb202ec6c385d90d52032c03285d9058a558405c82231db62a2454940b98bb202e477f8123058a55842e985b515a204441a4880f0f1205b439c80ce80cb032c92188b31002190406687390bb20192067ca1f1add019616283b50246091406783f300ca41aa067d1af1c850336065880124861764162818881971764abb40bb8bb255dc05c85d30bb235bc2b792431b2e02ec62780cb17f60e1c35487351b3e18dc5c888071dbe0d1456888011769032e2ec82dc817717645de40b9ab32176451c40b1803627f2057c693114a53ca055cd790e3902a671881591c0d028eada871a8143166c8b540698c761a8c32f405d818e0324382404f8d6e01a4a3a403f805e3ac200dc0a10d821814a67801b048a028c01f80190bf100fe302801b01421b04a67829b048a00fc02793f524ca144a027c01b0142181436094cf05360914a36803f009e114cae980a30aa6465c05486230e5a1ce41cd805c81531e1402587310e7e0e6c14283b1122206ca027c04f276500fe302801b01421b04a67829b048a51b40519219010a130c41680a9026e00fc2018769015e1c6a01fc2510e762e5401f80aa8153087c5fc404f809e1452051c3fb08a9002e00580008037550400d409d96d62bd4570822f1611006e36086050146088404e94cf0032131441684c30142009400d80a907b2100c1ff855b0e7a2e52054c6c10c0a028c110809d299e0064262882d0142009400d80a907b202be95580ab9b661c72054c6050d82028c110809d299e0064262882d12464aac1ec409d8142028c11080250036181476a809c80371b04302801a813b028c11086c1014218140548d810156027439a94cf0bfe0f2c39e86ef0e5e0a141cd83b3031241ac60c8dfd1b55016e2f5805a81571b0405080a3044202a43028557299e02bca6785f920ee1cc439f80aa815f1ce439680ab87360ecc2f78285031241d2054c0a304421b0405080250c0a27c200dc01b21b21172051c6050d82028c1e6875681471b0405080a309922fe414f84c501060d8c05486c10c5236043b1871a8153028c26486c1098602a412d8b948153028405184c90d82130c2ad825b17f20a7c975832d0e39028e36086050eae0f349d840a187ba0276360920680a301440004095812a02744d8838b1401027604a838d07222c7204ac7730126307c1d18b0681271dcc4f44091822604445e2408f818601c2046c0d30186035406488fb1b360cd203ec24d046e08fcae484d1006901360268107036204aa03cc255000101de96092b11b9500361ed800d039901b60668e8e807718ec36b803a80b727244ea82291365) (ReplayFast.packedGroup 6 0x36aa11cc051182908de0288b14846719cc2214183a02e453c2f4914282ef060c0b2407da9ee208c860405180a201f43a18177292508860188351110d08662948442842330740b24105a5020412107c5f902c907de94f816483db10b422141a180ca178a0a7c3db23ee053c84241639c3a17a475141098212267a091c75109990186a4581f702c648542da80610cfe07b404a874b11ba20240918447050a1b8411181a083ef04d467487b502c707b40b1806082471b8c03081ed050a111c45e867f024501862238609268a01842c541eda9162ef20f1c60502c9009e013902883c3025474141d79166157a0c0c6790885033634380cc8047080c0114177809e1aa20b9c545088505a6218844282cb078c97640a787c2008411d8173014e0d620b1c39313b9048601782a317460884ac24105a4620b82080d5692ada55ba046c0e30e9d01f62d5828480a327742d58392808b1ce402283930e5a2a4c0228739050a1cb40279576808b011409a9564808b1cb439a8d9f0e721cdc08280510e0e02346b78c4f16b204045da80451a62058c05d807d0242368c4b286cf0c762dcc6c340458e5a2d6439c8c4f120201120b1c72d0e6e35bc09a873914e20782046c0510e0e1cb46a54051820a1cb40468d5f0432013e373805113de013a046c1050e5a1cd46cf808d0e721cdc0b18b5718b235fc19c856b02ca0eec0b48db90c76220446788d30e5622dc40a8873102208dc2be8a7907d21a945e091c107a2259448082891b1e3eb469d41698e5a1ce462c8b570e6a367c094801102ed059639681350ece1cdc6bf81e11915058e082872d026a1ce40b1804f016f02dc1124163820a059402880250e5a058a0b2c7390e5a04d46be80b682431c1c0224105820a1cb45494105820a1cb45ac872d0e6a04cc6cf41058e5a1ce4627408d8e5a1cdc17a406180ca177a02ecf3303ae2d1479d405780ae12d2021c08d00c21ed43978135008601740bc88570d7e05940824061811a04d402e8061024205a42a08dd682430184046813500ba0416398907680c30234397813500ba010c35f80d103e207dc030810502410236399808d0e621cbc3da8043044a017435f81f900c235140c0408d8086089402e86bf02f2471c39787310c96215c04690770c0a2fc20c0c85720ee059606881218dea028a02ec73300b9043e2cc8bb0821707f46b480b384922fb202ec6bf0c961afc326810f00ba010c96080b307621d3c0b284a51cd224d2059c10f00ba010c96080b3126a1404229946d06960592059c05d0086408c087812101f201dc9588225174e53ec05994750e5e18bc8cb928f0e620d442528155066602ec08589b1028a05c40fe8d69046628b44e2803b13cd048611c834f024205963a784a517b5043e02e8043256208945d3872f204605a4783816529b20f240878d451a9e041411c8ea70242305a0b2c05d0086408c96092b10d7e2ecc7298169044a2e9c78394d9021e35146a791f70e621d343f28022821f0184224845309ee2f6c4c0946c820b53640218d452966353a073cce3184a0fd4633405d8d7e1c8c38e853500860894073864d0e5e1cc43a7805d0e6603d432582c304720d2c1a78023232e10fc3f792c7020a0e24087836f1701043e021840b00c2353a082cd550dea11dc0aa8211066626c40a2810e81cf1afc391810501ce1d3402186bf044a1ccc3978bdb1cd2060461b8caa81cf1afc39193870e3a1ccc16180e729ea129401185dd08a6161c1208bf102aa0592073c0e70bae17545ed946d06965502073c7310eaa1afc38e873305861c8c9c38043044a14d439780e702ea2784011834f0fde129445e8d550dea11dc0878155042217040a240e78d7e1c8c0738105894a192a073c7330e5e4e1c2ee80e71eba2cac2c181048303010c11286bf0e461c7429a806110b2351438240e5959202aa021c6c70c9a08f43998042816f1aa439a80b729a9023607280d30a66023427940e583da012a05bc285041d02ae05583dd157602dc10a8f370d8e1cec0728533065211dc38e40e587ba08540558f37016e1cec55d80e50a8205a2072c3dd078502de1ee821501563cdc3638bf5157641dc6cd40ab816e1cfca6a80b70e76039414a821507ba1b1c05583d081cb02dc10a873b0d8e039410a83dd082102de10a83dd0d8e1934948818104860934397873d016e109423c875b263603543908257857a104205bc39b0766000414283dd1e6e19b43768d79016e2d644f08277232e438c870848d1a1102de05b89e116b1093610a824d07ba1b1c32680e507a1093612686c70c9a0854055424d842a2ada121c3dd23f61f241ee91fb0e7a3dd4a7b83d083030604397824c83031b1c326821507ba090c8a98959030203941eb4243a4861ed400c838312b2090c0c68600849b1aa410ac739050a1b1c10a405dab8e01720b7c11102dd0926691865c84870f7430795ce847f0f7c2e14237812a480a119cc75188632e44e88d74845318ec3504227904a2ed2051c0a30e39058e09a839b0772058a112c05104331ce414286bf042b193439a872d0e7204d4107c39b0766537c06c800080a31cdc09a87390dce1cb41d984e70e6a46041cd926f293a014427386bf026a36ec1c041c383861e0a105c1c32471081e4a18a38840b403c86683bd21bd080e39982dc8313537c0c441fb964e)) (q (ReplayFast.packedGroup 6 0xdac3978059010644fc8b38ff125560282041c0f3232e1ccc39780590e6200ec9f4836b24ae163c01c80830e2e14d40088075010e07f41098d55035a0e240f7808922ca42ec7d190431fde40641738aed01c2066c8da861716b5022615489b0810f163c6de913b22623e5c2bc956881071c5c008808300ea029c6de826704ee42aa041d13f22ce3fc40fc80a080731cbc39993e900b2014402180f3010e00e42ab844325d2023423287c70d02027484540398086465c399872f00b24fa40799257010e0fa4398836b0e2e01440088fff018e022401c86750cb62124041805f9f8616842cc8fc08073119c234805f0b1e029404590ff1fea431c7d58f5505d2077c12980ff00720374105408b87d216747f58f5b1ff23c042bc808307da022a044c58f011202cc8b38fa70af22f1a059c3e90cea212404180a7842609dc10090bc8113455c85a827721e9021e39980f30e9e495c8cb858f0e2614d436687310e5e014402180890aae110c0468086811300443f883e901123cdc1e9875708ee029c307818b0711022600893810fe1020e29a90770c5617b437a81f10eaa0f6435585fe80771cc4397805900a21ccc0088089270e02f42aa80b706d600ec07480ed0166040c04190c920ee17b49588400820732d45a583f1160903b600881f921922d0c041c0ed0206020c7f941038cae0292076c10f1fe6166c8b440e9a9f210043b7403b8022102c3f880b304d603444a8907703fa00ea05bc4830e9e1ccc06383b101e6495c8cb87310e5e01640288733008600448d7925106d6083400f93d706b209a420580b7080219d4958884920ee042a063c0f324ae33bc1f1925106b102de20587f11fca3e7489f914b226e40e42bc8278814f02040be8e5b00490226398805900a21ccc0798011235e4e1c928836b003e011c3a7826901ea4f5c1ac840b1412100408592b120ed021eab78b4315d2086c5a9403b95ce2c445a58b0500762d1a041c2010b3619648b34051a32e010c07980bd0e62155c255872f0e9e495c2c780f5014e46ba027c42f088501160818442807f54a4221401180221ce4027401b8cea2c72008c01b0d860f7439a87390312074c3968011010d006e39b80450e5a068439b801b0e6a0144309801b0e6e014401f87210e6a12cc3f280c326e21b7a01fc7350de200fa028c1350e6a006c07487390e5a08940908051003601143a880890b1a2a843608753008a0894396801b01d2009409a86f10ec61d9438a8a9f14ee0f441e9811f1216020c0c8405180362ecc38d87230de24ac4729403f8fca09bc221401b8e72006c39a9181007e1d4c3a4403f80361cd4945401b80360f7401f8407008a014438b8abb0ed501461a3860302ca0f743619305080e35f439b87350e3a1b34396827f2ae60f4c0b88be1045215bc120401b8e5a014400d8135044a09140ba826280a300fc20387170ed6031405f80d100a1006e01f8407017e0344062801b0e2e1dac028c1d100ee0f6200dc72d19ae009492d81350e6e1cd413f9573016e1b04963801b0e3a110c0b286cd044a2a4c33980c70856089cab08051045e1f5c6d440c78e6a09fc54986730c7604d431f9561044e228c10d8739102232d44668242816f089401f8cd7080e04d40638755016e0f4c0c5808307a1031e5f884ab094e02262c58044810755cc068813527861ce40e987f7002209d413d9070807f04d404180c701aa1bcc202872d0e6e01143b589510c5a22ccab9801b0c0621641a392430ce203b4200830d011200fc14f80471db103b637984050ed61cdc3968739026a0be41ec824503a61fdc00883011831022602292431166180c1a386f3080a1cb409a830d053e092c1cd808881071cd40e38e1f1b02110c0f381dd0d8608541a3808319561c7407686cd122a048c14482230e5a09fcab98a930ce60e92041c7351b5e4e7439680830ed5079e66b886b01f2379a0eec72d004a071c70f84431b02150c39a827f2ae6089454982272b4e11d45f041c78e5a08c2090c07504fe55cc549823d04b6093412c863b03cd02de0e384f11785013e396804e815f19d405740ab8a120862027c1350156013c05b40ab826a2a4c0558a930e6a09fc090880d113e03649ff4121826a558454981dd012a1a2409041dd846e074c93f4121a4fe08e2072d56f170e02ea028c6a9026a014206cc67504c502aeab0822d04c5020e0f486c307ba020c055812101ca1aa4203840310021cdc36480d905b20b7c60d8df508de007400883ab040d03661ee86c3217204d440083dd01b104866be86a881370f740908085013613ec01a952d020e004a06cc1dd07ad0146ab4856d086215ec028956081070b7404140ab808a1aa2041c6a901060e6c14c84030e6a0044946808781b20002041c0830eb21aa2041c23b01060f7436480448107020c1ee86c30d5242e40224083853a55cc041828501562a4c31c844305120f74361816517c23eb42178287116e021c44e8260850f18e425c8fad085e1182142c1350475020e04186c30d521c74391840706bd07a69a986c30e4607a4936426184c20b82141d54902c901460288abe834301440d0420780a2081a06cc05101b10196028806484ff01446cf427b80a22b3a13cc0512711096e028891c84b30144492424d80a224da121c051188909060288d6e847b014448b423b80a2) (q (ReplayFast.packedGroup 6 0x17641768216825704d4028840a81bf026c06f4027813604fc09580df1362433c013412b80721cbc0008137025504fe01c872f027d037e886824f04e609dc06f906b25be437a09fc09b026a433c01389b1146604fc000812b05f60f8415890de827f0954a12408d826a04fc0468147121e433c013813397ae28ea046c13f136204cc0464147818204d406895a10816473c92882fd13c104fe06880d5026a063404d910b018204d420591cf24a23a2a099c039219e030409a80270816473c02892510bae0bb41ed8f22804f026c0138e7e813700e4399809a81c7078c0c2409b826a1fc401c83e9296653ec8e791f707b60144083821f00a605fc2ec8317036a026c0ab8756813701444b0843f02a1022665b8088811b2d0c1a08615037d021e099817b291a0d5a028c039121e051c8fb948d0072243c0a391f704060234028808901ee32da028c08700a10236487808c810f053c0718aa880a3014404d8045041e140c28094ce80a3021c0a780e30136014409f408d8072051c0468095044d023601c814701360782043c03907b6243c0a3835323ee014c10181350abe2164021872f08220234ae181570eae32ac061808682a322f46398024829f00e4398803901c626c402883db040604d4791816b028e053c2ee82ec8267243c01140e380721cc40a391f7291a00e404a82030e62051c1ed80e3013600ac09a81e113c2089c07c800c824f02540f089e11532089a071c03901c6473a04dc03901c600e4398803907b60d4c101802b026a1cbc23f8c031eba030c974800d012a067a046c3db06a6080c0f9815080a352340bd93d6805b4fbc2c6400f80721cb4aab80390e661d3c007808d0761003e3a8800f0e4638948f28126801f00e402880430c160834399872f0e5a1d3c05e8609121e1d4407a928b000a008c2aa855d01361acc4bc91c30b1e00b444393ef02664dc4958807726aa214ca7d800f13621fc4104413380721ccc487858f27de1cbc3a8928b0086182c106817513622aa40cb8e2f1bf218f45a9409b80721d3c48780f50046001430580510086083405e872d03721ccc3aa84b1089e162400d839506b204cc111824680a300e4305820d121e02f439681b90e661cbc3a787550ea201442c480f500460d6412f81270aaa006c1ca81330136194423b8d0c826700e4396840b046e3d44109412780721cbc48787510e3612cc29f87e4820b21bc3b88cc5183e04cc58e40518b161d543a8881b0b1e52c40828471047605fc0288127034e4eac1704051807205fc66c80390e5e0144008823b08e202f43aa8751121e080c011834f27de0624106812309621c5c35986ad001e26c45548df9032e073c7178e270c7a19645ae400f841a2a9c00794890ad219a211dc03916f2010c2af4105820a05fe3a78038820b04142c7858b103652c4487834f02fe12d411c417f80721d543a88df5250252345bc817e820b00e42c587550ea2163c487872f0476041425a423ba91a184a11cc0390e5e184a11bc197028a3a72042c081010904860dc91248097182448781210096048406c423181a24842102c32f0562081405d422f80b641ca112c2251d0d08a66b486151b41089e74681d91d0d089674081dd1d05035e0c2874502c9026e14e86bd07ba035c92a8ab901822e9c1858e4d06421ac4263809a810f00440438859126a1c146864223805e47b410f8eef2aa507e675d85e91d8104960fc8700810b02140c2410b87be4efc1ea409787be0b6c30580cb030a2e8c092810b16dd01fe03f809684370b2c8904207840e447210cc0c70196059210ac1072aa501ce7c982151f12300c7c581d91bc63e3c0798072842b06bc0d68f8f1eba3e2a109cecd1d4a388a107ce331c62076471c40a9836216940ec80a884173f540ac902c840f44942f49012803700e4397801a81b302f4107401b803609fc100844d01b22a4a100c01b04fe0734131401b8402081c3b8801b1989081e1008c350022368433a8b5a840330d402181f980222f2a0f8c01103e207e41198ab283f3010c5a941f1839a071c0218d9083d702f42c641cf839e3b2a0f4c181039a2d5a0f3c1eb1e25077e2978c108033048400c418b83c604840c541dd890a110a0ecc48d0885074e245844283a3123c22141cd8d02110a0e3c68d088506be2498442835b122422141a1890e110a0cdc5bf088506462328442831b179c31841658bf605920c5c5fd02c906162ff816482fb18040b2416d89860592090c4c902c9047e2678164821f062c0b2410b89a20592076c4cb02c903a6262816481c318a40b240dd8c4e0592066c18d02c9032e0c28164818f181c0b240bd8c060592044c135011102de04a8a348167025419d40a78a5e0762050c095019902761bc8822808304d4020402b826a00aa01dc1350075024e04a94ae81170044321408987b64212043c0111729017e04980ca80b3025473f404187b6104201dc3db039900e635480112aed0016079872f0e66004401d871727d200e49c3874f24ae01648d7925101ea4f5c020840b141219a4106800480b300445594039a70e00e43988cb500a21ccc021801102da06bc3b88d730fd6311a01cc73301e61cc41b5872f00764fa4008803900b2017c77e8dbd0106196c7de859d215d020e8a5859d1fc9017e02f865b014a3fe42ce917680b300ec01c87330e62) (ReplayFast.packedGroup 6 0xf65ab8d3704aa30c2010c17303562d5a001d57d02fe000c02391e50041000e013805300920044383817f270e00dc9189225012a0664001805b057e17cc07880010236128c036871b26aa0abc3f080c70372321c05b827320de00f4793406d8ea21d4c0e5405b804e014c024817f0042007c134827480434e1c8d780c10186022a001c0530042000a024c0432462012412292df07ca0ff2010c011012a05fca3092e7219e05a40f2826b15ba1fc40048ab2800726c4021870702fe4e1c01b9231244a02540cc8b6700b60084251806d1f16000c01e8f8880db009c0a84021936205fc9128095004214b47e981592055016e9128f7680a705fc0298065041a025412e805b06365234038806f0292030405f801d2aa609ac5af95190001016e12e817f00a602541068065121e016c06080c304d611fc03680b90b0e08940228a9913c22aa205cc06d02fe014c12e805b018209ac4878065018611fc1068943020101b6029825d00b60834487801117ea30dc0368943060e0162036c90f02fe0194061847f012a08342c38225008a39fc07c816e80b709740bf8053012a019402d80df1d19016e12e8053041a01b44a180b90226051c8c0882329f2537c02c9201028a562402d411382fe0194487806d0172110423e8101824e26c2036c02702fe02541068065121e23442c3810108fa089402285670a6a01b2080c02702fe0254032890f043a161c2c28265018203540ad85670449016e0138095048a016c1589062817305fc032855f083600da029c0b9022602540218027041a04bc029825d02023e4c7b8867b0cd1044e05c804302bd02e604a80b88213208c02c40b984ba009c106812f017204047b8866902d628c2080c027020102e6013812f041a04245548f70812324b404883f10b8e02e4089956882df38047458e731d0610642d08cb480db01b4334409b8136157c01b4169986e49aa0b3ce971d32074c749407b854601ec1e841618c2a00520afcb570eee2c720aed56902d207b464e40398a7a003c48793090b15001600280388087010c01c414b829600e20abc5c5007104fe5bc8038826305e401c4121a38600e208dc5d70071045e3a68038805300e48e180d5018600a429f86b481f700e439888f2819f3b5c57b406b847e076a02bc05700720af40358043151d00ae10183db00550266101840b186e022204bc59503221b4c0c08b9a80f71d4c03d4037812a00dc89389b1012e0484839827d04e6438c74394d70001025e01c812120e6033c04c8037004e00440218731012e1ccc4e989b1023608b407d80cb1462045c4c941218072009c090801100861ccc122811b0d860f745d982570e45048601c872d006e291a067c121007200dc01380cf00860914117412184ba449c090803713620f749f091dd28aa000413b827321c647648394121828e00e4399811b806e051450e40998132448c08d911303423a1c7ab910e823700e412e8e870e621ffa08cc50b0379026604c80ff97b600e204cc25d0132444c01b80ff032228ca07fc90f006e289207dc0370266048204cc039121e472c01b940d0e5a35ec8924037812a3a1c04a8037205a0264891816102ce3f540af8f8e813300e407d9231006e009c04a92250bb2175c39680ff04163e3c02381312aba04bc8d781072242030c04c8bf502ae05da07fc03901f6175c2ec8027012a2a940a88f8e81f700e404a8037205a52347c7816704161f0c8914037806e03be3998038806f03bc04a9231252e4abca3092e1235e02b47c78fd520e6007c01b910f02ba03fc89184a3041a433c97391272226099407d841f0002441c1b282730385033e04a82b1143502ce06980c301aa14cc09f40238046009a04bc0390bb233ba02fc0970049013e305890f01960a0c0c293570a72552c10d40158072555c0218d99002a071c5ad40158072555c0218d990232013c69986c1023618244878d71031a55bc6668b5b019e017c5db8347017602cc6d2872f002a368422d9489041a064471841198072046c487818d2ade0d84aab80431b3228ec0c48b5b0232066c3dc80bb11662b4ca44816e823700e40c6956f2aae010c6cc956916b606cc08d419b8072010c6cc8ccd0a1a30120c6c203010e014409587f11d39062651d819b1ae105267ab948d0421045e09794910291014e08b805282d719d47c940219eae4e1c038806f1f123e3c061802103ba11ec7c5411b812a05a408d416388f608920abcc11040d05460e2956e829f185456141478e5a00e209fcde701b104de37181d6825b084c096813703f2388209bc1af02c504b676081af1d51037e0f88038813705cc59a408d87ba0f7c09e4053804e0834140812f1ee1009e01c8733012a009a020c13512f5009e01c8041026a009c3978ab2804f014c09a8027239e102a013c02729fe014c09a8c3703e649444f0405384ba014c013826b01be0002029c25d008204d4559404181360104043812b1cfd0106013865504d604d4029817f011a01046958702808304d401381370e0a04b43558041081504de09a8d2a825b00e402181350e0a4cacae1840a811b026c004c009094639fa029c039004e195413580530e9e00042518e8d0cb23a3a029c0270caa09ac00540278072009c09580d12b420bf404680c1026a433c20591cf23ee0f6c5318f23019a494402980cb025a)))) (q (q (ReplayFast.packedGroup 6 0xf6435580a28073243ca4e85610c2600fc01c8131153d012e01483db009603a40589556809f00a4487810f028e18ca01cc065281a002c487855f041e00fc00182810cd2161c01c81910302106c8b1402f8052243c0a385ec804f02f4005802903fe0f7c10c805f0196013c0e4810b01c2037403f400b8052243c12e805b041a182c1ef802700ca4b1409b847f007e161c005821901962b62005c147041a00a40138065026e016c12e890f258a11fc0f3800b0dc622cc59f8161045235b40b981811d85009e106860b0b161634017802680b7016c305820c80b75184032802f0b1501662c3803980361692014c14701de00a201bc1b9008a000c0b08ecc80173b340058eb4805b019400784a70b15004e0548013036100a63f8890f054a102c4878029006e0194007802d00ca003c2c584990036020c89f4037921e008c01040298816243caab803900b2003c12e805b006e10f42c693ef03fa0eb4014872080b7555c12e80431796243c0118105002900e6aab840b121e06e45fa803900b301640104039817a243c12e81eb0b1600e4086806300b605c40c28539084e242403682d502cd01b612e8723250203ea031ce0f00450176004825d05e500263b88008807710943178028806f0194007858a801303bc60f86d70da619543ac835d0ee2017400480510256021c01b8b1d04aa073401d876101ce04c4766403ba16253e4a6f811c806f021c1ae812b00a207a40fd8e9c801301743b8835d0dae1b4c32a87590d9a002466f8b5704aa00dc20581fb18d2024c40a889b007604a41348cd3151a3d7c5cb403b8caa1b3485882490cea334c487949d2a7d00de5ab8a0506ba0f6c0158f2304aa195436680370cea195c669890f2a7e32d4a4e813b1fe500de7e2813b121e32d2004c05d0ee20d7436b87590086243c65a803714063344590813b0c6e095433a800907b600ac7918fc480130d743ac8c6701ce0cfc004403786ba1d6401d875d006d00ee3ac835d00ba1b3435b871d0e36157401d890f0fe2018a01dc0db00ee00ea031c6550d9a1adc94580a30e3a0be417e86b1293a092201bc6cd0d861c6c32a928b01b6102c1248531024210a4356400986ba00dc40a8819119e22ac331890f196a167c2b7856b0b2e0024ab48ff527de07aa02ec35d004100be017800f0b1900be21e890f04ba00bc9628480805f4a5c017405b812a0392000c18f000101660a5800080ab03d40004053812a1f7a024d1c50001011e08b8000807b02541a44037812a0d9a017c02700c210f409f802f261603dc4bf8cb703ed00be013843d00c200bc0ef84b2805f009c030843d027e051c985801b000203bc07b8cb712fe03d404c80890fe2060a013c055121e008c01b80270086114c01e81bb088a493c12e80470c2603ac1ca802e808f003c61080d6807b493c487825d23b6158c309403783521a9a013c90f04ba493c3098027249e03dc277801b12fe32dc10980e2804f493c4878023001e297434a81a9030a009c075802f8036084a013c90f249e08e2012c203025500861d88000803b12bc01f40139be607646f4400b83b23b02004c0652ad1000e65a878114490006077809502fe00dc001811b02a638149f7861900ca008412e8011004e0004004822902ee02d43348f70801300040bf80370006046c0a98031003a055406980bf018a38149f1861900420974008910b206228243348187047e0092000c17f006e000c08d8153005e008412e815501a209b406980310902007406293e3002200240058705000208fc3f84001804200440bf803700064e5c30c811b27c605540a98031002600bc12e80d104da00240698481001600040ea8705007a38149f78065004e0244a448f70807b18543f8817d031624bc1ec401382fe00dc08d800302aa034c010825d02a600c4240802f01a209b400e80bf018a38149f193ef0c324e5c0088d69012a0024005800108261c140ea8063047e004c3aa8b5f02ca053c5634037921e008402180270006054ca74801d04ba53849f193ef012a4e5c0088073071e26c45ad803715fe033c56e8111149a0fc4527403784ba08048864021921e000c0a98031003a00bc0aa80d3017e03449f18147281e008412e826d0e06120401e94bd07a60f7c04f8036807b02540058a091cfd00de001815501a6054c018825d0902051c0688703005e09b470293ef281e00840d189e1012a2d7c0058a568043000c0ab817e802f00440a1400384ba014c001801702fe01940138095023655bcab48049006e008402389e90ee200f2023c0272ade1d1c02c8147147500866b48c410042011a02cc0272ade0254010874714650126013956f012a32d46628b1d1402307c942807900fa02ea023c1471ae100f6013817f00ca55bcab48747028e314201bc9b1160e1d1c5a1402184aa0fc40848000802f000c0298017004200444be80530006005c0108043004e00dc122880101fd00de0018053012a005c010804304e209ac13480d510b200cc98a8162804302542af8037004200040a3882300fa00f200bc04702be051c00b404780a61b8c008840b000600f604a87f11cfd005e02986e300a6183400180950816005c8c094f904d6537c13484510182035402c80330ace11ec4fc822500ba142c08c8757038206dc4a18204802f240400b4021804200f404d814d1a59) (q (ReplayFast.packedGroup 5 0x4e0048147003255bc0d98012803355bc00981150281004eab78013033a55bc009822d1146204401e401382be00444be400f808655f2005c0032ad216ec65a4009aad2000e12e8019001e002400585f30005002e4bb80f3232e54b42b040038012003c0bd831b121e006423f80130052002c0018669003606448458f5321f60adc09e808d00ce048c16b834711ea0a2414086cf00d1002e007890f003211fc004800b003a008482081d1035a4124912903c8043002c0d781d91eae40ea00ec00b209641140e981dd209a489481f401b830208cc140804314610066007808f0011003e0328009001e162c00c80c30159006600481472aae0194007858d250238240a3802d0052385c9fe92fb08ed004e01488b32af90026abe8013005222cc0118021121e002400881b900163d4400c801d0036413c0998059032d008e48780231d7e1d443fe4021921e002400881b9002600847ae91cb180604b2010c90f001200440dc80130016006400e820f072a006c82790470bd2402a00ec90f001200440dc80291166010c00980030cd228c40b08191046645aa00cc0291166004402180130012002c4878037008a19a41198a3080270024014890f00ca003c0a3858b1c121634077843d002600643f2401380ca003c2c5843d01de16347048147001200a400980198192034c695806b042a051c0778d2b005252cc010401380260024032800f121e162c00d8395028e06e4109401380ca003c2c5843d01de1634704814700c200240148081020e00d400982bb0aca0064aa98c370325004e032800f1c12162c21e858d020e020401a890f003600241ca8147037200a41a388b32aa603440f78e9d00261bd400e822b1ddd0076014800f068e162c00d890f12f2163407793ef028e0f3448593c30e3205d47668eb7014a040a009c2a326550026014890f017a021400481f701b2043ca4e801300ca0184258843d028e374425980a701de02cc09c80198aca399c61b807a8027243c00480d9293a00a40fb80cd004e02f40058023002600740178039008a0124026803f0fba0c8c00c813d079a285c494403f805e243c0118039009a234400580450052135449a855f0c224fec09e83cd125100e6277823b14b900be023858c803b243c02386128027243c011800901b252740fb8027001600a4059816d01da047c0a3801d041e184c058858705023d4400194890cd2004c20d80968013009c005890f005e14f405980dd0a8200e41078003291219a40c880091d7100e6487806511e500be01380bd0052243c017875307ba013c0c2949d028e2fd4118863304a207d4025803900ca12c44798a9f289a) (ReplayFast.packedGroup 4 0x1b04963875f250203c496f91e526aa08d49eb844b07c2105416f4001801e0974000956f00260064006815f1b3a02846c8400d8002006400980110ee209746d04001921e0004005c1350012002c2dd81948017002c09a87248017002c50040078fe202ec19f927900a50006023800304ba55f4008890f1d9203bc03a8015003600340008e61000e09cc01d8e49096a02ac07e81f30442155474c865114110036001801b002a55f40778ec900220974259855d003a00cc1348e61000e09cc72480fd03e600345048e98803b000c007957d0966155c258801b01de3b2412e801d0042007c724826904e6398200dc25d16aa0056abe80ef1d92243c008825d002a2d6c4d8805d1d964fa4730865b1d660eb40188153060a383200ac003002603bc7648011002a3a643f8802b29f63984003865904e63b2c724871700ad0056001801301de3b24487801104ba02742058c371a563984003800d0fca196438b8ade80070054abe8023004a021c0148043004e0f8c454801b00063a42013c029004604d4013897c8053008c028813504061fc2013c043004600940438027041a071c5188e2c804f008c01280871d39008e00c8015aafa004400a400380060572010c00319790076001845e8037000c22b40158ee2005200cc25d198a004e009800f0249))) (q (ReplayFast.packedGroup 2 0x24006814701de015460f8a01121e32d409d856b06d6002c58e8cc304ba331431b8255000e00ac7e04011a4620002006c25d001e004400981350012005c006890f000a00543b88d991ae23584699400d801a004200bc0110082004a00ac90f0015004600b87711b4100360d28012800b000400180052462) (q (ReplayFast.packedGroup 1 0x345008cc3199a307c58e890f001632d41b5813b000e12ac254957d000a017464d84332b1a3bec0578fed10e2331437288b917fe331a003c00f0002) (ReplayFast.packedGroup 0 0x51c001800100aa003c07780090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35453 : (runProg 6 (evenMask 217) (s35453,get4 s35453 0) p35453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h48 h64 h76 h84 h96 h112 h116 h123
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7298,(R u1 Z3 1)⟩,⟨Z779,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z779,Z779⟩,⟨Z1591,Z5406,Z1591,Z1591⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6754 u4 4),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,(R Z7537 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z988,Z4952,Z988,Z988⟩,⟨Z1817,(R (R Z5571 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2676,(R Z6840 u4 4),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),(R Z4032 u76 76),Z7729,(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R Z5089 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1961,(R (R Z5687 u48 48) u112 112),Z1961,Z1961⟩,⟨Z2875,(R Z6915 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z631,Z4720,Z631,Z631⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5817 u48 48) u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,Z7097,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,Z7414,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4866 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5437 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,(R Z6774 u4 4),Z2427,Z2427⟩⟩,⟨⟨Z295,Z3782,Z7593,Z295⟩,⟨Z1064,(R Z4987 u96 96),Z1064,Z1064⟩,⟨Z1851,(R Z5604 u96 96),Z1851,Z1851⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6856 u4 4),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4352,(R Z7757 u116 116),Z476⟩,⟨Z1203,(R (R Z5123 u84 84) u96 96),Z1203,Z1203⟩,⟨(R u7 Z1987 7),Z5713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6939,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4753 u76 76) u84 84),Z663,Z663⟩,⟨Z1410,Z5266,Z1410,Z1410⟩,⟨Z2207,(R (R Z5846 u48 48) u112 112),Z2207,Z2207⟩,⟨Z3390,Z7149,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7469,(R u1 Z44 1)⟩,⟨Z910,(R Z4896 u76 76),Z910,Z910⟩,⟨Z1743,(R (R Z5474 u48 48) u112 112),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6795 u4 4),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3821,Z7622,(R u71 Z321 71)⟩,⟨Z1105,Z5020,Z1105,Z1105⟩,⟨Z1897,(R Z5630 u96 96),Z1897,Z1897⟩,⟨(R u126 Z2812 126),(R Z6875 u4 4),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z517,Z4508,Z7781,Z517⟩,⟨Z1288,(R Z5155 u84 84),Z1288,Z1288⟩,⟨(R u71 Z2023 71),Z5760,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u123 Z3069 123),(R Z6990 u116 116),(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨Z695,(R Z4769 u76 76),Z695,Z695⟩,⟨(R (R Z1469 u30 30) u61 61),Z5310,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2252,(R Z6715 u4 4),Z2252,Z2252⟩,⟨Z3445,Z7223,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R Z7510 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4924 u96 96),Z958,Z958⟩,⟨Z1764,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1764,Z1764⟩,⟨(R Z2635 u59 59),(R Z6814 u4 4),(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u7 Z342 7),Z3862,Z7690,(R u7 Z342 7)⟩,⟨Z1128,(R Z5058 u84 84),Z1128,Z1128⟩,⟨Z1928,(R Z5648 u96 96),Z1928,Z1928⟩,⟨Z2850,Z6891,Z2850,Z2850⟩⟩,⟨⟨Z553,(R (R Z4656 u48 48) u112 112),Z7823,Z553⟩,⟨Z1347,(R Z5181 u84 84),Z1347,Z1347⟩,⟨(R Z2078 u112 112),Z5788,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3231,Z7058,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4800 u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z5373,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2292 u76 76),(R Z6737 u4 4),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7303,(R u1 Z11 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4837 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1600 u96 96),Z5419,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2391 126),(R Z6758 u4 4),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z263,Z3750,Z7545,Z263⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨Z1821,Z5582,Z1821,Z1821⟩,⟨Z2680,(R Z6844 u4 4),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4162 u48 48) u84 84) u112 112),Z7737,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5096 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1966,(R (R Z5691 u48 48) u112 112),Z1966,Z1966⟩,⟨Z2884,Z6922,Z2884,Z2884⟩⟩,⟨⟨Z638,(R Z4737 u76 76),Z638,Z638⟩,⟨Z1398,(R Z5236 u96 96),Z1398,Z1398⟩,⟨Z2180,(R (R Z5822 u48 48) u112 112),Z2180,Z2180⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7444,(R u65 Z28 65)⟩,⟨Z875,(R Z4871 u76 76),Z875,Z875⟩,⟨(R u65 Z1698 65),Z5444,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,(R Z6782 u4 4),Z2443,Z2443⟩⟩,⟨⟨(R u7 Z302 7),Z3787,Z7597,(R u7 Z302 7)⟩,⟨Z1073,Z4993,Z1073,Z1073⟩,⟨Z1859,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1859,Z1859⟩,⟨(R Z2745 u61 61),(R Z6860 u4 4),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z486,Z4408,(R Z7764 u116 116),Z486⟩,⟨Z1212,(R Z5128 u84 84),Z1212,Z1212⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6950,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,(R (R Z4757 u76 76) u84 84),Z679,Z679⟩,⟨Z1414,Z5276,Z1414,Z1414⟩,⟨Z2224,(R (R Z5851 u48 48) u112 112),Z2224,Z2224⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7479,(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R Z4904 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1750,(R (R Z5489 u48 48) u112 112),Z1750,Z1750⟩,⟨Z2605,(R Z6802 u4 4),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z326 71),Z3825,(R Z7630 u116 116),(R u71 Z326 71)⟩,⟨Z1110,(R (R Z5036 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1905,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R (R Z6879 u4 4) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z532,Z4570,Z7791,Z532⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5163 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2053,(R (R Z5770 u48 48) u112 112),Z2053,Z2053⟩,⟨Z3091,Z7001,Z3091,Z3091⟩⟩,⟨⟨Z702,(R Z4778 u76 76),Z702,Z702⟩,⟨Z1475,Z5321,Z1475,Z1475⟩,⟨Z2262,(R Z6719 u4 4),Z2262,Z2262⟩,⟨Z3456,Z7238,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3696,(R Z7520 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z967 u84 84),Z4933,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1782,(R Z5518 u96 96),Z1782,Z1782⟩,⟨Z2658,(R Z6818 u4 4),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3881,Z7697,(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5652 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2854,Z6895,Z2854,Z2854⟩⟩,⟨⟨Z562,(R (R Z4668 u48 48) u112 112),Z7829,Z562⟩,⟨(R Z1364 u59 59),(R Z5190 u84 84),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R Z2082 u112 112),(R (R Z5797 u48 48) u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3257,Z7063,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5378,Z1553,Z1553⟩,⟨Z2310,(R Z6741 u4 4),Z2310,Z2310⟩,⟨Z3512,Z7267,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7353,(R u1 Z15 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4848 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1604 u96 96),Z5425,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2401,(R (R Z6762 u4 4) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z270,Z3755,Z7578,Z270⟩,⟨Z1046,Z4978,Z1046,Z1046⟩,⟨Z1829,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1829,Z1829⟩,⟨Z2686,(R Z6848 u4 4),Z2686,Z2686⟩⟩,⟨⟨Z452,(R Z4179 u84 84),(R Z7746 u116 116),Z452⟩,⟨Z1189,(R Z5106 u84 84),Z1189,Z1189⟩,⟨Z1973,Z5698,Z1973,Z1973⟩,⟨Z2897,Z6927,Z2897,Z2897⟩⟩,⟨⟨Z647,(R (R (R Z4744 u48 48) u76 76) u112 112),Z647,Z647⟩,⟨Z1402,(R Z5241 u96 96),Z1402,Z1402⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z5838 u48 48) u112 112),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3375,Z7133,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7450,(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z4883 u48 48) u76 76) u112 112),Z885,Z885⟩,⟨Z1726,Z5461,Z1726,Z1726⟩,⟨(R Z2451 u112 112),(R Z6786 u4 4),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u7 Z309 7),Z3800,(R Z7603 u116 116),(R u7 Z309 7)⟩,⟨Z1077,Z5010,Z1077,Z1077⟩,⟨(R Z1868 u116 116),(R Z5615 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2769 u125 125),(R Z6864 u4 4),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4443 u48 48) u96 96) u112 112),Z7769,(R Z490 u76 76)⟩,⟨(R Z1231 u84 84),(R Z5136 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z5736 u48 48) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u123 (R u121 Z3047 121) 123),Z6962,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨Z683,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z683,Z683⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5293 u48 48) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u123 Z2235 123),Z5858,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3425,Z7193,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7490,(R u65 Z68 65)⟩,⟨Z919,(R Z4909 u84 84),Z919,Z919⟩,⟨Z1754,(R (R Z5493 u48 48) u112 112),Z1754,Z1754⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z6806 u4 4),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3837,Z7639,(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5040 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1914,(R Z5639 u96 96),Z1914,Z1914⟩,⟨Z2827,(R (R Z6883 u4 4) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z541 u76 76),Z4600,(R Z7796 u116 116),(R Z541 u76 76)⟩,⟨Z1331,(R Z5170 u84 84),Z1331,Z1331⟩,⟨Z2057,Z5775,Z2057,Z2057⟩,⟨(R u126 Z3207 126),Z7015,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4786 u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5346 u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2268 u48 48),(R Z6724 u4 4),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3471,Z7248,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3712,Z7525,(R (R Z192 u76 76) u84 84)⟩,⟨Z972,Z4942,Z972,Z972⟩,⟨Z1790,(R (R Z5544 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2668,(R Z6824 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),(R Z3992 u76 76),(R Z7703 u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1952,(R (R Z5665 u48 48) u112 112),Z1952,Z1952⟩,⟨Z2859,(R Z6899 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z599,Z4676,(R Z7844 u116 116),Z599⟩,⟨Z1375,(R (R Z5201 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u57 Z2100 57),(R (R Z5801 u48 48) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7072,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4813 u76 76) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R (R Z5383 u48 48) u112 112),Z1560,Z1560⟩,⟨Z2323,(R Z6745 u4 4),Z2323,Z2323⟩,⟨Z3521,(R Z7276 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7379,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,(R Z5432 u96 96),Z1614,Z1614⟩,⟨Z2420,(R Z6769 u4 4),Z2420,Z2420⟩⟩,⟨⟨Z288,Z3775,Z7589,Z288⟩,⟨Z1054,(R Z4982 u96 96),Z1054,Z1054⟩,⟨Z1845,(R Z5598 u96 96),Z1845,Z1845⟩,⟨Z2691,(R Z6852 u4 4),Z2691,Z2691⟩⟩,⟨⟨Z461,Z4294,(R Z7752 u116 116),Z461⟩,⟨Z1195,(R (R Z5117 u84 84) u96 96),Z1195,Z1195⟩,⟨Z1977,Z5702,Z1977,Z1977⟩,⟨Z2920,Z6934,Z2920,Z2920⟩⟩,⟨⟨Z652,(R Z4749 u76 76),Z652,Z652⟩,⟨Z1406,(R Z5245 u96 96),Z1406,Z1406⟩,⟨Z2194,(R (R Z5842 u48 48) u112 112),Z2194,Z2194⟩,⟨Z3384,Z7140,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7459 u116 116),(R u1 Z40 1)⟩,⟨Z899,(R (R (R Z4887 u48 48) u76 76) u112 112),Z899,Z899⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨(R u57 Z2512 57),(R (R Z6791 u4 4) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3806,Z7612,(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5016,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5621 u96 96),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R Z6868 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z500,Z4473,Z7777,Z500⟩,⟨(R u57 Z1239 57),(R Z5146 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u123 (R u121 Z3057 121) 123),(R Z6980 u116 116),(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨Z687,(R (R Z4765 u76 76) u84 84),Z687,Z687⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5301,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2245,Z5869,Z2245,Z2245⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7501,Z88⟩,⟨Z938,(R Z4919 u84 84),Z938,Z938⟩,⟨Z1760,Z5506,Z1760,Z1760⟩,⟨Z2620,(R Z6810 u4 4),Z2620,Z2620⟩⟩,⟨⟨Z334,Z3854,Z7654,Z334⟩,⟨Z1124,Z5047,Z1124,Z1124⟩,⟨Z1922,(R Z5643 u96 96),Z1922,Z1922⟩,⟨Z2839,Z6887,Z2839,Z2839⟩⟩,⟨⟨Z547,Z4619,Z7808,Z547⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z5176 u48 48) u84 84) u112 112),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2069,Z5781,Z2069,Z2069⟩,⟨Z3211,Z7044,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),(R Z4796 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5353,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2282,(R Z6731 u4 4),Z2282,Z2282⟩,⟨Z3491,(R Z7255 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3726,Z7531,(R u7 (R u1 Z205 1) 7)⟩,⟨Z979,Z4948,Z979,Z979⟩,⟨Z1813,Z5558,Z1813,Z1813⟩,⟨Z2672,(R Z6835 u4 4),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4021 u48 48) u76 76) u112 112),Z7715,(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5078 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z5671,Z1956,Z1956⟩,⟨Z2866,Z6908,Z2866,Z2866⟩⟩,⟨⟨Z623,Z4702,(R Z7852 u116 116),Z623⟩,⟨(R u123 Z1385 123),(R Z5209 u96 96),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨Z3317,Z7077,Z3317,Z3317⟩⟩,⟨⟨Z754,(R Z4825 u76 76),Z754,Z754⟩,⟨Z1576,(R (R Z5400 u48 48) u112 112),Z1576,Z1576⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z6750 u4 4),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3531,(R Z7290 u116 116),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,Z7299,(R u1 Z5 1)⟩,⟨(R Z780 u48 48),(R (R Z4834 u76 76) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1592,Z5408,Z1592,Z1592⟩,⟨(R u126 Z2380 126),(R Z6755 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,Z7538,(R u71 (R u65 Z232 65) 71)⟩,⟨Z992,(R Z4953 u96 96),Z992,Z992⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨Z2677,(R Z6841 u4 4),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4094 u48 48) u112 112),Z7733,(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5092 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,(R (R Z5688 u48 48) u112 112),Z1962,Z1962⟩,⟨Z2876,Z6917,Z2876,Z2876⟩⟩,⟨⟨Z632,(R (R Z4733 u76 76) u84 84),Z632,Z632⟩,⟨Z1395,(R Z5222 u96 96),Z1395,Z1395⟩,⟨Z2173,(R (R Z5818 u48 48) u112 112),Z2173,Z2173⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7434,(R u65 Z25 65)⟩,⟨Z864,(R Z4867 u76 76),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z5438 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,(R (R Z6777 u4 4) u116 116),Z2439,Z2439⟩⟩,⟨⟨Z296,Z3783,Z7594,Z296⟩,⟨Z1067,(R Z4989 u96 96),Z1067,Z1067⟩,⟨Z1853,(R Z5606 u96 96),Z1853,Z1853⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6857 u4 4),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z4356,Z7759,Z483⟩,⟨Z1205,(R (R Z5125 u84 84) u96 96),Z1205,Z1205⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6941,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4754 u76 76) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1411,(R (R Z5270 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2220,(R (R Z5848 u48 48) u112 112),Z2220,Z2220⟩,⟨Z3412,Z7154,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7470,(R u1 Z45 1)⟩,⟨(R Z911 u84 84),(R Z4899 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1744,Z5477,Z1744,Z1744⟩,⟨(R Z2584 u58 58),(R Z6796 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3822,Z7623,(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5022 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1899,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1899,Z1899⟩,⟨(R u126 Z2813 126),(R (R Z6876 u4 4) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z518,Z4536,(R Z7785 u116 116),Z518⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5158 u48 48) u84 84) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2030,Z5766,Z2030,Z2030⟩,⟨Z3071,Z6992,Z3071,Z3071⟩⟩,⟨⟨Z699,(R (R Z4771 u76 76) u96 96),Z699,Z699⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5314 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,(R Z6716 u4 4),Z2256,Z2256⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,Z7512,(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1765,(R Z5515 u96 96),Z1765,Z1765⟩,⟨(R Z2637 u59 59),(R Z6815 u4 4),(R Z2637 u59 59),(R Z2637 u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z3866,Z7692,(R u7 Z343 7)⟩,⟨Z1129,(R (R Z5060 u84 84) u96 96),Z1129,Z1129⟩,⟨Z1931,(R Z5649 u96 96),Z1931,Z1931⟩,⟨Z2851,Z6892,Z2851,Z2851⟩⟩,⟨⟨Z556,(R (R Z4665 u48 48) u112 112),(R Z7825 u116 116),Z556⟩,⟨Z1349,(R Z5184 u84 84),Z1349,Z1349⟩,⟨Z2079,Z5793,Z2079,Z2079⟩,⟨(R u123 Z3254 123),Z7059,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4802 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),(R (R Z5375 u48 48) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6738 u4 4),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7305 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4838 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1601 u96 96),Z5421,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u126 Z2393 126),(R Z6759 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3752,(R Z7550 u116 116),Z267⟩,⟨Z1030,Z4964,Z1030,Z1030⟩,⟨Z1823,Z5584,Z1823,Z1823⟩,⟨Z2681,(R Z6845 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4170 u84 84),Z7738,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1175 71),(R Z5099 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1969,(R (R Z5692 u48 48) u112 112),Z1969,Z1969⟩,⟨Z2885,Z6923,Z2885,Z2885⟩⟩,⟨⟨Z641,(R (R Z4738 u76 76) u96 96),Z641,Z641⟩,⟨Z1399,(R Z5237 u96 96),Z1399,Z1399⟩,⟨(R (R Z2183 u105 105) u122 122),Z5826,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,Z7445,(R u65 Z29 65)⟩,⟨Z877,(R Z4874 u76 76),Z877,Z877⟩,⟨Z1712,(R (R Z5447 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2448 u112 112),(R Z6783 u4 4),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u7 Z303 7),Z3789,Z7598,(R u7 Z303 7)⟩,⟨Z1074,Z4998,Z1074,Z1074⟩,⟨Z1862,(R Z5611 u96 96),Z1862,Z1862⟩,⟨Z2761,(R (R Z6861 u4 4) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R Z487 u76 76),Z4416,Z7765,(R Z487 u76 76)⟩,⟨Z1224,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1224,Z1224⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6955,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z680,(R (R Z4758 u76 76) u84 84),Z680,Z680⟩,⟨Z1415,Z5284,Z1415,Z1415⟩,⟨(R u123 Z2232 123),(R (R Z5852 u48 48) u112 112),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3420,(R Z7168 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R Z7481 u116 116),(R u65 Z65 65)⟩,⟨Z915,(R Z4905 u84 84),Z915,Z915⟩,⟨Z1751,(R (R Z5490 u48 48) u112 112),Z1751,Z1751⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z6803 u4 4),(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,Z7631,(R u71 Z327 71)⟩,⟨Z1112,(R (R Z5037 u48 48) u112 112),Z1112,Z1112⟩,⟨Z1908,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1908,Z1908⟩,⟨Z2821,(R Z6880 u4 4),Z2821,Z2821⟩⟩,⟨⟨Z535,Z4584,(R Z7792 u116 116),Z535⟩,⟨Z1325,(R Z5164 u84 84),Z1325,Z1325⟩,⟨(R Z2054 u48 48),(R (R Z5771 u48 48) u112 112),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R Z3095 u58 58) u59 59),Z7002,(R (R Z3095 u58 58) u59 59),(R (R Z3095 u58 58) u59 59)⟩⟩,⟨⟨Z703,(R Z4781 u76 76),Z703,Z703⟩,⟨Z1476,(R (R Z5333 u48 48) u112 112),Z1476,Z1476⟩,⟨(R Z2264 u48 48),(R Z6720 u4 4),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3458,Z7239,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3707,Z7522,(R Z189 u76 76)⟩,⟨(R Z968 u84 84),Z4935,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1787,(R Z5519 u96 96),Z1787,Z1787⟩,⟨(R u123 Z2659 123),(R Z6819 u4 4),(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u71 Z363 71),Z3898,Z7698,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5067 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5657,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z6896,Z2855,Z2855⟩⟩,⟨⟨Z565,(R (R Z4670 u48 48) u112 112),(R Z7830 u116 116),Z565⟩,⟨(R Z1365 u59 59),Z5193,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u57 Z2086 57),(R (R Z5798 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7064,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4810 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z5379,Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6742 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,(R Z7270 u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7357,(R u1 Z16 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z4852 u48 48) u76 76) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1605,Z5426,Z1605,Z1605⟩,⟨Z2412,(R Z6763 u4 4),Z2412,Z2412⟩⟩,⟨⟨Z271,Z3756,Z7579,Z271⟩,⟨Z1049,(R Z4979 u96 96),Z1049,Z1049⟩,⟨Z1830,(R Z5593 u96 96),Z1830,Z1830⟩,⟨Z2687,(R Z6849 u4 4),Z2687,Z2687⟩⟩,⟨⟨Z453,(R Z4184 u84 84),Z7749,Z453⟩,⟨Z1191,(R (R (R Z5108 u48 48) u84 84) u112 112),Z1191,Z1191⟩,⟨Z1974,Z5699,Z1974,Z1974⟩,⟨Z2907,Z6928,Z2907,Z2907⟩⟩,⟨⟨Z649,(R Z4745 u76 76),Z649,Z649⟩,⟨Z1403,(R Z5242 u96 96),Z1403,Z1403⟩,⟨(R Z2188 u122 122),(R (R Z5839 u48 48) u112 112),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,(R Z7135 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7451 u116 116),(R u65 Z33 65)⟩,⟨Z887,(R (R (R Z4884 u48 48) u76 76) u112 112),Z887,Z887⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R Z2452 u112 112),(R Z6788 u4 4),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3801,Z7604,(R u7 Z314 7)⟩,⟨Z1079,Z5012,Z1079,Z1079⟩,⟨(R Z1869 u116 116),(R Z5616 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2770 u113 113) u125 125),(R Z6865 u4 4),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨Z491,(R (R (R Z4444 u48 48) u96 96) u112 112),Z7771,Z491⟩,⟨(R Z1232 u96 96),(R Z5138 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u71 Z2012 71),(R (R Z5737 u48 48) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z6972,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨Z684,(R (R Z4762 u76 76) u84 84),Z684,Z684⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5294 u48 48) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2237 u105 105),Z5860,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3427,(R Z7200 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,Z7491,(R u65 Z69 65)⟩,⟨Z921,(R Z4911 u84 84),Z921,Z921⟩,⟨Z1755,Z5498,Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6807 u4 4),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3839,(R Z7641 u116 116),(R u71 Z331 71)⟩,⟨Z1119,(R (R Z5041 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1919,(R Z5640 u96 96),Z1919,Z1919⟩,⟨Z2830,Z6884,Z2830,Z2830⟩⟩,⟨⟨(R Z543 u76 76),Z4602,Z7798,(R Z543 u76 76)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2059,Z5777,Z2059,Z2059⟩,⟨(R u126 Z3208 126),(R Z7020 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4792 u48 48) u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5347 u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2270,(R Z6727 u4 4),Z2270,Z2270⟩,⟨Z3472,Z7249,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3713,Z7526,(R (R Z193 u76 76) u84 84)⟩,⟨Z974,(R (R Z4945 u48 48) u112 112),Z974,Z974⟩,⟨Z1791,Z5550,Z1791,Z1791⟩,⟨Z2669,(R Z6829 u4 4),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),(R Z3996 u76 76),Z7704,(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1953,Z5666,Z1953,Z1953⟩,⟨Z2860,Z6900,Z2860,Z2860⟩⟩,⟨⟨Z609,Z4688,Z7845,Z609⟩,⟨(R u123 Z1376 123),Z5204,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R u57 Z2102 57),Z5806,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7073,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1563,(R (R Z5397 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2325,(R (R Z6746 u4 4) u116 116),Z2325,Z2325⟩,⟨Z3522,Z7277,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7393 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4863 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1623,(R Z5433 u96 96),Z1623,Z1623⟩,⟨(R Z2423 u48 48),(R Z6770 u4 4),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z292,Z3776,Z7590,Z292⟩,⟨Z1056,(R (R (R Z4984 u48 48) u96 96) u112 112),Z1056,Z1056⟩,⟨Z1846,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1846,Z1846⟩,⟨Z2692,(R Z6853 u4 4),Z2692,Z2692⟩⟩,⟨⟨Z462,Z4306,Z7753,Z462⟩,⟨Z1198,(R (R Z5118 u84 84) u96 96),Z1198,Z1198⟩,⟨(R u7 Z1981 7),Z5703,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6936,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4750 u76 76),Z653,Z653⟩,⟨Z1407,(R Z5246 u96 96),Z1407,Z1407⟩,⟨Z2196,(R (R Z5843 u48 48) u112 112),Z2196,Z2196⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7461,(R u1 Z41 1)⟩,⟨Z907,(R (R (R Z4888 u48 48) u76 76) u112 112),Z907,Z907⟩,⟨Z1738,Z5469,Z1738,Z1738⟩,⟨(R u57 Z2518 57),(R Z6792 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3808,Z7614,(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5017,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,(R Z5623 u96 96),Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z6869 u4 4),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z503,Z4474,Z7778,Z503⟩,⟨(R u57 Z1242 57),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),Z5750,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z6982,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨Z690,(R (R Z4766 u76 76) u84 84),Z690,Z690⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨Z2246,Z5872,Z2246,Z2246⟩,⟨Z3437,Z7217,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,Z7502,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z4920 u84 84),Z940,Z940⟩,⟨Z1761,(R Z5509 u96 96),Z1761,Z1761⟩,⟨Z2623,(R Z6811 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z336 7),Z3858,Z7659,(R u7 Z336 7)⟩,⟨Z1125,Z5049,Z1125,Z1125⟩,⟨Z1923,(R Z5645 u96 96),Z1923,Z1923⟩,⟨Z2847,Z6888,Z2847,Z2847⟩⟩,⟨⟨Z549,Z4644,(R Z7810 u116 116),Z549⟩,⟨(R Z1340 u122 122),(R (R (R Z5177 u48 48) u84 84) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2072,Z5783,Z2072,Z2072⟩,⟨(R u64 Z3219 64),(R Z7051 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4797 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),(R (R Z5356 u48 48) u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2289 u112 112),(R Z6732 u4 4),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3498,Z7257,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3727,Z7532,(R u7 (R u1 Z206 1) 7)⟩,⟨Z981,Z4949,Z981,Z981⟩,⟨Z1814,(R (R Z5566 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2673,(R (R Z6837 u4 4) u116 116),Z2673,Z2673⟩⟩,⟨⟨Z386,(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7716 u116 116),Z386⟩,⟨(R u71 Z1161 71),(R (R (R Z5081 u48 48) u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R (R Z5673 u48 48) u112 112),Z1957,Z1957⟩,⟨Z2872,Z6909,Z2872,Z2872⟩⟩,⟨⟨Z625,Z4704,Z625,Z625⟩,⟨(R u123 Z1386 123),Z5213,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5811,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,Z7078,Z3318,Z3318⟩⟩,⟨⟨Z758,(R (R Z4826 u76 76) u96 96),Z758,Z758⟩,⟨Z1578,(R (R Z5401 u48 48) u112 112),Z1578,Z1578⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z6751 u4 4),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,Z7300,(R u1 Z7 1)⟩,⟨(R Z782 u48 48),(R (R Z4835 u76 76) u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1594,Z5413,Z1594,Z1594⟩,⟨(R u126 Z2382 126),(R Z6756 u4 4),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z995 u4 4),Z4956,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨Z2678,(R Z6842 u4 4),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z415 65),Z4102,Z7734,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5093 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R (R Z5689 u48 48) u112 112),Z1963,Z1963⟩,⟨Z2877,Z6919,Z2877,Z2877⟩⟩,⟨⟨Z635,(R Z4735 u76 76),Z635,Z635⟩,⟨Z1396,Z5233,Z1396,Z1396⟩,⟨Z2175,(R (R Z5820 u48 48) u112 112),Z2175,Z2175⟩,⟨Z3326,Z7119,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7435,(R u65 Z26 65)⟩,⟨Z869,(R (R (R Z4869 u48 48) u76 76) u112 112),Z869,Z869⟩,⟨(R u65 Z1689 65),(R Z5439 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,(R Z6779 u4 4),Z2440,Z2440⟩⟩,⟨⟨Z297,Z3784,(R Z7595 u116 116),Z297⟩,⟨Z1070,(R Z4990 u96 96),Z1070,Z1070⟩,⟨Z1855,(R Z5608 u96 96),Z1855,Z1855⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6858 u4 4),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z484,Z4364,Z7760,Z484⟩,⟨Z1206,(R (R Z5126 u84 84) u96 96),Z1206,Z1206⟩,⟨(R u7 Z1992 7),Z5716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6942,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4755 u76 76) u84 84) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u123 Z2221 123),(R (R Z5849 u48 48) u112 112),(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨Z3413,Z7155,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7472 u116 116),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),(R Z4901 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6797 u4 4),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3823,Z7627,(R u71 Z324 71)⟩,⟨Z1108,Z5027,Z1108,Z1108⟩,⟨Z1902,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z6877 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,Z4548,Z7787,Z519⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5159 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2042,(R (R Z5768 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u64 Z3088 64),Z6997,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z700,(R Z4775 u76 76),Z700,Z700⟩,⟨(R (R Z1471 u30 30) u61 61),Z5317,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2257,(R Z6717 u4 4),Z2257,Z2257⟩,⟨Z3449,(R Z7225 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,Z7513,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z4930 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1773,(R Z5516 u96 96),Z1773,Z1773⟩,⟨(R u123 Z2656 123),(R (R Z6816 u4 4) u116 116),(R u123 Z2656 123),(R u123 Z2656 123)⟩⟩,⟨⟨(R u7 Z344 7),Z3868,Z7693,(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5061 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z5650 u96 96),Z1937,Z1937⟩,⟨Z2852,Z6893,Z2852,Z2852⟩⟩,⟨⟨Z558,(R (R Z4666 u48 48) u112 112),Z7827,Z558⟩,⟨Z1358,(R Z5185 u84 84),Z1358,Z1358⟩,⟨(R Z2080 u112 112),Z5794,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u123 Z3255 123),Z7060,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4803 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),Z5376,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6739 u4 4),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3506,(R Z7263 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z7322,(R u1 Z13 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4839 u76 76),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1602 u96 96),Z5422,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u126 Z2394 126),(R Z6760 u4 4),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3753,Z7568,Z268⟩,⟨Z1032,Z4965,Z1032,Z1032⟩,⟨Z1824,(R Z5588 u96 96),Z1824,Z1824⟩,⟨Z2682,(R (R Z6846 u4 4) u116 116),Z2682,Z2682⟩⟩,⟨⟨Z440,(R Z4172 u84 84),(R Z7739 u116 116),Z440⟩,⟨Z1177,(R Z5100 u84 84),Z1177,Z1177⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨Z644,(R Z4739 u76 76),Z644,Z644⟩,⟨Z1400,(R Z5238 u96 96),Z1400,Z1400⟩,⟨(R (R Z2185 u105 105) u122 122),Z5833,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3372,Z7131,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,Z7448,(R u65 Z30 65)⟩,⟨Z879,(R Z4875 u76 76),Z879,Z879⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R Z2449 u112 112),(R Z6784 u4 4),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3795,Z7600,(R u7 Z304 7)⟩,⟨Z1075,(R (R Z5005 u48 48) u112 112),Z1075,Z1075⟩,⟨(R Z1865 u116 116),(R Z5612 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2766 u113 113) u125 125),(R Z6862 u4 4),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4430 u96 96),(R Z7766 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5132 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u7 Z1997 7),(R (R Z5733 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u123 (R u121 Z3045 121) 123),(R Z6957 u116 116),(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨Z681,(R (R Z4759 u76 76) u84 84),Z681,Z681⟩,⟨Z1419,Z5290,Z1419,Z1419⟩,⟨Z2233,Z5854,Z2233,Z2233⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7484 u116 116),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),(R Z4906 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1752,(R (R Z5491 u48 48) u112 112),Z1752,Z1752⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R Z6804 u4 4) u116 116),(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z3833,Z7633,(R u71 Z328 71)⟩,⟨Z1113,(R (R Z5038 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1909,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1909,Z1909⟩,⟨Z2825,(R (R Z6881 u4 4) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z538,(R (R Z4593 u48 48) u112 112),Z7793,Z538⟩,⟨Z1326,(R Z5167 u84 84),Z1326,Z1326⟩,⟨(R Z2055 u48 48),(R (R Z5772 u48 48) u112 112),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u123 Z3107 123),Z7006,(R u123 Z3107 123),(R u123 Z3107 123)⟩⟩,⟨⟨Z704,(R Z4782 u76 76),Z704,Z704⟩,⟨Z1481,(R Z5341 u96 96),Z1481,Z1481⟩,⟨Z2266,(R Z6721 u4 4),Z2266,Z2266⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,Z7523,(R Z190 u84 84)⟩,⟨Z969,Z4937,Z969,Z969⟩,⟨Z1788,Z5531,Z1788,Z1788⟩,⟨(R (R Z2662 u113 113) u116 116),(R Z6820 u4 4),(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3974 u76 76),Z7700,(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5068 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5660,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,Z6897,Z2857,Z2857⟩⟩,⟨⟨Z569,(R (R Z4671 u48 48) u112 112),Z7831,Z569⟩,⟨Z1372,(R Z5195 u96 96),Z1372,Z1372⟩,⟨(R u57 Z2089 57),(R (R Z5799 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7069,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4811 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1557,Z5380,Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6743 u4 4),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z7271,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,Z7358,(R u1 Z17 1)⟩,⟨Z811,(R Z4857 u76 76),Z811,Z811⟩,⟨Z1611,Z5429,Z1611,Z1611⟩,⟨Z2413,(R Z6764 u4 4),Z2413,Z2413⟩⟩,⟨⟨Z272,Z3757,(R Z7586 u116 116),Z272⟩,⟨Z1051,(R Z4980 u96 96),Z1051,Z1051⟩,⟨Z1832,(R Z5594 u96 96),Z1832,Z1832⟩,⟨Z2689,(R Z6850 u4 4),Z2689,Z2689⟩⟩,⟨⟨Z456,Z4236,Z7750,Z456⟩,⟨Z1193,(R Z5113 u84 84),Z1193,Z1193⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨Z2908,Z6932,Z2908,Z2908⟩⟩,⟨⟨Z650,(R Z4746 u76 76),Z650,Z650⟩,⟨Z1404,(R Z5243 u96 96),Z1404,Z1404⟩,⟨Z2189,(R (R Z5840 u48 48) u112 112),Z2189,Z2189⟩,⟨Z3380,Z7137,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7454,(R u65 Z34 65)⟩,⟨Z895,(R (R (R Z4885 u48 48) u76 76) u112 112),Z895,Z895⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨Z2453,(R Z6789 u4 4),Z2453,Z2453⟩⟩,⟨⟨(R u7 Z315 7),Z3803,Z7605,(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5014 u48 48) u112 112),Z1082,Z1082⟩,⟨(R Z1870 u116 116),(R (R (R Z5618 u48 48) u96 96) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z6866 u4 4),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4452 u96 96),Z7772,(R Z492 u76 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5141 u48 48) u84 84) u112 112),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u123 (R u121 Z3055 121) 123),Z6973,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨Z685,(R (R Z4763 u76 76) u84 84),Z685,Z685⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5296 u48 48) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨Z3428,Z7202,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7492,(R u65 Z70 65)⟩,⟨Z926,(R (R (R Z4914 u48 48) u84 84) u112 112),Z926,Z926⟩,⟨Z1757,Z5502,Z1757,Z1757⟩,⟨Z2613,(R Z6808 u4 4),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3840,Z7643,(R u71 Z332 71)⟩,⟨Z1121,Z5043,Z1121,Z1121⟩,⟨Z1920,(R Z5641 u96 96),Z1920,Z1920⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R Z544 u76 76),Z4604,Z7799,(R Z544 u76 76)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2062,Z5779,Z2062,Z2062⟩,⟨(R u126 Z3209 126),(R Z7032 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4793 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),(R Z5348 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2271,(R (R Z6729 u4 4) u116 116),Z2271,Z2271⟩,⟨Z3475,Z7252,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z194,Z3715,(R Z7529 u116 116),Z194⟩,⟨Z975,Z4946,Z975,Z975⟩,⟨Z1797,Z5555,Z1797,Z1797⟩,⟨Z2670,(R Z6830 u4 4),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z368 71),(R Z4010 u76 76),Z7705,(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5073 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z5668,Z1954,Z1954⟩,⟨Z2862,Z6901,Z2862,Z2862⟩⟩,⟨⟨Z620,Z4696,(R Z7848 u116 116),Z620⟩,⟨(R u123 Z1377 123),Z5206,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7074,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4821 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R (R Z5398 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2330,(R Z6748 u4 4),Z2330,Z2330⟩,⟨Z3525,(R Z7288 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z7401,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4864 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5434 u96 96),Z1659,Z1659⟩,⟨(R Z2425 u48 48),(R Z6771 u4 4),(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z293,Z3778,Z7591,Z293⟩,⟨Z1058,(R Z4985 u96 96),Z1058,Z1058⟩,⟨Z1848,(R Z5602 u96 96),Z1848,Z1848⟩,⟨Z2719,(R (R Z6854 u4 4) u116 116),Z2719,Z2719⟩⟩,⟨⟨Z472,Z4308,Z7754,Z472⟩,⟨Z1200,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z1200,Z1200⟩,⟨(R u7 Z1984 7),Z5704,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6937,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4751 u76 76) u84 84),Z654,Z654⟩,⟨Z1408,(R (R Z5251 u48 48) u112 112),Z1408,Z1408⟩,⟨Z2198,(R (R Z5844 u48 48) u112 112),Z2198,Z2198⟩,⟨Z3386,(R Z7143 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7463,(R u1 Z42 1)⟩,⟨Z908,(R Z4889 u76 76),Z908,Z908⟩,⟨Z1740,Z5471,Z1740,Z1740⟩,⟨Z2576,(R Z6793 u4 4),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z319 71),Z3809,Z7615,(R u71 Z319 71)⟩,⟨Z1103,Z5018,Z1103,Z1103⟩,⟨Z1894,(R Z5624 u96 96),Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R (R Z6872 u4 4) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z514,(R (R Z4486 u48 48) u112 112),Z7779,Z514⟩,⟨(R u57 Z1244 57),(R Z5151 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R (R Z5754 u48 48) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u123 (R u121 Z3059 121) 123),Z6983,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨Z692,(R (R Z4767 u76 76) u84 84),Z692,Z692⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨Z2250,(R Z6713 u4 4),Z2250,Z2250⟩,⟨Z3441,Z7218,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,Z7503,(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4921,Z942,Z942⟩,⟨Z1762,(R Z5511 u96 96),Z1762,Z1762⟩,⟨Z2632,(R Z6812 u4 4),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3859,Z7666,(R u7 Z337 7)⟩,⟨Z1126,Z5052,Z1126,Z1126⟩,⟨Z1924,(R Z5646 u96 96),Z1924,Z1924⟩,⟨Z2848,Z6889,Z2848,Z2848⟩⟩,⟨⟨Z550,(R (R Z4654 u48 48) u112 112),(R Z7813 u116 116),Z550⟩,⟨Z1341,(R Z5178 u84 84),Z1341,Z1341⟩,⟨Z2075,Z5784,Z2075,Z2075⟩,⟨(R u64 Z3220 64),Z7055,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4798 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R (R Z5366 u48 48) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6733 u4 4),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3500,Z7258,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,Z7534,(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z4950,Z983,Z983⟩,⟨Z1815,(R (R Z5568 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2674,(R Z6838 u4 4),Z2674,Z2674⟩⟩,⟨⟨Z387,(R Z4026 u76 76),Z7723,Z387⟩,⟨(R u71 Z1163 71),(R Z5086 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨Z2873,Z6912,Z2873,Z2873⟩⟩,⟨⟨Z628,Z4708,Z628,Z628⟩,⟨(R u123 Z1387 123),Z5216,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5812,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨Z770,(R (R Z4828 u76 76) u96 96),Z770,Z770⟩,⟨Z1579,(R (R Z5402 u48 48) u112 112),Z1579,Z1579⟩,⟨(R Z2345 u125 125),(R Z6752 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7295,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7302,(R u1 Z9 1)⟩,⟨(R Z783 u48 48),(R (R Z4836 u76 76) u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1595,Z5415,Z1595,Z1595⟩,⟨(R u126 Z2384 126),(R Z6757 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z247,Z3739,(R Z7544 u116 116),Z247⟩,⟨(R Z996 u4 4),(R (R Z4959 u48 48) u112 112),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨Z2679,(R Z6843 u4 4),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),(R Z4124 u84 84),Z7736,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,(R (R Z5690 u48 48) u112 112),Z1965,Z1965⟩,⟨Z2878,Z6920,Z2878,Z2878⟩⟩,⟨⟨Z637,(R Z4736 u76 76),Z637,Z637⟩,⟨Z1397,Z5234,Z1397,Z1397⟩,⟨Z2177,(R (R Z5821 u48 48) u112 112),Z2177,Z2177⟩,⟨Z3328,Z7128,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7440,(R u65 Z27 65)⟩,⟨Z873,(R Z4870 u76 76),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5441 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,(R Z6780 u4 4),Z2441,Z2441⟩⟩,⟨⟨Z298,Z3786,Z7596,Z298⟩,⟨Z1072,Z4992,Z1072,Z1072⟩,⟨Z1857,(R Z5609 u96 96),Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6859 u4 4),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z485,Z4404,(R Z7761 u116 116),Z485⟩,⟨Z1207,(R Z5127 u84 84),Z1207,Z1207⟩,⟨(R u7 Z1993 7),Z5722,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6949,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4756 u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1413,Z5275,Z1413,Z1413⟩,⟨Z2222,(R (R Z5850 u48 48) u112 112),Z2222,Z2222⟩,⟨Z3415,(R Z7156 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7477 u116 116),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z4902 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6799 u4 4),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R Z7628 u116 116),(R u71 Z325 71)⟩,⟨Z1109,Z5028,Z1109,Z1109⟩,⟨Z1903,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1903,Z1903⟩,⟨(R u126 Z2816 126),(R Z6878 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z531,(R (R Z4562 u48 48) u112 112),(R Z7789 u116 116),Z531⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5161 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2052 u48 48),(R (R Z5769 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z3090 64),(R Z6999 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z701,(R (R (R Z4777 u48 48) u76 76) u112 112),Z701,Z701⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5320 u48 48) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2258,(R Z6718 u4 4),Z2258,Z2258⟩,⟨Z3451,Z7232,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,Z7518,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z4932,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1779,(R Z5517 u96 96),Z1779,Z1779⟩,⟨(R u123 Z2657 123),(R Z6817 u4 4),(R u123 Z2657 123),(R u123 Z2657 123)⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R Z7695 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5064 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5651 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2853,Z6894,Z2853,Z2853⟩⟩,⟨⟨Z559,(R (R Z4667 u48 48) u112 112),(R Z7828 u116 116),Z559⟩,⟨(R Z1363 u59 59),(R Z5186 u84 84),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z2081 u112 112),(R (R Z5796 u48 48) u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u123 Z3256 123),Z7061,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4804 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1547 u96 96),Z5377,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2295,(R Z6740 u4 4),Z2295,Z2295⟩,⟨Z3509,Z7265,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z7343,(R u1 Z14 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1603 u96 96),(R (R Z5424 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2396 u112 112),(R Z6761 u4 4),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z269,Z3754,Z7572,Z269⟩,⟨Z1044,(R Z4966 u96 96),Z1044,Z1044⟩,⟨Z1826,(R Z5589 u96 96),Z1826,Z1826⟩,⟨Z2684,(R Z6847 u4 4),Z2684,Z2684⟩⟩,⟨⟨Z444,(R Z4177 u84 84),Z7743,Z444⟩,⟨Z1182,(R (R Z5102 u84 84) u96 96),Z1182,Z1182⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u64 Z2895 64),Z6925,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z646,(R Z4742 u76 76),Z646,Z646⟩,⟨Z1401,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1401,Z1401⟩,⟨(R (R Z2186 u105 105) u122 122),Z5835,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3373,Z7132,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7449,(R u65 Z31 65)⟩,⟨Z882,(R (R (R Z4876 u48 48) u76 76) u112 112),Z882,Z882⟩,⟨Z1724,(R (R Z5457 u48 48) u112 112),Z1724,Z1724⟩,⟨(R Z2450 u112 112),(R Z6785 u4 4),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u7 Z306 7),Z3799,Z7601,(R u7 Z306 7)⟩,⟨Z1076,Z5008,Z1076,Z1076⟩,⟨(R Z1867 u116 116),(R Z5613 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z6863 u4 4),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4442 u48 48) u96 96) u112 112),(R Z7768 u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5133 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u71 Z2007 71),(R (R Z5734 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u123 (R u121 Z3046 121) 123),Z6961,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨Z682,(R (R Z4760 u76 76) u84 84),Z682,Z682⟩,⟨Z1424,(R (R Z5292 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u123 Z2234 123),Z5855,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3424,Z7192,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7486 u116 116),(R u65 Z67 65)⟩,⟨Z917,(R (R Z4908 u84 84) u96 96),Z917,Z917⟩,⟨Z1753,(R (R Z5492 u48 48) u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z6805 u4 4),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,Z7634,(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5039 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1911,(R Z5638 u96 96),Z1911,Z1911⟩,⟨Z2826,(R Z6882 u4 4),Z2826,Z2826⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4594 u48 48) u112 112),(R Z7794 u116 116),(R Z540 u76 76)⟩,⟨Z1328,(R Z5168 u84 84),Z1328,Z1328⟩,⟨(R Z2056 u48 48),(R (R Z5773 u48 48) u112 112),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7007 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z705,(R Z4784 u76 76),Z705,Z705⟩,⟨Z1487,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1487,Z1487⟩,⟨(R Z2267 u48 48),(R Z6722 u4 4),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3470,Z7245,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3710,Z7524,(R (R Z191 u76 76) u84 84)⟩,⟨Z971,(R Z4939 u96 96),Z971,Z971⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨Z2667,(R Z6822 u4 4),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z365 71),(R Z3976 u76 76),Z7701,(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z5070 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨Z2858,Z6898,Z2858,Z2858⟩⟩,⟨⟨(R Z572 u4 4),Z4674,Z7843,(R Z572 u4 4)⟩,⟨Z1373,Z5198,Z1373,Z1373⟩,⟨(R u57 Z2095 57),(R (R Z5800 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7070,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4812 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,Z5381,Z1558,Z1558⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6744 u4 4),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7368 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1612,(R Z5431 u96 96),Z1612,Z1612⟩,⟨Z2418,(R Z6766 u4 4),Z2418,Z2418⟩⟩,⟨⟨Z287,Z3763,Z7588,Z287⟩,⟨Z1053,(R Z4981 u96 96),Z1053,Z1053⟩,⟨Z1835,(R Z5597 u96 96),Z1835,Z1835⟩,⟨Z2690,(R Z6851 u4 4),Z2690,Z2690⟩⟩,⟨⟨Z459,Z4248,Z7751,Z459⟩,⟨Z1194,(R (R Z5116 u84 84) u96 96),Z1194,Z1194⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨Z2914,Z6933,Z2914,Z2914⟩⟩,⟨⟨Z651,(R Z4748 u76 76),Z651,Z651⟩,⟨Z1405,(R Z5244 u96 96),Z1405,Z1405⟩,⟨Z2191,(R (R Z5841 u48 48) u112 112),Z2191,Z2191⟩,⟨Z3382,Z7138,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7456,Z35⟩,⟨Z897,(R (R (R Z4886 u48 48) u76 76) u112 112),Z897,Z897⟩,⟨Z1735,(R (R Z5466 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z6790 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3805,Z7608,(R u7 Z316 7)⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨Z1871,(R Z5620 u96 96),Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R (R Z6867 u4 4) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,(R Z4464 u96 96),(R Z7774 u116 116),Z493⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5142 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u71 Z2016 71),Z5744,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z6978,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨Z686,(R (R Z4764 u76 76) u84 84),Z686,Z686⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5297 u48 48) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2244,Z5866,Z2244,Z2244⟩,⟨Z3430,Z7205,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7499 u116 116),(R u65 Z71 65)⟩,⟨Z928,(R Z4916 u84 84),Z928,Z928⟩,⟨Z1759,Z5504,Z1759,Z1759⟩,⟨Z2619,(R Z6809 u4 4),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z3841,(R Z7650 u116 116),(R u71 Z333 71)⟩,⟨Z1123,Z5045,Z1123,Z1123⟩,⟨Z1921,(R Z5642 u96 96),Z1921,Z1921⟩,⟨Z2836,Z6886,Z2836,Z2836⟩⟩,⟨⟨Z545,Z4616,(R Z7801 u116 116),Z545⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z5175 u48 48) u84 84) u112 112),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2068,Z5780,Z2068,Z2068⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7037,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4794 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5350 u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2276,(R Z6730 u4 4),Z2276,Z2276⟩,⟨Z3489,Z7253,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,Z7530,(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,Z4947,Z977,Z977⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨Z2671,(R Z6831 u4 4),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),(R Z4014 u76 76),Z7714,(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5075 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨Z2865,Z6902,Z2865,Z2865⟩⟩,⟨⟨Z621,Z4700,(R Z7849 u116 116),Z621⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2145,Z5808,Z2145,Z2145⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7075,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4824 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,(R (R Z5399 u48 48) u112 112),Z1574,Z1574⟩,⟨Z2336,(R Z6749 u4 4),Z2336,Z2336⟩,⟨Z3527,Z7289,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7413,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4865 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u48 48),(R Z6772 u4 4),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z294,Z3780,Z7592,Z294⟩,⟨Z1060,(R Z4986 u96 96),Z1060,Z1060⟩,⟨Z1849,(R Z5603 u96 96),Z1849,Z1849⟩,⟨Z2735,(R Z6855 u4 4),Z2735,Z2735⟩⟩,⟨⟨Z473,(R (R Z4342 u48 48) u112 112),Z7755,Z473⟩,⟨Z1201,(R (R Z5122 u84 84) u96 96),Z1201,Z1201⟩,⟨(R u7 Z1986 7),Z5706,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z6938,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z657,(R (R Z4752 u76 76) u84 84),Z657,Z657⟩,⟨Z1409,(R (R Z5261 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2204,(R (R Z5845 u48 48) u112 112),Z2204,Z2204⟩,⟨Z3388,Z7148,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7466 u116 116),(R u1 Z43 1)⟩,⟨Z909,(R Z4892 u76 76),Z909,Z909⟩,⟨Z1741,Z5472,Z1741,Z1741⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6794 u4 4),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3818,(R Z7616 u116 116),(R u71 Z320 71)⟩,⟨Z1104,Z5019,Z1104,Z1104⟩,⟨Z1895,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1895,Z1895⟩,⟨(R u126 Z2809 126),(R Z6874 u4 4),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z515,(R (R Z4488 u48 48) u112 112),(R Z7780 u116 116),Z515⟩,⟨(R u57 Z1248 57),(R Z5153 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),Z5759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u123 (R u121 Z3060 121) 123),Z6988,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨Z693,(R Z4768 u76 76),Z693,Z693⟩,⟨Z1464,Z5309,Z1464,Z1464⟩,⟨Z2251,(R Z6714 u4 4),Z2251,Z2251⟩,⟨Z3443,Z7220,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,Z7508,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4922,Z943,Z943⟩,⟨Z1763,(R Z5512 u96 96),Z1763,Z1763⟩,⟨(R Z2634 u59 59),(R Z6813 u4 4),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u7 Z338 7),Z3861,Z7688,(R u7 Z338 7)⟩,⟨Z1127,Z5054,Z1127,Z1127⟩,⟨Z1925,(R Z5647 u96 96),Z1925,Z1925⟩,⟨Z2849,Z6890,Z2849,Z2849⟩⟩,⟨⟨Z552,(R (R Z4655 u48 48) u112 112),Z7822,Z552⟩,⟨Z1346,(R Z5180 u84 84),Z1346,Z1346⟩,⟨(R Z2077 u112 112),Z5786,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u64 Z3221 64),Z7056,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4799 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z5369,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6735 u4 4),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3501,Z7260,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3732,Z7535,(R u71 (R u65 Z221 65) 71)⟩,⟨Z985,Z4951,Z985,Z985⟩,⟨Z1816,(R (R Z5570 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2675,(R Z6839 u4 4),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),(R Z4030 u76 76),(R Z7728 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5088 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1960,(R (R Z5680 u48 48) u112 112),Z1960,Z1960⟩,⟨Z2874,Z6913,Z2874,Z2874⟩⟩,⟨⟨Z629,Z4716,Z629,Z629⟩,⟨(R Z1388 u89 89),Z5220,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5814,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩,⟨⟨Z775,(R (R Z4829 u76 76) u96 96),Z775,Z775⟩,⟨Z1590,Z5404,Z1590,Z1590⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6753 u4 4),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3546,Z7297,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35453 ok35453)
