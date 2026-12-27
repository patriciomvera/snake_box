import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s12777 : Store4 := (node (node (node (node (node (lf 155659) (lf 855784546461073558) (lf 16577880243) (lf 8264825971336519286800)) (node (lf 5301739535) (lf 14698537163) (lf 2056383) (lf 1116988376643207214)) (node (lf 14429642887) (lf 9076798001593970114710) (lf 3162451) (lf 1564838)) (node (lf 15100813457) (lf 1990891) (lf 981891931620196380) (lf 14093533264))) (node (node (lf 1409392645) (lf 68723570860061) (lf 8121147447) (lf 8855301925681393827856)) (node (lf 720655664502898824) (lf 1071978770998050958) (lf 17249018081) (lf 131953073193006)) (node (lf 1269787) (lf 104576584825608357357961242) (lf 3178861) (lf 1004423676336767044)) (node (lf 129204361732267) (lf 134155989721284) (lf 878301994572759086) (lf 129204361732267))) (node (node (lf 11208417415) (lf 516155) (lf 141303956283625) (lf 11543969816)) (node (lf 12013756563) (lf 14832836819) (lf 3391773) (lf 119860592590926)) (node (lf 6936696433977169445004) (lf 14832853149) (lf 3383707) (lf 1099000919121363032)) (node (lf 1071961176664260750) (lf 136355549880550) (lf 13087801408) (lf 1071961176664260750))) (node (node (lf 13624500363) (lf 680003) (lf 2072701) (lf 8265006121918684200988)) (node (lf 1253525) (lf 14832672917) (lf 3522871) (lf 9298240000213807661152)) (node (lf 8191210140627507527822) (lf 106390194929471083827036192) (lf 1134996725959720976) (lf 1900710)) (node (lf 12550856883) (lf 16175194343) (lf 1080977173353726030) (lf 12550856883)))) (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 68727597867123) (lf 8855139796094808195088)) (node (lf 13892722831) (lf 13624713357) (lf 9445859000902036996286) (lf 12886310976)) (node (lf 10330573015638421454868) (lf 66526426882073) (lf 3490139) (lf 14966734898)) (node (lf 1466531) (lf 1990819) (lf 1135014318951071772) (lf 16375513168))) (node (node (lf 565253) (lf 139101174472891) (lf 16712130775) (lf 123154966773776)) (node (lf 87970662170760) (lf 53331750412305) (lf 17248821441) (lf 123157785346106)) (node (lf 10537361547) (lf 121510733373595) (lf 3178869) (lf 1099000917913403462)) (node (lf 8633913990596238000266) (lf 15638257863) (lf 981891932828155950) (lf 8633913990596238000266))) (node (node (lf 684626317392527492) (lf 1564859) (lf 1153058410315284696) (lf 117657945423896)) (node (lf 1220629) (lf 14832787653) (lf 3522847) (lf 123159664394326)) (node (lf 1319067) (lf 794719) (lf 878297594512916496) (lf 1360008)) (node (lf 385041) (lf 16040943819) (lf 14362894422) (lf 385041))) (node (node (lf 9731940491) (lf 1728707) (lf 1153060609606975708) (lf 131951865233436)) (node (lf 1677910035) (lf 990910679371776148) (lf 3522875) (lf 15570821256)) (node (lf 6509830173) (lf 1153045214564909216) (lf 13087473688) (lf 127557845696600)) (node (lf 102816619585683) (lf 16040911023) (lf 1008923977362178134) (lf 102816619585683)))) (node (node (node (lf 1204359) (lf 103916399648923) (lf 16712114419) (lf 1080958478233501712)) (node (lf 13892706439) (lf 13557596300) (lf 8658067521) (lf 15033794656)) (node (lf 88520954912905) (lf 136904298930391) (lf 3440993) (lf 14966997074)) (node (lf 1035927981531652258) (lf 7852630117) (lf 105564660326464) (lf 107759387934788))) (node (node (lf 13221601413) (lf 12953559197) (lf 16577781975) (lf 9150548910053085855760)) (node (lf 3422773267) (lf 1728595) (lf 3318163) (lf 8855446063959214129210)) (node (lf 12550627467) (lf 9224371956933029609626) (lf 3424633) (lf 122609640030288)) (node (lf 11611226252) (lf 16577781959) (lf 1135014320695902262) (lf 11611226252))) (node (node (lf 83572548509828) (lf 11806492703664705601568) (lf 8389615707) (lf 9298122867041077215256)) (node (lf 10268876947) (lf 14161584277) (lf 3309861) (lf 138553095848026)) (node (lf 1826977) (lf 1843423) (lf 13087408144) (lf 1114192)) (node (lf 7583686673) (lf 15772246187) (lf 16107044931) (lf 7583686673))) (node (node (lf 95118293082253) (lf 1876165) (lf 2105595) (lf 8855446047466539712540)) (node (lf 5838921751) (lf 1098999269854576788) (lf 3506497) (lf 1004423672578670604)) (node (lf 6510092321) (lf 1925349) (lf 1008913529116033048) (lf 115461338054716)) (node (lf 16443220117) (lf 140753663541480) (lf 1117012567442522202) (lf 16443220117)))) (node (node (node (lf 1597579) (lf 9224227823600260169882) (lf 2072821) (lf 102264245534736)) (node (lf 1140973581) (lf 44535523139655) (lf 8657838145) (lf 1117015864433901664)) (node (lf 972865490711134356) (lf 15101272217) (lf 3162467) (lf 1004411581708681284)) (node (lf 32438747488267) (lf 827461) (lf 119859855065178) (lf 32438747488267))) (node (node (lf 11208302727) (lf 12684992669) (lf 13872528070710259515480) (lf 9298239956233342550032)) (node (lf 12013707411) (lf 16309215443) (lf 3326229) (lf 138551351017536)) (node (lf 85837127663781805736280084) (lf 53332555816989) (lf 3375485) (lf 134155384815696)) (node (lf 96218744414351) (lf 136905372803301) (lf 1080971125435793466) (lf 96218744414351))) (node (node (lf 11476770955) (lf 140750441922720) (lf 16846315707) (lf 1008900885000749084)) (node (lf 10537345173) (lf 16443449541) (lf 3244337) (lf 138554572243056)) (node (lf 1237135) (lf 1843297) (lf 1008895936393117712) (lf 972868788909965332)) (node (lf 7583834129) (lf 1639378441600868452) (lf 963883583041880142) (lf 7583834129))) (node (node (lf 11610988677) (lf 1035941177349128326) (lf 2105535) (lf 864786797510000686)) (node (lf 14429659287) (lf 9076798002144061571270) (lf 3293509) (lf 14966489108)) (node (lf 10805780625) (lf 1925351) (lf 878304192388087836) (lf 120959433146436)) (node (lf 16376103060) (lf 17181843688) (lf 1135030264486920288) (lf 16376103060))))) (node (node (node (node (lf 9518817189505810874372) (lf 1107989974220161190) (lf 16846315699) (lf 9150269686876188377104)) (node (lf 9731956875) (lf 13893197963) (lf 2023663) (lf 1135002775152721966)) (node (lf 14429905047) (lf 1777753) (lf 3277139) (lf 122610043371608)) (node (lf 15101075617) (lf 1925315) (lf 1008913529384468508) (lf 14764703824))) (node (node (lf 106501) (lf 68723839311901) (lf 7986798647) (lf 9298023783451228373008)) (node (lf 720655664502898824) (lf 1071978770998018190) (lf 17249018049) (lf 105565599039546)) (node (lf 3959660571) (lf 104576584825608357357895706) (lf 3244397) (lf 122608700719172)) (node (lf 6862972516324592599178) (lf 1892455) (lf 11678277678) (lf 6862972516324592599178))) (node (node (lf 13356032135) (lf 516151) (lf 136905641238745) (lf 1008900884732313624)) (node (lf 14161240211) (lf 14564352197) (lf 3490077) (lf 123159127523406)) (node (lf 8117288054694580748428) (lf 1843421) (lf 3506559) (lf 122610311331932)) (node (lf 1071961176664227982) (lf 136355549880548) (lf 1008911880586788928) (lf 1071961176664227982))) (node (node (lf 1155085) (lf 1614019) (lf 68727329366109) (lf 8855301932278463594524)) (node (lf 1286293) (lf 16443482261) (lf 3359035) (lf 122606956118058)) (node (lf 2214830105) (lf 1013431976714764448) (lf 878287699444989976) (lf 103365233737788)) (node (lf 12282388627) (lf 16175194319) (lf 1117005970372755534) (lf 12282388627)))) (node (node (node (lf 1335429) (lf 94905178124558541550665770) (lf 13724936103172250681444) (lf 783720902826508304)) (node (lf 11745222795) (lf 14832722061) (lf 2105473) (lf 1080969475228827712)) (node (lf 1261056276323049494) (lf 66526963769369) (lf 3318163) (lf 1004418177570586674)) (node (lf 19596607492) (lf 1597603) (lf 95669054890030) (lf 15571026008))) (node (node (lf 9463472261) (lf 12685107373) (lf 16712130743) (lf 131951059927056)) (node (lf 87970662154376) (lf 62127843434513) (lf 9482761497348356702400) (lf 131953878499386)) (node (lf 14698127515) (lf 9224371956933029675210) (lf 3277173) (lf 1004423676739420234)) (node (lf 8633913991695749628042) (lf 15638257831) (lf 1116999921649516590) (lf 8633913991695749628042))) (node (node (lf 79174032212100) (lf 1564855) (lf 1121531563521933528) (lf 123155503644696)) (node (lf 15944596496389) (lf 16443482323) (lf 3178789) (lf 136353804124246)) (node (lf 1319063) (lf 778331) (lf 878301992559493136) (lf 118758396985432)) (node (lf 925743) (lf 16040943787) (lf 14631329882) (lf 925743))) (node (node (lf 95118293049483) (lf 178127595151426) (lf 1153060609606975676) (lf 138548935098396)) (node (lf 1677910023) (lf 1098999269854691476) (lf 3350935) (lf 14966390892)) (node (lf 4362346521) (lf 876645) (lf 927848735823216664) (lf 103366038880306)) (node (lf 8929061901273685835922) (lf 16040714415) (lf 1080981571400237142) (lf 8929061901273685835922)))) (node (node (node (lf 1335431) (lf 138001394393259) (lf 16712114405) (lf 7084333429808762830864)) (node (lf 13892968591) (lf 14765605004) (lf 8658034785) (lf 16107536496)) (node (lf 119307280490633) (lf 123709622509721) (lf 3490145) (lf 1900767)) (node (lf 1035923583015338118) (lf 893029) (lf 1409187) (lf 127557845057616))) (node (node (lf 882786900221427845) (lf 16980123837) (lf 16577650871) (lf 8855419019271705673744)) (node (lf 5570453523) (lf 12470512451469747699730) (lf 3293453) (lf 9298167921729048674362)) (node (lf 14698373275) (lf 9224371956382669815962) (lf 3449251) (lf 122610042732624)) (node (lf 103365704237196) (lf 16577781927) (lf 927848738104918074) (lf 103365704237196))) (node (node (lf 2885787659) (lf 106115624304800) (lf 8389615675) (lf 783720903631814684)) (node (lf 10268876947) (lf 14832836805) (lf 3326245) (lf 131956428636256)) (node (lf 1269911) (lf 1827035) (lf 927831143100301328) (lf 14496628824)) (node (lf 532497) (lf 1639371844329750628) (lf 16107724912) (lf 532497))) (node (node (lf 10537279629) (lf 1613957) (lf 2105591) (lf 9298167905236374257692)) (node (lf 10268893331) (lf 48934106587207) (lf 3522881) (lf 122604942622732)) (node (lf 10805813401) (lf 1990885) (lf 1080971123154092056) (lf 120958896275516)) (node (lf 16376103090) (lf 16175186152) (lf 1135026965952036954) (lf 16376103090)))) (node (node (node (lf 1597587) (lf 1548349) (lf 2007269) (lf 8855274904083629555728)) (node (lf 5435957261) (lf 61028331806791) (lf 17249050865) (lf 1135030262943416416)) (node (lf 972861642219094152) (lf 16711884953) (lf 3228003) (lf 1004413780731969604)) (node (lf 1342130966160039946) (lf 16443580645) (lf 131952939393136) (lf 1342130966160039946))) (node (node (lf 13355786375) (lf 16980091053) (lf 1693423836756623448) (lf 7084252369413516525592)) (node (lf 14161191059) (lf 16309248211) (lf 3375385) (lf 8855446067257749012544)) (node (lf 85837127663781805736280076) (lf 68725718605853) (lf 3391869) (lf 122609640243282)) (node (lf 131403384971431) (lf 1117024664621465828) (lf 1135014320964337722) (lf 131403384971431))) (node (node (lf 13624254603) (lf 1597507) (lf 16846250171) (lf 102265050841116)) (node (lf 10537345173) (lf 14564237461) (lf 3162419) (lf 8265123242996786741326)) (node (lf 1826967) (lf 53332555800657) (lf 1080953530431176720) (lf 107762072190996)) (node (lf 1369155863667130384) (lf 7584210991) (lf 1008919577168183374) (lf 1369155863667130384))) (node (node (lf 11611119757) (lf 1035945575395639430) (lf 2056439) (lf 11678351406)) (node (lf 12282159251) (lf 8191327264458147414166) (lf 3342661) (lf 122605479264276)) (node (lf 12953329817) (lf 1990887) (lf 13087506460) (lf 15570862148)) (node (lf 1499191) (lf 7852679251) (lf 1117024662070427760) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 1107989974220161174) (lf 16309182643) (lf 7084252365015470014480)) (node (lf 9731956871) (lf 8634058124478159274122) (lf 2023647) (lf 1008906383632629814)) (node (lf 1253401) (lf 66526963769431) (lf 3342675) (lf 1004423674591936554)) (node (lf 1368227) (lf 1925283) (lf 1080971123422527516) (lf 1900624))) (node (node (lf 172037) (lf 12953559227) (lf 16712130803) (lf 113259361976336)) (node (lf 79724123619464) (lf 8781650092016033906830) (lf 17248952545) (lf 8265006138411358617658)) (node (lf 6107144219) (lf 121510733439179) (lf 3260781) (lf 122608834707526)) (node (lf 8633913991695816810658) (lf 16040927463) (lf 13087653934) (lf 8633913991695816810658))) (node (node (lf 84122371432583) (lf 516143) (lf 141303956185305) (lf 8043618169236979400728)) (node (lf 14161436819) (lf 16443449555) (lf 3359007) (lf 131955220676686)) (node (lf 8117414157133615939732) (lf 2072797) (lf 734172510832263184) (lf 134155384815724)) (node (lf 8781505959233624260750) (lf 7315742795) (lf 1080969471201927232) (lf 8781505959233624260750))) (node (node (lf 1206973497100812292) (lf 1630403) (lf 114852675792889672658288700) (lf 119857237147676)) (node (lf 1220741) (lf 16443285653) (lf 3391803) (lf 1826952)) (node (lf 2214830097) (lf 9445746397716005191840) (lf 878301993096364056) (lf 972880884745830460)) (node (lf 16308953267) (lf 16175194287) (lf 1135020368882270286) (lf 16308953267)))) (node (node (node (lf 1597573) (lf 94905178124558541550665754) (lf 1675405039932162148) (lf 864785696119324688)) (node (lf 13892706443) (lf 14832672909) (lf 8658067577) (lf 1135012670757371968)) (node (lf 84122774184073) (lf 16711885015) (lf 3375457) (lf 14966882372)) (node (lf 100617059360903) (lf 8929278100447367282850) (lf 107214062059566) (lf 15571058780))) (node (node (lf 10000343173) (lf 139100906021037) (lf 16577880279) (lf 138548129792016)) (node (lf 3422724115) (lf 62128917192721) (lf 3260675) (lf 8265123232001670463546)) (node (lf 12550627475) (lf 8191345281055680184474) (lf 3309941) (lf 122609103372362)) (node (lf 103365704237196) (lf 16040911047) (lf 13087719478) (lf 103365704237196))) (node (node (lf 83572078723204) (lf 1564847) (lf 1153058410315186392) (lf 136349643374616)) (node (lf 1243006692703223812) (lf 14832787605) (lf 3227941) (lf 138552827412566)) (node (lf 1319055) (lf 778327) (lf 837759150552727568) (lf 15570616456)) (node (lf 4362461201) (lf 16846250187) (lf 15033983072) (lf 4362461201))) (node (node (lf 95117487743109) (lf 1459221259480481796) (lf 9445872513900345000124) (lf 8043708243428550230044)) (node (lf 3691192343) (lf 1098997070428668052) (lf 3375425) (lf 134155384979572)) (node (lf 6509830169) (lf 13060808272824844976194) (lf 963859940656201752) (lf 107764756545596)) (node (lf 16443220147) (lf 1974385) (lf 1135024766928781398) (lf 16443220147)))) (node (node (node (lf 1597575) (lf 9224227824150620029082) (lf 16712114405) (lf 95667175669776)) (node (lf 7600842263877932630150) (lf 14765555852) (lf 8658034753) (lf 16644407416)) (node (lf 119307817394313) (lf 136903762043033) (lf 3514795) (lf 1826924)) (node (lf 1035927981061849222) (lf 7852564549) (lf 1597612) (lf 127557845221464))) (node (node (lf 9597689991) (lf 106115557073053) (lf 9150697582724241866934) (lf 8855446040869469945872)) (node (lf 10134659219) (lf 12470512453668770955282) (lf 3277077) (lf 123158187999296)) (node (lf 1286173) (lf 1810525) (lf 3539321) (lf 122610311200848)) (node (lf 12617883788) (lf 15503777959) (lf 981891933633462330) (lf 12617883788))) (node (node (lf 9597722763) (lf 140750441922748) (lf 16980598971) (lf 11544002588)) (node (lf 10537312403) (lf 16443482329) (lf 3162411) (lf 136354475212896)) (node (lf 1269903) (lf 1827031) (lf 963877532305375248) (lf 1900680)) (node (lf 925761) (lf 1639378441600868458) (lf 16644595832) (lf 925761))) (node (node (lf 11611021453) (lf 1035945575865442498) (lf 2105583) (lf 819750801236213806)) (node (lf 10268893319) (lf 103367511432038939215052822) (lf 3547567) (lf 1099000914021089292)) (node (lf 10805813393) (lf 1876163) (lf 1135014318682636312) (lf 13153992772)) (node (lf 134153036513428) (lf 17181843694) (lf 1080987066810892384) (lf 134153036513428)))) (node (node (node (lf 7158066364012550996100) (lf 35738222026781) (lf 8121147495) (lf 105562780467216)) (node (lf 79724190736521) (lf 1071978770998051014) (lf 17249050817) (lf 105564793733166)) (node (lf 972865490711134344) (lf 1117015867454570648) (lf 3260771) (lf 122608700489796)) (node (lf 102816082665643) (lf 15638241477) (lf 136350985904248) (lf 102816082665643))) (node (node (lf 11208351879) (lf 9298023808194401632412) (lf 136905775554793) (lf 8264843990133075312664)) (node (lf 12013723795) (lf 14698569875) (lf 3424537) (lf 9298167925027583557696)) (node (lf 121508719730843) (lf 68725987057693) (lf 3416479) (lf 1099000918718709842)) (node (lf 855780147877691534) (lf 131957033582820) (lf 12886237248) (lf 855780147877691534))) (node (node (lf 11476885643) (lf 565315) (lf 16846119099) (lf 8264979100320919928860)) (node (lf 10268876933) (lf 16443449493) (lf 3277107) (lf 9298140915524447191126)) (node (lf 1564815) (lf 106390194929471084095537184) (lf 1080971122617221136) (lf 1359952)) (node (lf 1466419) (lf 7449927727) (lf 1008919579315667022) (lf 1466419))) (node (node (lf 6346382602072256233604) (lf 1663051) (lf 2056431) (lf 1008901985586118702)) (node (lf 14429642899) (lf 9076798002144061571222) (lf 3244363) (lf 122605479493652)) (node (lf 15100813465) (lf 1892547) (lf 927848736091652124) (lf 13154222148)) (node (lf 11437512784544503578646) (lf 7852679219) (lf 1135039060579942512) (lf 11437512784544503578646))))) (node (node (node (node (lf 1138821) (lf 1107989974220062870) (lf 2007157) (lf 85771570872336)) (node (lf 11745239183) (lf 14832722117) (lf 1958111) (lf 12483657786)) (node (lf 10330573015638421454868) (lf 53332287348761) (lf 3359063) (lf 1099000916034355242)) (node (lf 1400995) (lf 1990851) (lf 1116999920441557020) (lf 884816))) (node (node (lf 4630683653) (lf 106115557187757) (lf 16712130791) (lf 119856431841296)) (node (lf 87970662170764) (lf 62128917192783) (lf 17248952513) (lf 8855301948771138011194)) (node (lf 10537361555) (lf 138003542139083) (lf 3285391) (lf 1004423676470984774)) (node (lf 8633859947400709554314) (lf 16577798375) (lf 963877534318641198) (lf 8633859947400709554314))) (node (node (lf 84122371432581) (lf 1581247) (lf 1153058410315284712) (lf 8265006119719660945432)) (node (lf 7748434236364146507923) (lf 14564352149) (lf 3490079) (lf 119861129461846)) (node (lf 86441664369572614215221262) (lf 1810589) (lf 94568939913232) (lf 9396355084)) (node (lf 532527) (lf 7315742763) (lf 13826023502) (lf 532527))) (node (node (lf 95117487743115) (lf 1663171) (lf 114852675792889672121417788) (lf 123155772080156)) (node (lf 1237015) (lf 1098999269854691524) (lf 3506491) (lf 122609103601738)) (node (lf 4362346525) (lf 1153045214564941984) (lf 878304192119652376) (lf 990910676418134104)) (node (lf 12550824083) (lf 16040943791) (lf 981902379597906006) (lf 12550824083)))) (node (node (node (lf 1138823) (lf 94905178124558541550600218) (lf 1675407238955417700) (lf 11543904272)) (node (lf 11745222791) (lf 14765605060) (lf 8658067553) (lf 14362706006)) (node (lf 119307280507017) (lf 14564384921) (lf 3408225) (lf 14966898758)) (node (lf 819750800901554310) (lf 1876069) (lf 107214598930486) (lf 1900652))) (node (node (lf 13221568645) (lf 12953559213) (lf 16577880247) (lf 8265105194513416765456)) (node (lf 5570207763) (lf 1513271052884099088) (lf 3285391) (lf 9150566947541339553850)) (node (lf 14698111123) (lf 9224371956933029675162) (lf 3252619) (lf 1099000918181838922)) (node (lf 12617883818) (lf 16040911015) (lf 981891933365026870) (lf 12617883818))) (node (node (lf 83572548509830) (lf 1581121) (lf 1153058410180968664) (lf 138548666662936)) (node (lf 1243008891726479364) (lf 16443400389) (lf 3260709) (lf 123159932829786)) (node (lf 1564833) (lf 778319) (lf 864780748316999696) (lf 13154451524)) (node (lf 7583834159) (lf 16846250155) (lf 16107462768) (lf 7583834159))) (node (node (lf 9731940485) (lf 1459221259480481796) (lf 115457138689183988937637950) (lf 9298122869240100470812)) (node (lf 5838675991) (lf 1098999269451923604) (lf 3408193) (lf 122604942393356)) (node (lf 6509830161) (lf 1892581) (lf 963877532842246168) (lf 111063291478076)) (node (lf 16443138197) (lf 7584194641) (lf 1008926176385433690) (lf 16443138197)))) (node (node (node (lf 1204363) (lf 9224227824150619963546) (lf 2040053) (lf 7084387473004291375120)) (node (lf 1187857) (lf 1695823) (lf 8657969249) (lf 1080977171810222158)) (node (lf 720660063086346376) (lf 16711950553) (lf 3539297) (lf 16376389748)) (node (lf 1400875) (lf 958565) (lf 117660831809622) (lf 1400875))) (node (node (lf 10134560903) (lf 139101174472877) (lf 2039929) (lf 9150593946049359642640)) (node (lf 10403094675) (lf 14698602707) (lf 3293461) (lf 131954281152576)) (node (lf 51129237020685) (lf 68725987057755) (lf 3187075) (lf 14966161488)) (node (lf 1433647) (lf 136905372803303) (lf 1008913531397734458) (lf 1433647))) (node (node (lf 10403029131) (lf 1153027620231151776) (lf 16846315739) (lf 981879287236476956)) (node (lf 1220755) (lf 14832836757) (lf 3326251) (lf 138553498501216)) (node (lf 1826971) (lf 1827023) (lf 981891930814890000) (lf 107761535320076)) (node (lf 925713) (lf 1639378441399517284) (lf 16913031292) (lf 925713))) (node (node (lf 95118293049477) (lf 963883583311200390) (lf 2105567) (lf 837765199745728558)) (node (lf 12282175639) (lf 119311441748167) (lf 3260741) (lf 122606687780884)) (node (lf 12953329821) (lf 1876131) (lf 878301993364799516) (lf 118760409858116)) (node (lf 16376021140) (lf 140753663541480) (lf 1080987068958376032) (lf 16376021140)))) (node (node (node (lf 1089541) (lf 68723839311931) (lf 8121147479) (lf 8265006115321614434320)) (node (lf 88520417976457) (lf 999912930287337614) (lf 17249018097) (lf 113261375242286)) (node (lf 972865490711117960) (lf 51133398278219) (lf 3342691) (lf 1004421477313478724)) (node (lf 96218878664843) (lf 16443547845) (lf 136352529481848) (lf 96218878664843))) (node (node (lf 13355835527) (lf 532543) (lf 136905775456473) (lf 783720903363379224)) (node (lf 14161207443) (lf 8929206034056095482002) (lf 3375389) (lf 9298239982621621616704)) (node (lf 121508719763613) (lf 1810651) (lf 3359103) (lf 122610042896472)) (node (lf 1071961176664260774) (lf 136355080093924) (lf 12885450816) (lf 1071961176664260774))) (node (node (lf 13624369291) (lf 614467) (lf 9298289549712696230074) (lf 105563585773596)) (node (lf 10268876933) (lf 16443482309) (lf 3359031) (lf 9298167937122211463254)) (node (lf 1826959) (lf 106390194929471084095471648) (lf 1116999919636250640) (lf 14496874584)) (node (lf 1378164161762451474) (lf 16175194347) (lf 1080977171206242382) (lf 1378164161762451474))) (node (node (lf 3154255887) (lf 12175328519691862294538) (lf 2056415) (lf 1080959579624177710)) (node (lf 12282159239) (lf 9076798002144061472918) (lf 3293521) (lf 1099000914557960212)) (node (lf 12953329809) (lf 1892515) (lf 963877533110681628) (lf 13556645962)) (node (lf 1396180759832092694) (lf 7718199347) (lf 7895891089861657165840) (lf 1396180759832092694))))))
set_option maxRecDepth 524288 in
private def p12777 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90427184ad041a039c0ee8204866305541984503876a010c13d40e9844e03a226ec0930a811356297835c8847055405441df8106029a075c42304dd03a6281819d04ae05240a684d4800703ac07481df09ba000a263c123098d04a609381290039131e11084c68f7f05fc3df442d885a1222200c401091105de0bb84a704ad1f36278851306c114860ce87f902aa1f320cdc22103350ace19e848f0565140e0ce847108ea085c0aa87f889ab1fe423e821689a7048c263c453041d11061aa850287cf06f40e183e70351108e26984fa87bb056408b43d38f3a081a036c45d0665019e03680670039066e229812304820cf424781690692143428784e309821474107820d027204ec23384650882014c1e383fd015a0f4c29084d50156131c0cd81df08460f7428c47fd82f202823fdc0f704091fe60ce87a48fef06ac0d847f5810e1f223f9c0f7040d1fc601c81928f670eac0c940a382aa028a1ebc3930f4e1ecc1eb428185020a823f2c075014d1f5e04387a48fab021c2a147b18f6a0aca3cbc39b077d09ae24c826a8c2701d414a436783020d9a2a1c3e50f4915061f587a48a7f0eac3e0453d873a0ea41df453b895e13da29bc159023914be28e850e84b3091c12c452b895a1432293c17b08ad14561f182a2819f1144067450b891e142619e835c89eb0f940df44e989d2145a220c4650722119a1f4c349088107060c281c081ff092c07f435f849a0fa21a5c3910f6108fe11f86128647129c1fa40cf86960c8a013c027019d0ace1a4835e83ff090c0ff420b8482082a135c23f0f2d094611f825084bb0974135426184c20aca262c4f5098913ce27a84f289d313d427444e189ea13820a3c515028d130e28a84c289d7145428444d389d6134a27fc50b09fd12ce28584b28a3b14f429d44e58a7a139228cc5410a3112b62a084ac8a0f150428344e38a82138a26fc54109bd146e293852a89fb14bc27e44d98a5e1362263c537098d140629b850088df150c23745198a7e11ba1b6c51d06d9132628d836c898f14641b64147898e051a262c4c9028d12b62628146800712b4001420d84820832107c241041d0c861a5832085eb0d3417a427f84be09fa15ac26105690d761a4835c8f8b05c43f24259830609623e0c1850fa9136e1aa87c482df05bc26d47bd82fe1f02202c4050f791e9e1c987a685770d4c15d4051849a01420dfc24d037d071612681c4854b0d5c15241a3830e068a0d3c187034d06960c381a486570d4c195428584ce0a1214fc357053d0a761ab829c85470d5c15142038496080a103c24b040d082612582088433092410c4195830a06520c8c185032106a60c381a8857f09a415f418f830a063a13dc26504f50c061aa830085ff0d5417f42fd86aa0bf2100c24b04010816125820483d706240f541ab830e06aa13cc26504f109d6132827484ef099413b42f986aa0be217dc35505f50956123825484a7091c129436586a20d923ccc3e30f310cce1a98332865f0d4c197432d86a60cb2198c35306610d8e1a8836286cf0d441b347cb830e1f2a1c5c38b0fad12d61aa84b48f53092c3d447ef815200f40c945338212144425ec533097907060c78195075e07023f6c3e507e114b60bc80a889f3103413784f90a5912de25b852c8fd7023c045801c8fd30df400a81928fcf092c21580f704091f961a4849906b91f8e126808700a11f860bc811686c30d241b047df87560efa3eec3e107be0e323edc24b01ee08023ecc5110a6314cc29847d786fa00540ca42158492085228fc14902a6045a26bc3c700a60db40cd851f09d6135a3eac03903291f4e0b9811681ff081c07b80ff00991f4613283a904f11f3e0c283ab0321085e12482168f9b092422a82168f970f4403081a88f9305d403880a6838709340e147c7848e05dc12943e9837e0fa41f3838c8dab0c2418386d484b312a412c474781361d1a3e2c0f905f913e628584f887f30fe406644b78a1612da25cc4eb0971117e1bc837b08bd1e6e1da879a8f8712a40c182568f83021c05347bf893a095a309c49104a1136e1a48497055a0d7a055c53709b50296055814d0149047e0e581d50c25046e08d814b023d1ef606282be83fb090c0fe47bb8a1e130629e84c08f7305fc04380a8832706140c9479b830a1e6a3dbc2470946096222bc24704b10c8e092832285430d5c04982a08577115c15d832e8f6b13c4289c5150a2512c6124845b07be1222067c0ad019d113e1f283f484db0e3c3c5839d0eee00a40c5878b09a212c427c839d0eee0974014826c8897113c239844a8f67148c266426d871e09b23d8c46307ad09be12e826e8f5f0f1c1e947ad82f604623d5c1730231148e29785228f5310cc08182048f4f008c0c544cf815e033a25ac43302060bf2220c169028e0d7426285410a190fe6267852709690fce21e844109110f661f183f480a30f940e1404f80a20014027436986a20da21eac43f088a12221b5c3d906d60f5205bc3f308ea0fe205ac0b7016a0582150c3eb05411e9612681c08f470d5c1f582a48f430ff40ef479f86ae0a8226ac53709a9140e07c8160895f12bc28144dd895e13720dec24d037903f607e810100391e7607f80fb003903d607a80f30039095e12382568f37010c0ca479986a60a04150453989c6150429c478f87de1e3a3cbc17104a1) (ReplayFast.packedGroup 6 0x8ac10b482f845e09523cac22b10a110ee11184210875073606481f8823f047c41781cc823f047c31542bf867e0afc17644d3820a134a0e6c6a1039a1ada3c9c16708751af613382630521135619e84d48d4b08e40da46618cc21a9411086bc892b022414f443b892a10ea325c79307de1e5231dc17102d205b431d464983020da2050c8090c8d01c60ba807101410eb61d682748c8f192432540fd90ae03f2054c14b0151058e32381630cc1219e0c381b090b717542e683050b91015e03a80a480ab015c02a8160807f00fc13c47bb8796069a211c149084514e60a5885a88cf14e423347b9867a1eec3dc485f8b2a164c1c644db89b611d440a885e89b7136c430c8610cf521961d283bc90c7038408d48618392183a42fc4db0fdd217620c847d08ea212a054c159015103560398347014a029c2c880d5028600b440c485b82b2029a101c1850312080a236c47d08ea0d1423643bb874a0eea2cbc41708910ae618782b88b1f09a4132859707fe163a42cc38d01f209a4132830090af09a413282f88b3f0c1c3474233846609522cec59d0b3e0e320f2c1e504092116015804c89b70f943498845042a136a42ac187030a210a07ec0fd05fd136e1f2885485730ae426d485589be1a4a346c683038e1a32105c4530415135626a8466856f0adc18e47f185860c0232cc2230cb11fbe3448679838e19ea15bc2b707fd18363f887ee8c1719e430681c70c1519e60e981c90cf1214e0f087a882ef08c40bb47bb8f760d72428c1eb03ed111e2418475088d1ec619e82230f6907f607681fc893312643d8826a85eb107c17a484f909e1a4a3cec06f0f39213615b831c908f040c103423f82ce088c11f47c5908a1a4a33fc181014d18463e28611039219fa345c8470d161842420c279011e06f23c7c493008621023c2c31d05820c02279c78f0f09010602081948927010c0c941ff892a05ac0ff443b84a213cc21d4361892605b418583608c7f072c31f47cd82e21f3226fc1d70c1d07fe0ff84df04a1106e20d827107411f16426860e8f6b1f143da826a8f9b12643e6826a909f1a240e7867a909b074433d484b868a11a2424c0e103f11f4601d87d0908f075c0ea860c908b07543444843810e06f2420c3eb0ad91a2e0e9868a907f072c34943f980460fe23ffc81f0ffd14ae0b6852a88170e4420547b982d21ee241ec1c90a8d20ee18d8824841b088410642b382d20aca28ac0890a2916460a48155014d0f9e0e3859083470f9c0d14809886620220fec42103f91b0602c80550f49189e367862705521b0241cc285051d20de0a9814b028515be1e482848adb0eb413c44a98ada15bc1c64439860a10e20c1c18309520d9241ac0590351149e25185268fcb05fc3f2444b882e112a419c48708ee0fd2418c169027112de0b4813a8873124c21c4025804a12da383c72f0c9a1c1a385c35106a61b3c332833d0da11c060578700815b02bc056870a905b009406644f9805213e2267c059034d102e231840a81770d541a980ba81670c7c05944b787f612dc267466d86a60d5c14c831f0cd91f660b6849306ba1f6421d453381de05b4183848f0a660d72365c35506ae14d2326c35306ae18c603083d1050910161aa8353080912de25b840e8c5f10dc1a8835506161b2a29dc039009902ee05d82be880b09a42024535807609da051c1490145134e3178630835706c40da822b0355115622a846a8923134c24883c304a10fe61fc87a687ff10cc326426f8a7609ba059c0b307fe0ad2279c4f30a69149628d85248e030c7c15a434b878e0d2a374c701104620b4374482f83a2076434e482d84961c0412687ce905702e40f54829805a044c024482780b206aa31bc3d100c206aa317c309061618ba318c6310c060c1c31b40eb873200a4075427b807609ea075c0eb0315209607081189047092c12688218072063a28cc24108a6146226fc4df09d91b1636286c390421b0c155862890430ab415386248d8b18ac36282a90da5207e0c38185037d100e25385268803100c200446788a6119a3ffc01d0fd61ffa1b3c4a506cd20760c084a506d105ee0bd825288bb04cc22e832e8a5f123c297481b8942112240cc083010a0072408c047008a0072106c12308a608323dec17f0f6d08560bf8087042a20423dcc33d027513860bf82528717138428b421582fe021c3de8059071606ec0c382151016115c1298473044a08bc0d4838300de1b563ce801d03c608121c5c1c308ea095c112822f07cd08563de8059030e021c0bf86d504ae11c423a81c307161ee401580390f8200741bc8819035204b40f38214903301d43de46d58f7a01640438225045e0f9c0d483790f821ee20ffc0ed084207fa325c64b0d971b543644657866e0cf432b464d82060c02085c16d0215192632686cb06161922326c305060e193221cc41f0871030e11887c6817f030c05f8160902f0adc17c481582fe115a409c007001e0132408c7a5101f11d422b480d82fe129c22b47bf84661efa272c3eb01260a8a1e1c4e509dd0f061e0836f0785202e047818d0385037e06980df003914ae1a4830701de14ac1b0480187d62002093c3cf0351035609380d50285202608182fe900f03e417f452f86ba14bc23248058fd6070a401c26904ce0cb2400c09303850a8615087cb09b91ffe0cf87a48a83)) (q (ReplayFast.packedGroup 6 0x1e6c3cb826b10f2207c0fd8897052e1fe444783ed036e00ec13283350136025c1d7873510e602dc3e483f506460134422827d0a7a1f7c0b1848b003e06d41c7821b0f32082c0c584cb099a02ac26c81db04a213c427684ef0a2613ac271851d0162196c06786450d5e033c24686ac8417062c07584d1099a13fc291836b055e1e42058c4530416083c23280b10f41026e02d81d504f2223c01d804f0096007c015802d005e02dc3ef838f020a062c075875709a2026c3ad877d096622841fc427980b60754135803b10020e843f1827902b2013c1d88281061e0bf2140c1d500b609ac3f1803b074205340ac804f009600b417b811884f7074c35a423f878608fa135c503100214d20eac1d505720f041d4827b00b61f44400853f1156024c26e866106ee09ac1b88853035109ae01d8265000e204c1d7888283ab016c15c87d109ba200429f83a904f60f043d481e3113e077442981b50d4a21bc10d822f04d6013c18a886910360ac426e819703aa18e431a84dd032e0c440e986090c360cf42298123098e139c2758281064218ca188c6210b8a1a9c331819b096d07560ea81d70c46185c30284410c3d09ae15c866100b61f4426e88010a7e0ea413d83c10f52078c44f81b5045e086c43786a510a6065c1bb8093115600ec13283af062209ac0ea86b50d72197c22086a284d7124433486d90d561adc26383c304d512460b186bb0dc21ac424886708883119c1dac3ef09d10ebe1268179008e110402e86bf0ff50e86400856d03850ae615c803b009a00bc075877a85731d84281830f05710b2e305862b03a61ada15cc7610a061e6c081879700b6225c26e83af114a1b2c01d826505fa0b2c02582b9005a1eb2165c24d02f2011c0b080bf00ba222215cc7610a061e6c081879705fa016c44b84dd076a061401d804b0d1600ac01781a105720e8416582948c1707540eb861c8a13072c30a405b80b6013c28486110806182a284c03b00b6012c015850900b600ec025802b005e06c4453c63705211e5e1d8843304f5016e02d84930ec1016e45386cb007609941e083a90fa2224c43c827b077e0224439837707360fd423c84a70f2e211404f805b088202d406081f68f2f02240538179009a1e5c3f748ab876210a413d48a7914e22a63de8876914f127c1fa887987c621e23cbc5090f2d228e18580ed02151afe060801c8c7318e40e986be8c6b18d40e986ba88cf123c19e84668f8f00ac14a40c5818a12d23bac14d08ea1e9224ec34305d111362418475089908d611a87c688ab127422a409b8eea026c3ab489f830e00ec132802b113d0826215820882f708bc0bd42bf857e0bc244ec1b500b206ba439c089114521a607c8429062a0bf2250c0690a710c4625083110c9105f618c817c8fef03dc02047cf89b60fc23d7c3b9084d1e9e21587f28277048c110813a8f2f001c01587f68c4707540eb8622885b0d54216474386f60dcc1df44b7867a0acc09184b7041907ae20081ea8e6b12941fa42bd810e21ca097c12f057a0cb2108c21103d51cae12180ed09891c9e25382548e430aa41594237846e22721fbc8690f9e0fda0e2c18703891c1640484930f1d1bc63ee83f08d87127c1fa439388861e5a14fc15f06a205441ab80a70d89019605383f50d89008e3898833004603ac39082890e560d441ab873500a61c9c14c87430d8a01d41f7869680a70d541ab829e80470a4c37880230c9a1c143a1873507261e9c029835106ae134426684b30a4601943d780970d850ad61fd82b4914b124c049889688270cf40b4852e8823052c22b4363882610441c6433183e2046214fc3a904e9016e015805a853b0d0c0c0c18106c504ce14e829f08fa0cc2036c13300d9228e1f1879e8547022415148a18002019202dc05b0039227e02c801c913b127412a427f878a09fa24cc1710931226e125842b0911225e021889682fb05f41b1489987720edc1c64897876a09e244ac43105fd049e109812691270de41b883be8117003c045819500a122461d58194911f127c227488d84461e72213c427084a0e3240dc0f702fa10ac3f3811903de206a17ac0ef06120bd2445c42905fd0eb628181c307d60eb2444c81f003a1fac01c81c2838b06140e2488784ce098c14745938b26165400e403f86f600fa442c04b006a00ec15148838076012a423c47d08e20fd23e1c49f07ed19861d483bc8cbb08bc3e1442f8cba1982012c397004908ce24e823283cb10bc0f2478f8866211a249c3b50925000e0768002875f0ebc3c748258a722092440c0090022013243fc03b009921f61d2839d077921ee0058013009921e601d856c90ef21dc35081c70d6d21de0e581d50d39064e01c819290d30ebc0c8484b833a21a2418c187035d1f8607a87e083270ebc0c947f187f6103a343c419109505ae343868882c705ac0b146878caa0874343463b8fe20c720b1c63b02c51e76092833910611ace17f86468ce701a43ce463d8d220c2c320416b8c7605ac0b3863c8cbb19cc10f82230cb919ce359821d0ce521d603a829090e701d433f44e9856613a4263487180ea06d242cc30310d51e563ca81f885730ae442c44c38336131c091833d056612de273809b098612da437c23b036921b60c381ac8a8315042864509845606d2246c48d06161422233c467098d21ae07e864690d3) (q (ReplayFast.packedGroup 6 0xc065802906b202043e6821b10e10206031813b0b99018e0a380630ba61544001849f002a0df40ca87e3102a17040e385a480c7174c040806300e3074c2a840638102038c0018015001a013407680990fd2030c04380290036005400c800d0b261734038857b0f62018c2eb40ed801a005402680a88103000c2e084a301021fa4208809881c700a40b2831b0005032e3de85c08167127c3f6409b8b82000c251882f0b290266215820680ff21741fa40038006018e1318267068a0a3a001c26304d2000c070806306321272031c5d70b9a02642ea800302e6018c0b882a50b81018e001807f0b92018c001848f01c200a413182690b960cdc1ae85110a6210e420381ac813315ec2e6837d06ea0efc01487b101021fa43b0407f861e02ca031c3410255000e00185cd0686221a001c5690bae038c0a5806301de02042e08029067a123c0b4835d0a1a138c09a834904b6041c2f885a9048a03b406480cb013606cc2da8221041a131c091809907fa06642cc8003045e12b4270807f0aad026e11281090b5e026c0ee81f4821308940f081f481db00a419e848f02d20d7428884bd04ca09a4084853301da05ba083c029067a123c0b4835d0a1e1304131826704d20cfc177880306560324090814908e205dc09c40ef80521ec2031c0ef0436123c0148169024a1ee403186bc81df0734014833d091e05a41ae850f09820e1c1ba838306fa22343ce80810b82086c07785ab0b3a13842af81d1012e17ea077c029067a123c0b4835d0a2212f407785ad01da0422077c48f067a0494014816906ba143c260888d01021e7422885c10436042c0998511097a099413481fb07fe025c0b680ef020d05b62f581d1031504ce014816906ba145c1a4858d048a01fc1f4872b01de163a085c10b09c21c9c2ae410b8052123c1ae85130692099413484e10a9209141ed82f681c7052c131826901c607542b140e38296098c13480e303aa161a071c16d0bae123c0a58359069200a4131826504ce09a408584bb097a141c288836106ba0cd417780e30306076c0368803065604cc2bc815308f615f428c830105360bd42bf410b8296098c132826903de0ffc0ea80290afe03bc08541ef82da098c13481ef05de228c1a3857683df00a406480e3021203b42bb41d581c606b61a382ee829700a40a588868317099413485a107fe169a0c1c26504d2107c210826a82ef086c12b416f8bce0ffc2d7414b85aa059204cc029082614bc0b685628053098c132826704d20c0c0bb802910ae0bec239847b02960d9419582e702de106404c80eb0ef105be134830302ee098c1574029805209a4181817702dd00a60bb8303056205dc181818b035a17a40c185c104c6099c134857f05ce0ba420c81f103de17b4111876d0ede1dac3b980290ee106b60bb8303052e15a418485d4831707542e44177831617240bb81d5035905de0c5834310b60c0c0bb41d5860e15a20d9c45308a216d20d6c3430b9904ee1328267054e0ab409d418b860602cc0c583430ad2173418585d482ef098c134841702ed05ee20b88488167099413481d4805300a41cc826f016505de07082ec82df098c07082e882cb03ac131877682c7123c3dc414783a6072404085a48277171c24a855081e311ec238844881cf11ec23540c387ca1cd204cc1db041e1622040c081042a1702040c5c1010202640bb857a8133154406181d70b0902062e088870aa20cd4119859501ce0264074816304ca09a432e80f10bca16ec2d885f90102090409183ff012e0aa42f685fd092e14aa078c16301e2025c0eb85e081e303c432e822f0276025c13e413b82ca0aa415984e90a1e065c26081b300c604ea078c0e9012e0a0204cc0e70b2a03a42a88165066a058c1338269048603b4117865d01e202642d985b7069e020415482b30a1a12b409081250b6a0ccc238882e813303b41218165066a058c0918221028e1774247816f07d202643dc416f86160c1c2f182b90bb1051e09180ed048605941a78081095a051c25f84e70276131c0318197035903c611781650bca16ec2fc834f0102048c395851702de1c9c2fe40e78b2a15440b180e7010205ec2b540e782c603c42ca80e90aa2059419a80e702f615d42b2856708a60884091822f0cba025c12a85710ae611cc2a0816e81cf058c07880e901ce048c0bd856681e309941348349069a0d3c2ee856b0bb20c4c0ea40e782c6039c28b817b0ad615d432e87210ae1039e1218165098a039c078838706ea0e0c1be826504d205ec254830108e620ba119c2330b810bde2378421083e152c1ff855485730c340c542b184c609a4157c0e305d10a961188252841f083c2fc429784c609a420b82e68503075c2dc427d83ae17da13cc4a3105d09ae2bb83ff0afd09461108466841f0ce42f9420b829a150a0fec19b0565076e0ed833b067a17ba0edc583066e16020eac0f905f5062e214885682c70fac132826701260a92095c12b1005033e04987a2816310ac102814b0f6d02ae1b7837b076e1bc204dc16d091a0e2c0fe4097845e1c9a02dc79b1001007e13c889700b61e6c00f82a110a609aa01dc60f03a61a2200fc01f00b6075413c88a50f36223c01d80b70a7a025c3e3804a812f21e405b826b111e14f42a18797103e00ec13283af108a0a5200fc05b03aa09e44528543032e) (ReplayFast.packedGroup 6 0x5141bf804d02f2019c1e081511075056e34a868f060a1a420abc33d066e1992098c131025a0072033c019005e05141bf804d01c206ec1d383ab074a0dec1bc817901fe054408c82d3058620340bc83f508e211e424d815700ea019c2c88293002e0cbc142415783ee07e4081823d015e079c0aa4151894203d20a2c02f009a0e7406a83bd0636127c0a284830b2d051606a839d02871b0c1de4137873a050c017813682870f8c43240fb912a222c06a40c781f6031a077c14d07b9037612580f7015d034606880dd01dd04e60bc8087015d04de151888481ab0e741df40b188a6088420940ab848e02c406d80d5015504d60608164804300841ea412b804207aa02ac02100a9036e010889a81ab008420040bf804202fa066c021096102d601080b48177008424440af80420582056c17501a901960b988370231014e0c18448804b00841e58138804303ac010402380721eca010c48708ee0fd4012802300ca0084146829e8043019405780530e721cdc3998391004202b439840af81b60192010c05300ca1ce41fd802500460a3437786e50d961c9417982e10df602bc01080bb04c10196243847707ea1c7439183ef0e3a0d5c37286cb0e32019438d83510d8a0a6443a869680cb033438e848702be11dc1a8815106ae0192082c37b06e60ef2029c41706aa0d440298647004a008c17182d502b6054408c40db804a0b4c01140cd804a0a2c01140bb815e0fec2828501097214a40ec80cc815b0094164802280a7009401182d505be1c7a013c6010bfe0c1430140258e26009437581350176009c16c871700a604dc09a83fb01760d44013835502a2056c16d8025022e0c7421b86e70c9a04ac3714053804a02ec01382d903b90096029870f01b604d40568025020904d605d802705861c4206dc0bb004e09cc138813505b2036a09ac0390fbe0c6c0264025826e02ec01382d908ee11fc19a8469004a1cbc3838289078e0f5c37a4025826a009209bc0bb004e0b6423b847f066a11a41a9831f0da1041605680bb004e0b6c16c87450dfa0fec1cb80250fe204dc29486f30a020a24380872c815b02b408284630e290416013828901760b64029835106a60d5c39487390e5e0c7c14c86270db601cc19e866c815b1184013833502ae02ec16d81510285009e38680270dca02ec16e8717058e1c441fd835106aa044c18e843703a1009e19a80ad05de101438686f90e2e1c241ca8026815b1c340a2839904ba13ec25c80bb08860b141a88355063a041437c882d03da02b20a2c419066a05440ab814503a902ee41980bb02be121c0e1847702a2115c43b40bb817611dc24285970fbd02ee1cd833506e60e7405d41dd8dda118c3754143828607520edc3ab077904d609a81d4804f097427b851b09f612e41fe8027081e04d423081d586a20d4c014870b06720cdc335400184fe000415a40db88ee11fc19a846906a20d540ea86fd05a20b6c39d873f05e6076c06d41d583aa0b6c37b41d588ee11fc19a846906a20d540ea86ff0e820b4406d873d05e6076e0ed83370d91076e1aa83530d8d0756231870301b70d441aa835303b61b7436f833906b6075433780db0ca1076e1a883530dae1b441ad83070672193c33580db81b61bea0ecc62f0819075618386cc83a30e5427c41cf801e012a05dc2f101760b9a0e6c18b0891071610f87b4813701240e4809a824b105c0fb409b8092026c0e38124837705d403983470252050a030c06107a2069a0a0c1730a3e0502048c091003906ce1bf8377077d01b622e828b00d902ae1e7813a8007000c05541ad800620120ccc0030f5d062e00183628313000c4444129800604a20c1c003084d05de00183d282e3000c44c416f80061f820b6c0030ce5035600180d482cb000c408416380061ffa0aac0031031052e00186d481bf000c06f414980061f720a3c00306bd03d600180f4803b000c00e413b80060e3209cc00307e60f3c1b14133837606c426d412b869614942054125813208bc2a74121868605f2085c189030a0822076c16901d904260b48162820f08b4290410381820842077c003036e01243f540ed891e135204cc8310131038e2de81c70091032e1f38048813720f4024407b831206143ed40498b46012403d88550196026c15480ed0ab501ee02485a301de06240c2818710aa207c0de847508fa05540a6821908ae151c2a7807b01c608ec2b0810304721512081c33d0931038e0c2876280f7086c03d80e281df168c07785bd103e061c0c281bd029a203a077c5a303b203b42e7409b813606140c384f50bbd012602485a301da17d40c2818710aa207c0de855908ea05340ec84570b8503b60c2818709e9032e02485a3013603b4065855881db01242d1809b055a0aac2ed40e38a9e153410e854481970a9c2a9409b81260fac0e2409987120ddc1c2837f10bd01262d18855103e06140c384f5037a053423a836900260ddc0c2800b062e0c641dd80490e9901ee03d886c81030624038c0e103ed019e001817900e20114408806703bd01c600180a50a5a02140334063861a222a014c6d70cce0cec367401b8a061e5c3f94019805e012a00ac00308b2116c44c400d820610cc3c28808800700a400c801b002a00342c980030b9a026c03181cf057a1692014c0710135000e2ca8003005209e42e0402980e2)))) (q (q (ReplayFast.packedGroup 6 0x21d4142833f0c2503b618186b28183030405740db81b601d402e40db81da036a0b3c05d03421f52076c05d01da06d20abc3b7093e06640e640ed816e03b40a1c0010302127c1ec40ed80ba06c405b853f0fc603b2090c6d70cce1ad411f8667098e1aa2076c22b114d036e02b805c815b136c39a407f912e0ea43c7827480df048405d4003893e000a033c22101d90176033805d00fe01bc1d587f70dd205e4211818a80ff1d5402ec067008e01140bc806f00fe02dc011889311221f54043805d01b901fe03781bb1046019c0238045093e1f0c1db802311221fdc3ea813901b60f3c02e406f901a1f8c3f7406780fe136c0b380ad016e05b405280a900d201bc44981b30026019c3ea87e3031a20d400e81e90409019e0568167016e05b405480a50e6a20340f0884702e2224c03480730846050c03384930a2a06dc10b8157001a0adc41c4157901205ac0ab406782da02b40548066818f0b0416b80c682e30e7429e87df034a1d2a0b6c0b702da008c061803902ce060405681e10fbe211414a826d003e00320b6c0ad10f6004c0b6802b02ed05b600980ad0a72081a0b3c49f015a02dc1fa83df02ce02a408581e502e1059e24f83f5089e21ec0c980ad0856081c0b6853881970c0c40481de815b02b44068688815b01fc12781ef015a032c40e80c30606071c34686810ca619d40b3843a819707bc05680cb03ce07c43f1879b03d6145418e80b711260eac3ef808b00820e74009878506020a3c426828483e3071c127868d0f62194a0f3c1ef03b9032e0f780ad03ce032a0f7c1ef0fc619e20f7c49f111e0fda0f5c26d0fbe1e2a065c6430d3207fc34240ad849e032c05641e78cb21a6a0abc69502ae107c34741e1860620740ee41df8c82167c3484131849204c20d2c31d086618ea094c1290349077631e869482af1a2434a87930ca903fe015884501fe0072014c02902ae19ac19c86d082630134098807c83b307843fd41d1805e21fa0ddc3e5032506de11e81e104310036006831c834f204c42c41778a7605da0d2c1310479065614283290529062e09c860c83070c2c3ec4177902605da0c0c181000102d607a801d016a04620c0c53d026d04b61ef818a80bb01740d481a7025a0f940c4417d8116069203fc49b00fd05d600f88090a7d05ce02e81a882df03bc3fe4143899e0dc40a1416180de01a40b7413b890611d422440c5818a1ea2066c0cd0275035e06b801c81ff03d407f414f89360fc20a4c2830f3d00f601e819481f7003c07d4145902e117a0a0c3e5036e0124126849f030602ea050c303014104ee22c813a81f7001407d4121885a10c409d402789a6009a08fc3cd0175045606c814081ff04b405740fb80220622036c05907a21f2c036828481ab000400f8136819305fc053409f82f2029a03ec10f022a02ba012c0250315019e009820680c7053c0ae80a680a71ef440683c0802711cc0be4001828a1f441ce8067006a00dc0ba806301aa0a34144801305b20b0c000807503b9000602781210636047c1df8403074603ec3bf87830f0e1e2400087808027019c009805301aa0a340b987d1006e018c0a2803502ea003c04f80c9005e1d7c3ae80ff00fa011432383b7115101f602787ab00f903fe033828d02e600dc04f80c900ea013c3d6814500ce00d40ba80fa81ab1f44033803700c6051401a81750026003c07f875f02920b7c1a1805302c20602029c39d01aa0ef424f81d500a505861bc81aa8293051407f875f0fa2019c01b8063006a05d4007809f01920a4c0b9814906f20a140b082cf035606061d3815b076e1124251884e82c30bac22e86370362105c0ad40ff80ce0514008800f013e032401782d905a60b0c149814906f20dec1d3828501fe1174428414980ce004c007828705120e7406a83bd093e0fd40ea856f0292014c15d831b0b22013a0a2c03907560512029c18b00a503ee07d8150813f027c0b0804f02421b140338035007205d40c081bb01f709ec15480fa8377100c02741818d8a013c201815081f718940e4869e813f03ec0ec828d013e077c0c081bb03cd050e0d38143112506ee03387d1006e018c01a803902ea074417287b70376213a0e8c045007207420f3c1d9051a077c0c08067008a1f4401b80630072079c323875883cf019c0098039006a05d407d81df0f7a213c1db849f07ea075424181cc83bf076414680fb00ce1f4401b8063006a00e40ba81dd83ba22a41e041dd808a0d9c18e844509b60fd20ecc067006a00e40ba80fb0fa200dc03180450cfe029c0bf81d9109e136c3614143834e1eec1bc814283b300e418e81d18c8e1d7a07dc067006a00e40ba800f00ea1f9443b81d10356127c0ea4063873a018c07d83bf05860e9c18041d587be0fd20e8c893035506ee24f844902fb120c1fa411f8782149c08f417580a221f40e1417382fa0604027416180ce00e43ae41518c2a071c30e412f8f4e0efc1d387f2802b092400a80ba80030e441e2825f063e0fec264836d09fa12bc0004067803200bc026817901c2019c16c812f00ea0542097c019005e019c16c8417078220740a283ab0fc601340bc80e1074e1f44403841905be0dfc0dd83a502c20274034828907ea03d400e812f08f2129c19880af025a056c3b2842f0ece195c3464161809a057e0bc81518a720462033c019005e) (q (ReplayFast.packedGroup 6 0x15202fc38102ae1d0a02dc1870125015e01b8056803f007c06d40598c5607243504021804201fa014c0fb0051015606d80ad059500f60ac82050079014e24f8448808b05340ac8044809b1f7c3a4404b807200ac014404988e6039a023c0230fbe013c3a44045805a046201bc001001900d6027807e80530034000804a80230024008804a803b00d404a401b88860f02000c179004600a4024824b01ee01540268045008e027400d83c10001006e07b824b0636042c05a40018052013404e804901ee05e412580550002011c022824b02f202d40c2876080031d840c28029009a02740bc8045009203dc1258055008e00740308037040a120c3d2830f0036139405f800100ea01b4038828e809b03840294049805201d4014804d013a011c0228049013205e402d8059015603d403281a280b70134011805b02d901360148049013203840b0404981c200a403a8049004605c2024c0490052014c04e804d0dd2017a026c02902f2008c08c80f3009a01a40b2405f808e0114011831b00fa0f0402f87c10ec1017e1bd837f014a1064094405381de14b2024c0750053027c014808709c2007a014c049005101361bf818506ee0ef43b04037840208141d9860c805301cc0298029013e01140bc81590106046443380de805301cc023802902f200dc06e805310ce05540148001052a078c0634037805201cc087813900a6000401b8875009a06c201bc31b061e014c000809f02ba020c044802300de21d40a184ab06f20e0421a803680a701cc02380290146014c0bc80f700f6037402f811880a7020410a808100e601140c780530ec1028e040824700e6011c022802900460c6c087807d0272205423980a30106052a051c18f07821d82040c08102f22092040c0730052008c08780ec80e30b54038407381c205ba02fc0d302a9012618c829c8053028c0a9817901c20464000829505220b5402f8081026a01c200fc02310ed000600f80730001007e0008075004602a400f8001008e05e402480e1023201a407a401f800201d416d80a9000202740238045005205e404081f701c604c4034801d00c2091c23c848101ad0006070815f004602a40008047005205e416d80a7010e02040fb815503c6007a054c1790152047416d811681db04e44274001873a0002032c8210f8205ac09c837902e500a617282df05b200a403980648053008c1cf82d905ca046c000829d02f2046416f82cf08321e340af815305120cb401440018cc20002072c543007a06fa033c6830ca619dc033867c81c7044c0fc40d1829a0564068811881b308a422a400386fe000a055c24901fd024e25180aa812309543ba8252803300e400c4077830e18c400e8077029100fe26e803e811b0eb4047809304ed00fe01f889706de210201fc4dd112e051c01f81bc80ef0234048406b80d608e408a406b81b201dc03580f50fa501e603c814a81af1a1c11e40cf873a1f7a065c1f3105607e2019c079006501064048040802f005c0b140ad87ca059a03fc0ad00fe09643e240ad815a01fa060c3b7025a04ea012c187004902be0a6853680ff218c03f878b00fe112c0ee4085833604da03fc7530e9207740ef83ab010a02bc065807f10a60a8205ec7470ea1010602082fe8177039406b40af8f36010444540a1896a1e6c17c82fb07660102042c705031e124c0c88101112901be1a2829480c704fc09e80ae801b013c031800d009e008c44088130056136c0c0406380ea0032024c0490396166a030c0bd0181016e0b58842809b01841138636806f0f2408f402f80b61392006c06f00c6096400681d1005e013402780370f7a2054239863a801b018c12c806f009e1ef40298215001a007e4108760801b007c006829480c701bc0b48085003e018c000802f05b2111c0bb4063817605a405088130316018c400814280c705a440980bb0142062c042806f087e1114099804f003e204c03140bb803e204c0b480bb036a06c411582910c6e0f442728142817713cc349406380c60a5414882a301760c9c14240c989ba1f2c067408580de013c0b4888101c6007c29c8085005e01340aa867f0c76120c0c44085878213cc18188770d6e1a4c14a87f5057a19a436987b1068a1b62037c0ed03a2000422580ed005e0744000853b0ed2013c076802f009a021433f887b110203240e881a7090601ba050c37906e20ef2037c1690782013c00f867f0142191c0ee816901c6007c20d86e90ec206d40d8886f10421f0411584ab03420ecc0a2806e81db040c23a84db105e040c0b480ed10ca0f0420a813a81db040c26d801f08fa11d42418169089a013c43b85910a722174324884b052a03b419a864b0319040e0b48103009e138410a822f02d9040e027801f054605a443b87d70522040c318418d8d6e1b6436981c50d55062e0d5884e82ef204c4408176831303ec43b4181831205b2064c155019105de0c4887682e308540b6c83f0cf505ae41180391042021c0e041698046013a00ac49f0029059e40f81ac828f059c0a3413782d2142a000c137000104e6126813882cf215404d414b8406052a0a8c1950521050e148828502070cfc14a40db82a207240e9869c814b07dc08181f880bb001c0e7402380ba01d40118515003e0292011c05d00ea036c02e8539014a004c05b82070286008c3ea8167033e) (ReplayFast.packedGroup 5 0x1e00d844307360132002c23b009211b4003837306e206d40d7889d104e032c405800b000a052a003c22d08da0364003400b847607e2003c107003d0016002800b000e02ea00ac015006e013c02e80d5093e0f6424f81d5111e054400e8070802b00dc027801700da008400880d5093e026c060805f002a01bc092401581360054214843d057d005e0d883b9002e01f401b802100220edc01280730f29008601b804f021a044441d401b808e006a00bc03903b6000c3d9400f8c5a18a430e87b10c0d002601581b48007113c239800f001201fc00180f905fe1f4415081d9005d000e004844f002e1294001815a8013003c004802110c50026007844f08e6000c1f2880b0ff61fcc0118027005a002401581b503da1d0c06a8175057d00b61f28028804f00b403d402387ca202c011809b001e02bc08d8543033e037a00bc00304da1f7c3af400f801e00343a9400f889e1294239800307ca008c019853d006209cc006807f004e003c00b4027801a026c07e80bd004d00c62278003006614f4252847307ca008c04d86c1006221aa019c00d00fe113c252847300061d241d580350f36010c01d819f00f200343a4803b0006113c23984a5075600d4021879b07ca0a54148808d00fe028406282cd064a00cc03b403b8006113c23984a5001a1d241d5803f006b01043234021801a14fc030400381660edc01180030856014c012854309ea00f406881ed035e00d2001c0b307720edc1f280230136039401280f10282068401080350a7e00a402281c2800300ec001808109be01a4040803b000205fc006825300fe1efc181805b0c7e072c34086830b1619f410d8231044a195433b80670246042419e80b107de0e44032818281031a4c01d8403001a129c00184db0e920fc403ac0cf01d61d3a034c2590075016e10a803b8076008c3e24021893e0ee41db802101ca01a41e780748007149c00687550006128c1ec87bd00b609e4308405b8006016c26e84a304aa149c006827900fe008410980c9061a023202dc27909b5000e2518083000609e43e740038106000c13c802310c1000e2518457029a095404183b90006149c006805b07ca150c04582790101020e293800d0946205412c86c50ea10206093802080fb04bc006407b8172058a03ac17d0351011e1cd8443008e0e4c20183e100ea00ac014801e80eb0b6416a829480e704142128052804b1ba401240638dd2018a038c6e900f901be374812a80db149c0bd80010d161f9c0f6842b0636014a010c6e9004101a623d80cc80cb13a4204841d09ad016e1f287b700b6082a02cc05903ae1422030c0d100a1015600680010022))) (q (ReplayFast.packedGroup 3 0xc6c00d80170002007c002830307ca0fb4010804b0032043c01480090362065c0ce81b900460074007402380c60a52010c01b002e000400f80050606005c00f83e500020fb404d80e100d603bc2a187f9001e065c00ec12103a616fc32f86a3010a1ae2002c3e5029e1f7c00380048037007c00b8003016d005e165801703ae000402c80e90c32096411b82350c5218b4303801b032e0ed4128401b845e024200bc0170d26174435b805901d21aac00d84dd046e1b6412c82350da61b140fe86688037005c35b869300b203a4355862b032e17443498259046e08d436986d90cd208842614017849e0b2a005c0570001) (q (ReplayFast.packedGroup 1 0x1c000800500a2023c3a4800d00220154414802b002a1d0c3ca80130fe500160028009009e01d405b80168013007c4478016800b005c00f80c30036) (ReplayFast.packedGroup 0 0x16005c0008097002e02dc00f80170006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12777 : (runProg 6 (evenMask 217) (s12777,get4 s12777 0) p12777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h22 h24 h36 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u19 := (R u24 (R u20 (R u18 Z971 18) 20) 24)
  have u28 := (R u24 (R u20 (R u18 Z981 18) 20) 24)
  have u4 := (R u24 (R u20 (R u18 Z982 18) 20) 24)
  have u52 := (R u24 (R u20 (R u18 Z983 18) 20) 24)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s12777 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z1388 u92 92),(R u113 Z2953 113),Z4747⟩,⟨(R u15 Z309 15),(R u102 Z1899 102),(R u127 Z3256 127),(R Z5325 u22 22)⟩,⟨(R u79 Z556 79),Z2241,Z3697,(R (R (R Z6246 u19 19) u28 28) u92 92)⟩,⟨(R u79 Z793 79),(R u113 Z2534 113),Z4172,(R (R (R Z7667 u28 28) u92 92) u104 104)⟩⟩,⟨⟨(R u1 Z40 1),Z1510,(R u63 Z3025 63),Z4856⟩,⟨(R Z400 u88 88),(R Z2027 u104 104),(R u127 Z3296 127),(R (R Z5470 u36 36) u100 100)⟩,⟨Z618,Z2318,Z3810,Z6556⟩,⟨Z1053,(R (R Z2593 u82 82) u118 118),Z4320,Z1053⟩⟩,⟨⟨(R u65 Z128 65),(R u63 (R u15 Z1569 15) 63),Z3108,(R (R (R Z4942 u22 22) u36 36) u100 100)⟩,⟨(R u65 Z449 65),(R u106 Z2163 106),Z3452,(R (R Z5763 u36 36) u100 100)⟩,⟨Z718,(R u106 Z2381 106),Z3881,Z6688⟩,⟨(R Z1179 u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z4516 u36 36) u100 100),(R Z1179 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R u49 (R u1 Z1679 1) 49),Z3177,Z5144⟩,⟨(R u106 (R u90 Z501 90) 106),(R u106 Z2180 106),Z3579,Z5870⟩,⟨(R u79 Z757 79),Z2479,Z4046,(R (R (R (R Z7340 u19 19) u28 28) u52 52) u92 92)⟩,⟨(R u90 Z1262 90),(R u127 Z2837 127),Z4640,(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1393,Z2966,Z4765⟩,⟨(R u79 Z335 79),(R u102 Z1957 102),(R u127 Z3263 127),(R (R (R Z5363 u22 22) u36 36) u100 100)⟩,⟨(R Z588 u28 28),Z2252,Z3739,(R (R Z6404 u28 28) u92 92)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2538 113),Z4188,(R (R (R Z7672 u28 28) u92 92) u104 104)⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),Z1530,(R u127 Z3050 127),(R (R Z4864 u36 36) u100 100)⟩,⟨(R (R Z404 u88 88) u104 104),Z2039,(R u127 Z3300 127),(R (R Z5668 u36 36) u100 100)⟩,⟨(R u79 Z646 79),Z2330,Z3842,Z6600⟩,⟨Z1074,(R u113 Z2623 113),Z4352,Z1074⟩⟩,⟨⟨(R Z189 u100 100),(R u127 (R u79 Z1595 79) 127),(R Z3120 u92 92),(R (R Z5015 u36 36) u100 100)⟩,⟨Z459,(R u106 Z2167 106),Z3467,(R (R Z5775 u36 36) u100 100)⟩,⟨(R u79 Z742 79),(R u63 (R u15 Z2411 15) 63),Z3992,(R (R (R (R Z6767 u4 4) u19 19) u28 28) u92 92)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R u113 Z2738 113),(R (R Z4568 u36 36) u100 100),(R u24 (R u20 Z1188 20) 24)⟩⟩,⟨⟨(R u102 Z277 102),(R u113 (R u65 Z1705 65) 113),(R Z3224 u118 118),(R (R Z5154 u36 36) u100 100)⟩,⟨(R u15 Z513 15),(R u106 Z2184 106),Z3596,(R (R Z6018 u4 4) u52 52)⟩,⟨(R u15 Z762 15),(R Z2505 u104 104),(R (R Z4084 u36 36) u100 100),(R (R Z7389 u19 19) u52 52)⟩,⟨Z1273,(R u127 Z2850 127),Z4680,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1479,(R u106 Z2994 106),(R Z4796 u22 22)⟩,⟨(R u79 Z344 79),(R (R (R u102 Z1973 102) u104 104) u118 118),(R u63 Z3268 63),(R (R (R Z5378 u22 22) u36 36) u100 100)⟩,⟨Z602,Z2274,Z3760,(R (R Z6472 u28 28) u92 92)⟩,⟨(R Z965 u84 84),(R u49 Z2546 49),(R Z4270 u22 22),(R (R Z7752 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z68 65),(R u90 Z1538 90),(R u127 Z3061 127),Z4892⟩,⟨(R u1 Z423 1),Z2083,Z3326,Z5702⟩,⟨(R u79 Z658 79),Z2345,Z3860,(R Z6632 u104 104)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R u113 Z2634 113),Z4468,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z1629 u28 28),(R u63 Z3127 63),Z5046⟩,⟨(R u90 Z488 90),(R u106 Z2171 106),Z3495,(R (R Z5782 u36 36) u100 100)⟩,⟨(R u79 Z746 79),(R u127 (R u79 Z2437 79) 127),(R (R Z4012 u36 36) u100 100),(R (R (R (R Z6822 u4 4) u28 28) u92 92) u104 104)⟩,⟨(R u24 Z1192 24),(R u113 Z2745 113),(R (R Z4579 u36 36) u100 100),(R u24 Z1192 24)⟩⟩,⟨⟨Z287,(R u106 (R u102 Z1755 102) 106),(R u127 Z3248 127),Z5187⟩,⟨(R u15 Z531 15),(R u106 Z2188 106),Z3618,Z6088⟩,⟨(R u15 Z768 15),(R u113 Z2526 113),Z4108,(R (R Z7637 u28 28) u92 92)⟩,⟨(R u90 Z1333 90),(R (R Z2907 u88 88) u118 118),Z4704,(R u90 Z1333 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1499,(R u106 (R u90 Z3010 90) 106),(R (R Z4839 u36 36) u100 100)⟩,⟨(R u24 Z356 24),Z1978,(R u63 Z3274 63),(R Z5413 u22 22)⟩,⟨(R Z614 u92 92),(R u106 Z2281 106),Z3765,Z6536⟩,⟨Z1037,(R u49 (R u18 Z2551 18) 49),(R Z4296 u22 22),Z1037⟩⟩,⟨⟨(R u65 Z117 65),(R u90 Z1543 90),(R Z3094 u28 28),Z4902⟩,⟨(R u65 Z440 65),(R u106 Z2112 106),Z3420,(R (R Z5716 u36 36) u100 100)⟩,⟨Z694,Z2352,Z3873,(R Z6652 u104 104)⟩,⟨Z1167,Z2684,Z4504,Z1167⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1657 u88 88) u92 92),(R u127 Z3163 127),(R Z5084 u22 22)⟩,⟨(R u90 Z497 90),(R u106 Z2176 106),Z3547,(R (R Z5787 u36 36) u100 100)⟩,⟨(R u79 Z751 79),Z2454,Z4034,(R Z7063 u19 19)⟩,⟨(R u24 Z1202 24),(R (R Z2779 u22 22) u38 38),Z4628,(R u24 Z1202 24)⟩⟩,⟨⟨(R u102 Z292 102),(R Z1814 u100 100),(R u127 Z3252 127),(R Z5316 u22 22)⟩,⟨(R u79 Z545 79),Z2236,Z3639,(R (R Z6124 u28 28) u92 92)⟩,⟨(R u79 Z789 79),(R u113 Z2530 113),Z4144,(R (R Z7648 u28 28) u92 92)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R (R Z2911 u88 88) u104 104) u118 118),Z4720,(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z1389 u92 92),(R u113 Z2956 113),Z4749⟩,⟨(R u79 Z328 79),(R u102 Z1901 102),(R u127 Z3257 127),(R Z5326 u22 22)⟩,⟨(R u79 Z557 79),Z2242,Z3703,(R Z6276 u19 19)⟩,⟨(R u79 Z794 79),(R u113 Z2535 113),Z4176,(R (R (R Z7669 u28 28) u92 92) u104 104)⟩⟩,⟨⟨(R u18 (R u1 Z41 1) 18),Z1516,(R u63 Z3036 63),Z4858⟩,⟨(R Z401 u104 104),(R Z2028 u104 104),(R u127 Z3297 127),(R (R Z5653 u36 36) u100 100)⟩,⟨(R u15 Z621 15),Z2319,Z3813,(R Z6564 u118 118)⟩,⟨Z1070,Z2594,(R (R Z4330 u36 36) u100 100),Z1070⟩⟩,⟨⟨(R u65 Z130 65),(R u63 (R u15 Z1572 15) 63),Z3111,(R Z4948 u22 22)⟩,⟨(R u65 Z450 65),(R u106 Z2164 106),Z3456,(R (R Z5764 u36 36) u100 100)⟩,⟨Z719,(R u106 (R u102 Z2385 102) 106),Z3885,(R Z6696 u118 118)⟩,⟨(R Z1180 u88 88),(R (R Z2699 u84 84) u100 100),Z4538,(R Z1180 u88 88)⟩⟩,⟨⟨Z247,(R u113 (R u65 Z1695 65) 113),Z3194,Z5145⟩,⟨(R u106 (R u90 Z504 90) 106),(R u106 Z2181 106),Z3589,(R Z5972 u4 4)⟩,⟨(R u15 Z759 15),(R Z2502 u104 104),Z4052,(R (R Z7346 u19 19) u104 104)⟩,⟨(R u90 Z1264 90),(R u127 Z2840 127),Z4644,(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1469,(R Z2986 u42 42),(R Z4784 u22 22)⟩,⟨(R u79 Z340 79),(R u102 Z1959 102),Z3264,(R Z5370 u22 22)⟩,⟨(R (R Z590 u4 4) u28 28),Z2261,Z3756,Z6428⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R u113 Z2539 113),(R Z4255 u22 22),(R (R (R Z7679 u28 28) u52 52) u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R u90 Z1531 90),(R u127 Z3051 127),(R (R Z4865 u36 36) u100 100)⟩,⟨(R (R Z405 u88 88) u104 104),Z2040,Z3316,(R (R Z5669 u36 36) u100 100)⟩,⟨(R u79 Z648 79),Z2342,Z3847,Z6616⟩,⟨Z1075,(R u113 Z2624 113),Z4364,Z1075⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),(R Z3121 u92 92),(R (R Z5017 u36 36) u100 100)⟩,⟨Z470,(R u106 Z2168 106),Z3488,(R (R Z5777 u36 36) u100 100)⟩,⟨(R u79 Z743 79),(R u63 (R u15 Z2417 15) 63),Z4000,(R (R Z6774 u4 4) u19 19)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R u113 Z2739 113),(R (R Z4572 u36 36) u100 100),(R u24 (R u20 Z1189 20) 24)⟩⟩,⟨⟨Z281,(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z3225 u118 118),(R (R Z5156 u36 36) u100 100)⟩,⟨(R u15 Z517 15),(R u106 Z2185 106),Z3613,(R (R Z6024 u4 4) u118 118)⟩,⟨(R u15 Z764 15),(R u49 Z2510 49),Z4092,(R (R Z7567 u28 28) u92 92)⟩,⟨Z1287,(R u127 Z2852 127),Z4684,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1482,(R u106 Z3005 106),Z4802⟩,⟨(R u79 Z346 79),(R (R (R u102 Z1974 102) u104 104) u118 118),(R u63 Z3270 63),(R (R (R Z5379 u22 22) u36 36) u100 100)⟩,⟨Z606,Z2275,Z3762,(R (R (R Z6484 u28 28) u52 52) u92 92)⟩,⟨(R Z966 u84 84),(R u49 (R u18 Z2548 18) 49),(R (R (R Z4274 u22 22) u36 36) u100 100),(R (R Z7824 u52 52) u104 104)⟩⟩,⟨⟨(R Z87 u82 82),(R u90 Z1539 90),(R u127 Z3063 127),Z4895⟩,⟨(R u1 Z426 1),(R Z2107 u42 42),Z3378,Z5704⟩,⟨(R u79 Z660 79),Z2347,Z3861,(R Z6636 u104 104)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u113 Z2635 113),Z4484,(R (R Z1126 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1653 u88 88) u92 92),(R u63 Z3128 63),(R Z5073 u22 22)⟩,⟨(R u106 Z489 106),(R u106 Z2173 106),Z3496,(R (R Z5783 u36 36) u100 100)⟩,⟨(R u79 Z747 79),(R u127 (R u79 Z2443 79) 127),Z4018,(R (R (R Z6824 u4 4) u28 28) u92 92)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z2776 u22 22) u38 38),(R (R Z4580 u36 36) u100 100),(R u24 (R u20 Z1199 20) 24)⟩⟩,⟨⟨(R u102 Z288 102),(R u106 (R u102 Z1756 102) 106),(R u127 Z3249 127),Z5189⟩,⟨(R u79 Z539 79),Z2191,Z3619,(R Z6096 u118 118)⟩,⟨(R u79 Z785 79),(R u113 Z2527 113),Z4112,(R (R Z7639 u28 28) u92 92)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z2908 u88 88) u104 104) u118 118),Z4708,(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R u106 (R u90 Z3011 90) 106),Z4846⟩,⟨(R u24 Z369 24),Z1983,(R u127 Z3292 127),(R Z5414 u22 22)⟩,⟨(R Z615 u92 92),(R u106 Z2284 106),Z3769,Z6540⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2569 113),(R Z4302 u22 22),(R (R Z1046 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 Z1544 90),(R (R Z3096 u28 28) u52 52),Z4910⟩,⟨(R u65 Z441 65),(R u106 Z2115 106),Z3432,Z5747⟩,⟨Z695,Z2358,Z3874,(R Z6668 u118 118)⟩,⟨Z1168,(R Z2694 u100 100),Z4512,Z1168⟩⟩,⟨⟨(R u65 Z227 65),Z1659,(R u127 Z3165 127),(R (R Z5128 u36 36) u100 100)⟩,⟨(R u106 Z498 106),(R u106 Z2177 106),Z3553,Z5828⟩,⟨(R u79 Z753 79),Z2465,Z4038,(R (R Z7108 u28 28) u92 92)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R u63 Z2815 63),Z4634,(R u24 (R Z1206 u22 22) 24)⟩⟩,⟨⟨(R u102 Z293 102),(R Z1815 u100 100),(R u127 Z3253 127),(R (R (R Z5317 u22 22) u36 36) u100 100)⟩,⟨(R u79 Z550 79),Z2237,Z3641,(R Z6144 u104 104)⟩,⟨(R u79 Z790 79),(R u113 Z2531 113),(R (R Z4152 u36 36) u100 100),(R (R (R Z7649 u28 28) u52 52) u92 92)⟩,⟨Z1341,(R u49 Z2920 49),Z4724,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1390 u92 92),(R u113 Z2958 113),Z4757⟩,⟨(R u79 Z331 79),Z1923,(R u127 Z3258 127),(R Z5348 u22 22)⟩,⟨Z565,Z2248,Z3706,Z6336⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2536 113),Z4180,(R (R (R (R Z7670 u28 28) u52 52) u92 92) u104 104)⟩⟩,⟨⟨(R u18 (R u1 Z43 1) 18),(R u90 Z1527 90),(R u127 Z3045 127),(R (R Z4860 u36 36) u100 100)⟩,⟨(R (R Z402 u88 88) u104 104),Z2029,(R u127 Z3298 127),Z5659⟩,⟨(R u15 Z622 15),Z2326,Z3814,(R Z6576 u104 104)⟩,⟨Z1071,(R u113 Z2621 113),(R (R Z4332 u36 36) u100 100),Z1071⟩⟩,⟨⟨Z172,(R u63 (R u15 Z1573 15) 63),Z3114,Z4997⟩,⟨(R u65 Z452 65),(R u106 Z2165 106),Z3460,(R (R Z5765 u36 36) u100 100)⟩,⟨Z720,(R u106 (R u102 Z2391 102) 106),Z3978,(R Z6712 u118 118)⟩,⟨Z1181,(R u49 Z2706 49),Z4543,Z1181⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R u113 (R u65 Z1701 65) 113),Z3200,(R (R Z5152 u36 36) u100 100)⟩,⟨(R u106 (R u90 Z505 90) 106),(R u106 Z2182 106),Z3591,(R (R (R Z5984 u4 4) u28 28) u92 92)⟩,⟨(R u15 Z760 15),Z2503,Z4072,(R Z7348 u19 19)⟩,⟨(R u90 Z1265 90),(R u127 Z2841 127),Z4648,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1470,(R (R Z2989 u26 26) u42 42),(R Z4788 u22 22)⟩,⟨(R u79 Z341 79),(R u102 Z1968 102),(R u63 Z3265 63),(R Z5372 u22 22)⟩,⟨Z593,(R u106 Z2271 106),Z3758,(R (R Z6456 u28 28) u92 92)⟩,⟨Z960,(R u113 Z2540 113),(R Z4256 u22 22),(R (R (R Z7682 u28 28) u52 52) u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1535,(R u127 Z3056 127),(R (R Z4867 u36 36) u100 100)⟩,⟨(R u1 Z414 1),Z2050,Z3323,Z5698⟩,⟨(R u79 Z656 79),Z2343,Z3848,(R Z6624 u118 118)⟩,⟨(R (R Z1123 u82 82) u88 88),(R u113 Z2632 113),(R (R Z4432 u36 36) u100 100),(R (R Z1123 u82 82) u88 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R Z3122 u92 92),(R (R Z5019 u36 36) u100 100)⟩,⟨(R (R Z483 u26 26) u42 42),(R u106 Z2169 106),Z3491,(R (R Z5778 u36 36) u100 100)⟩,⟨(R u79 Z744 79),(R u63 (R u15 Z2420 15) 63),Z4002,(R (R (R Z6776 u4 4) u19 19) u52 52)⟩,⟨(R u24 Z1190 24),(R u113 Z2743 113),(R (R Z4576 u36 36) u100 100),(R u24 Z1190 24)⟩⟩,⟨⟨Z285,(R (R Z1735 u36 36) u38 38),Z3226,Z5167⟩,⟨(R u15 Z518 15),(R u106 Z2186 106),Z3614,(R Z6028 u4 4)⟩,⟨(R u15 Z765 15),(R u49 (R Z2524 u17 17) 49),Z4098,(R (R Z7633 u28 28) u92 92)⟩,⟨(R u90 Z1321 90),Z2859,Z4692,(R u90 Z1321 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1496,(R u90 Z3006 90),(R (R Z4803 u36 36) u100 100)⟩,⟨Z349,(R (R (R u102 Z1976 102) u104 104) u118 118),(R u63 Z3271 63),(R (R (R Z5380 u22 22) u36 36) u100 100)⟩,⟨Z609,Z2278,Z3763,(R (R (R Z6488 u28 28) u92 92) u118 118)⟩,⟨(R Z967 u84 84),(R u49 Z2549 49),(R (R (R Z4276 u22 22) u36 36) u100 100),(R (R Z7846 u52 52) u118 118)⟩⟩,⟨⟨(R u65 Z115 65),Z1540,Z3068,Z4898⟩,⟨(R u65 Z434 65),(R Z2108 u42 42),Z3417,(R (R Z5713 u36 36) u100 100)⟩,⟨Z671,Z2348,Z3864,(R Z6640 u104 104)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R u113 Z2636 113),Z4496,(R (R (R Z1128 u82 82) u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1654 u88 88) u92 92),(R u127 Z3154 127),(R (R (R Z5078 u22 22) u36 36) u100 100)⟩,⟨(R u106 Z492 106),(R u106 Z2174 106),Z3517,(R (R Z5784 u36 36) u100 100)⟩,⟨(R u79 Z748 79),(R u127 (R u79 Z2446 79) 127),Z4028,(R (R (R (R Z6826 u4 4) u28 28) u52 52) u92 92)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R (R Z2777 u22 22) u38 38),(R (R Z4584 u36 36) u100 100),(R u24 (R u20 Z1200 20) 24)⟩⟩,⟨⟨(R u102 Z289 102),(R Z1812 u100 100),(R u127 Z3250 127),(R Z5314 u22 22)⟩,⟨(R u79 Z543 79),Z2214,Z3620,Z6100⟩,⟨(R u79 Z786 79),(R u113 Z2528 113),Z4120,(R (R (R Z7645 u28 28) u92 92) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z2909 u88 88) u104 104) u118 118),Z4710,(R (R u90 Z1337 90) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1503,(R u63 Z3023 63),(R (R Z4849 u36 36) u100 100)⟩,⟨Z380,(R Z2024 u104 104),(R u127 Z3294 127),(R (R Z5454 u36 36) u100 100)⟩,⟨(R Z616 u92 92),(R Z2293 u100 100),Z3771,(R Z6544 u104 104)⟩,⟨Z1051,(R u113 Z2570 113),(R Z4306 u22 22),Z1051⟩⟩,⟨⟨(R u65 Z126 65),Z1550,Z3099,Z4917⟩,⟨(R u65 Z446 65),(R u106 Z2116 106),Z3434,Z5749⟩,⟨Z707,Z2364,Z3875,Z6672⟩,⟨(R Z1176 u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z4514 u36 36) u100 100),(R Z1176 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R u49 (R u1 Z1669 1) 49),(R u127 Z3166 127),Z5134⟩,⟨(R u90 Z499 90),(R u106 Z2178 106),Z3559,Z5856⟩,⟨(R u79 Z754 79),Z2477,Z4040,(R (R (R (R Z7336 u19 19) u28 28) u92 92) u104 104)⟩,⟨Z1235,(R u63 Z2824 63),Z4636,Z1235⟩⟩,⟨⟨Z294,Z1871,(R u127 Z3254 127),(R Z5323 u22 22)⟩,⟨(R u79 Z551 79),Z2238,Z3665,(R Z6164 u118 118)⟩,⟨(R u79 Z791 79),(R u113 Z2532 113),Z4160,(R (R (R Z7650 u28 28) u92 92) u118 118)⟩,⟨(R Z1364 u28 28),(R u49 Z2921 49),Z4728,(R Z1364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1392 u92 92),Z2965,(R (R Z4758 u36 36) u100 100)⟩,⟨(R u79 Z334 79),(R u102 Z1955 102),(R u127 Z3260 127),(R (R (R Z5353 u22 22) u36 36) u100 100)⟩,⟨(R Z587 u4 4),Z2249,Z3716,Z6348⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2537 113),Z4184,(R (R (R (R Z7671 u28 28) u92 92) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z44 1),Z1528,(R u127 Z3049 127),(R (R Z4863 u36 36) u100 100)⟩,⟨(R (R Z403 u88 88) u104 104),Z2038,(R u127 Z3299 127),Z5660⟩,⟨(R u79 Z645 79),Z2329,Z3823,Z6588⟩,⟨Z1072,(R u113 Z2622 113),Z4348,Z1072⟩⟩,⟨⟨Z178,(R u127 (R u79 Z1589 79) 127),(R Z3119 u92 92),Z5008⟩,⟨Z455,(R u106 Z2166 106),Z3465,(R (R Z5774 u36 36) u100 100)⟩,⟨(R u15 Z741 15),(R u106 (R u102 Z2392 102) 106),(R Z3986 u22 22),(R (R (R Z6719 u4 4) u28 28) u92 92)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R u49 Z2707 49),(R (R Z4560 u36 36) u100 100),(R u24 (R u20 Z1187 20) 24)⟩⟩,⟨⟨Z276,(R u113 (R u65 Z1704 65) 113),Z3201,(R (R Z5153 u36 36) u100 100)⟩,⟨Z512,(R u106 Z2183 106),Z3595,(R Z6000 u4 4)⟩,⟨(R u15 Z761 15),(R Z2504 u104 104),Z4076,(R Z7388 u19 19)⟩,⟨(R u90 Z1267 90),(R u127 Z2847 127),Z4676,(R u90 Z1267 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1471,(R (R Z2990 u26 26) u42 42),(R (R (R Z4789 u22 22) u36 36) u100 100)⟩,⟨(R u79 Z343 79),(R (R (R u102 Z1971 102) u104 104) u118 118),(R u63 Z3267 63),(R (R (R Z5376 u22 22) u36 36) u100 100)⟩,⟨Z600,(R u106 Z2272 106),Z3759,(R (R Z6460 u28 28) u92 92)⟩,⟨(R Z964 u84 84),Z2541,(R Z4264 u22 22),(R (R (R (R Z7685 u28 28) u52 52) u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z65 65),(R u90 Z1537 90),(R u127 Z3057 127),Z4890⟩,⟨(R u1 Z415 1),(R (R Z2053 u36 36) u38 38),Z3324,Z5700⟩,⟨(R u79 Z657 79),Z2344,Z3854,Z6628⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R u113 Z2633 113),Z4452,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z1606,(R Z3123 u92 92),(R (R Z5020 u36 36) u100 100)⟩,⟨(R (R Z484 u26 26) u42 42),(R u106 Z2170 106),Z3493,(R (R Z5779 u36 36) u100 100)⟩,⟨(R u79 Z745 79),(R u63 (R u15 Z2421 15) 63),Z4006,(R (R (R Z6819 u4 4) u28 28) u92 92)⟩,⟨(R u24 Z1191 24),(R u113 Z2744 113),(R (R Z4578 u36 36) u100 100),(R u24 Z1191 24)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z1737 u38 38) u42 42),(R u63 Z3247 63),Z5182⟩,⟨(R u15 Z519 15),(R u106 Z2187 106),Z3615,(R Z6076 u104 104)⟩,⟨(R u15 Z767 15),(R u113 Z2525 113),Z4100,(R (R Z7635 u28 28) u92 92)⟩,⟨(R u90 Z1324 90),(R u24 Z2875 24),Z4696,(R u90 Z1324 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1497,(R u106 (R u90 Z3007 90) 106),Z4838⟩,⟨Z353,Z1977,(R u63 Z3272 63),(R Z5394 u22 22)⟩,⟨(R Z612 u92 92),(R u106 Z2280 106),Z3764,(R (R Z6492 u28 28) u92 92)⟩,⟨Z1023,(R u49 (R u18 Z2550 18) 49),(R Z4292 u22 22),Z1023⟩⟩,⟨⟨(R u65 Z116 65),Z1541,Z3071,Z4899⟩,⟨(R u65 Z437 65),(R u106 Z2110 106),Z3418,(R (R Z5714 u36 36) u100 100)⟩,⟨Z689,Z2351,Z3866,(R (R Z6648 u104 104) u118 118)⟩,⟨Z1129,Z2678,Z4500,Z1129⟩⟩,⟨⟨(R u65 Z225 65),(R Z1656 u88 88),(R u127 Z3162 127),(R Z5083 u22 22)⟩,⟨(R u106 (R u90 Z495 90) 106),(R u106 Z2175 106),Z3525,(R (R Z5785 u36 36) u100 100)⟩,⟨(R u79 Z750 79),(R u127 (R u79 Z2447 79) 127),Z4032,(R (R Z6972 u28 28) u92 92)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R (R Z2778 u22 22) u38 38),(R (R Z4588 u36 36) u100 100),(R u24 (R u20 Z1201 20) 24)⟩⟩,⟨⟨Z290,(R Z1813 u100 100),(R u127 Z3251 127),(R Z5315 u22 22)⟩,⟨(R u79 Z544 79),Z2217,Z3637,(R Z6108 u19 19)⟩,⟨(R u79 Z787 79),(R u113 Z2529 113),Z4140,(R (R Z7647 u28 28) u92 92)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z2910 u88 88) u104 104),Z4712,(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1504,(R u63 Z3024 63),Z4855⟩,⟨Z390,(R Z2025 u104 104),(R u127 Z3295 127),(R (R Z5465 u36 36) u100 100)⟩,⟨(R Z617 u92 92),Z2300,Z3774,Z6552⟩,⟨Z1052,(R u113 Z2575 113),(R Z4308 u22 22),Z1052⟩⟩,⟨⟨(R u65 Z127 65),(R u63 (R u15 Z1563 15) 63),Z3105,(R Z4937 u22 22)⟩,⟨(R u65 Z447 65),Z2135,Z3451,Z5751⟩,⟨Z713,(R u106 (R u102 Z2379 102) 106),Z3880,(R Z6684 u118 118)⟩,⟨(R Z1177 u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z4515 u36 36) u100 100),(R Z1177 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),(R u49 (R u1 Z1678 1) 49),Z3175,(R (R Z5138 u36 36) u100 100)⟩,⟨(R u106 Z500 106),(R u106 Z2179 106),Z3572,Z5859⟩,⟨(R u79 Z755 79),Z2478,Z4044,(R (R (R Z7338 u19 19) u28 28) u92 92)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u127 Z2834 127),Z4638,(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1896 u38 38),(R u127 Z3255 127),(R Z5324 u22 22)⟩,⟨(R u79 Z555 79),Z2240,Z3694,Z6168⟩,⟨(R u79 Z792 79),(R u113 Z2533 113),Z4168,(R (R (R Z7660 u28 28) u92 92) u104 104)⟩,⟨(R (R Z1366 u19 19) u28 28),(R u49 Z2932 49),Z4745,(R (R Z1366 u19 19) u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12777 ok12777)
