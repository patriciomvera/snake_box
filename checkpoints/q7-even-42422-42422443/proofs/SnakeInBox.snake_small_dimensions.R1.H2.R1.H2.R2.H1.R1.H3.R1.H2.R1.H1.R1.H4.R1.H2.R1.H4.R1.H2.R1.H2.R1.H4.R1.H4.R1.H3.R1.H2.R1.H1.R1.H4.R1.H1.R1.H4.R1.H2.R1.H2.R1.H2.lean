import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s18532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963856087936237596) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 6375899196) (lf 57727112241161) (lf 57727112241161)) (lf 68725718605853) (lf 3490073)) (node (node (lf 81000833945388945089052676) (lf 100067638165556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 93465468026888) (lf 33538930286613) (lf 33538930286613)) (lf 7986815079) (lf 3244381)) (node (node (lf 99516339658901) (lf 117653516222540) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570810909) (lf 801722101559345172) (lf 68723570810909) (lf 68723570810909)) (lf 16577880243) (lf 16913031292)) (node (node (lf 121506840682645) (lf 945832893937762316) (lf 121506840682645) (lf 121506840682645)) (node (lf 102158438020455122562727954) (lf 101162049650744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9298289549712696230074) (lf 756688305919426584))) (node (node (node (lf 873778601320824964) (lf 9150359772062875484200) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12550758539) (lf 122609640030276) (lf 12550758539) (lf 12550758539)) (lf 123709890977949) (lf 3506485)) (node (node (lf 5301739535) (lf 117659958689846) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 990902974870536200) (lf 31339772796967) (lf 31339772796967)) (lf 13282196226605860044840) (lf 3211625)) (node (node (lf 14429642899) (lf 8265123242996786741326) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 1098959680723976212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136905641320629) (lf 702640712344371216)) (node (node (lf 1269911) (lf 909808494965243924) (lf 1269911) (lf 1269911)) (node (lf 51132995510293) (lf 134148204068932) (lf 51132995510293) (lf 51132995510293)) (lf 1153060609606975708) (lf 837753099212242968))) (node (node (node (lf 4764917767) (lf 1080956277062467624) (lf 4764917767) (lf 4764917767)) (node (lf 15973302414) (lf 111057654505546) (lf 15973302414) (lf 15973302414)) (lf 1827031) (lf 3293509)) (node (node (lf 10805715085) (lf 8265069188806141919290) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 8117333081340843999244) (lf 66524279136309) (lf 66524279136309)) (lf 138554573144236) (lf 3219847)) (node (node (lf 828750302635278484) (lf 14965850175) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1053955576127045770) (lf 828753595599355942) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880247) (lf 8264961079325340647440)) (node (node (lf 10805780625) (lf 1099000915765919782) (lf 10805780625) (lf 10805780625)) (lf 1843353) (lf 1153058960071049438) (lf 981868287690965016))) (node (node (node (lf 5033517067) (lf 123156845821996) (lf 5033517067) (lf 5033517067)) (node (lf 102816485367955) (lf 828739301008310280) (lf 102816485367955) (lf 102816485367955)) (lf 843843) (lf 3539279)) (node (node (lf 14161436819) (lf 14630469716) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628641944) (lf 76972793757708) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1958095) (lf 11543085091)) (node (node (lf 14698373275) (lf 6980100104) (lf 14698373275) (lf 14698373275)) (node (lf 1974479) (lf 990889780730888242) (lf 1974479) (lf 1974479)) (lf 17249018041) (lf 1134986279256686608)) (node (node (lf 88859811120682653817520134) (lf 1004413779524010034) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 138003407790235) (lf 3285391) (lf 98966515908636)))) (node (node (node (node (lf 286739) (lf 1134992876326453276) (lf 286739) (lf 286739)) (node (lf 57728185999369) (lf 111057050353724) (lf 57728185999369) (lf 57728185999369)) (lf 68725987057741) (lf 3440927)) (node (node (lf 86321394720907) (lf 12080283700) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363464596172608782356) (lf 101159767834632) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6912794663) (lf 3375457)) (node (node (lf 810733705035423890) (lf 138546787287116) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516155) (lf 828743699994705940) (lf 516155) (lf 516155)) (lf 9224480056519836713138) (lf 6346364587667236257808)) (node (node (lf 990879889489084564) (lf 1004423672578670604) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1089990970954113218) (lf 120952453627964) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 70926889558109) (lf 774702704428941336))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 14966128708) (lf 1417261) (lf 1417261)) (lf 123160135155868) (lf 3522871)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 6272559594774731063308) (lf 101717107957927) (lf 101717107957927)) (lf 7181262891) (lf 3457393)) (node (node (lf 7896026202252887867526) (lf 1008926169741606996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12027664488512300269574) (lf 1098959680724041748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136355885498548) (lf 92368640737296)) (node (node (lf 1826967) (lf 1004423673115541524) (lf 1826967) (lf 1826967)) (node (lf 65426781003847) (lf 990902975675990090) (lf 65426781003847) (lf 65426781003847)) (lf 974959) (lf 119856968712216))) (node (node (node (lf 91269532598407) (lf 1134999473396285480) (lf 91269532598407) (lf 91269532598407)) (node (lf 7583670313) (lf 990907373118521426) (lf 7583670313) (lf 7583670313)) (lf 12987084341976450695200) (lf 3293511)) (node (node (lf 5570207763) (lf 688204) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 801717703512834060) (lf 31339638497305) (lf 31339638497305)) (lf 1957999) (lf 3506557)) (node (node (lf 3959660571) (lf 14966128703) (lf 3959660571) (lf 3959660571)) (node (lf 42336231399437) (lf 801734196187250730) (lf 42336231399437) (lf 42336231399437)) (lf 9150697582724241866934) (lf 9664299024)) (node (node (lf 417827) (lf 122606955561002) (lf 417827) (lf 417827)) (lf 51133398278219) (lf 8658034801) (lf 9150566928849641881624))) (node (node (node (lf 13624254603) (lf 94563637755948) (lf 13624254603) (lf 13624254603)) (node (lf 837769598330101906) (lf 828743699054886920) (lf 837769598330101906) (lf 837769598330101906)) (lf 1925351) (lf 3359063)) (node (node (lf 29139004497941) (lf 16912449620) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 76972793823244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2105585) (lf 13087719478)) (node (node (lf 51129505521677) (lf 747674510333100044) (lf 51129505521677) (lf 51129505521677)) (node (lf 1843345) (lf 101159767867448) (lf 1843345) (lf 1843345)) (lf 8389615675) (lf 8265123208911926280208)) (node (node (lf 127005875314855) (lf 122607895019576) (lf 127005875314855) (lf 127005875314855)) (lf 9224371956933029609626) (lf 3211529) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 1008892084881096732) (lf 1204357) (lf 1204357)) (node (lf 10994736881380184383522) (lf 6980100156) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 51132995575837) (lf 3227943)) (node (node (lf 95117487743109) (lf 136351522422836) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443154611) (lf 4563894280) (lf 16443154611) (lf 16443154611)) (lf 62129454243881) (lf 3490145)) (node (node (lf 3691192343) (lf 1008926169741606988) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 828743702276407316) (lf 581699) (lf 581699)) (lf 68727597867061) (lf 83572547584016)) (node (node (lf 270363) (lf 1004396185324437524) (lf 270363) (lf 270363)) (node (lf 8929206034056095482002) (lf 1098999263142838332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227422780) (lf 810731500911099928))) (node (node (node (lf 10000375941) (lf 11274977320) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 122609640030278) (lf 4094009357) (lf 4094009357)) (lf 138553499295900) (lf 3178813)) (node (node (lf 1695887) (lf 113262180548666) (lf 1695887) (lf 1695887)) (node (lf 828762948696850582) (lf 7748299120674179547148) (lf 828762948696850582) (lf 828762948696850582)) (lf 1925291) (lf 3277173)) (node (node (lf 31337759285257) (lf 1135043453861691476) (lf 31337759285257) (lf 31337759285257)) (node (lf 50033081294923) (lf 8117513229723985657876) (lf 50033081294923) (lf 50033081294923)) (lf 8121147479) (lf 94567664025616)) (node (node (lf 2214830097) (lf 1004400584578973734) (lf 2214830097) (lf 2214830097)) (lf 12618104422856248573974) (lf 2105583) (lf 138548666662936))) (node (node (node (lf 9740061023700435124228) (lf 7896026213243641315372) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 1099000918718709842) (lf 1466419) (lf 1466419)) (lf 17248821469) (lf 3260747)) (node (node (lf 82814444134824463330082835) (lf 16107044940) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974313) (lf 7453313345080875483148) (lf 101717107974313) (lf 101717107974313)) (lf 7449960527) (lf 3441023)) (node (node (lf 10537361555) (lf 14965768200) (lf 10537361555) (lf 10537361555)) (node (lf 1495245658989871116) (lf 945849385739583530) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 66528306077753) (lf 131951059927056)) (node (node (lf 12148121733) (lf 122606955855914) (lf 12148121733) (lf 12148121733)) (lf 104576584825608357357961242) (lf 17249050865) (lf 756690504405811228))) (node (node (node (lf 13624369291) (lf 1116987273641558060) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322962) (lf 990873288056143880) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1925315) (lf 3539287)) (node (node (lf 83418980732527781374738436) (lf 136354475212896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451504222362) (lf 909804097522712588) (lf 137451504222362) (lf 137451504222362)) (lf 8255332435) (lf 688163)) (node (node (lf 51131384569869) (lf 1004403881369075724) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728595) (lf 101162049568824) (lf 1728595) (lf 1728595)) (lf 16980599019) (lf 85772107743256)) (node (node (lf 127005875298439) (lf 122607895101496) (lf 127005875298439) (lf 127005875298439)) (lf 53332555817037) (lf 3178765) (lf 113260167282716)))) (node (node (node (node (lf 1597575) (lf 9150593952646429409308) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 14965850180) (lf 11611234443) (lf 11611234443)) (lf 105180088500219139439820828) (lf 3326251)) (node (node (lf 774698310208405636) (lf 1008905279020564532) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 115454224400392) (lf 134702591025301) (lf 134702591025301)) (lf 13282196226605860044900) (lf 3195235)) (node (node (lf 10268893331) (lf 1135043453861691468) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 909808493555843092) (lf 1728707) (lf 1728707)) (lf 112434676557187077582389300) (lf 6641530507245635469328)) (node (node (lf 1319067) (lf 81370236354580) (lf 1319067) (lf 1319067)) (node (lf 64327135158341) (lf 990907372917112900) (lf 64327135158341) (lf 64327135158341)) (lf 17249050869) (lf 9297969744653746339864))) (node (node (node (lf 1543577607) (lf 136350717116456) (lf 1543577607) (lf 1543577607)) (node (lf 1417357) (lf 945866978798223434) (lf 1417357) (lf 1417357)) (lf 778327) (lf 3178821)) (node (node (lf 18143082815497) (lf 131953878499386) (lf 18143082815497) (lf 18143082815497)) (node (lf 1107986125593821334) (lf 747674510937079820) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16175161517) (lf 3424633)) (node (node (lf 10268893333) (lf 9298276029010826690656) (lf 10268893333) (lf 10268893333)) (node (lf 99740291233316286277107722) (lf 1098959680724336660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130791) (lf 98965710602256)) (node (node (lf 6509830161) (lf 122606687141926) (lf 6509830161) (lf 6509830161)) (lf 1843415) (lf 2056415) (lf 1134990677303197720))) (node (node (node (lf 5033271307) (lf 113261241024556) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 134155384815720) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 843877) (lf 3457357)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (node (lf 101716973658265) (lf 9002839847275296391180) (lf 101716973658265) (lf 101716973658265)) (lf 16040943823) (lf 13087408144)) (node (node (lf 12550627475) (lf 122609103093768) (lf 12550627475) (lf 12550627475)) (node (lf 12322920488879339945998) (lf 990885382684442666) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130805) (lf 963849490866470928)) (node (node (lf 12080971908) (lf 97862910771250) (lf 12080971908) (lf 12080971908)) (lf 121510733439131) (lf 3162371) (lf 6641602571436743295004))) (node (node (node (lf 24740957921293) (lf 981879282807242796) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864371) (lf 91263491948552) (lf 64325255864371) (lf 64325255864371)) (lf 7047258181) (lf 3473755)) (node (node (lf 86321931657363) (lf 113255335444556) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570860077) (lf 9003001976861882023948) (lf 68723570860077) (lf 68723570860077)) (lf 16846332147) (lf 14631329882)) (node (node (lf 85837127663780156267462668) (lf 76972189859852) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 50033618214931) (lf 945857082321043512) (lf 50033618214931) (lf 50033618214931)) (lf 16846315707) (lf 9297861658262689251352)) (node (node (lf 2751782921) (lf 990893079467360312) (lf 2751782921) (lf 2751782921)) (lf 68725718605909) (lf 3277077) (lf 131951865233436))))) (node (node (node (node (node (lf 90119) (lf 981870486714155036) (lf 90119) (lf 90119)) (node (lf 3825541129) (lf 14965833788) (lf 3825541129) (lf 3825541129)) (lf 53332555767885) (lf 3391773)) (node (node (lf 81000834017446539126980612) (lf 819754093865517108) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524332597) (lf 97860561813512) (lf 64325524332597) (lf 64325524332597)) (lf 7047274567) (lf 3277149)) (node (node (lf 99516339626117) (lf 119852807913548) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570745373) (lf 8117369114535909539860) (lf 68723570745373) (lf 68723570745373)) (lf 16846315731) (lf 5637767203)) (node (node (lf 121506572181645) (lf 1004418175020449804) (lf 121506572181645) (lf 121506572181645)) (node (lf 133605361377491) (lf 8117477220718175928376) (lf 133605361377491) (lf 133605361377491)) (lf 2072701) (lf 6641602569237720039448))) (node (node (node (lf 1089541) (lf 6715425583125804515368) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 120952655151172) (lf 15772115115) (lf 15772115115)) (lf 139103053766813) (lf 3359031)) (node (node (lf 5301723147) (lf 123157516910646) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855654) (lf 990907372917112840) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13282196226605860028456) (lf 3309929)) (node (node (lf 12282159239) (lf 981902372551442516) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 945837291111743508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104664576181) (lf 8264843985735028801552)) (node (node (lf 1269903) (lf 1004413777510744084) (lf 1269903) (lf 1269903)) (node (lf 64327672045589) (lf 990902974870536262) (lf 64327672045589) (lf 64327672045589)) (lf 1056879) (lf 10201169944))) (node (node (node (lf 4765048839) (lf 1134999473396219944) (lf 4765048839) (lf 4765048839)) (node (lf 15973269646) (lf 122609103339594) (lf 15973269646) (lf 15973269646)) (lf 1827023) (lf 3342661)) (node (node (lf 87970662170764) (lf 9298140900131284402234) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772715033) (lf 765688909446594572) (lf 31339772715033) (lf 31339772715033)) (lf 16108044460) (lf 3375485)) (node (node (lf 1269787) (lf 122609103093823) (lf 1269787) (lf 1269787)) (node (lf 1053962173196812426) (lf 8117396146029278461990) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577781975) (lf 102264245534736)) (node (node (lf 1008894837687255184) (lf 1004403883382341674) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 2039961) (lf 8658067577) (lf 1008889885857841176))) (node (node (node (lf 9597722763) (lf 131952938975276) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 76969840574472) (lf 133603213615283) (lf 133603213615283)) (lf 843811) (lf 3162451)) (node (node (lf 7748434236364146507923) (lf 15033172052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424494424216) (lf 1098955282677465100) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1974385) (lf 11543273516)) (node (node (lf 1286173) (lf 14966128648) (lf 1286173) (lf 1286173)) (node (lf 1695889) (lf 1098976173398392882) (lf 1695889) (lf 1695889)) (lf 1153058410315284664) (lf 8265069165716397735952)) (node (node (lf 12282306727) (lf 1004423675128807474) (lf 12282306727) (lf 12282306727)) (lf 9224371956933029675210) (lf 3318163) (lf 810733699934355484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896134290838605381660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 122609103093820) (lf 12416524455) (lf 12416524455)) (lf 53332555702301) (lf 3490079)) (node (node (lf 95117487743115) (lf 117659824472116) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622771) (lf 909828284765110280) (lf 12416622771) (lf 12416622771)) (lf 16040911015) (lf 3408225)) (node (node (lf 810731505810817156) (lf 981902372551442508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516151) (lf 7453313349478921994260) (lf 516151) (lf 516151)) (lf 2007157) (lf 6641512492847125954576)) (node (node (lf 990879889489084556) (lf 76972794044428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 981902380672499858) (lf 134148203774012) (lf 981902380672499858) (lf 981902380672499858)) (lf 68727329235005) (lf 8043555118842196099096))) (node (node (node (lf 1409392645) (lf 102265856147496) (lf 1409392645) (lf 1409392645)) (node (lf 4094009387) (lf 134155384815684) (lf 4094009387) (lf 4094009387)) (lf 1135030266232520860) (lf 3359035)) (node (node (lf 1187983) (lf 1008906378532192310) (lf 1187983) (lf 1187983)) (node (lf 135802102669491) (lf 6789068428839538032652) (lf 135802102669491) (lf 135802102669491)) (lf 1958123) (lf 3482023)) (node (node (lf 1253401) (lf 1117012562409111636) (lf 1253401) (lf 1253401)) (node (lf 12027736546106338197510) (lf 1098959680724058132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 138554908754100) (lf 8264898028930557345808)) (node (node (lf 1826959) (lf 81370840555540) (lf 1826959) (lf 1826959)) (node (lf 47834326425623) (lf 990907373722501202) (lf 47834326425623) (lf 47834326425623)) (lf 115457138689183988937637950) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 98967589650476) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583670289) (lf 1004423677276291154) (lf 7583670289) (lf 7583670289)) (lf 12987084341976450695200) (lf 3342663)) (node (node (lf 5570224147) (lf 14362001484) (lf 5570224147) (lf 5570224147)) (node (lf 66524279119913) (lf 828739301277106188) (lf 66524279119913) (lf 66524279119913)) (lf 7584211051) (lf 3539325)) (node (node (lf 6107144219) (lf 76972189384712) (lf 6107144219) (lf 6107144219)) (node (lf 51132458688525) (lf 828755793951522858) (lf 51132458688525) (lf 51132458688525)) (lf 2039929) (lf 9664364560)) (node (node (lf 12148121769) (lf 909820589593149482) (lf 12148121769) (lf 12148121769)) (lf 67626206978123) (lf 8658034785) (lf 9298140881439586730008))) (node (node (node (lf 11476787339) (lf 963864884029259820) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620331187) (lf 81367887151112) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1990887) (lf 3408215)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 1098955282677530636) (lf 102816283967642) (lf 102816283967642)) (lf 1990771) (lf 13087752250)) (node (node (lf 33537050976269) (lf 801717705861644300) (lf 33537050976269) (lf 33537050976269)) (node (lf 1974417) (lf 909828284765143096) (lf 1974417) (lf 1974417)) (lf 8255266907) (lf 9298140877041540218896)) (node (node (lf 12282290311) (lf 101161445654584) (lf 12282290311) (lf 12282290311)) (lf 9224371956382669815962) (lf 3260681) (lf 102265050841116)))) (node (node (node (node (lf 1597573) (lf 1134992876326518812) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 14966128700) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 68725718556701) (lf 3309863)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573461) (lf 120952453562376) (lf 134702322573461) (lf 134702322573461)) (lf 66527500754985) (lf 3514795)) (node (node (lf 5838675991) (lf 1135026961187029068) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 9002839851673342902292) (lf 614467) (lf 614467)) (lf 66528305913909) (lf 684626313297985552)) (node (node (lf 270351) (lf 1004400583371014164) (lf 270351) (lf 270351)) (node (lf 51132995625029) (lf 111055641034820) (lf 51132995625029) (lf 51132995625029)) (lf 14020102025498824769596) (lf 810731501447970840))) (node (node (node (lf 1155205) (lf 117659019165736) (lf 1155205) (lf 1155205)) (node (lf 11611234445) (lf 120952655151174) (lf 11611234445) (lf 11611234445)) (lf 1826911) (lf 3326269)) (node (node (lf 1187857) (lf 12482936890) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 8117234002149041668108) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16040943819) (lf 3309941)) (node (node (lf 10330320810210796666888) (lf 8265123247394833252438) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 58829979639883) (lf 9002956945263654748180) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 774698306382430224)) (node (node (lf 6509830173) (lf 1004403883113906214) (lf 6509830173) (lf 6509830173)) (lf 16577650899) (lf 2105567) (lf 83568521478168))) (node (node (node (lf 9740061028098481635332) (lf 102266124582956) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439284441139) (lf 120953259155548) (lf 32439284441139) (lf 32439284441139)) (lf 17248821469) (lf 3293515)) (node (node (lf 10134659219) (lf 16643981388) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 7748461250260765179916) (lf 101717107974297) (lf 101717107974297)) (lf 16175194347) (lf 3506559)) (node (node (lf 10537361547) (lf 6375899144) (lf 10537361547) (lf 10537361547)) (node (lf 61028197556295) (lf 990885382684377130) (lf 61028197556295) (lf 61028197556295)) (lf 13872528070710259515496) (lf 136349106503696)) (node (node (lf 98967590600836) (lf 1098971775352168490) (lf 98967590600836) (lf 98967590600836)) (lf 104576584825608357357895706) (lf 17249050849) (lf 756690504942682140))) (node (node (node (lf 13624500363) (lf 1135001672419475500) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1098959680723648520) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 3359067)) (node (node (lf 83418980840614172431630340) (lf 138553498501216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504349) (lf 8117513225325939146764) (lf 33539064504349) (lf 33539064504349)) (lf 8255332403) (lf 688195)) (node (node (lf 85837127537679366701088780) (lf 122604942229516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033618231379) (lf 1098979471933276216) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003) (lf 702645109854011416)) (node (node (lf 1035927981128999046) (lf 909828286174543928) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68725987057755) (lf 3326221) (lf 10469670940)))) (node (node (node (node (lf 1204363) (lf 94569274638376) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 111057050353732) (lf 15772000427) (lf 15772000427)) (lf 105181121531399715726983196) (lf 3244337)) (node (node (lf 774704907479523466) (lf 1135006070465986612) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443154581) (lf 120952453627912) (lf 16443154581) (lf 16443154581)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 10268893319) (lf 963883575726997582) (lf 10268893319) (lf 10268893319)) (node (lf 55531042086981) (lf 945837291111677972) (lf 55531042086981) (lf 55531042086981)) (lf 112434528969722038816768052) (lf 6715317483540607893520)) (node (node (lf 1319063) (lf 122605479165972) (lf 1319063) (lf 1319063)) (node (lf 46734814781461) (lf 1098993765584617540) (lf 46734814781461) (lf 46734814781461)) (lf 141304224719069) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (node (lf 11476983951) (lf 1004418179181199434) (lf 11476983951) (lf 11476983951)) (lf 778319) (lf 3195205)) (node (node (lf 1140957193) (lf 136351925076026) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 6567806579146423091212) (lf 1515577) (lf 1515577)) (lf 16980467885) (lf 3449251)) (node (node (lf 12416393367) (lf 14965792776) (lf 12416393367) (lf 12416393367)) (node (lf 99740291233317385788735498) (lf 765703203097755686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775) (lf 810727103401459728)) (node (node (lf 10805813401) (lf 1004413778718703654) (lf 10805813401) (lf 10805813401)) (lf 2040023) (lf 2023663) (lf 927825091759816728))) (node (node (node (lf 2885804043) (lf 11543412780) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 666609712007053320) (lf 102816619602099) (lf 102816619602099)) (lf 876645) (lf 3359055)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280873) (lf 76970377838604) (lf 136901614280873) (lf 136901614280873)) (lf 1958123) (lf 13087473688)) (node (node (lf 14698111123) (lf 122609640030216) (lf 14698111123) (lf 14698111123)) (node (lf 16040714443) (lf 8117477213021594533930) (lf 16040714443) (lf 16040714443)) (lf 16712130745) (lf 981863889644388368)) (node (node (lf 12081004676) (lf 122607492431922) (lf 12081004676) (lf 12081004676)) (lf 138003542139083) (lf 3187075) (lf 94568469331996))) (node (node (node (lf 42333143965709) (lf 1008900880974118956) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 91266444738568) (lf 33538661834773) (lf 33538661834773)) (lf 7852564549) (lf 3490139)) (node (node (lf 99516071190675) (lf 963883575726948428) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860061) (lf 765693304540315668) (lf 68723570860061) (lf 68723570860061)) (lf 16443662547) (lf 15033983072)) (node (node (lf 85837127663781805736230924) (lf 122604942311436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 63227757748243) (lf 990893079265837112) (lf 63227757748243) (lf 63227757748243)) (lf 16846250203) (lf 6346436649659320827928)) (node (node (lf 7046766631) (lf 1004423675531460664) (lf 7046766631) (lf 7046766631)) (lf 51133398294557) (lf 3293461) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 1008892084881031196) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 6375915580) (lf 7046897705) (lf 7046897705)) (lf 68725987057749) (lf 3522845)) (node (node (lf 81000834017453136196747268) (lf 102266661453876) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 101159096745992) (lf 64325255864341) (lf 64325255864341)) (lf 7047274535) (lf 3342685)) (node (node (lf 6641530511650192507012) (lf 123151745450060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11658900734477227950124) (lf 828743699323617300) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 16846315699) (lf 5756068777307456864272)) (node (node (lf 720662262378037388) (lf 990868890009985036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 133605092909203) (lf 9002956965054864048184) (lf 133605092909203) (lf 133605092909203)) (lf 68727732084829) (lf 94568200896536))) (node (node (node (lf 872488965) (lf 98967321215016) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 122610311200836) (lf 15771984011) (lf 15771984011)) (lf 139103322218653) (lf 3424567)) (node (node (lf 5301723143) (lf 131953610063926) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 1098993765584617480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925227) (lf 3342697)) (node (node (lf 14429642887) (lf 1008923970718318676) (lf 14429642887) (lf 14429642887)) (node (lf 47834057990151) (lf 990873288056537108) (lf 47834057990151) (lf 47834057990151)) (lf 139104933028021) (lf 6346436645261274316816)) (node (node (lf 1826971) (lf 1004418175557320724) (lf 1826971) (lf 1826971)) (node (lf 64327135043605) (lf 8117513259410799607882) (lf 64327135043605) (lf 64327135043605)) (lf 1056863) (lf 10201235480))) (node (node (node (lf 11208351879) (lf 927833887852838952) (lf 11208351879) (lf 11208351879)) (node (lf 130853293572238) (lf 1098989367538212938) (lf 130853293572238) (lf 130853293572238)) (lf 1843297) (lf 3162439)) (node (node (lf 1204243) (lf 9298167921729048674362) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 9002776796880513089548) (lf 66524279136297) (lf 66524279136297)) (lf 16913350828) (lf 3391869)) (node (node (lf 1946378259) (lf 122609640030271) (lf 1946378259) (lf 1946378259)) (node (lf 8634058124478159274122) (lf 828753597881057318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781943) (lf 837748701165731856)) (node (node (lf 319523) (lf 122606955495466) (lf 319523) (lf 319523)) (lf 136354475983000) (lf 8658067569) (lf 1134990677303263256))) (node (node (node (lf 10403029131) (lf 136350985551916) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 990868890009567240) (lf 133602945163411) (lf 133602945163411)) (lf 942187) (lf 3227987)) (node (node (lf 1220629) (lf 16107044948) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 945832893065232396) (lf 33539064487979) (lf 33539064487979)) (lf 1657395039200723048) (lf 13087637548)) (node (node (lf 51129237069845) (lf 666609717040283660) (lf 51129237069845) (lf 51129237069845)) (node (lf 15101190289) (lf 990889780730953778) (lf 15101190289) (lf 15101190289)) (lf 2056315) (lf 1116971880478834704)) (node (node (lf 11342766215) (lf 122607492726834) (lf 11342766215) (lf 11342766215)) (lf 8191345281055680184474) (lf 3326211) (lf 810733700471226396)))) (node (node (node (node (lf 1106053) (lf 8265069172313467502620) (lf 1106053) (lf 1106053)) (node (lf 12349415590) (lf 122609640030268) (lf 12349415590) (lf 12349415590)) (lf 68725987057693) (lf 3522847)) (node (node (lf 95118293049483) (lf 123157382692916) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 990893079265738760) (lf 134702591025331) (lf 134702591025331)) (lf 16577781927) (lf 3440993)) (node (node (lf 810733704834072708) (lf 1008923970718318668) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 7748461254658811691028) (lf 1597507) (lf 1597507)) (lf 68727329415253) (lf 6715299469142098378768)) (node (node (lf 990878240020267148) (lf 122604942589964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1089988771729391762) (lf 990907372917112892) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 14020102025499227619420) (lf 8264916047727113371672))) (node (node (node (lf 4630618117) (lf 837761894768394280) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 122609103093830) (lf 3020251149) (lf 3020251149)) (lf 1135030266232520860) (lf 3506491)) (node (node (lf 1171595) (lf 963870381587464246) (lf 1171595) (lf 1171595)) (node (lf 135802102669479) (lf 666609714691473420) (lf 135802102669479) (lf 135802102669479)) (lf 2056427) (lf 3178869)) (node (node (lf 13745439023113) (lf 1135030259721961556) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504384708614) (lf 7748542319452104507412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138555110105268) (lf 8855193839290336739344)) (node (node (lf 999887088542466190) (lf 122605479460884) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12618104422856248672326) (lf 9003002015344788996178) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2105595) (lf 131951596797976))) (node (node (node (lf 13745036271621) (lf 810742496564248620) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583637521) (lf 115455701016658) (lf 7583637521) (lf 7583637521)) (lf 1585337444088922144) (lf 3162443)) (node (node (lf 5570256915) (lf 14630469708) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 828739301813977100) (lf 66524279119897) (lf 66524279119897)) (lf 7584211047) (lf 3359103)) (node (node (lf 3959644179) (lf 122604941836296) (lf 3959644179) (lf 3959644179)) (node (lf 51132458639373) (lf 93463052255274) (lf 51132458639373) (lf 51132458639373)) (lf 66528440393833) (lf 119856431841296)) (node (node (lf 11611218053) (lf 1004413778987139114) (lf 11611218053) (lf 11611218053)) (lf 67626072694859) (lf 8657969249) (lf 9298167903037351002136))) (node (node (node (lf 13624270987) (lf 981879282807177260) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177462849682) (lf 81368424022024) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1892547) (lf 3424599)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451504287914) (lf 990868890010042380) (lf 137451504287914) (lf 137451504287914)) (lf 7852679251) (lf 1597516)) (node (node (lf 51129237020685) (lf 1004400582834143244) (lf 51129237020685) (lf 51129237020685)) (node (lf 16175079569) (lf 945857082320977976) (lf 16175079569) (lf 16175079569)) (lf 8255135803) (lf 9298167898639304491024)) (node (node (lf 15503646887) (lf 122607895085112) (lf 15503646887) (lf 15503646887)) (lf 1810525) (lf 3293449) (lf 9297996768450533867548)))) (node (node (node (node (lf 1138823) (lf 8265123215508996046876) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 134155384815676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725718491165) (lf 3162411)) (node (node (lf 95118293049477) (lf 98961684267060) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622741) (lf 6979813384) (lf 12416622741) (lf 12416622741)) (lf 66528037642341) (lf 3539297)) (node (node (lf 5838659603) (lf 1117015860944044108) (lf 5838659603) (lf 5838659603)) (node (lf 680003) (lf 81368424349716) (lf 680003) (lf 680003)) (lf 68727329169461) (lf 8264825971336519286800)) (node (node (lf 221207) (lf 1004403881905946644) (lf 221207) (lf 221207)) (node (lf 64327672045651) (lf 990902974870536260) (lf 64327672045651) (lf 64327672045651)) (lf 16980599029) (lf 8043591147639215128600))) (node (node (node (lf 1220741) (lf 123156577386536) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 122610311200838) (lf 1417387) (lf 1417387)) (lf 794719) (lf 3350935)) (node (node (lf 9346855575561) (lf 117660227125306) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685277846) (lf 9002677717688710758412) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15772246187) (lf 3252619)) (node (node (lf 10330428900450345598996) (lf 9150593986731289870426) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99739700883462732043010058) (lf 990873288862040084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 8264916043329066860560)) (node (node (lf 2214797329) (lf 122606687060006) (lf 2214797329) (lf 2214797329)) (lf 14430134423) (lf 2056439) (lf 981868287690899480))) (node (node (node (lf 9740061028098951421956) (lf 8043618180232095678508) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 63225878437907) (lf 122610311299164) (lf 63225878437907) (lf 63225878437907)) (lf 2105569) (lf 3342667)) (node (node (lf 10403094675) (lf 16912449612) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 8117396131735627300876) (lf 136901614297269) (lf 136901614297269)) (lf 16175194343) (lf 3539327)) (node (node (lf 12550643867) (lf 14965833736) (lf 12550643867) (lf 12550643867)) (node (lf 43435743043599) (lf 93465468174378) (lf 43435743043599) (lf 43435743043599)) (lf 13872528070710259515448) (lf 138548129792016)) (node (node (lf 12081004712) (lf 1099000916034355242) (lf 12081004712) (lf 12081004712)) (lf 121510733439179) (lf 17249018097) (lf 8264898035527627112476))) (node (node (node (lf 7453250302387237781643) (lf 927836086876094508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 765703198936973320) (lf 33538930286643) (lf 33538930286643)) (lf 133056612319426) (lf 3391835)) (node (node (lf 83418980840616371454885892) (lf 136355548954736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860085) (lf 9002956940865608237068) (lf 68723570860085) (lf 68723570860085)) (lf 7718199347) (lf 1597524)) (node (node (lf 85837127663781805736280084) (lf 76972189843468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834460741651) (lf 101159767932984) (lf 47834460741651) (lf 47834460741651)) (lf 16980598971) (lf 8043483061248158040088)) (node (node (lf 1384489) (lf 1004413779926663224) (lf 1384489) (lf 1384489)) (lf 53332555816989) (lf 3457297) (lf 117658213859356)))) (node (node (node (node (lf 1597579) (lf 774711499985092648) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 122609103093828) (lf 102815948431499) (lf 102815948431499)) (lf 105181121517887267174711324) (lf 3162419)) (node (node (lf 774704907278172292) (lf 12214435894) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319124) (lf 134148203773960) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 13282160193960349040680) (lf 3342691)) (node (node (lf 12282175639) (lf 1008919572671791182) (lf 12282175639) (lf 12282175639)) (node (lf 11953868503918561476612) (lf 990873288056471572) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 112434676543674628493180980) (lf 85771570872336)) (node (node (lf 1319055) (lf 81370236370964) (lf 1319055) (lf 1319055)) (node (lf 64327135158293) (lf 120953259130948) (lf 64327135158293) (lf 64327135158293)) (lf 17249050845) (lf 819738700702728216))) (node (node (node (lf 4764803079) (lf 92364614500392) (lf 4764803079) (lf 4764803079)) (node (lf 11409866894) (lf 990902975072010314) (lf 11409866894) (lf 11409866894)) (lf 1843423) (lf 3227973)) (node (node (lf 10035172900632860393480) (lf 138550948364346) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 6789167508031340363788) (lf 31339772813353) (lf 31339772813353)) (lf 16980517037) (lf 3506553)) (node (node (lf 10805780629) (lf 122605479125012) (lf 10805780629) (lf 10805780629)) (node (lf 1053962173398212802) (lf 828753594928267302) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130743) (lf 100065222246416)) (node (node (lf 10805813393) (lf 1004418176765280294) (lf 10805813393) (lf 10805813393)) (lf 1761433) (lf 2023647) (lf 8265069170114444247064))) (node (node (node (lf 5033287691) (lf 117659287601196) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 747674506507681800) (lf 100617462112403) (lf 100617462112403)) (lf 876647) (lf 3457359)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628740264) (lf 945832893065166860) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 16040911055) (lf 13087506460)) (node (node (lf 12550627467) (lf 120952655151112) (lf 12550627467) (lf 12550627467)) (node (lf 1071978770998050958) (lf 828760191998033970) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17249018101) (lf 1008885487811264528)) (node (node (lf 1368103) (lf 122607492448306) (lf 1368103) (lf 1368103)) (lf 138003407855819) (lf 3195139) (lf 774704903452196892))) (node (node (node (lf 42334217707533) (lf 8265123224305089069100) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524299827) (lf 93462515236872) (lf 64325524299827) (lf 64325524299827)) (lf 1892455) (lf 3539291)) (node (node (lf 99516339626131) (lf 981897974504865868) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661785629) (lf 9002776801278559600660) (lf 33538661785629) (lf 33538661785629)) (lf 16443662515) (lf 16107724912)) (node (node (lf 86322065875085) (lf 909804096918732812) (lf 86322065875085) (lf 86322065875085)) (node (lf 102158438020456222141603906) (lf 1098979471933341752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846250171) (lf 92369177608216)) (node (node (lf 31338833174537) (lf 101162049855544) (lf 31338833174537) (lf 31338833174537)) (lf 68725718605901) (lf 3326229) (lf 138548935098396))))) (node (node (node (node (node (lf 155659) (lf 1116978477548535836) (lf 155659) (lf 155659)) (node (lf 7046766601) (lf 14965850172) (lf 7046766601) (lf 7046766601)) (lf 53332555767837) (lf 3359007)) (node (node (lf 81000834017453136398098436) (lf 12080218164) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325524299797) (lf 101159633616904) (lf 64325524299797) (lf 64325524299797)) (lf 7449927751) (lf 3318163)) (node (node (lf 702645114753925252) (lf 136347495596108) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11658900734476825231388) (lf 828743699860488212) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 16309182643) (lf 6198790635077291409424)) (node (node (lf 8117288054694580748428) (lf 990868890211549196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133605361344659) (lf 990893080071340088) (lf 133605361344659) (lf 133605361344659)) (lf 68727732084797) (lf 774702703892070424))) (node (node (node (lf 1409359877) (lf 810740297004122152) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204810) (lf 6980100164) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 138553499295962) (lf 3506487)) (node (node (lf 9731956875) (lf 136351656640566) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 1098999263142838280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449960523) (lf 3285391)) (node (node (lf 14429905047) (lf 1117010363385823316) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854511682) (lf 81370840334356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 138555110105330) (lf 6862945479326081286160)) (node (node (lf 1237135) (lf 990873288258060308) (lf 1237135) (lf 1237135)) (node (lf 1761367) (lf 945866979402203210) (lf 1761367) (lf 1761367)) (lf 1007735) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 963862685006069800) (lf 11208417415) (lf 11208417415)) (node (lf 3020234769) (lf 1099000918181838922) (lf 3020234769) (lf 3020234769)) (lf 1585320401457348640) (lf 3227975)) (node (node (lf 3422724115) (lf 9298276008120105762874) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 6789203536828359393292) (lf 66524279136281) (lf 66524279136281)) (lf 16913399980) (lf 3416479)) (node (node (lf 1946378251) (lf 122610311200831) (lf 1946378251) (lf 1946378251)) (node (lf 51132458688581) (lf 91266444918822) (lf 51132458688581) (lf 51132458688581)) (lf 16577650871) (lf 8264979093723850162192)) (node (node (lf 352291) (lf 93464864260138) (lf 352291) (lf 352291)) (lf 1794139) (lf 8658067553) (lf 8265123213309972791320))) (node (node (node (lf 11476770955) (lf 138550008840236) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 76972793364488) (lf 133603213598867) (lf 133603213598867)) (lf 106994141370981130044981282) (lf 3277139)) (node (node (lf 29138736029715) (lf 16643981396) (lf 29138736029715) (lf 29138736029715)) (node (lf 94905178124558541550665754) (lf 990868890010025996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1974511) (lf 13087703092)) (node (node (lf 33537319477261) (lf 1004384090159480844) (lf 33537319477261) (lf 33537319477261)) (node (lf 1974497) (lf 101159633649720) (lf 1974497) (lf 1974497)) (lf 8389615707) (lf 1134986279256752144)) (node (node (lf 15503532199) (lf 1099000916571226162) (lf 15503532199) (lf 15503532199)) (lf 9224371956933029675162) (lf 3178761) (lf 8264952078723155656732)))) (node (node (node (node (lf 1138821) (lf 981870486714220572) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 122610311200828) (lf 1400875) (lf 1400875)) (lf 68725718556749) (lf 3162407)) (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170901) (lf 101162049536008) (lf 12148170901) (lf 12148170901)) (lf 135255904018598) (lf 3473761)) (node (node (lf 810733705035423876) (lf 1135024762163740748) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 565315) (lf 8117396136133673811988) (lf 565315) (lf 565315)) (lf 68727597867093) (lf 6862873421732043227152)) (node (node (lf 990879889489035404) (lf 1099000914021089292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1089990970752647314) (lf 120953259130940) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672658288700) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 11274911784) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 115455096930374) (lf 33538124898317) (lf 33538124898317)) (lf 138553297944732) (lf 3522875)) (node (node (lf 1171591) (lf 12482871354) (lf 1171591) (lf 1171591)) (node (lf 135801968418983) (lf 666609715228344332) (lf 135801968418983) (lf 135801968418983)) (lf 1925323) (lf 3195253)) (node (node (lf 18143619751945) (lf 1117024657037197396) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 9002920916466635718676) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 9297915697060171284496)) (node (node (lf 2214830105) (lf 1099000914557960212) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248672278) (lf 1098999263142936668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105591) (lf 136349643374616))) (node (node (node (lf 22541666230281) (lf 100067101294636) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369155862324903952) (lf 122609640210514) (lf 1369155862324903952) (lf 1369155862324903952)) (lf 1843421) (lf 3244363)) (node (node (lf 5570453523) (lf 15033172044) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 828739301948194828) (lf 66524279021593) (lf 66524279021593)) (lf 7584211023) (lf 3383707)) (node (node (lf 6107389979) (lf 122607894986760) (lf 6107389979) (lf 6107389979)) (node (lf 1495245658989871172) (lf 909820588183748650) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 70926621122665) (lf 123154966773776)) (node (node (lf 12148088965) (lf 1004423674591936554) (lf 12148088965) (lf 12148088965)) (lf 50033349713947) (lf 17249050873) (lf 92369446043676))) (node (node (node (lf 11476885643) (lf 1008900880974053420) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376486105234) (lf 945837291111350280) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1990891) (lf 3490135)) (node (node (lf 46732801187861) (lf 123159932829786) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504287898) (lf 8117477196528920117260) (lf 137451504287898) (lf 137451504287898)) (lf 7852679219) (lf 13826023502)) (node (node (lf 51131384569877) (lf 828739303625916428) (lf 51131384569877) (lf 51131384569877)) (node (lf 131956429406352) (lf 990893079265771576) (lf 131956429406352) (lf 131956429406352)) (lf 16980599027) (lf 6346382606463792283672)) (node (node (lf 15503515783) (lf 101161445670968) (lf 15503515783) (lf 15503515783)) (lf 53332555817045) (lf 3326217) (lf 10469605404)))) (node (node (node (node (lf 1204359) (lf 9298140883638609985564) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 6375915588) (lf 12550774955) (lf 12550774955)) (lf 105181121531399715726983244) (lf 3244331)) (node (node (lf 702640716170477700) (lf 981883680853688372) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187381) (lf 134148203708424) (lf 16443187381) (lf 16443187381)) (lf 66528037642281) (lf 3162467)) (node (node (lf 5838921751) (lf 1135030259721961548) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 81368558567444) (lf 1663171) (lf 1663171)) (lf 112434676557187077582389332) (lf 6198808649475800924176)) (node (node (lf 86441664369572614215221262) (lf 122605479100436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995624981) (lf 111057654333508) (lf 51132995624981) (lf 51132995624981)) (lf 16980599005) (lf 8264952076524132401176))) (node (node (node (lf 1006706695) (lf 131952670539816) (lf 1006706695) (lf 1006706695)) (node (lf 11611234445) (lf 134155384815686) (lf 11611234445) (lf 11611234445)) (lf 778331) (lf 3547567)) (node (node (lf 1140973577) (lf 123157785346106) (lf 1140973577) (lf 1140973577)) (node (lf 1107986675685179542) (lf 6789149493632830849036) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16980517099) (lf 3375481)) (node (node (lf 10330428900450345598984) (lf 9298276025712291807322) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99740291179273090748661770) (lf 9003001981259928535060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130803) (lf 9150359758868735950864)) (node (node (lf 6509830169) (lf 122606687125542) (lf 6509830169) (lf 6509830169)) (lf 1108007568553951382) (lf 2056431) (lf 1008889885857775640))) (node (node (node (lf 2885787659) (lf 11543347244) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 1099000919389798492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1843361) (lf 3375437)) (node (node (lf 12013707411) (lf 13825114190) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 828739304229896204) (lf 101717107875993) (lf 101717107875993)) (lf 1974511) (lf 1597475)) (node (node (lf 14698127515) (lf 14965850120) (lf 14698127515) (lf 14698127515)) (node (lf 12322848423038629232654) (lf 1098971775351881770) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13872528070710259417144) (lf 79170474967056)) (node (node (lf 11544100996) (lf 1004403883919212594) (lf 11544100996) (lf 11544100996)) (lf 138003542139091) (lf 17249018081) (lf 9297915703657241051164))) (node (node (node (lf 1155085) (lf 8265069181109560524844) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 828753594659684360) (lf 31339638579221) (lf 31339638579221)) (lf 7852597349) (lf 3440987)) (node (node (lf 83418980840616371656237060) (lf 138555109113976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064438813) (lf 990868890815528972) (lf 33539064438813) (lf 33539064438813)) (lf 16577896691) (lf 14362894422)) (node (node (lf 85837127663781805736280076) (lf 122604942295052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 63228026216531) (lf 909828284765208632) (lf 63228026216531) (lf 63228026216531)) (lf 16846315739) (lf 8264843990133075312664)) (node (node (lf 3825541159) (lf 1004418177973239864) (lf 3825541159) (lf 3825541159)) (lf 51133398294605) (lf 3424531) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 8264916056523206393896) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 115455096930372) (lf 129205167038635) (lf 129205167038635)) (lf 139103322218715) (lf 3227955)) (node (node (lf 774704907479523460) (lf 12214501430) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 120952453644296) (lf 1499191) (lf 1499191)) (lf 13282196222757368004648) (lf 3178857)) (node (node (lf 12282159251) (lf 8265105228598277226574) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 81370840268820) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 139104933028083) (lf 702640711807500304)) (node (node (lf 1826977) (lf 122605479182356) (lf 1826977) (lf 1826977)) (node (lf 64327672045637) (lf 1098999263142838340) (lf 64327672045637) (lf 64327672045637)) (lf 16980549853) (lf 102264782405656))) (node (node (node (lf 2617368583) (lf 1008898681950797864) (lf 2617368583) (lf 2617368583)) (node (lf 15973302438) (lf 1004423676739420234) (lf 15973302438) (lf 15973302438)) (lf 1827035) (lf 3260741)) (node (node (lf 9731956877) (lf 1116994970222952506) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813337) (lf 765688907030675468) (lf 31339772813337) (lf 31339772813337)) (lf 16913400042) (lf 3187075)) (node (node (lf 12416393365) (lf 14965833791) (lf 12416393365) (lf 12416393365)) (node (lf 981897982089117834) (lf 828753595465138214) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577880279) (lf 819734302656217104)) (node (node (lf 15100813469) (lf 1004423674323501094) (lf 15100813469) (lf 15100813469)) (lf 2040033) (lf 1958111) (lf 9298086838244058185752))) (node (node (node (lf 2885902347) (lf 119858310889516) (lf 2885902347) (lf 2885902347)) (node (lf 133602945179827) (lf 765688905285599240) (lf 133602945179827) (lf 133602945179827)) (lf 942183) (lf 3490127)) (node (node (lf 14161240211) (lf 14362001492) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424628740248) (lf 990868890009960460) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1958119) (lf 92364614205475)) (node (node (lf 14698111115) (lf 122610311200776) (lf 14698111115) (lf 14698111115)) (node (lf 1843407) (lf 9002839868166017318962) (lf 1843407) (lf 1843407)) (lf 16712114361) (lf 1080943082922934288)) (node (node (lf 10847144904496058220550) (lf 909824987639660594) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 120410684874907) (lf 3219847) (lf 8264916049926136627228))) (node (node (node (lf 42334217805837) (lf 9298167914032467279916) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 990885382684229640) (lf 64324987412501) (lf 64324987412501)) (lf 7449944167) (lf 3178845)) (node (node (lf 86321931657349) (lf 1008919572671742028) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570810925) (lf 6789203541226405904404) (lf 68723570810925) (lf 68723570810925)) (lf 16577880275) (lf 16644595832)) (node (node (lf 88521223348365) (lf 1004413776973873164) (lf 88521223348365) (lf 88521223348365)) (node (lf 102158438002440724053245970) (lf 990893079265853496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846119099) (lf 756688305382555672)) (node (node (lf 57728185999399) (lf 122607895380024) (lf 57728185999399) (lf 57728185999399)) (lf 51133398229021) (lf 3424537) (lf 85767544733724))))))
set_option maxRecDepth 524288 in
private def p18532 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31f2363c4d7047d09be070850704dd1b16006801702191afe21a8bd08d7706cc5f644498b96112235ac43718b91ac60148c108d572eb445346a9861e2fc2349c02f181119ee2548bfc8c6f00bc5ee4211838e084210ac1c70429084e0e3821286770c4c19d432786220c9a196c31106590a9e18582a683c307140f041df838a077a19bc313066d0a8e18582a284b3072412c431f861e0c7a191c30f06450dfe18a837e86530c44194432b86220caa1bec31506f90f4e21b83d286b310ec1ac46038c6e180a317c6370c5d18a631b8628832f1a4c0cb465f8d26197a31ac6930cf518063498600801718d400546338c6a18ca2f9c6350be517be31a85ee8d4f1aac354465d8d561972068c6bb01a119b635d866c8d3b1b1c36246758d8e19d2306c6cf0c19179636785e48ce71b3c33946698d9e19a232dc6cf0cb518ae367862a8c471b3c311469b8d4e1ac2341c6a70d051a0635a86808c9f1ad4327461b8d6a186a305c6bf0c15176635f85d88cc71afc33145ab8daa16aa34cc6d30b551a5e36885aa8c1b1b342d544678d32119a305c69708cd182634e84668c0f1a6c23341978c16065a301c60d032d17de30481968bcb181c0cb40d18bee0342005c5e5001517762ee800a8bb31764005444b836610d4225868b0d8e180c0a481750d8a15a42c786890d9e18ac13f82e786120b9a174c30905d10f4621b83d0875b10e41d643af88720eba1d8c43907610d5e21d8356866b0c4c19a433986260ce21c0c315070131f621a8448888f10d42234c67887e319a087c43f021d30fe18c8c3e981f12a46074069862e01a25fac50717e92f9e18b8be697ab0c3c5ea4be9862e2fa2360c3110d812eee2118bba8d4300d4350435d88860d721f1c43f07c50d1618b8344867f0c5c19f433d862e0cf21c4c31907110e4618c839087170c641c543b788820eda1a0c31706810d0e18b8342871f0c641c743eb887e0faa1f3c43f07cd0f9621f83e487d310fc1f44c3b863230ea63dc13518f31a342ffc6bb0bfd31de0f9848b048131d61ec81ac98e700bc190466f8d2619ba312c6bb0c4931c610b82ea98df05540c24c6d8a360c84359c6410d6531ae0638c508bf717ec3594c69896e11d2633c15f021d319605780ad00410c8618783208ea3047415a4249848e09243a84c638ae6108c2d0438d86320e32630c14902e9317e1ce8b988c0b18dc3024c5d829e15b41b983d098b715d4176444d886a113262cc4d509a611d262bc11d0561154e21a85cb0892154c62ac68d0d731aec35c4c53886a06cc2038448975b2eb43be82c710512eb616782c50f35296e5d68c5302de05c452d4c5394e205ac5324bad94d6298c0b68a92973f2cdc5cf839b17593146187802f01e6301c190438d8a0e0e32453c8a70f5d30ce61987fa989f054c0468184989b26bc528839b14550e36070838c9897312c40c8403100d312e20384111229312656e8aad07362b6a619cc3310c9311e019823903ad11b6236801903e531160cc81a10281186631a8618914f20e416188a69887067c0d48140988330d40dd81a1031130fe06c838e987b110421e83c4987710fc22083889873123424585c0986f085c17642578392095a61ac1bb028130ce17b88ba98630c6406c838c985f15d41774c2d86320e32615c1d7185312ec23a4c27890600f424f80530d0f1a8c2f6c6870bd930962ba82f0984705540c54c21896a01cc1134c1f8b8614442c74c1d8522076a60dc479093d306611f8c1789be305626d8474863b0c3c18e4c13838e015c10a4c1188f20c825dccbb918222204163889098232ee43c74105806a0412607c1c700c20852320c6870c8117ee34385fa981b00cc0e94c0b8066076a604c30f069a05b45ea8bdd180f190c2fec6350bf92a8e5518aa707322a6a602c0ef02e9300e21a85cd0895300614d8bf897ff027c2e785c097fb0184109461d8d7e18725fdc29517f300d40ec4bf788ea147c25f4bf581c20e42152c30b05492fce2f4863a97e300a418f4bef8066075a034c069067d2fb621a844b02e62fae34585718d8e180a04fc5710ade11d204dc09b001e027a5f4c06906812f9e03483428d231a4c3484be580622f140104be38afa134c2e04be1887e15fc2e04bdf8a0e0384136418f89ee11d429c8528831b06340cc818e97bb09fc1d280c701e91b062448043065917a636085e897b715d42e04bd98bb618e22f0c5e10d6214725ebc547024e0ad2326c64d0d7e18e25eac47b005e0e941914bd3873a032407a4bd18366065c22486070d9e1a222fcc6a70bf11af630086930d792f3e2588475003a089a5e6c4d70485043e2b983e68213043c008810897970c5c25a807306812f26590829716092f1e2be82ec978b035406981ac8d430a5410581d28c1f1a843074bc3888613841ae4bb585262ed2324c6870c91191635f864c8bb7176c3224bc18c8a1a8635f869e8cb31aac32c46158d7e1852333c5e10ccd194e24f85df8bbe1a822f1c5e30ca5187e35f860e8c2f187c35a86168beb1aac2fa4bbf824204940104bbd8246047c0104119823604640104bbb8ae6055c1f34219843209025dccbb9059a0b043cd4bb9914e0afc3d74bb795aa02ec5464bb581ae13f41364b83833606840c54b7796ee2dec1a48b8296ef0d2c1a68b76976706740d1818a976316cc02280470359) (ReplayFast.packedGroup 6 0x67c0d28d6b9816062a48dc5b90b66142c2d0490b887a110421f891b1ad62954485893307ee2432485ca55088210fc20183ef1215349601a8d249ae704046504d6b923628a46b5843f087a109c6b28a4f0732167c52c491b9236248e6ac8a42923710fc22089230886246c19889009ad726b46b1c3a5073629646b48a4e9ac311bc2624d5b81b20e426aac98d08f225cc6b08d631ab6259c0178d6b064218ec2ef8d550a9600bc6b583210c8617bc2fe8c3d025635cc4c7828718a20014029894c9ae714b4294859f09f613f44c4898312da05bc064827b01e9356e6b1898d1af235cc6b289831ac211e46bd8d5b0bde190c35283211aaa0e4c2a58cfb131135ee21e819f034a10fc084818b0b3e109a6bccd65130626346b08479087a11044c78d7307320c84321863b0bde177c6ad8d551aef152c1e24d65888210fc6b24d7581ae04126b1cd631ae700a44a64d6d8ac630f26b1c273131a358423c8d6312e235b4190863b0bbe35542a58551131e0a6c148896712da35c60638c511adf04ac61e4d6d8b6616f46b589671ada30f414d85629adb35ac4b38441087e0a6c07d898f07160e644c14d6b874a0e6c4c789831ad313ec61d4d6392e611e46b14d67830a10a26b2c0d90715358e1398295052e0a2c4b3898f12da00bc1d288c589de031c19086390c8618fc30e85fd11893586103894c9abf0c645fa4d5d8c76177c32185ef090600f424e824b00a1356e095894d1a2625ea6acc43f0886355e257833c9aab33d44bd487390e621bc1f9886c9aa715fc0b082f089e713cc2b48258889310d4202850f089231542aa47798eea1de43bb4bdb8ba22f6a6a8c04303bd34d602c834b1a6935361b883ed1a99353e2b983e29a9b0f8c1e4834b1205352e25884c29a9312bc1a04d47896a0d0a6a2c12b0789350e21381570861350621384311a7f055c1f54ce3890600f4195461b8906127a308c54719c5087610e815d05d5093e0ef824f0c36184269ec01b0139231634d82590c6e0bec28e48c3803602623f6c0cf09ea0e020e2c55f0a5100fe46188c507ea1fb2005c1c500b600fc0054d3b8ac615446194d398262314269bc5510a3534d61e483389a670144343849c9a63120c24e4d2f89f630b2696cbf3064134ae014832117e60142694c20700a5349e163884e9a4b0a6c0ed4d2388d21312690c36710c1347e23484be9a3b177c60d4d1b8a4e346623784be8d7b1af409a4d17895e2fa268ac59f0a4d33be677882298d70e946354d13807a014a688c2e51109343e27d8c309a1b00f409880529a17109c1ea83b69a1319bc34c4d0784162fea5f3c4af17cd0c9e24183269a0b0e9419046018c0204d2681c4fb0a4d340625784be99ff23d416388a4981708e46054cfd889e10c267dc59f0a5933e62cf852a99ef120c01e832c99eb120c60d4cf381b2042a3ccc7970f2a0fcc3cc4cf189f630fa677c82505861e3a676c3090ad218321c2c385076d328e18c86ed0dde1bdc37c86f506e60cc41fb8ba48a0b14146514ceb8ad2164210cc02118ca0862674c1130b9633860db8ce10269333e2e38cce814f029c0548020976316c45d88242854f14d408b82a68da3044c29883ae8b271b442c946958d1a1a3c35c86a70aae16a42724629889a3394314869499cf2ef4010825d05692f960338be481bf0b1c06f4ce5858e044429982a6984330841f5806f02b6089c238802099c7049c1db4ce198f211323bcc3f30ef1337e298855490a30444089885081bf044466f40db81be036c0d648178812102c1f888169847062c6118153044d204e204840b0806204a66fc5cb192306dc6484cdd82aa0bc266dc6b30a2d331e08b8cc699b30a3c6504cd582aa30ba5efc0af03d6090a134cbdf02b609a2664c4e119912f7e5ef8cd504d5335e1b788a701621384610835c903303a40d781748d9b06cc36646278c02189a403c8071032105448a4807881a10244034cd58a0a0f9a669cae319a302ec54b4ccf98fa1b442c745ab8c5216aa369c5c70da53336632824299970c6418b83e4999302c41214cc78a6a0a92330c6030cc1331609f81088897103422544678bbe119a661c1e3047e08f42dd81a7056d229e05888a69983020c2f98642997f07741064cbd82ae10840c54cbb88de14a265cc66d0d1932de0758172996b19d43454cb38b6e1b2a658c6690d121132657c1bd0126030a656c217184932ae05580c285d305241744ca982a2054c01042e985f60ba2653c1551849329629f85c0994714042e04ca1806a076a64fc2170d96068c61245e58bca1a24223424583d60adc2dd8244993b171c63e4c9b8b6e0bc264cc14905d315a41744c9781fe03e40104c95856e069c5e64c938d2e19b41d84c91889a31e409b4c8f847a090c26d8226991b15c43458446991707046408c89834e0502643c56d06620f4a048c57f07d5022e048808b0041321621883e89907045c1d84c818382030a63fc031012d317605586cb842e090231ac5c5082a052c2b383310b2218d41e946058c0a1b2a608c11d056d30262e384090da52ff60ab83e88c6b18d43644bf1815609025f6c0ab175905de0bb8beb18f92f761b983d097a302ac10b8bad89ae0902453c4e104811b56333863e8da731f42c886d18d3a1a2a0cbc1970d311b3e23d8c6c8d9b171c2068c7c8c5b18b42e3840d0d22)) (q (ReplayFast.packedGroup 6 0x2892192c64506260c9419b4677869200b400584791ad2292c02c8313088210fc22186771202240c47c870306460de431c83258bb20c9451a4677869219da348c6450c720c7a33bcd6914961e6433b850b00ee067c0d2843f0f521a44489829b112e062c507830110051a4621e8441033e06941e68373121a243c2e3858d0d921a44629818b10011ea625e878b835610f40cf844301860dba33bc441087e21b41b9886a810b19f402c834b0f1611e40168677063e190c2f985fb010a1e661148d248bf710f421f83fb0bf519de1a580770ced1e2e1a58d6900ee16e421e819f034a10fc51083c91a9a2444203818b10051dd625884c08cfb35a403b8a3b147e28741a683930cef10f40cf81a5087e240c48283f503161ffa317cd6900ee067c0d2843f1352268c0c389a5079218bc4078393133518be4d189a91ad226941e4834b0b72353421e843f0bf7101c488455787921fb2279c2351a4901a621f844300d10fe60c4809a85ff10fc22188fc81ef1ae434b400b9452002c17f843d088203dc09583c50abe27fc6b189ad0b72069469280350536042c06b89e505de284c13a82351a22274217fc00b05fe0a5c1fc84fd03890fe6509800b05fe0a5c605898d0352067c0d285bd13ca0fe415c8d07135a061413d816b0fc90fe64f2800b05fe0a5c605898d0b7206ac0cf81a505de258c06180bb0e761cfc129874485ff002c07b89ff07f227946bd888905360bfa1fcc00b01ee04ac0cf81a509fa0a4467c8c0b14aa2634509818b02e235d43f242ff935a04c44b1400b887a110421f8a59001628a46ac847b14860d1c1a48a55131a0fe4214842702c6060c2c189ad005e17ec2798a4f06322fd461d89e509d60bfa279c4ed0f8e2f4a005ca2914b20fe4005802912c50f46095879882cb31542ab400b81ee04ac3cc8a59001613b40b2847b064618fc34d851707a2160c1d58a5487a30f24491400b82ca296423d83230c7e1a6c31c861d0c8603dc4a48441086610fc527831917ea27940058d651359002e27785fd08f60c3c13f8637018e147428d81af029613cc12c825708020f4417d81110cee19f4312862f0c0633940058c9882cb296423d83230c7e1a6c32185fd0c72187418780f71292110421f8775149e0c645fa89e5039213bc3c58a551aca26b413f8637018e146c0d7816504ae1ea4206851c8f5310f42208433087e110c4998921022e1b4405187978cda17da3c5ca590c7e1a6c32185fd08f61e2c2c18441087e0c645fa89e5087a359421589ad02c618da3c5ca59088210fc18c8bf513ca13bc07b812b087a35dc28b477594b211ec191863f0d3618e433180f7025613b41be838101921dd43cb878b0a2e1e662a58c3c8f2f03dc09585b30b7a0aec6b6478b81ee10f421f8929022606dc2e38c7b18f91dd652c847b064613b431f869b0eea1e2c28e477588f60c8c31c866309da0e0406480f706fa18fc3cb87750f17162c50947758d061a6c23d841719d2145a1fcc3a507320fe44d645e18bc218fa2fdc273181503de220843f01ee293c18c8bf51aca0e2c61d8d6913ca26b406284eb14b209fc17f8a55074628a423d8c5085ff09fc21e843f0eea109c2148a290b06058c23d851d0bf618da07bc2ff131a10f421f879914b213b43c58a55084e10a4514858302c6060c509847b073226b4143802f0f8e03da3ccc5a314aa1e2e6ac8a4307921e2c1c98a288f173564521843f12060d1c51442ff9ab2290c21f82ff0b4629541a58a291ad2293c1e483931205168e2cf83aa85ff0bfc52c85a314aa1e543cc87970f151e666b28a4f09da3564521805905fe10f421f8a29069200b423d83990646190c31f85f30d3614742c1842b02c635cc11480848f2f0a0c509479580ee1e3621e819f034a10fc6b34775874a28a22d1c7750b451e2e09f89fe8eeb00ac3ba89ac8b4729642d187759ab229646b28a4f072a290c2dc8d4c8b4726b451483a302da3564521834b0d262f544f286430f6a17f452780c901e10eae21e843f084d0d5621f844300e612d41a2419787560ea41aa8353032d0fe66b28a4e85ff10fc17f843d07f2160c21340a58b4631f2051c0a3014a17621fcc77505fe10fc1fc87cb0b3e29645148d650f820e6452743f99ab2290c3ba890b088635941fc8373149d1dd621f84431ab2290c3ba87cb0f7e0cc43dc4775935a356452182ff087e110c2cf8a5914520e943e083f98f660cc43dd42ff887a10fc52a87750f2e295417f878b07f210f421f87750ef21ea42dc819f034a284c0c5818905321e6411b82f505e21e7a17fc3f914aa10f421f87750ef21ea40cf81a51426062417f82990f291e2e21e843f0f160fcc3c647978f961e5c3e64799887a10fc3cc47b5888210fc6af4777869a0c8a3bac91b033e06946b58775123604223baca1314aa10f40cf81a5087e26b40c4816f0eee1ed43ba491b8b7216cc6bc85a08f8f17ec28e47b587e21dca3d4c7a907f30fe448d8a5887f3295421e83f914aa10f421f87c70f9610243da47798ef235f43e3840d0f9535f61fa84010f9935e621e84411af91ea66bc879514aa10f422087a91afb14941e247a9887e1ea421e83f99afa1f341fc87c29afb0fcc3cbc3ef0f891e5652a843d087e1e5c3ca83f10f2135ee13a8a129af335e44ff8a131aeb09cc1408275135a35d44f24d7984e6) (ReplayFast.packedGroup 6 0xa440fa84c7098a264c27184a5039213d4233849c810f00fc0438c0b188e0b6416d8c3c810f002c020803f001226bc4ca8551087a10fc6058c4704e607d414e87b5134a13b42138477016a160c28c86af1a3a266a020c009007e060c21e843f085100fe0028104801300142dc819f034a10fc0048967135200cc5f38239134600fc60e899305de06244cb809d1ad2019c4d2899107920b941158854807f001400489af12ce08e46058033135216e40cf81a50312265c04e806713220bc4020803f132500262dc85b30012021c0b485a10196002c2d985bd1ab225fc5058a471816162c14a856313ea154448c41698536302c082cd5512ed032e2dc85b30b42021c004843f0196302c4b9898f1aca162c4c183c91225032e004800b0b6616f414a85630196263c4b8855111a5032e2d985bd052a158c2dc85a1010e0024005843d087e08e408284c510e611bc25887030196285411589d4819710fc1cf89070aa2032c4f483c90b16244a043c009001616e42d981a50b7a26245078c0b04720a6c14782950b42295c177856313f6154445f887105f22462004c00b0b7216cc043831300122624317867d1816311c11c829b051e0a540fa85a114ae278c4fd84c7098a11dc277855109c61294233849a8013021c1a3816909e600220b4c087068e05a4605897682d316e42d985a1010e0d1c00585bd087e0a542b1810512e6263c4b88d650b1615444c183c9126d041611c84c509620022043cd59001616e42d9843d0b7a10fc4bf8a3f1416302c14d82950b42291c2b189f50b16154449c83f1126d01064d7800b0b7216cc0cf81a50b7a0a2c0c4899705e234ec4ca403f8b7216cc21e819f034a10fc2c582e50312168401f4009834a16e4178800b0b6616f44e48a2512ee280c605829b051e0a5451585630b42276c4f6858b05ca154446340059ab20014016802512a90016020850b0012359400282290b7206942de803503ae33641778509010e08c411689c4810f16fc0d58bcf03ce090a002c00500ee1e2a002c0050b6601042858009001616f4043816906920eac25e8ca1052a27d42b1810482d310f421f8169051312f421341698a16002c2d985bd19420a542b189ed020b15444324087820a0012020c009000a01042d18a471456021c1a48105875612f442b4041800a002404380410b46291a043c2290462349450a4041810e0d2402040878b4628aa020c00b08f2010432185f3010d03362428584810f10f421f844308520dbc0b180b3010d032e528855113ed02e62588226810b13f41498cf880830d2418f40098f2a00160058085000a268c4d789a9133601dc0cf81a5030e00244d789a913360e7c1a5843f1205002605a839f08ee00b43bb863f0d3618e42ed8313127a1104219843f07920f2c4d2831917ea264c0e484ef001215342a7860b094e0ccc34c866f01720eb41d78041065502e621e84410886247c1fa880a816b120c4cf400989de145c2c58996800f04fc61e4005864a02140058d6500120c3c23c802d069a00140038a3b148e0e4c27683230c72020430581c70392273433b89e08103120c5164007869a00b40058479061e35942198059016a25145288007073e1ac431c86430c76176c32285ef0bbe0ce419b83cb040e28c4241803d06a6020419640b5869a00b41c98d350c9a0c8a003cd6512b5001619280850012002c6b280051476294402c895b1aca02ec0034081893e014c2a6854f1a121b42003c34d073e00b423c83230c8617cc040817114190016232845d064a0214004834d005a002c23c843307260c8c31c86430cc617cc0828943148e25641448381000e001406580cd05fe13442c489bb017205a405a8d2b0106082411486a113e905a6330835881730d340168169017202022c4c6390c3e077a144c34d005a11e41c983230c72176c1448ce31459161601d81df8402077a144c943069a0e4c219828909a215ac1a6802d08f20e4c191863f0d3611941f985170a9a153c30686990d1216140c9844c8b0b197c1ac4289887a2412082c325010a00241a6802d001611e41c983230c72198c2548557020a275433b89e6820b02141928009072611941a6802d001611e419186390cc60f241be8381022a01642ab863b0bbe18fc341869b0c8617cc22e85b3087a16f421f810518da145c24f858b0b1216142f1856305761f044948289036e180431045e3887a10fc49a87c9081a0b24648804f010116161e1892a820b155c254800b0aa2041409f89d70cee270a082c00b0aa211941e48381018a155c21f8585020a058c20e8511112d1616147829513ad00266b2800b143a28ac510847709da0e542c2855113da1e6400484a9139208d414a8ca080130f241898d350ca2178c333860700120e023ccc483143116165158d651442002c23b87a913b60e541e484ed062624fc219879906fa0e0400481150f7234d432885e30d36181c28b847f0902120c2c2858919251ee6254867713911ea61ca84ed0aae1e6633186ad0a2e162c5014703888210fc6ad46c99aca292a192c08506490de621e84431a56127405984e306dd0c96192802d14490c9652b8d651496002c23b8a3f00b219f451283990692110421f84431202240c47c832306f20ccc19286388cfb071c0e489cf13c619de11a8cd88c5f120c51a4085801618bc33e80850cee))) (q (q (ReplayFast.packedGroup 6 0x17e40798281140500e600480cb041600cc4bb80e5033e0694501818502d61f4a015c005040e2552002c0e702d20014015820908f2002402d802f019200e2015c00502d2039c23c800900b600bc064802b00730c8432185fd12a2253414080f4805700a401b847900b634b4686400582d200ac00480c900b6157c00281f501ce020405a828d007102d601784790642190c2fe81f5052e0b8c0958c5101e202d41038950816b05ac13d896c805702d4002c0e7006e11e4002800900b600bc4a683210c8618ec2f785df03510016002805b01ee00aa07ac16b01e900ae0038479000a00ac190863b0bbe127c2a581c881ef00dc0038479000a00ac02d83210c76177c24f849d0c8617bc31c81690192142c0408311041606a449d81c50b9211042198443108a211c26783a901ee337a0e2c66309e20e042b586df0c1506a6003849f0a9635bc689416981ce00dc23c8d690a16001c4c180050056016c19086390c8618ec2ed85ef0bbe05a40d4849f093a17244ad803d1a260cb43688cdf0cd21ada0d4cd69040e256a0b4c005005600dc23c805b0642190c2f781690412256a0b4c02b1a1a256a073c03701ce0024017805b1ad2256c23c83210c76177c003803d040e0de2073c4790012016c01780c90642190c2fe8c0b04e603cc0958c47001200bc23c805b064218ec2ef8007087a11040fa8d77093d032e14b820b03b102d6103894e8103002402d80b5136e11e407389c102d213ac0e28c5104e602042a58528810302d44db847900b600dc0e28c5102d2039c4e08081064218ec2ef80cb137a110421f8cf50352249c1bb892a835306a42de855f13660adc15e83c30f39071606589bd02d213d44d880e71382016c01b89b7010211e4190863b0bbe06a42de812b052630f42a5855f19ea26cc15b82c30522220a0b4c0e71382016c4db808108f20c8432185fd0c72198c06589bd016a10f421f8381038a314407a812b02c605a461e89bf0856149444441c580b626dc0408479064218e433180b5019626f41c086430bfa10f421f829301e2058c0b481c5085626fa149c0e71382016c01b89b7010211e4190863b0bbe04ac61e854b0abe33d416489b2838b016c4db808108f20c8431c8663016a032c4de838101ce27040b4859f137d05a602d843d07ea0ffc48240e780b626dc0408479064218fc34d80cb137a02d427680e7025b31441e8851a81cf0a1c4da40cb936e110421f831917ea26c405a805b087a11e40408d6918762704275827f18da31442a58d44816b110421f80c9018e26f46af89b0810300bc004405b816a016c072843d088210fc14980cb074a313404089c0819710f4220843f136e2884040c20b071630ec008801708d60b640ec405b816a00dc6b48a2108f200bc04089f701ca256c621805a810335a41d08081149502d61cd8397073a28ac2d18a2481030a5c2af8cfa80bb0a5c0e2405b987a0824098854b184d01560138d0c80a716cc21e84410b7a310c0654037806e11e450c4037801200dc1518a18806f286418789570d6218ec2ef8007087a110401b83c50a96081c60d4037861e255c35886430bfa26e40048037004e03940958c4318a203c4105827300120764019897b02d6281a01bc0c9018e00dc518850713b900e615482dc806f110421f80c501920e4451840078906255c0048483000e28dc3cc802902d22504240845908be10f4219843f074a09fc19086390c8618fc33185fd0bde1a6c4ee87b5146200dc064837f01e20e040b1814b0072124c28b8583080210b431740378906001c51b816904fe27743da8a310f3200a422c83a5064218e4331845f01ce0e0409784830f32001c51b8169050e0e940738037128204b4219848108be00a422c83210c72198c13f89dd0f6a28c41bf83b10ce2180c1e78d59010100de0148459064218e42308463006e176402d805d01020d544e2400789060bfc00380b50abe1e64014816904e62504240845908be10f422084331ad214b41e28a3102560e6c06483210c72190c33185fd0bde0dfc1c080f1029600e40fa8491092624bc25e81d48073015402981b1007200dc3cb83b085ff002424189f101ca310c098848305fe28dc10487990052250422c846108c610f421f84431ad230f4518854b0736032419087c30f761f0431c86430c76028c2fe85ef0bbe03c402984a302960fd401c85cd0d7d0bfe0b48285001105a60b4879885b307cc16982d5078905a6241800902d20a8e1d2839b146e35a45184169801200bc22c8169090612141518a370abe0c8431c861d08be11f44dc82d91ae2277427e828d04da005c10581f285b30a7c15489dd018e095a151c009005e120c2428169090211fc22c845f18da153c24989b9005e0c8431f869b0a3a31b415d89410866082c16c86970c4a0bfc4ee82a305160aa441142ff805e0c8431c861d018e095c6728c5085b3161c5034169890627c422c81690f6a255c0048a310f3203241cd8d38852716cc2de8563039310f422080e518860f120b4c48313e2010405a89570262082462185b90b6606942de8c3d0ac605a43c987810a4a072c1778a070f8a1e2417c87a082d3120c6b48a3107361e62020c0e50081032e2b183c4810f187c2f340078abe001a01fc5ef0c950026020800b001200fc043899b08f235a44d28315016a302c62382390b3e) (ReplayFast.packedGroup 6 0x122e2dd848a84a309443f684630f6216ec41e88448917181c15b848b185521162db85b10c0a168412887b1015632bc2dc42518c0a1fb43c1829717f61efc11a83a9070a1af41f682bb0b720b541dd825110670f2c2368c1684a320d4223868d10520944419483d8f3a0c643e443c98b9a0f2463e4823950207fc53a480b94ce07fc52e480791e20b14451480198ce35223fcc39f07262a923f6c783188d1f965838b1307322c323eec2c5109d1f66064839b18a1021e10080868f9b1f341d2839b17091f365be839d16f11f2e3e58a6d14de0e6453947cb8f960e941cd8aa48f972a741ce8a988f930edc1e24507802234f2224c5cd0891038628380e08f8f1f1c3fb4783839618122dcc0ab09c2136c2dd83c5085216e423183b706320e0c60b45b988520f142df80c117d21e0c2dc460f8c1e1e123e3c8b705ee2182368c1cf0041177607581af058e177235ec6d10d791f1617b88ae8f872cc41cc8b248d9b1eb436687f88f831b6c37e84f30df51efe2db85b1052e16822dec5b70b7616f22dcc5b907891eee0e584c28b7316e421447b9835e32da3d8c5b10b761ea629285628f43085c1318c5a8f3b137c2918c148a1303642844777815632ba3a1c807189624c2316c15b190912ce244877687a334fc213405b8b960f4402d42e78e861d520e2c4b306b60cf20cac1c5032a0b9a174c1b30c5a0ba20f0c26f0c21010e02181e08e871c7417d87428d6f0bcc17a87fc88fb1adc23e4799895612fa3cbc69d0b191e561f5842882cb172c0b240e181c20e3a24ec49d0ea51e4e0808c348f171d4c38882c70e791e2607e81848f070ed463a45b98b6e16ec2dc45c38b8623ca3c0c347069a2bc23bbc043049d1dbe12d821c8e5b1fdc45b82fb11e51c0e1fa88cc8dbf036408344b5881612d2054c88f11720bcc3fc404981520122368c1b3036e1dc225ac5cd0969118e0cd8462824702a409180488d9b03ac472427b84f62d7a360cb73160a09fc5ae46bf8f1e1dc418087b08d7b1eac0d787f68d6323ac15388a28d4f12cc1a0469980ca018c0d64697881620f20a0c11902820082343c17d013919f600d81068a271f8428987f28cf700540578c8e8cef102c35d465189ae19422dec5230a1105962de853102c919c62cf84c4828303ec0a0466f877a2172226c1b9089919a66a984288ccf21d4434833110f1177608885330bb919962db85b10b4119865eb83c48aaf172c2ab4175882605d22aac5c30366155232fc14905e63012328c4ab098119360aa825b05dd15561808554896b06bc63e868d0d1617fc2b884b50269155620685110aaa31f2065c4dd019519262898b128c8b098c1774133880e03ac2238c790265184e16886128c5f0794024461383c6184a314c031020d188601485aa8c27097c159460f9a4e2192306c3190a0e11d22abccbf0aad181e12f82b484a314d408b85b70b7619b43128250889306dc0758c7b18a50ebe16a856286e311243c1878901de1dba128c3af198e0dc412885088c0b135c301c4db098518060d9871c8aab1a3434586b90d3a15542d38c1e8bf730b41f545f99232144c44d45b987d606841db458f836e04442dc41758b1e18140ba45eb8a2a22422f4c785059a212a0bcc0eb02f1178e2118bfc8bbb1af42aa44a781d2129a2dec5cb089916e663d8446824f049c15c44a78602129a2d9c117075d164e20686cd0602164a224c5b308921f622d9c0e901d621322d5c03d19ee00fc02845a3861614d42d582a68b130dcc1d744f3836e13ca2c3c0510bd217722c2c3e907c6056c6164557836e18a22a7c5cd089915361fb88ee8a7f113c2d0451b8852168217ec2fd0ff106460c88d308a3300f42308d3082532f1409444f38b9a0f2422644eb82c205641c741918d3e187c0c844e5824e0ada26cc3c106dd06462448d5082f70704655417982f206440bd44b5832a05d2253c40d0d9a2fac0bd442b849210ac43143238b8e0c8a24ec73d05821ce224dc8f504961d4a249c2cf0f5910ce2198a8f03f629da219c20703f22d12124c4330492092c39440cd890a0334307849c892314cc19244338866092439644818bce014223fcb2701ee2ce223ec5c30a221552233c5cb036e1132232c6130c921b02231c1a701851186343805088bb052435f444b89c20dba224c0ed0fb91076014841c8867091c41b442b8e62093440d441d80a22fcc35443d198aa11321e5c0ab04790f2634786a709c90eb61038a848757019c04c43a98332068c0614087805200ec066808700a10e160de818486f300bc1d284ef0d9d0dde0898c9086af18e430f80cc867320ec18187ce866f02ac0de80c28073031c01c432d88ee34da07ac39301e90c962e1844886470bd4225431588f231ca17fc02d0eed0b760578bb085b3053c64342a9882217ea152c53f07090a8e0df8cbc85270c3c358428d838e19ea140c43f1775095e1ea834283932f1408641c58a660a920d4c06700c609020b4c0a106ad03de1cf83a5166903d61a383c90aae1074340866481e703cc07a888901d21e9207ac0ef01d61e3a079c7710fc203b43f940e7896a01cc21183428197136423a40b580ce089a040c1bb1916023c04481190281016e2e58cde807313bc12b402b8b9606dc65886d0800b002402d802b000a35a40408037144203244aa8027007227b40988d0d0bd6)) (q (ReplayFast.packedGroup 6 0x1bb404b80a10876174414085730dba17040a481170dfe172c0bb84bd0dc9045e435853b0dd21bdc08b85e4814b1b641ae86ef0dda0f8c1f680a1037202941a8835d0dde1b6405086ed03720f8c1f680a505121be404b86d7062e0c6403d86dd09ca34fc38086f50aca171c63e86890d16196c34e816906b2121c26884e3061a0c5c18c834f0b1a0c6c1cc850f0a1a182c34f8499174d0a261f183ed0db206e4222835d0dde1bb404b80a1078e0cc4052835100fa0a2437240a58cae196432d868f014a0d621f1c6d90dda025c00e801307c608e404c43e386ba1bbc18b83e30df20fc41988aef00f601f436e86e5046a0ffe5d98bac87c70c5c18c80911142332c1f186eb0dba068c2b98bad0e02083c174417581de14540ba409786ba0dbc37686ef003a004c18b8319032e108436e809707fe1be42b9841f07c50ffe36c807b062e0cc41ff844f15dd108621084250772189a210c421114122c61df86fe86bb13841ae48a5846a1b1a1aec31701620d72451c1a103360622450c157199521060588bc28e931d2442048498b820f7441248298b3a165c2e0482590560e3a0bbc14908160bdc03f8176901f0fc42058403101d1b4e20681b30da516061eb85808fcb102420188488fc30afc41447cd895612b42e047b5859a20923a4c4e30c451c36386888e8e1f1df412687108e1b1ce412688248e17148c68d46c9982e11d425882408d5312ac2588bf08c471d24311882e8d3722943d682bf111d19e628f84748cbb20e447a824d0ea5191612688308c870c0445e442d8c5a10b210dc46f0435188e12688d08be706a404c45f18352027222dc4fb0d21084e05c806b0485020e0168057010617c42f986150c86084c22d831e8c3f167c68045fd8b3e12fa2fcc0ab048502d625882370169049e2a381268437086c60c45eb852e0a445eb456d8cc60e02288cb91074a2e220f0c1e117ad11f63f086b70fd50bfe1cf82fe879f110465242d98a0a09c20c9c4110cbd053e198856d029e0b641e78679032619741ac43d387e20cc41e7cc7d196a0f4a1e6c5790c890dfe2e28cea86ab11e4695419585ea065219ac7cd0fc90cae28885eb0bf10ac6070861083bf1bb401041dd895e0d0a094c1290359065e23884be825f0974158412d8b6e0bba078c2fb115d01a63ff8909081a2412003c069144a0024017800b08f20c84003863f0d36031c4df868114ae188c19a89fb041603c46ac8a3e81e30d246238988818f16fc0d581dc80d3002451286a907361b2452b400792be28940058479001200bc18f8639018e0c3c23e8007147e0d5403489cf1312071c02b85d8800f11f4512800b08f20024017831f0c72187c00380f103be1a02078c47d0c76177c31f869b0c8617f431c86630bb62894004802f018e002c0038479128e10f42208a570c4604b431b80f113c604ac09787b514960e041bf83cd079e0f142a58a350932145c19585c5032d04b6005800908fa190c2f78a25005e04b40748d28825b295c311863f0d360024063800b144a11e409646c99ad2292a354c3a507321b244d4462b99821aa223ec03d1469031e06480c708f9188e27784ed08fb278c3da8a4a84a71c3438782530e15065616082530a6615a423e86230c56065233ac40d0366333a335c6750cd5226e26f85c0912f06f4049818a82ef06cc0bb457b883e043a0afc15f0af521e60b08091071a21e2441c16110f315fc177487583360612348c3170d2115ee0ad80208123058404845778aee15ec23a487385ca2762438c5730b410ca623d83288cfb003c33e46d5887610d448e4691895e11d2254c02d0d220162234ccd913410cee21d843700c212a419d437d88d2130a19ac2850659005e00b810680b310ec21b805886530e6419086d5064f10dc21c84ed06f9085621d8439064d016602c8334829b00f4194405f8c2a017c10a814d0bb121b601280508763153c65c83b090d714f42e041dd83ba090a42ac4b908e9213625884c480e701cc6a348478a76158a422c01111851f0626b8bcd0f8208fa41ec50504d520ce05781f28bd7143c2f547ed97961fb41a0482b8a0613fc2e045119212225428889068fe335245e587ed815a09023e0c0ad044d1efe27c84f70b811ec607e810318c91eae29c853708e91e9e2ea8c690a6e147c2b147a1846a330a3c1c03503a511362e6844c870f0e1c1f546cd81fe03e463281ad02a6325a358c1010319126e24d88648d030014005463d8fe222c417d88dc8c271f3c41d82fb1055170e2e585c28bc7150430944e58ae6178a152c54709c9048609082a4832f10ec0cb4627862e328a312c82f11a60b3c3d146078f42305a2dcc8e30fe60fd4470448b882e1a0431e445d87fe102c494430b873a2b9209bc36b06d204da153c373165904de3f6817b026d0946185811708b904de24587ed0f620b5415d8605075216dc2d885250b420fb4128878309920eec11a8bfb070a1af409b88a30f561fdc47183cb022203ac0ee8606826f111c3468137079216e209bc6250bfe07ec10381370f360a9c3d34137826e044408988a08c0f04d431386b08b7322943d686cd0b1d122e3c1860504a208d43f687bf03a2118c2db848b0b6202ac4198caf0a4616e42d0448b8f061324303848a8f7f1fb41d4878317f61efc1c285b88c0f1bfc3e084970df9094612887ed02f5) (q (ReplayFast.packedGroup 6 0x14121fac0050a29036e00280da87e7001461c429f800a12a20d6c00517c506ae00285c0818f00140d64053861a14e42d14037902e00da020c29f05c1001602080c7000a014a003c3cd08e9001600281ab0b7e0fca002c041188e00143c68006833f11ec0cf40c7818e1a021f9c20b0485067e13f8c6a800b067c00241a591a61e8c1668886833f0fb40cf81a5008206221c8c76107e61d6a154cd2303e504160898ce0806f00dc40483f3100500de1fa840d12250016002843f0552002e381880307de1ffa004c46f098500166ac83f9087a110c002834b068e04141b780b312aa286401e8009139212c411b84c28013002c1038313088210fc0e38061001208e401384c300a211bc2f385d9018a03241c88a20800b0fe421e8443143a0dbc05989590016081c23c8087006e001401e8a4700120e8c69543f98c12110c21f8421067a28743048443087e108419e834d12fe0fb41b583f88c130dac1a5810507da0fe60cf81a5008208e41fc4421896206ac5d642a9887a10fc1548811100a0fdc40a42a9887a10fc15484211209178e1c784fb0ade1682097c1e30bc6073c097850d0b8914862908474832f33dc1048196824f049c16f40198222044c00c4607837631140c244a38b9e14f42b144a18112023c08c438181920e02232c413122d0196032868688b316ec2d885628033119400c43d38946116425041df87a6077a009c0130d9117e600986788bcb004c61445c5802633322d9c0130f39086e009821a8aef004c2bb415f8026057a2d4c0131951168e00987a68b27004c3d5459180261ec22c6c0130d9915ae00988548acf004c368414180260502065c0130195020600980808433004c10c40a78026029a29ac01319cd14ce0098c968a2b004c5f2450d8026305a045c013011513d60098c6889e3004c62c44d180263062254c01317fd129e0098bf6831f004c0c7409f8026027a24cc0131779046600981188913004c5df40218026008223ac01308e90c660d98318890f0d242544387815e18ba17fc47b05fd04be08f812e82b7056c1c3447380263192099c1af026511c60d784a688db171c2c9445d8872168a210c41108b905460a8878887c7108c44b43d38cd61ad21d7c0130c0d0e1627086a686ff15642ae85c0849f00f424481f9049d0dce27384e90f7d0db629c848e86bb0bec449435187d60f942b98430869f2394322874a86631c3c3d6432188f60c82191c6cb034631c218dc2351759077e29a81de8633101c32f43178baa158a186c5cf0f510ade29e82b685d30dac04c42a796ee2b5212ccb8907322e32108c5b50b41083e5ce8ae906962e5a0efc3730b6506665738af307322be20cbcbc10c35064e09b85f882ef0b24167889082eb0ea41c2416985f631820a7c7970d15007e27a801e819f133c1e44097834a1702021c53d0565007e06782e504b2185c607401d826e2fc200cc4890085004e1ae831b029e1bbc36e8701087605dc37e84cf0b8a025c00986eb0ad21bb420a837f0d861b4c67686fb02d222c2009c097029e0c6c38081770dfa0d7437786dd003e006400e8013062e0c6404881930df1025e04b831b029e05d437387010dba02ac17d83030dd61b9462e8217047a16dc176825b039611b20bbc14f012e0c6c38086dd02ee0bec18186eb17a21b920bbc31b012e053c36e836d0df606cc5f6820f0e02007c00c801d00260c5c18c82e90dd6024437c85671812077a0bac31b029e1b7418c831702ee024437c814b0e02159c0cb86fb0b8e0c040d981750de9065e04b836d0636053c18c831702ee024437c86dd0e020c041ae86ef003e006400e80130dfa064e31a81de82ef05dc0a7809706da065a0bbc31b029e1bac38086dd06461bea0a7c097003a11c418b8319029e1be404881770dfa2fb425e822682ef053c37c81770dda15cc18b831907d6066437a83ed01221bac18d86dd054e1bec0d9809708e2138c60184c30d1615c40c986e7026e2fc411b8caa829f025c0a7836b0df9053e1ae86ef0dda0a9c108859706361b7437d83f5012e02ac239801f08e2004c27184cf0b9a130c0a786eb18ba085c61b8137069e08f2108c31b0dba052c15386fb07ea06cc1ae86ef0dae025c238830d062e0c643768331172a2e945d1836b0dfa130c26785cd04520f240a783d308f2120c37584f10ad6085c3048b5b0c320842153c35d0dde1bb41a886f906620c6c36e801f00260c5c18c86f507820ee436d81070dee03ac1534351883e05da1a7c1d903c609b218dc097037a0c6c0498caa8637025c1b5847109850c2615681f2851316ec11f4177862e0c646a741178ad21b4a052caf901762a9a04bc0a509ae025a052c0a50df60d9c04b40a58db20c5c18c81b907c60fb414486f901221bac08b87010b8e15a463e868b0d3a029437f86f50a1e1632052c097014a0d74377817706a616a41f183ed0db206e408b87010b8e31f4345869d0d1a19b418c831705121be404886eb06121ba464183bb0ded0c2629e830882ef0f8c1f686d906ba1bbc0dc81170e02171c63e868b0d3a1a2418c831705121be404886eb012e10ec676852f02d21bfc0bb86f70a6a1ba4184c5d50ad216442c682f50a160ebc373417782d20eec37f4169863214cc29886e90c221bda08bc319062e0a2437c80910dd60c2421f83e307da1b640dc835d0dde) (ReplayFast.packedGroup 6 0x12c423a41318ab615840d5412b83760612043c02908f21462035c4c50ade11d201bc5930ac5008e09c813d018d001e114800703aa008c00382290d9a08b412486c7179a01ac0d181d7006e02e42588035079a11d4098828b04b6187426286590d5608ec118812b16e22cf4542808716cd08ee5308ab715ae19e4566422d8156090c28681d7001e323c1d483cc845716fc28284c48073123c04f4007800e008c1068229004600e40cfc6c70012134201cc22903b600440078023096202e426184c509d2139c5e6840d034630bc155862e800f008c01c86c7004600e411484b1039e135c2e287c104c2001a0b7c0711a91056e62d8bc70c4d001e0e786c7179a171410981a3000e04c66178d228073073c01182290c0a090c2e281a3047e1dd41098261185d008e114813100461b3434081d7006e0754006800f002200d40c6816f04922eb40ad8039017216d432682a882df075c00681410856056e26b8bad0a0a2132098c20b00461b3411481e7006e004c0988bad08de135c0ad85d1013e1a641b383f9079e335405c800f00360f140ed8d730071056e366802303ce08a401b8d61002504c611480370012004a01bc1a3033a06142c88ca08047008c01b86810492135c11486cd03ae07540068011006a00e419c82a903da04c4116812b098a11bc25880130d921b0c5aa861d040a1c1a098c27315c22b2c5318adb155a11e409887d915ba056c2f58d2e82b70a7427482ae8073135c25b85d10d3a0a741fc8475091a07b420682d8804708a435080370d02092426b86cd03ae0754006800f004609cc14b828b0282056c01c822d02de1314282840d01722d5c5a48b4d15f61a4c5a9416f89d216fa095c24700f21f3a01ccae114c62b6c5568ae315920e940cf84ef052604ac36786390a9600e20adc249045208ac11883390a0a103405c8aa9158a2afc55d8ac102de18220a0c48d061100de114803703b60044650820b0d02079c0f1814109ae056c11d824b045a094c2628699093a01f403c87ee84a711bc25884ad002609b43618a7d05da18745a480bb04a5092e26b81e303ce08a4650820b0d9a298c55681310496131423a85d10d321a7421f866b1892239a125c22919422ab40ed801108de004c136861d159209dc3c7423b89ae079c114803703b6003c650820b03ea1b3434086c915962a14125823b096202e405d807f0026131420687190d0e1404360415b8282135c0f181e7045200dc0ed8023001e328410581f50d9a08ac118815b05fa12dc2e8869909ea027c1b383610d3a10fc2d08bb90fe231143ca42fd898a11bc25880131552297c30e81310d7d056e11884d70d9a08a43648ad714c22b3411d84b1017211e400984c5081a1a1c27f8335159e357414941418452082c366815b028208a40f3820b0c0a078c01b8ca10d9a1a0434d861d07860904009849b093a1dd4343866b00f2144c668424b95962a145b88b67017611e420e803d16d105060f18229006e082c36686810282056e6a586c882831a6c1e1849d04960bf431b40b197860dba01bc1e503c6079c0e7820b0d9a1a0411486350162138c26b836706c213a42b387f104821b240ce80ad08e605040ad8627095a18b421683d3045a29f45a78b5301760d2c01b875c87a72b841e98a6282b713d404f868702b6146a1e9c2730452189c256862d085a2b7c3bc8131155a349466c86d715c62b2427783d28163073c058463583ca078c0f381cf04161b343408229045608c405884d706ce0d843f886350ace090456181a308e61b4c27a80530d0e3094619855115891b4e31384ad05e218b421687c7006e2b022b3c4e906ce135c0f281e7039e159a31ac4e909ae07940f381cf041608a43648567847612c42b38013098a1a740ae843f013e16846108428816308a400484c3002612c40ce80ad01621b240a0836f077e18d22b3c6d30acd19ae3358ae08daf08a469280d90dae08b45718adf072a2b7236bcb5316ae0e545a846c98d9208ac1188abc8da702e4003c159000d1a6e34d86d304961cf415f87388da71c4412587ac8c6b18d4125878a855f0fe415786d18b7e11d2366c2290d0217ce01986050be51b26565822d16951b0e53e813115f51abe1a884288d0308a4111c36b0d01001e11180068b5b16d42d6856286730ce412386ae8d6b10345f084268d5f1c7418187548d4f229c1b746798cf2092c043469d898a195e2e880050b2a195a133c26708e91a662c9829e8d0f166421e46818d52130a33cc20708f2033233ac03b090a34ca335c55115c5197e22080988cb317542ba8593035613542d1465787e611d2322c489076d18de125888e8c6b33fc3d6462f87f209b22efc15900410f4e2a8832d040a1abc2ef83d28c4f072c262461d833a322230bc2d30f250576110815d19360902023c047008a031a020c4771a0900e630e80410071183610480548c130e9431b8c070641179e0e4817d018d15a62b485e716660e7c59145e787260e5459445698f862cda1b9c5750b4105862b482fb0ce902460b082f105de2f2c3068090800b00141b9437f800a0dfa2e0c005107916fe00287cc8b1b00144244515800a2092282c005105104a6002812885b3001416c44a9800a226a221c0050b1911060028698887f0014415443d800a1efa210c00510d5072600281c8881b00145ed43f9800a))))) (q (q (q (ReplayFast.packedGroup 6 0x10425e80cd096e0d5c2204015802a02e2066c20d008210cc25e81fe8083229400c83c1041a07fc290820d00320a141de843109d2139c69184b30a8a315c066804103fa216a290c20d050a10cc417836108620a9c5e586c689670834220c0070c110be639a807b0fbd0b263ae807910090a1600c82c906d60be463f406380c6008a13cca8501762b2a13bc277050a09e45804277964209dc5b14397812a04040464357848e304217cc13d02721102164c0190c3a2f3208cc36b072d02560808606811b02540468119186900661b38018858f0e3419a424f8da61ca20fcc2c7113d074e1d9858c835b02ec54d4019803206b425c85d5006e074c25e851883a7134c1b68520835b0834003801906d60e5c0d382b70dce10cc40d41919106109a020c38d03a60ce200cc0190082083435584b9048e3252020c20d0081033625881ad0425010626a801989c610cc1648019045201040668a8703f22b32066c479019a29dc0c88a88819b11e412780bb019a2ada127c02908f2021c17c8b4080832a3c5a28ad7170202ec127401985920d84219820d06d6001c392881f10421dec40e85cb0d8e12c45e582a70ce212cc56b8a61159a2adc5678ad900320d5c0208ce0896702ec543834915150b26363820d086608dc0ffc0071035045e39587170e5e045c39341f9817607e425941fd859207fc11781fc8e7b20fc42187d1022e20b22f8c1a70be107f6411820903fa2cea21ec3f9087a0a7239dc7db00f61cc21e8c3b307a11ce613e828715fd1c560d887148087010c15e472190621e9416788e68e2310fc1c446d38da61c4238ec4d704310b0e26b85c483f32a1c0fc8b3e857b0af41618cee8e1f00d40eb46098c12206a2efc5df00fe01f439045df8ffe01e43ab42cb8596212a0d6c24703590b26405820903fa2ae2159c24705650b0e164877c857b0af43c782c31101037606e82f08ac7212c2b1881a85df0bb417782210bbd0bee3fd88bb05f623da385c76f0bbe0baa180c301111115a638585688e0f1fcc47482fb11650bd645b82f511e515a6286852709761c0a228c4510ad210ba077c0ef01da1dca381c5990b2a13fa380c1a110e91bfe0af83ea85630ac41e246fd8c0a0902184c309098d1be61b586ed098d15a62bb81aa872f2f342154339867215a41d18396894f16541f984a6854f2ddc15386f9068e2b42164c2c90fc11a8637e88868ac70b243c242bd85920af43cd447f8b9e158a07bc47f01ee1a8237ec2c90f45099613282b887170f541c5417782ee1df43da88388df714f42df46f996ee2b322b0c56110690de61bc883a81ef11fc07b83a1175d1bde2e780368deb173c2d046ef8c0a2fc2376c1370a091bae211818c8dcf1b9c40d4493906e124c47a46e986d2188a373c84f05861e122aec5590aba1b962df84be8dbb21041b746db978233d2354c6a917e204dc25f421997be0862350cba107462e72184c59906110b4612d82ec825f0b4409744438376110a020c02f00810eae01a83aa84a715e435042338466094a30bc2350ee90576056815c823b047430b438782360e1a315c0290c551a562e4869480bf071c02f424f800e093a066c20101991b66003885689ab001c26a46d78ad613c424742678cf2099c40846d3859e1d4a26ac4d51035087e0ac821e858b227c16288e68d9b052440c46c991e6233c20788e287570a3c0ec4397872e0eac5cd430191d20c043f946c39526081c5c746bf905e20c441a87e506711ade61883ea859b0b3447344b396ea12cc59f421f843e0bc2350c26305d91a6e5468207170d0eb61d68b708d2f1fdc44682f3116d099e20884151259098613082ea843f087c13382ee86bb0d7444246438d6e190a349c40511a91a060db87a286732e7c19c8c5f0ad119e622288130cf119d620186748cf301a433ac405080e20220a7c5c7029e31f2335c409080623a22f4c5e910c90f3e2e884f5013e0f3a32cc20d0ba212dc32b80368a8317442a042fd85fa06aa326c4e510f9045e17d811683a700d414781d285970b2c43240898112023c010463787ae109a31ac2fb10a504d642881348c5b03f4081802083ff07fc54a81fd168d07fe10481ff14f118263ee886489ab2194167878489a7134c26a852108b117c60d08075093104a62d4812886f310241bc45eb80363522169c25b05a515be2b38911120a0fec4024567901e002a2b0c5610fa2100c3e94561880e1a5a2a2c43d0a4d0de620a87d482ef05dc1bc82cb0f5d0de644882cf0f1d0c0e54b8a9114d60de454142f9840219d217bc2f70fd60be43fe42f786060bdc45e454183d2146e25b809f09fd0ad612382b4844f091c3a8406f80de089a184c5bf09850196060803100c906b60d581ad06111466002852a8a2710fc61641bd837a061a060c0c1017e031a280c585071113fe12381aa89df0b542908562808b08fc120804507a5126e3bf87d101d2209a186c53d05aa0c32210c5cf084110b60d58243048e12340f943e989ae17542c981aa85a70b4c3a843d387e607ca1e6c8e111920fc447143ab874215a219cc569074a2e7a184c57908e90bf61e7854308e90b663b3873b0eca1cfc0ca8744855715440cb42a9806617c2129c0330755092e1cd83a515e9036e06d8c2c84932abc55a83991561091e2a2854108e908ee2bb815f07d108c6109823e845b) (ReplayFast.packedGroup 6 0x9c618583cc84c7098c177426d8996133430541a18342069c244426b8486096611881a3185d06b60d68ae6831716a40c540dd84da0374135424f960a2dbc0b68aca81a7034c1db40b98172215a122c0070c1d08ee03d8732808301041be84c70476174c04f853e847701041b78d4b114d086e00385e88433174c20f887082a3001c42540e183c60a92020c00f047601041cb8219188e038410c8245008206fc11d8151046a093c147821b0ba610941d784410801093e0df8151053a31bc0c68271084a3462122c219188e038402081bf0476054411a81d1048a0a3c12784bb084a2e0c15a424f9a32093a122c1bf02a20a8c627818503ba17c403a8245004108660e5823a81c308ec02080e1020603f410c8239046a11cc23e824103021992127c4730a1a090210ccd191a3e038411d8041038703f408184730025038611d804103960a7411c81d104321bac070834f03861aac19a42198476072c0e88219053908ee1278d190082347c11c823b0026113c5d9424f846a229c11c8041049e2fe401a850903ca16a41b781bf084a062a127c18d084a0dba126c1770f422ee210ccd190436097410c41c384ba097c10c4041846a08e4020824d038611f2126c235047201042c6407380e60dba10cc50d043109260dc8600847708d43534153893a06640ff40ed89d62a8a020c3c102a6010400780ec82bf0d7418082eb066903b60bb8330808303b40a983b9001e0f0468f823903a2340411d8041002e1b7c0af842f080508ee07684bf03a208d40a983b9001e0f0439086ab0926093c12482b10dbe09342078613089e09620a9c3b9001e0f040768d191a3e072c11c8235097e1e6468084ad0476330c2a48153178e0d745658b7308a22ddc195423b87de2ee210fc2770d81054e136821f04d5041e5b58b6f15960d2c13c81cd0476054a076c10707820ee400780ed08aa09240e5804088ab12ec12383c10cfa005c0e8853484930a740e58239071a1c84124824e81db003c08383c102120fbc22a87a101d91156083800f0f421c321f7c00f0f4205da083c3c10772003c1f781cb047207443558041020e036433e80d50af607742278403854e188a020c041069d0fbe1e0800f17720cc400785d3089e08340f383ee8663042438680ed86620d3c32e80ed0c911006201824082a71d8438f84010eb501d60a9807487ef3374334421b897e347c68c821b1066004a129c21704a6143414583228797094c38581f108e90ae61d182b882bf057c08c436d86da0a7a1d7c42517650e162c8818485bf33241b7423d88e608f213fc6c314b6081c290427d94fe02ec5604129820604a2132c265014a2c7413e8b02832b1db43a081950e8d0996052828704fe2d82007c00f07820992156ca7101762aca124c7cb01760922132c2ad04ca185c68c84d0855b099400782ad0bae156c37242ad801e082c13282e1055a1154372426584ca003c16f83bf05c50c661d78c9e80e7229c039884085bf12ec132800f077e0b8412383190ad20b7a18cc44f077e0b842e9826f03da0fba16fc5d3089e1532132c00f077e08d40e5826485871bb42ce82c283332a8c05d8198859719e4364400f846a003a144c33906ae0bac309426f8b2a1664291856e801f08e400740a987ee0d5a041c567059616e2007c6a70d521a9c14486a70eee1a9c1d48c250b1a1af400786970152153c34585710105049e1e2812704de0b7a041c5cd057609941dd80f30bc6020c1c283190ee204143fa43858f1e04144454083916a04143cf400f8b1a331435380b304520f2c5f8820b03b2003c1c280f315f62ab458a82c50105178e44488b305e61fca2e5c3a1073e2f222dec30106ba0bac19c42b9873e2c52093c1270789087610e82b88b7700d4683850885131e645f8419d802606160d1819d0309099617182df039a082c14482648a1308fc268823d0b7616dc23980d70a1116be2398240814f029c640406d80da3522132c4d1047a069c13284728b1b229c23e81c106dd11f665586a686bb0d74321847c86bb0d7423e4141828216fa108c5af042116064008d568afb0e2461685eb0b0915be1f985e4825710c46a1813f0255140e190847b19b509be13786108933165c2818580891301d424444038b7a14321f7c09f0b4100e62da803886170c2c20183ef11990ae624c82b88a9b168401cc5b70071148659a816b15ed104e21f8c30803f2d945ac8b99003e2e52207c40f08261044421440f8fae103c3e84511975e2e741cc8baa84b309645c844eb8ff22a641ca8a9c85eb0bd444644b38b5e0b0a220cc630bc50bae6a980e105d50fde1fb8403080e1f8a1fbc7e708222262175c2ed05d6140c27543578a222c72185c54d119d0b465ce8af706922ea2165c56f07ee104440a42c788061a4a133c4970d2901a61338068802f003400b426f81c2354c13742699aa609a2162caad06922c62161c5b50b760bf2160c2cb10350ac62be82d0850b0ac45eb424b8a6630d208cc57707d50106163829c803300641e180190082092c08c80410032023604686068233006408c8041049703fc07c82c2823300640208c41041a0462124c183049107fe444889f0582239a0c1c24b06162baa08cc1190032010430381010f05046600c80410306187408c41fd858a20c2066c3b303550106106804081731f143f740418032)) (q (ReplayFast.packedGroup 6 0x2be42e884f10be077c42940a98d9219ac46482c70d9100e642280d6800b135c05485d1015e035401c85a1000a017206ac20b001902be00680a90ba202bc25b80750b2e13fc10581db002218bc13540d3878a079c1e740af801a02a40e7820b051600e403a84e7048602bc07a40a989ce01d46b08d23001a082c05440cd87ae0332006c00d0abe0354069807503a9034e273800d077601d406984b70b26175416a829f06da07bc5fd828b01da075a07bc0090a5103d6177823081db004407640e380ea131a006c00d01ab01d4215400d81aa139c25b85d100ea075c0ea828b17f60034008829701c60b841de80ed800e144c07685970672216a076c3d304b210b2071c4b7054a091c0f6848e81ab01d426380d380ea075c00684e9098a12c40a086c6811b0c3c1888b9280eb01d404684bd097616542cc80e301aa03b4294868709c213640698075011a12ec2ca859901c60354076824d0a5213ec2cf868709c2160427e84bd0b0608e40e6820d06de079407a818b021103d60c680f315562c145878aff160e2c34585817101e903b625d84bd0f75035603a808d097616542cc80e301aa0f0425e80ed0a52112c34340ed80ea023425d85950b32038c06a83c1097a09bc16f40e38bf2164c25440d78062042a06ac08d00ea12f425d80d50e06034c2b4852909f6167c270858102ee08e420140d580ea02342cf85950b3212f406986ab01ae14a427d868709c2160407183d3086608e406a40e3801a076206bc4bb097a167c13785230b66332421984d10fda08dc06ac2a70e91034e0fd808d811a06fc03a40bd836a02f2054c22d047d023625c80750152072c25c8075011a02a6296852b09f20fa2046c075011a0f0c054408d80ea300404680750152134c1bf83bf01a608d4623818481a710c42b2850b0522311c19180d305961af4361827f0e5a053c3fe40a9800a149a052cd0301c5023627384e900ea157c2a2407581ee01d425e804080eb02341a784b90c4e311c11a80f700ea0d9c0528d5305d6109c06a872901ae1ac404180a901da2eda054c2950151035e1e286ab05c212cc1db8bb71706020a06ac0f7069e12e4046862700ea0d9c11a80a51aa6109c1758c4701ae0354358808304a61a6c076c19903f9035613880d481af109c06b874b01da081c28840d58d560b8434d40a580ea0d3c25c808d0c4e311c07b80d50862041c1de80d3021a0d84052410d80d219e43968807075a0a5415c85cb17150296361870705ce1cb417d80a50b86143c46e88bd11521ff447680a104a1034e21880d2820f10c435582e101a60b2c3618bb705cd0356046834f03a212e43138c47046a03dc06a84e909ce0ffc1e284b3020e109a06ac0d5072d041e17e83db07ae068203ac08d03a208d41a784b9048e01d412d83cb043901d6046834f0972189c623823501ee01d408340d381a60de439e40d3822e184c069410786ce10c408382cb021a09fc36187f305ce029415683a5035904361448830820f0a541478bd7044e0f1203ac08d069e03dc08e84b9048e07443138c47046a041c14583ab04be097400c856b03e20d9c01080750789041e1b3811d0972189c62382350cc20a540c240d781ae1da4083875c81af035c1c8410787fa1db206bc40907e21daa069c303152502a619c8830811b034c1de808d069e0f0427484e7015204fc11a8c4703b204ac06a80110b7a0fba054c0d3069e02a430e831a81532fe4046c34f09ce13a406983c101ee023416b813f01ae08e411a820b01520fe436b85b501b902a621885bd01520bb42da85790dad02a6218810701520d5c3a186790572334c0ca410788622224034826505b1035e11c80d5827e04ac0c6408d81a60ef41a7836109ce13a41e084b901ee083411a812701aa023421885bd01ae0e341348339010607fc5b740d7886216f410f80a9111103561068127047208d40e6813d0826057c218810d03921b1406a80d700da079c19183e506ba020c0a9810682bf03e42d74127844e07a415740d381a603dc171834f01a603dc11a820b06ce049a069c34f01ee034c25c8235188e2fe40af4185830a2eb20afc17709d2139c1b383c509660bf415a815f0661034e0e682350472034a03ac18d0e02342c03a40d3869e12e407b84e909ce0d9c1e284b305fa034c15a8cfd0656093c6a9828501062ee45b7424f83c22ee42e0824f04f2087c38c42b5831a1c0435a82b5076d034e0858cf301a50d3e07b8040866309e41d68728860702ec56f40f781ee0cc40fdc4bd001d03de1f1834f075e0f3425c85d507860efc2c983bb06620aec2a584e706c2100413982d5046a311c145818d01ee20c4034827f0fe503de0c6833901ee0bac207820703f6296c181872d03561c4433a856507ba18f43fe87f50fd22a7c55083530b8e1172207c5610511100611a8c4703b20634008832b07df144c19c86bf00d21b0a1f1c3cd077e0d3c11c8431030a0c6a1e6c00f06610ebe198800f046a082c363434f866208d42dd433186620d3c25c837d8b260c5a1a7c3bf1a021b72198c5ad006e1bd20eec67d0dbe043c0ee4075830a01d2162c2c5162906fe2ae8d1a831706fc0c5432b821216f201bc4bb0b3a00da0d0c1a1076d0c2e25b86568603055c1f142b5895a1262158c5770d6d0a962e8851a854714f427740918afe024213bc0310bcd) (ReplayFast.packedGroup 6 0x125c1b484f311c5029e02487a506d203844718557113d0276094855280d31f6c0d8873080c70bdc05387da80a314345f840478962019c03a84c4801708fc20682128007001c42b806300d2002c07487ef00920144001400b81d2011c010800a80d3072c023402181560082031c0ef01d101760f1820c808f01a40d08047027602e441740478db20274034804700ea018c0558caf02b2317402e88d1105e233c09384c9092e0f220acc0ab195e002a04ec6e900d30dac074405d8cf2233a023c8d300ba03a402480ab105e011c07786d9077e057403480e50212005c46781270cf21fbc46488d5013a1a2c2b88169115e317410b85b109be136c1518c7680d31fbc218815902fe01a433c846482bb01243d1415981d62322077c0070eee215a074c0750db1017602e84bd0db1017602e8623018b019c5f8405d80c61812028c16300a21ecc077879080a303a4075889480070424001404780a20174102804680bb29ec0fb804680a3080c023c13b0865009627d805c80072c5409d8025160a001c0c88aad14d6080c05d8003163d00960ac807501660dac535815d155a009458b803d032e01442f786a5162a04ec1628b1f069a2c146808479018a065402341978406003c582415d847205660ac8b1502762c7c5358b1702ba01ac58e83471632345c1b0813082bb11e458280470aa206540cb86a3074e19046058293027a0e641c68b1a82b30b142578a6b163e2ab405d8007162a04ec1a68b05163a19c4023855109860df41b587368043085c12085b70041054e2ef81530fb5008610b815d05e205640e6802103ca08f20e2c8e703f21e920e0c4d7089502062cf81be807700ec0148479090a02020d9c4f106fd06562a882090c3500fe01f8194834b0e9423d88c4832700bc1d280f581ea0c820bfcb35040e29c20bec51d0d660a4a0afc605055104b6229859b086104ae23c8d3081330fec04c409d880a0272076c15904c103560d980ec80e301c406a408d86260232094c4450d7a012412440f1820204a206dc5b507a103260e98512818b167c58e409d836e3272033c2350445018e25e800f00ea018c0fa8049018e02cc25e84bb0452072c1068235047203241d481a5184a002c5428b711596000c5b3406380c601d402480c7097a12ec0c983190192002c31283ad105d018e03a80ab00c6031c033800b0aea327c07882170a1a13f42d0815f07ed019e024812b075a126c0848b0480c701d42d8823517e1015e003885a808f04ec5398b1304062ca401480071672011c11c8235156a2bf405d81c700ae000c1a4834d165e2cdc595803d0b5602741aa83a7018a0dd41c58b32808f2ce45398b130406001c594804700ce2ad405d8063000711e400140638692130c2578b2e80071074001862a808f0dac03a804700ce2ad2023c18f14e602ec003836b0e6100e625783d504ae071400d85150b3a13a468040318472026c11c803902fe05f42c880fd051e00c402383f501b5011e023867b025a171201cc23304722114018803904723034105823c807307040bf817d0472303410680470072018c2994039847200e20e0c239013506be019864c83530a0401988ee81e332cc61b40b9875a08141018a948017002c0af80b88017002c0d488d280171fbc45782f3110e03c446a80b90a4a0efc467800b0dea12ec2c986ed00e9002e07888d50ae6002c07888d50ae623343f788af05e6221c1dd88c9061a232c0ef889c835303c446a80b9097a1fbc45782f3110e02e40e588d1119e152c417862300921e8c312826708cd0686024862281e303c43f7406b8b3e19c46b08d23095634541bf84ad00d5065601e886c832308e4033418f86d601d208bc117001d062e2e8842a830b06ac1bf8cbb031d05ee10f873904f62c4a0bac1e7041905ce3d282cd111103262e784a70ded031e3bb807480670da421280c9031a057c22b88a30066197a05fc0bf018d0326064815f86d201d2064cd250ba6109410885bf19421c3c1b387ba8147032401384830bb6198c136860b19c60e0419980a306b1054e11d886882831044205887a827f1054205887e827b0a7409dc089000902660a58bdc80cf311c6058033027a04ec05a84b100ce15d409f8193013104fe0f281e704c611d209ec0330ca206a417484c6827700cc605801d108a036a098c4af098504ae350882e8087010c0bb41278d02233a08dc53b0c89045e1b5800481f306c403d817281b718142d740bf876a036a053c63510cd0276188803d0b0d023e282842907660d42044c11704450206230849e80cb33540c84049813a0704024810102f6128405f82768093049c024809d01262fba024c049013a020401a80f900ca029c08d808880cb027407c80ff011e0194053408f813a024c0534049827604fc04e8127011e03042d4820b0091049e0ba809d813a08e40bd411786d6003a00fcb7b17122d9413a801e82170b443c0820e812f01c40858096806f167c01b409d82f600cc04e80670ddd04365b68b7307322d9a085c3e10685041e2b9858481ef027c37a40f588f61782045c08b08c5030e04580c281db06bc38a40d789ae06aa06ac3df067d00362be8580800b0354006800500ea157c07b40d581aa035c0028075077e03b42ba8cd681db181409840d7800a0102006c0050019035600280e2801b003416d82970081))) (q (q (ReplayFast.packedGroup 6 0x23fc21a80a30452029c011806506c60b22053c1310199028e051804906c6019402e803f004610ec21a880d11fe1ef436a834d01d6269a051c065004610d403a808585f221ba032c05d031a028c21d8437086a248403280850846029c0114085887610d421b892102ae017401181bd01520dba032c4350876008c00788ff019a02a4040405d807e008c007843b086a017405f810506920334042859f13be10c40328a0901c6230402382e51395041605f843b086a23fc071c05d1081033601f802306920d3451e40bf80ba10ec21c835f06ce0da405f83b911f502fe01f8023001e0d241a680711479029e25780a9097d028e007836106c601c202ec05d004501de0b684190d0618fc18e405980f61da201fc0591332285c4a9803f144e192c2f7860d019901c62cf80e280b30164011406d814e187a02cca17144e0854323864f00b2286c02ec00f095e02a40df84c3005601d419e834100920c0433e4059801e016419d834b138e288c2cf8046807f085402e8960804725d4001800f014625940118117037d008e01f800f014625942cf85950b32261c1a3839312fa2604257845b1a1e33c406c82fd09ba0f7c093860300da0d0401180c70cf900fe00780a312ca10ec21a803f1a1e13ec1d981050b3e16542cc8077130e06ac1a380cb12fa01b448e807108ae02fa082c0a312ca003c68783bb1a0501de0078979086e10d42c1859f130e105c4a580770cfd00fe001800f0146259421c810512fa12bc01f81290b2a16642c0835b09fe0bf434381ab030a22b45da8691091a0a644b58969054225ba094c00f0146259468081178536146201fc00f087610e421a8081089e167c27384e9084e247401f8924820b003c21d8439086a0cbc1a389870102113c2cf8d4109ce13a4213891d124a12b401f40ef868e000a051c98b0146261c4bc8975074203a2051c97501460e6c4c0800f089e13ec2cf81bf1a2a18dc273837e8147028c4a540e981f20c52051c97912ea01742ed8639062a262a03bc5db00b9003e0518191001e03bc23d807701d200b424380a9065204c451c40e993020ca4014894a80ef028c0c8800f01de01dc23d843901d200144b7898b12f20aac4a540cf820e0e2203bc00f00ee12bc26180a9887610d41b580a706c20d9c47f807d0ec501de05480a301de11ec243802d001e131c2c18077147a282408283210c7218542618d4b094a272c1178c13019e0b943ed89df02d611a2082c00f014603bc2638009074a268461f8c3107760ef41d984e500821be408440ef814610e45138a1712a611dc15580cd827627aa05cc43f0826033461f4077886e10d417f834d073e122a007c117001e028c09480b9005a000c1a48077148227cc50482050aa20a0c23d83210d9e18ec22f865280ef02e409480a3001e00b408b80ef00ee28440828a0481df27f408289ee80ef03bc0518129017200b4141807700720ca4526407781de028c00780b9040a154403b814d007228ba0a6c32709da198c356832c81df02e409480a300060d3408b8a5313f208142a88077146502e6051800f0252045c4f58a01017203bc51140b9886e10d42c5817101721a1420d40b98b1605c405c41298322045c4b789750146262c102855112f201de36d8214807f0bf41ed8840801f08a401f80a7001d00fe0518191007e04a4001897513d62804141807702c601ec21d8235029a10c42178d5305ce0d9431e414d887610dc25d814d043223641b2874c829b10e421a874f111a0b0c47540778146064401f8129086e10d403b8a1f073a2664227814d03521fda0a6c44f046a271c5008435084e354c17a88b7051e21ca03bc235138e08a401c8077143504a60518191007e288c1ca8a1f0746266406c897500060d2c50d8127046a00d468086650b5d02e6114863314020a0c183403f873e03bc4c38003073e0e6452480b901b20d2451e803f024f139c27480c8807f28cc00789f912ba080c05d803f00b903be21d843500ea113c0774105864203e65ec821481df0d8c46d40e9887610d41b48363000e21da067c437086a06ba05cc39f074a269a054c007014d028e00380a3014f10ec21a836b06ce0d8403a8876814710ec21a80a300ea00ac1b488da8147352c4e984c3095e291400380778676195430c828c80bb10ec21c814c80570d8c03a4027800e1b9a010c57101f1007600e8049004e00ac3f9810901e62324003885b009205cc1b588e511121e9402e802106d222cc47182f309690176473804902e60dac472883105c6125c588402b800e1ddc42d402780ae0efc1b588e511c6173402487a5036e02ac444877711921fcc079840b18061a2c2b8802700ee0ea401588b30d9632b4474846d0a16003c22c402b85e61b32013c4710cee23a40a18149195a22ca00ec02711ce0efc00e8067114d00760158067003900ae46b836b11ca01243d288e3036e02a4067800710b6072c3bb88310862081c102813b1519009e2a58049014e237c0138721106200ac1b488e2805701243d2836b11ca125c0db8164804f0dac47286f30de2152c02487a5016607d41b488e3005606dc08985310b92153c1d88c910d1a1a2401e86b90cb6009a015c2bb00ba0712013c1130a6206dc1d8802b0b92337c0b28105192213b424a802701461202053c13b00920dac472836311ae133c3d280a71062) (ReplayFast.packedGroup 6 0x12bc302800706fa183c1598541098900ae38780310c0a001c09d829b006a1bf466185af070a068c056860f01b203b43ed85ad10b60fac42f811b07f602ba00ec02b056d005e03d807d0fb5002e03385970b3e113c1fb800b002e11640624017809200041e282450a8e1bb40f0400b889e012400580370789002e0338597089e0fdc25d804900020eec16181e1177100062278001097600dc0058049018e019c2cf8429078a0b0c084801d066a0e0c028400b80ea0006022859f002e00e456c8ad708ee016c2c18acd005e2b4c01684ed0732002c02780410a960efc28b850308521ab400083c70ad9013e23b804902122984139817c805f00e400b8acd00b616742cf802f04460102017cacb15b2116442380b9071a002c563817b005e069201cc05b0012026c2838039185a0e3c1ec83b5018100e62cf809b0092141c3148335003a026a016cad915962b34569828709da064a00bc59f00b616740168847008a01041dc8429002e007419a803907b2181404740178b2e0ee421480490b3a042400b867d026e0d8c05c8d49006a1bfa016c04500ca00b41e18007009d00b6032859f08b216742c1827300d602e40298b7316da04345b384ed005a03d2029c59f00ca01ac07284a300b60fb41118153077e0f0c03787db010a059c223868d0bfe04d4029406f80de000c03e87230e36163c382406f80f201fc3ac875f0e261d74089844880d7167c09e838d066a00740a9406580b6167c0208049089e0f1202dc05b09e213d4282848d0031016e25e860508d6011425b84bd0b3a0f3c1b3843f06c21fc43578429034621e40378bac80b30424079800a809f0dc4084800a8057048c08f808a80172c1c588802b14d20644555800b000602ec1038349161612bc2fe804f06aa00f4584404f801600e419a402b83222aac53484e30176081c0438b08802b01d4002400b80162aac5878003069a2c1a005cb07161e00ac0058361002900ae01580159a2e03bc585400b960e2c3c26380450006026c1a383631a2e2c2a002c223009e10ac30284b7000a0a940f68247001500160028605009e10ac25b83610fda0d9c02d80070c12000c02c818b008a006415385970a0a0fcc00a80910851016e027842b000a0092027c05700b6001c03888610e6206e443385c7080a31f434785f5103610ac2ea8361000621646b080a107861e1402780bd0e76009c1bb885d0a7601aa02dc42b000e348400380730f0a219402b88670a1e1cc440d81b9080a016c3ed816110a6019403b8609040a0b4c297809c80ef1244192884f0a5e0b4a032c007109601942aa405b800e219443380570e6206e403987850a1e01dc032805b0cdd01de003886500ee04743044077800e1cc40dc8491023a213a039c00710ca015c433850f0e62206c0da82cf00e2218420283250b4e053a038c367085501ae69186d0804f063c035824500e204bc0134071843601ae022806b08de063c262406b86d601d403580451a4501ae0358191033901ae15d818f00d60c5c29c853703863282035c18f1a49009e1b5807500d6175415d807100e6134c01386fb0b7e12b42588cdd0029009e03582bb00ee0c5c29e802680ef1a74038407380d6175402282bd0df61312038c2bb003101ae15d8019008a1aac0bb84d503d6074438e85a9023e03f412e806a80db044c2c440258b4612dc23580250ded01661b584bd00b101ae052813c80b3011404d40538f0e01ec3844045818e01142cf8d2503220632007c00f0bed0116063805300b206ec0228155194e08841b9818905ba14ca029c06b00a60114332405d837631140c3405380b201740298231048207940d380ad049501ae02c81bb008a12c405a8c2280b30114332804500ba031c02c85d106e6014c32c803301a608c202cc05d008a0164108847f00810116019805903820114036805d00a606441c2824303ce01ac05885d1087a13d2035c053008a016401981c103220e1412181e7013e078c0f282410846060431680f1044a01ac17e406d8846039c4538d56808b108c02c8033008a12f4039404588460164019804500d71744039404580b2014c01981c1084601742cb80730cb212dc17e805d006632840c886070789005624681f3002a0112032c56307860b02029c0c703aa031c09d8c47012a014c08181d680a704ec62380590066063421585d100a60f1425b85970966035a02ec00500b30cdc0498222807f001c3c240258b2a06ca007c191001d008e03a806a801f0164227800f004600fc0168437086a00941a6806500ee01744ce4065804600fc1a6805d00ca26ac011803f069a00b421b843500ed009602e89a7001e00fc52980e91465003e01f800f00da0e841cd8a491466294c10a864b0bde2574306802513f101b602e803f0046269c1a6899d1356019601f8479004600b407c831e80b310dc21a806500da205421d892100460d8c02c891080db028c032800f087610e421a807100da243447f80a709f60f5c09683b3019606aa053c435087224341de87b70c2222ac007850b0b4a0eec48285dd122901b6011807100fe028c053806d001d029e011803f069201744d0816b141101c6032843b086a203403883630e4501c6051800f016601c4032843508760d8440640a380ca008c051836b06c210ec21a880d11fe01ec3b140a3814608a421d8435014e)) (q (ReplayFast.packedGroup 5 0x1b8c370801304e60054099804d0176012c35d8147029205142ec8631060a00ea00ac11302222174070884e80271814003813b02a200bc02c4011800e217c001800710c6113434585710d1219cc346866d008a1f6c20380050276052c01f80390f72217405d83bb01c20042004c00d000e0052000c00d000a04ec0ba80030012000c09d801300021872007c00d001d005e00680568017002c06a401580161cc2000c00b000100463c2886501be213a007c4c700070d84006836b09c604ec27384e9002a07d401a800700060d9c008801d0036007c08587db0032011c262813f094a01a4398808d000e06b400b827d08f226145768a6515de071c030803d090604ac05b80290d3e1a8c30a85db0c16176402f85ed181e33dc12a837b022a003c02a80d08033001c09d8035003a007c3ed836709d2139c00c836b004a15041858141000e015c3078731077a066421f80ce8023000c003800d027600d400c836b07da08ac011848d0022011427a80570fe21cc421487db10c201a421f80170232111c0c1814300421a2a008c13b00320034115848d0b6a0dac0118d61098a12bc218802d1a86109c6a085fb05620e34008813d03b5006e257816f1aae3524262810f0036032200fc01f004d00be2f482bf0842213a015c01d0005007e01b805c803b0a9c257800d0c0a130c1b087f0802b002c00a400d80ea002e044804906d602cc0058369010200342638309026201142ac83c5074e151c1d982451a9e020c0178042801b08a4005836b011202041b4836300ce012405981bf0b3201142ca80410bca0fcc106804f001a041c28083c50106152c292801f003a037200fc02b003e2d0c5c380311519013e2a184a88083002c1b581bf06d2012427b851f09f602ac1e287c90242066c020400b80160dac3cc80c48017022400586650189010e5c38a8d16fe18845bd4041824a030a01dc133017632340bc40398132169c0364037806e03fc08081d8806f04e41c38442806b0dac2f94031840200ea017c1f5000900b61dc80da80570aec02140019942181401a800101f6352c2d740019a961814003870f02760a6c01a8031005600b437e819f0b5e0e140f380d901da216c017800101ee0102017c063021900b6016802b00621814003870f051e04ec14d80350006056c01784c5095a090445385af070a068c06c806307d604343338b6a805f016c153402d80561814387813b053600d4257802d098a12bc022805b0ba2084404b81dc805b12bc30286fd033e130445385af034602b40f38001013e0d1406c83e680571814003870f051e04ec14d802b095e00b40cf84c11986079c34c860e805b) (q (ReplayFast.packedGroup 1 0xf0400385e9025e183a001c3bf0003003400380170002002400780450fb6002c430803f0006001c43180110ae601143ed84070b9a160c002813b01d6) (ReplayFast.packedGroup 0 0x1001e113c006803302be04ec00280030056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18532 : (runProg 6 (evenMask 217) (s18532,get4 s18532 0) p18532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s18532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5159 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R (R Z6495 u94 94) u98 98),Z980,Z980⟩,Z2358,Z3437⟩,⟨⟨Z269,(R (R Z5510 u32 32) u96 96),Z269,Z269⟩,⟨Z1300,(R (R Z6790 u68 68) u116 116),Z1300,Z1300⟩,(R u49 Z2596 49),Z3745⟩,⟨⟨Z497,(R (R Z5796 u102 102) u106 106),Z497,Z497⟩,⟨Z1519,(R Z7096 u94 94),Z1519,Z1519⟩,(R u113 Z2953 113),(R (R Z4552 u32 32) u96 96)⟩,⟨⟨Z710,Z6079,Z710,Z710⟩,⟨Z2108,(R (R Z7657 u99 99) u116 116),Z2108,Z2108⟩,Z3175,(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5206,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 Z1063 87),(R Z6548 u98 98),(R u87 Z1063 87),(R u87 Z1063 87)⟩,Z2378,Z3569⟩,⟨⟨(R u15 Z309 15),(R (R Z5602 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z6859 u68 68),Z1343,Z1343⟩,(R Z2672 u36 36),Z3794⟩,⟨⟨(R u79 Z551 79),Z5828,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u36 36),(R Z7127 u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2995,(R Z4761 u106 106)⟩,⟨⟨(R u79 Z747 79),Z6139,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2154,(R (R Z7767 u98 98) u116 116),Z2154,Z2154⟩,(R Z3226 u94 94),(R Z4995 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5282 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6619 u116 116),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2446 79) 127),Z3639⟩,⟨⟨(R u104 Z394 104),Z5683,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1398,Z6942,Z1398,Z1398⟩,(R u118 (R Z2801 u114 114) 118),Z3868⟩,⟨⟨(R Z612 u68 68),(R Z5918 u99 99),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1920 u102 102),(R Z7334 u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3057 127),Z4834⟩,⟨⟨(R u79 Z789 79),Z6292,(R u79 Z789 79),(R u79 Z789 79)⟩,(R u108 (R u100 Z2286 100) 108),(R u127 (R Z3263 u95 95) 127),(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5369 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z6719 u68 68),Z1267,Z1267⟩,(R u49 Z2516 49),Z3688⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1445 u96 96),(R (R Z6989 u94 94) u116 116),(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u127 (R u87 Z2852 87) 127),(R (R Z4269 u32 32) u96 96)⟩,⟨⟨(R u79 Z660 79),(R (R Z6019 u68 68) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z7584 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u108 Z3116 108),(R Z4875 u102 102)⟩,⟨⟨Z941,Z6420,Z941,Z941⟩,Z2341,Z3324,(R (R Z5104 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5164 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,(R Z6503 u94 94),Z990,Z990⟩,Z2362,Z3463⟩,⟨⟨Z275,(R (R (R Z5535 u32 32) u96 96) u106 106),Z275,Z275⟩,⟨(R Z1309 u18 18),(R (R Z6820 u68 68) u99 99),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u49 Z2610 49),Z3758⟩,⟨⟨(R Z508 u106 106),(R (R Z5801 u102 102) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7109 u99 99),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2961,Z4735⟩,⟨⟨(R Z720 u94 94),Z6088,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z2130 u106 106),(R (R Z7693 u94 94) u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3189,(R Z4945 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5236 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z6560 u98 98) u116 116),Z1076,Z1076⟩,(R (R Z2396 u102 102) u106 106),Z3579⟩,⟨⟨(R u79 Z331 79),(R (R Z5607 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z6886,Z1369,Z1369⟩,(R u49 Z2719 49),Z3829⟩,⟨⟨Z562,(R Z5843 u106 106),Z562,Z562⟩,⟨(R Z1787 u36 36),(R Z7136 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3015 u106 106) u114 114),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6156,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2203,(R Z7812 u116 116),Z2203,Z2203⟩,(R u63 Z3241 63),(R (R Z5007 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z5297 u106 106),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 Z1195 24),Z6659,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R Z2477 u44 44),Z3649⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z6960 u94 94),Z1408,Z1408⟩,Z2806,Z3878⟩,⟨⟨(R u15 Z621 15),(R Z5942 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1931,(R Z7412 u94 94),Z1931,Z1931⟩,Z3068,(R (R (R Z4850 u32 32) u96 96) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6312 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2300,(R u63 Z3269 63),Z5049⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5383 u102 102) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u81 81),(R Z6736 u68 68),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u113 Z2530 113),Z3716⟩,⟨⟨Z471,(R (R (R Z5737 u32 32) u96 96) u106 106),Z471,Z471⟩,⟨Z1471,(R (R Z6998 u98 98) u116 116),Z1471,Z1471⟩,(R u118 (R u104 Z2899 104) 118),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z686,Z6039,Z686,Z686⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7634 u94 94) u99 99),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u63 Z3128 63),Z4894⟩,⟨⟨Z952,(R Z6452 u94 94),Z952,Z952⟩,Z2345,Z3352,(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5174 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u23 23),(R (R Z6523 u94 94) u116 116),(R Z1045 u23 23),(R Z1045 u23 23)⟩,Z2366,Z3501⟩,⟨⟨Z285,(R (R Z5540 u32 32) u96 96),Z285,Z285⟩,⟨(R u82 Z1323 82),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2654,Z3762⟩,⟨⟨(R u15 Z518 15),(R Z5807 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7115 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2978,(R (R Z4740 u32 32) u96 96)⟩,⟨⟨(R u15 Z726 15),Z6112,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2135,(R Z7729 u94 94),Z2135,Z2135⟩,(R Z3201 u54 54),(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1090 24),(R Z6580 u99 99),(R u24 Z1090 24),(R u24 Z1090 24)⟩,(R (R Z2400 u102 102) u106 106),Z3598⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z5655 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1388 u95 95),Z6895,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u118 (R u113 Z2733 113) 118),Z3847⟩,⟨⟨Z579,(R Z5852 u106 106),Z579,Z579⟩,⟨Z1873,Z7159,Z1873,Z1873⟩,(R u63 Z3024 63),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨(R u15 Z760 15),Z6244,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2214 u44 44),(R u127 Z3250 127),(R (R Z5011 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5346,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,Z6672,Z1235,Z1235⟩,(R u108 Z2492 108),Z3666⟩,⟨⟨Z429,(R (R (R Z5722 u32 32) u96 96) u102 102),Z429,Z429⟩,⟨Z1422,Z6974,Z1422,Z1422⟩,(R u63 Z2820 63),Z3883⟩,⟨⟨(R u79 Z645 79),(R (R Z5988 u68 68) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z7438 u94 94),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z3086,(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R u82 Z907 82),(R Z6340 u116 116),(R u82 Z907 82),(R u82 Z907 82)⟩,Z2318,(R u127 Z3292 127),(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5388 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),(R Z6744 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2535 113),Z3724⟩,⟨⟨Z481,(R (R Z5748 u32 32) u96 96),Z481,Z481⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z7013 u116 116),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2929 49),(R (R (R Z4525 u32 32) u96 96) u106 106)⟩,⟨⟨Z691,Z6056,Z691,Z691⟩,⟨Z2083,(R (R Z7640 u94 94) u116 116),Z2083,Z2083⟩,(R u127 Z3152 127),(R (R Z4910 u32 32) u96 96)⟩,⟨⟨Z963,(R Z6460 u99 99),Z963,Z963⟩,Z2350,Z3372,(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5188,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1052 87),(R (R Z6536 u98 98) u99 99),(R u87 Z1052 87),(R u87 Z1052 87)⟩,Z2370,Z3525⟩,⟨⟨(R Z296 u102 102),(R Z5555 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1330,(R (R Z6842 u68 68) u98 98),Z1330,Z1330⟩,(R Z2668 u36 36),Z3767⟩,⟨⟨(R u79 Z539 79),(R Z5816 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7120 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2987,Z4754⟩,⟨⟨(R u79 Z742 79),(R Z6131 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2144,(R Z7755 u98 98),Z2144,Z2144⟩,(R u118 Z3214 118),Z4978⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5266 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z6607,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,(R u63 (R u15 Z2420 15) 63),Z3632⟩,⟨⟨Z364,(R (R Z5660 u32 32) u96 96),Z364,Z364⟩,⟨(R Z1393 u95 95),(R Z6929 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u118 Z2783 118),Z3860⟩,⟨⟨(R u108 Z595 108),Z5871,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1896,(R Z7171 u116 116),Z1896,Z1896⟩,(R u127 Z3049 127),(R (R Z4815 u32 32) u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z6260 u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 (R u100 Z2273 100) 108),(R u127 Z3255 127),(R Z5028 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5365 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,(R Z6708 u116 116),Z1260,Z1260⟩,(R u49 Z2509 49),Z3675⟩,⟨⟨(R u65 Z441 65),(R (R Z5727 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1434,Z6981,Z1434,Z1434⟩,(R u127 Z2846 127),(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z6000 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2001 u40 40),(R Z7449 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u108 Z3100 108),(R Z4870 u102 102)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u114 114),(R Z6411 u98 98),(R (R u82 (R Z914 u81 81) 82) u114 114),(R (R u82 (R Z914 u81 81) 82) u114 114)⟩,Z2328,Z3317,Z5074⟩⟩,⟨⟨⟨Z261,(R Z5398 u106 106),Z261,Z261⟩,⟨Z1292,(R (R Z6768 u68 68) u94 94),Z1292,Z1292⟩,(R u49 Z2544 49),Z3738⟩,⟨⟨Z486,(R (R Z5789 u102 102) u106 106),Z486,Z486⟩,⟨Z1509,Z7033,Z1509,Z1509⟩,(R u113 Z2943 113),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨Z696,(R Z6067 u99 99),Z696,Z696⟩,⟨Z2096,(R Z7646 u98 98),Z2096,Z2096⟩,(R u127 Z3163 127),Z4920⟩,⟨⟨(R u24 Z976 24),Z6479,(R u24 Z976 24),(R u24 Z976 24)⟩,Z2354,Z3417,(R (R Z5145 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5160 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z987 24),(R (R Z6496 u94 94) u98 98),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2359,Z3452⟩,⟨⟨Z270,(R Z5514 u106 106),Z270,Z270⟩,⟨Z1301,(R (R Z6807 u68 68) u94 94),Z1301,Z1301⟩,(R u49 Z2597 49),Z3746⟩,⟨⟨Z502,(R (R Z5797 u102 102) u106 106),Z502,Z502⟩,⟨Z1520,Z7103,Z1520,Z1520⟩,(R u113 Z2955 113),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z715,Z6080,Z715,Z715⟩,⟨Z2121,Z7663,Z2121,Z2121⟩,Z3177,Z4938⟩⟩,⟨⟨⟨Z35,Z5222,Z35,Z35⟩,⟨(R u87 Z1064 87),(R Z6555 u98 98),(R u87 Z1064 87),(R u87 Z1064 87)⟩,Z2384,Z3572⟩,⟨⟨(R u15 Z315 15),(R (R Z5604 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1363,(R Z6870 u68 68),Z1363,Z1363⟩,(R Z2673 u36 36),Z3799⟩,⟨⟨(R u79 Z555 79),(R Z5838 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,(R Z7131 u98 98),Z1737,Z1737⟩,Z2998,Z4764⟩,⟨⟨(R u79 Z748 79),Z6140,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2155,(R Z7772 u99 99),Z2155,Z2155⟩,(R u63 Z3234 63),(R (R (R Z5003 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5284 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z6620 u116 116),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2447 79) 127),Z3641⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5701,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1402,(R Z6943 u116 116),Z1402,Z1402⟩,(R u118 (R (R Z2802 u102 102) u114 114) 118),Z3873⟩,⟨⟨Z618,Z5922,Z618,Z618⟩,⟨(R Z1922 u102 102),Z7339,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3061 127),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),Z6304,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u108 (R u100 Z2288 100) 108),(R u63 Z3265 63),(R Z5038 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5370 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R (R Z6720 u68 68) u94 94),Z1268,Z1268⟩,(R u49 Z2517 49),Z3697⟩,⟨⟨Z455,(R (R (R Z5734 u32 32) u96 96) u106 106),Z455,Z455⟩,⟨(R Z1446 u96 96),(R Z6991 u94 94),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2859,(R (R Z4271 u32 32) u96 96)⟩,⟨⟨Z671,(R (R Z6020 u68 68) u116 116),Z671,Z671⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z7587 u94 94),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R Z3119 u116 116),Z4879⟩,⟨⟨(R u87 Z948 87),Z6436,(R u87 Z948 87),(R u87 Z948 87)⟩,Z2342,Z3326,(R Z5106 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5166,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z998 82),(R Z6504 u94 94),(R u82 Z998 82),(R u82 Z998 82)⟩,Z2363,Z3465⟩,⟨⟨Z276,(R (R Z5536 u32 32) u96 96),Z276,Z276⟩,⟨(R u82 Z1316 82),(R Z6821 u68 68),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u113 Z2633 113),Z3759⟩,⟨⟨(R Z509 u106 106),(R Z5802 u102 102),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7110,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2965,Z4737⟩,⟨⟨(R Z721 u94 94),(R Z6091 u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z2131 u106 106),(R (R Z7696 u94 94) u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3196,Z4947⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5247 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1078 24),(R Z6568 u98 98),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R Z2397 u106 106),Z3589⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z5621 u102 102),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1371,Z6889,Z1371,Z1371⟩,(R u118 (R u113 Z2727 113) 118),Z3830⟩,⟨⟨Z565,(R Z5845 u106 106),Z565,Z565⟩,⟨(R Z1788 u36 36),(R Z7144 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3016 u106 106) u114 114),Z4780⟩,⟨⟨(R u79 Z755 79),(R Z6159 u116 116),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2204,(R Z7837 u116 116),Z2204,Z2204⟩,(R u63 Z3247 63),(R (R Z5008 u32 32) u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z5329 u32 32) u96 96),Z146,Z146⟩,⟨(R u24 Z1198 24),Z6660,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R Z2478 u40 40),Z3651⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1409,(R Z6971 u94 94),Z1409,Z1409⟩,(R u63 Z2808 63),Z3879⟩,⟨⟨(R u15 Z622 15),(R Z5955 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1933,(R Z7423 u94 94),Z1933,Z1933⟩,Z3071,(R (R (R Z4852 u32 32) u96 96) u106 106)⟩,⟨⟨(R u82 Z901 82),Z6319,(R u82 Z901 82),(R u82 Z901 82)⟩,Z2303,(R u63 Z3270 63),Z5050⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5384 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u81 81),(R (R Z6737 u68 68) u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u113 Z2531 113),Z3718⟩,⟨⟨Z472,(R (R Z5739 u32 32) u96 96),Z472,Z472⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z7000 u98 98),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,Z2912,(R (R Z4472 u32 32) u96 96)⟩,⟨⟨Z688,Z6051,Z688,Z688⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z7635 u94 94),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3138 63),Z4897⟩,⟨⟨(R u87 Z960 87),(R Z6455 u98 98),(R u87 Z960 87),(R u87 Z960 87)⟩,Z2347,Z3355,(R (R Z5127 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5177 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u23 23),(R (R Z6524 u94 94) u116 116),(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2367,Z3505⟩,⟨⟨Z287,(R (R Z5541 u32 32) u96 96),Z287,Z287⟩,⟨Z1324,(R (R Z6835 u68 68) u94 94),Z1324,Z1324⟩,Z2656,Z3763⟩,⟨⟨(R u15 Z519 15),(R Z5810 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7117,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2981,(R Z4742 u102 102)⟩,⟨⟨(R u15 Z728 15),Z6120,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2141,(R (R Z7733 u98 98) u99 99),Z2141,Z2141⟩,(R Z3203 u54 54),(R Z4972 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5262 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1108 82),(R Z6587 u99 99),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2401,Z3604⟩,⟨⟨Z353,(R (R (R Z5656 u32 32) u96 96) u106 106),Z353,Z353⟩,⟨(R Z1389 u95 95),Z6897,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2738 113),Z3848⟩,⟨⟨(R Z587 u44 44),Z5853,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1885,Z7162,Z1885,Z1885⟩,(R u63 Z3025 63),(R Z4792 u106 106)⟩,⟨⟨(R u15 Z762 15),Z6248,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u108 Z2218 108),(R u127 Z3251 127),(R (R Z5022 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5352 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1236,(R Z6691 u116 116),Z1236,Z1236⟩,(R u104 Z2494 104),Z3668⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z6976,Z1423,Z1423⟩,(R u127 Z2834 127),Z3885⟩,⟨⟨(R u79 Z646 79),(R (R Z5991 u68 68) u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1989,(R Z7440 u94 94),Z1989,Z1989⟩,(R Z3092 u44 44),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u82 (R Z911 u81 81) 82),Z6347,(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,Z2319,(R u127 Z3293 127),(R Z5066 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5389 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R Z6747 u68 68),Z1288,Z1288⟩,(R u113 Z2537 113),Z3733⟩,⟨⟨Z483,(R (R Z5749 u32 32) u96 96),Z483,Z483⟩,⟨Z1506,Z7023,Z1506,Z1506⟩,(R u49 Z2930 49),(R (R (R Z4527 u32 32) u96 96) u106 106)⟩,⟨⟨Z693,(R Z6060 u94 94),Z693,Z693⟩,⟨Z2084,(R Z7642 u94 94),Z2084,Z2084⟩,(R u127 Z3153 127),(R Z4912 u102 102)⟩,⟨⟨(R Z967 u81 81),Z6463,(R Z967 u81 81),(R Z967 u81 81)⟩,Z2351,Z3380,(R (R (R Z5141 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5197 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1053 87),(R Z6539 u98 98),(R u87 Z1053 87),(R u87 Z1053 87)⟩,Z2371,Z3547⟩,⟨⟨(R Z297 u102 102),(R Z5558 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u82 Z1334 82),(R (R Z6844 u68 68) u98 98),(R u82 Z1334 82),(R u82 Z1334 82)⟩,Z2669,Z3773⟩,⟨⟨(R u79 Z543 79),(R Z5817 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1729,(R Z7122 u94 94),Z1729,Z1729⟩,Z2989,Z4755⟩,⟨⟨(R u79 Z743 79),(R Z6132 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2145,(R Z7758 u98 98),Z2145,Z2145⟩,Z3215,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5267 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1167 87),Z6608,(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R u63 (R u15 Z2421 15) 63),Z3633⟩,⟨⟨(R u24 Z365 24),(R (R Z5661 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1394,Z6933,Z1394,Z1394⟩,(R u118 Z2788 118),Z3861⟩,⟨⟨(R u108 Z601 108),(R Z5874 u68 68),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1897,(R Z7304 u116 116),Z1897,Z1897⟩,(R u127 Z3050 127),(R Z4819 u106 106)⟩,⟨⟨(R u79 Z785 79),Z6264,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u100 Z2276 100) 108),(R u127 Z3257 127),(R Z5029 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1262,(R Z6713 u68 68),Z1262,Z1262⟩,(R u49 Z2510 49),Z3680⟩,⟨⟨(R u65 Z447 65),(R (R Z5728 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1435,(R (R Z6982 u94 94) u98 98),Z1435,Z1435⟩,(R u127 (R u87 Z2847 87) 127),(R (R Z4080 u32 32) u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z6008 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2006 104),Z7464,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u108 Z3107 108),(R Z4871 u102 102)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u114 114),(R Z6412 u98 98),(R (R u82 (R Z915 u81 81) 82) u114 114),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,Z2329,Z3318,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨Z262,(R Z5399 u106 106),Z262,Z262⟩,⟨Z1294,(R (R Z6776 u68 68) u116 116),Z1294,Z1294⟩,(R u49 Z2549 49),Z3739⟩,⟨⟨Z488,(R Z5790 u102 102),Z488,Z488⟩,⟨Z1510,(R Z7071 u94 94),Z1510,Z1510⟩,(R u113 Z2946 113),(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z697,(R Z6068 u99 99),Z697,Z697⟩,⟨Z2099,(R Z7648 u98 98),Z2099,Z2099⟩,(R u127 Z3164 127),Z4921⟩,⟨⟨(R u24 Z977 24),Z6480,(R u24 Z977 24),(R u24 Z977 24)⟩,Z2355,Z3418,(R (R Z5146 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5161 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z988 24),(R (R Z6499 u94 94) u99 99),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2360,Z3458⟩,⟨⟨Z272,(R (R Z5521 u32 32) u96 96),Z272,Z272⟩,⟨Z1304,(R (R Z6818 u68 68) u94 94),Z1304,Z1304⟩,(R u49 Z2598 49),Z3749⟩,⟨⟨Z506,(R (R Z5798 u102 102) u106 106),Z506,Z506⟩,⟨(R Z1522 u32 32),(R Z7107 u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,(R u113 Z2956 113),Z4733⟩,⟨⟨(R Z718 u94 94),Z6085,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2125,Z7677,Z2125,Z2125⟩,Z3183,(R (R Z4941 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5224 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1065 87),(R Z6556 u98 98),(R u87 Z1065 87),(R u87 Z1065 87)⟩,Z2390,Z3575⟩,⟨⟨(R u15 Z318 15),(R (R Z5605 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,(R Z6873 u68 68),Z1364,Z1364⟩,Z2700,Z3800⟩,⟨⟨(R u79 Z556 79),(R Z5839 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1783,(R Z7133 u98 98),Z1783,Z1783⟩,Z3004,Z4768⟩,⟨⟨(R u79 Z750 79),Z6148,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2156,Z7804,Z2156,Z2156⟩,(R u63 Z3235 63),(R (R (R Z5005 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5285 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6627,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,Z2454,Z3642⟩,⟨⟨Z406,Z5704,Z406,Z406⟩,⟨Z1403,Z6945,Z1403,Z1403⟩,(R u118 (R (R Z2804 u102 102) u114 114) 118),Z3874⟩,⟨⟨(R u15 Z619 15),Z5930,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1923,(R Z7340 u116 116),Z1923,Z1923⟩,(R u127 Z3062 127),(R Z4842 u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u108 (R Z2291 u106 106) 108),(R u63 Z3266 63),(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5371 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,(R Z6727 u68 68),Z1277,Z1277⟩,(R u49 Z2518 49),Z3701⟩,⟨⟨Z459,(R (R (R Z5735 u32 32) u96 96) u106 106),Z459,Z459⟩,⟨Z1452,(R Z6995 u98 98),Z1452,Z1452⟩,(R (R Z2880 u40 40) u54 54),(R (R Z4272 u32 32) u96 96)⟩,⟨⟨Z678,Z6031,Z678,Z678⟩,⟨(R u104 Z2065 104),(R Z7593 u98 98),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3124,(R Z4887 u106 106)⟩,⟨⟨(R u87 Z949 87),(R Z6440 u116 116),(R u87 Z949 87),(R u87 Z949 87)⟩,Z2343,Z3327,(R Z5108 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z6512 u94 94),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,Z2364,Z3467⟩,⟨⟨Z281,(R (R Z5538 u32 32) u96 96),Z281,Z281⟩,⟨Z1318,(R Z6825 u68 68),Z1318,Z1318⟩,(R u113 Z2635 113),Z3760⟩,⟨⟨(R Z510 u106 106),(R Z5803 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1659,Z7112,Z1659,Z1659⟩,Z2971,Z4738⟩,⟨⟨(R Z722 u94 94),(R Z6092 u116 116),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z2133 u106 106),(R Z7719 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3198 u54 54),Z4948⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5249 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1079 24),(R Z6572 u99 99),(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R Z2398 u102 102),Z3595⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z5632 u106 106),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1376,(R Z6890 u94 94),Z1376,Z1376⟩,(R u118 (R u113 Z2731 113) 118),Z3842⟩,⟨⟨Z567,(R Z5849 u106 106),Z567,Z567⟩,⟨(R Z1789 u36 36),Z7146,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3017 u106 106) u114 114),Z4781⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6160 u116 116),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2210 u44 44),Z7839,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3248 127),(R (R Z5009 u32 32) u96 96)⟩⟩,⟨⟨⟨Z152,(R Z5333 u106 106),Z152,Z152⟩,⟨(R u24 Z1201 24),(R Z6663 u116 116),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R (R Z2479 u40 40) u44 44),Z3661⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R Z6972 u98 98),Z1410,Z1410⟩,(R u63 Z2811 63),Z3880⟩,⟨⟨(R u15 Z630 15),(R Z5956 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1942,(R (R Z7434 u94 94) u98 98),Z1942,Z1942⟩,Z3073,(R (R Z4854 u32 32) u96 96)⟩,⟨⟨(R u82 Z902 82),Z6320,(R u82 Z902 82),(R u82 Z902 82)⟩,Z2312,(R u63 Z3272 63),Z5053⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5385 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u81 81),(R (R Z6738 u68 68) u98 98),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u113 Z2532 113),Z3719⟩,⟨⟨Z475,(R (R Z5742 u32 32) u96 96),Z475,Z475⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7005 u99 99),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u49 Z2920 49),(R (R (R Z4520 u32 32) u96 96) u102 102)⟩,⟨⟨Z689,Z6052,Z689,Z689⟩,⟨(R u104 Z2076 104),(R Z7637 u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u63 Z3140 63),Z4900⟩,⟨⟨(R u87 Z961 87),(R Z6456 u98 98),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2348,Z3357,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5183,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,(R Z6532 u94 94),Z1048,Z1048⟩,Z2368,Z3517⟩,⟨⟨Z290,(R (R Z5552 u102 102) u106 106),Z290,Z290⟩,⟨(R u82 Z1328 82),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u82 Z1328 82),(R u82 Z1328 82)⟩,Z2658,Z3764⟩,⟨⟨(R u15 Z525 15),(R Z5812 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7118 u94 94) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2984,Z4747⟩,⟨⟨(R u15 Z731 15),Z6124,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2142,(R Z7744 u98 98),Z2142,Z2142⟩,(R u118 Z3208 118),Z4974⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5264 u32 32) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u118 (R u82 Z1109 82) 118),(R Z6588 u99 99),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,(R u63 (R u15 Z2411 15) 63),Z3613⟩,⟨⟨Z354,(R (R Z5657 u32 32) u96 96),Z354,Z354⟩,⟨(R Z1390 u95 95),Z6900,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2745 113),Z3854⟩,⟨⟨(R Z588 u44 44),Z5864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1893,(R Z7167 u116 116),Z1893,Z1893⟩,(R u63 Z3037 63),Z4795⟩,⟨⟨(R u15 Z763 15),(R Z6252 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2219 108),(R u127 Z3253 127),(R Z5024 u102 102)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5358,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1254,(R Z6692 u116 116),Z1254,Z1254⟩,(R u108 (R u104 Z2497 104) 108),Z3670⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z6978,Z1424,Z1424⟩,(R u127 Z2837 127),Z3886⟩,⟨⟨(R u79 Z647 79),(R (R Z5992 u68 68) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1990,(R (R Z7441 u94 94) u116 116),Z1990,Z1990⟩,(R Z3094 u44 44),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u114 114),Z6348,(R (R u82 (R Z912 u81 81) 82) u114 114),(R (R u82 (R Z912 u81 81) 82) u114 114)⟩,Z2326,(R u127 Z3295 127),Z5069⟩⟩,⟨⟨⟨Z244,(R Z5390 u106 106),Z244,Z244⟩,⟨Z1289,(R Z6764 u68 68),Z1289,Z1289⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3735⟩,⟨⟨Z484,(R (R Z5750 u32 32) u96 96),Z484,Z484⟩,⟨Z1507,Z7026,Z1507,Z1507⟩,(R u49 Z2932 49),(R (R (R Z4528 u32 32) u96 96) u106 106)⟩,⟨⟨Z694,(R Z6063 u98 98),Z694,Z694⟩,⟨Z2087,(R (R Z7643 u98 98) u99 99),Z2087,Z2087⟩,(R u127 Z3154 127),Z4916⟩,⟨⟨Z970,Z6464,Z970,Z970⟩,Z2352,Z3395,(R (R Z5142 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5199 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1057,(R Z6540 u98 98),Z1057,Z1057⟩,Z2373,Z3553⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1337 u94 94),(R (R Z6847 u68 68) u98 98),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2670 u36 36),Z3774⟩,⟨⟨(R u79 Z544 79),(R Z5819 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1734 u36 36),(R Z7124 u94 94),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2990,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z6135 u99 99),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2146,(R (R Z7763 u98 98) u116 116),Z2146,Z2146⟩,(R u118 Z3217 118),(R Z4984 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5278 u102 102) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6615,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2437 79) 127),Z3635⟩,⟨⟨(R Z375 u40 40),(R (R Z5662 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1396,Z6934,Z1396,Z1396⟩,(R u118 Z2794 118),Z3863⟩,⟨⟨(R u108 Z604 108),Z5882,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1918 u102 102),(R Z7332 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3051 127),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u79 Z786 79),Z6272,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u100 Z2277 100) 108),(R u127 Z3258 127),Z5032⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5367 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1264,(R Z6715 u68 68),Z1264,Z1264⟩,(R u49 Z2514 49),Z3684⟩,⟨⟨(R u65 Z449 65),(R (R Z5731 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1442 u96 96),(R Z6986 u94 94),(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u127 Z2849 127),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z6015 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2029 u99 99),(R Z7567 u94 94),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u108 Z3109 108),(R Z4872 u102 102)⟩,⟨⟨Z917,(R Z6416 u99 99),Z917,Z917⟩,Z2338,Z3319,(R Z5081 u106 106)⟩⟩,⟨⟨⟨Z263,Z5408,Z263,Z263⟩,⟨Z1295,(R (R Z6782 u68 68) u94 94),Z1295,Z1295⟩,Z2594,Z3741⟩,⟨⟨Z491,(R Z5791 u102 102),Z491,Z491⟩,⟨Z1517,Z7081,Z1517,Z1517⟩,(R u113 Z2947 113),(R (R Z4544 u32 32) u96 96)⟩,⟨⟨Z702,Z6071,Z702,Z702⟩,⟨Z2104,(R Z7651 u98 98),Z2104,Z2104⟩,(R u127 Z3165 127),(R (R Z4926 u32 32) u96 96)⟩,⟨⟨Z978,(R Z6483 u116 116),Z978,Z978⟩,Z2356,Z3420,(R (R Z5147 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5163 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z989 24),(R (R Z6500 u94 94) u99 99),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2361,Z3460⟩,⟨⟨Z273,(R (R (R Z5533 u32 32) u96 96) u102 102),Z273,Z273⟩,⟨Z1307,(R (R Z6819 u68 68) u98 98),Z1307,Z1307⟩,(R u49 Z2606 49),Z3756⟩,⟨⟨(R Z507 u106 106),(R (R Z5800 u102 102) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1526 u32 32),(R Z7108 u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u113 Z2958 113),Z4734⟩,⟨⟨Z719,Z6087,Z719,Z719⟩,⟨Z2128,(R Z7682 u116 116),Z2128,Z2128⟩,Z3184,(R Z4943 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5226 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u81 81),(R (R Z6559 u98 98) u116 116),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R (R Z2395 u102 102) u106 106),Z3578⟩,⟨⟨(R u79 Z328 79),(R (R Z5606 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z6880 u68 68),Z1366,Z1366⟩,(R u49 Z2712 49),Z3823⟩,⟨⟨(R u79 Z557 79),(R Z5841 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1786 u36 36),(R (R Z7134 u98 98) u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z3012 u106 106) u114 114),Z4772⟩,⟨⟨(R u79 Z751 79),Z6155,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2189,(R Z7805 u116 116),Z2189,Z2189⟩,(R u63 Z3237 63),(R (R Z5006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5292 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1194 24),Z6628,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R (R Z2476 u40 40) u44 44),Z3645⟩,⟨⟨(R u1 Z414 1),Z5707,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6959,Z1404,Z1404⟩,(R u118 (R (R Z2805 u102 102) u114 114) 118),Z3875⟩,⟨⟨(R u15 Z620 15),Z5938,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1929,(R (R Z7350 u94 94) u116 116),Z1929,Z1929⟩,(R u127 Z3063 127),Z4845⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6311 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2295,(R u63 Z3267 63),Z5047⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5372 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,(R (R Z6728 u68 68) u116 116),Z1280,Z1280⟩,(R u49 Z2524 49),Z3703⟩,⟨⟨Z462,(R (R (R Z5736 u32 32) u96 96) u106 106),Z462,Z462⟩,⟨Z1470,(R Z6997 u98 98),Z1470,Z1470⟩,(R u118 (R u104 Z2888 104) 118),(R (R Z4380 u32 32) u96 96)⟩,⟨⟨Z685,Z6032,Z685,Z685⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7633 u94 94) u98 98),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u63 Z3127 63),(R Z4888 u106 106)⟩,⟨⟨(R u87 Z950 87),Z6448,(R u87 Z950 87),(R u87 Z950 87)⟩,Z2344,Z3351,Z5111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5173 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z6520 u94 94),Z1023,Z1023⟩,Z2365,Z3498⟩,⟨⟨Z284,(R (R Z5539 u32 32) u96 96),Z284,Z284⟩,⟨(R u82 Z1322 82),(R (R Z6826 u68 68) u116 116),(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R (R Z2645 u99 99) u116 116),Z3761⟩,⟨⟨(R Z511 u106 106),(R Z5806 u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2977,Z4739⟩,⟨⟨(R Z723 u94 94),Z6100,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z2134 u106 106),(R (R Z7727 u94 94) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3200,(R (R Z4968 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,(R Z6579 u99 99),Z1084,Z1084⟩,(R (R Z2399 u102 102) u106 106),Z3596⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1382,(R Z6891 u98 98),Z1382,Z1382⟩,(R u118 (R u113 Z2732 113) 118),Z3843⟩,⟨⟨Z576,(R Z5850 u106 106),Z576,Z576⟩,⟨Z1871,Z7151,Z1871,Z1871⟩,Z3018,Z4783⟩,⟨⟨(R u15 Z759 15),Z6168,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2212 u44 44),(R Z7850 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3249 127),(R (R Z5010 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5341 u32 32) u96 96),Z158,Z158⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z6664 u116 116),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,(R u108 (R u104 Z2491 104) 108),Z3665⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R Z6973 u99 99),Z1414,Z1414⟩,(R u63 Z2814 63),Z3881⟩,⟨⟨(R u15 Z634 15),(R Z5984 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z7436 u94 94),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,Z3082,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R u82 Z904 82),Z6336,(R u82 Z904 82),(R u82 Z904 82)⟩,Z2313,(R u127 Z3291 127),(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5386 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u81 81),(R Z6742 u68 68),(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u113 Z2534 113),Z3722⟩,⟨⟨Z478,(R (R Z5743 u32 32) u96 96),Z478,Z478⟩,⟨(R (R Z1496 u94 94) u95 95),Z7012,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u49 Z2921 49),(R (R Z4524 u32 32) u96 96)⟩,⟨⟨Z690,Z6055,Z690,Z690⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7639 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3151 127),Z4905⟩,⟨⟨(R u87 Z962 87),(R Z6459 u99 99),(R u87 Z962 87),(R u87 Z962 87)⟩,Z2349,Z3359,(R (R (R Z5139 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5186,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1051 87),(R (R Z6535 u98 98) u99 99),(R u87 Z1051 87),(R u87 Z1051 87)⟩,Z2369,Z3521⟩,⟨⟨(R Z295 u102 102),(R Z5554 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u82 Z1329 82),(R (R Z6838 u68 68) u94 94),(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z2665,Z3765⟩,⟨⟨(R u15 Z531 15),(R Z5813 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7119 u94 94) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2986,Z4751⟩,⟨⟨(R u15 Z741 15),(R Z6128 u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2143,(R (R Z7745 u98 98) u116 116),Z2143,Z2143⟩,(R u118 Z3211 118),Z4975⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5265 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1112 118),(R Z6600 u99 99),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R u63 (R u15 Z2417 15) 63),Z3620⟩,⟨⟨(R u24 Z359 24),(R (R Z5659 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1392 u95 95),Z6920,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u118 Z2781 118),Z3858⟩,⟨⟨(R Z590 u44 44),Z5868,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1894,Z7169,Z1894,Z1894⟩,(R u127 Z3045 127),Z4797⟩,⟨⟨(R u15 Z765 15),(R Z6256 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2241 u99 99),(R u127 Z3254 127),(R Z5025 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,Z6700,Z1259,Z1259⟩,(R u108 (R u104 Z2498 104) 108),Z3671⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R Z6979 u116 116),Z1428,Z1428⟩,(R u127 (R u87 Z2841 87) 127),(R (R Z3930 u32 32) u96 96)⟩,⟨⟨(R u79 Z648 79),(R (R Z5996 u68 68) u99 99),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1999 u40 40),(R Z7443 u94 94),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3096 u44 44),(R (R Z4869 u102 102) u106 106)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z6404,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,Z2327,(R u127 Z3296 127),Z5072⟩⟩,⟨⟨⟨Z247,Z5393,Z247,Z247⟩,⟨Z1291,(R Z6767 u68 68),Z1291,Z1291⟩,(R u49 Z2543 49),Z3737⟩,⟨⟨Z485,(R (R Z5752 u32 32) u96 96),Z485,Z485⟩,⟨Z1508,(R Z7031 u116 116),Z1508,Z1508⟩,(R u113 Z2940 113),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨Z695,(R Z6064 u98 98),Z695,Z695⟩,⟨Z2095,(R Z7644 u98 98),Z2095,Z2095⟩,(R u127 Z3162 127),Z4917⟩,⟨⟨(R u24 Z975 24),Z6472,(R u24 Z975 24),(R u24 Z975 24)⟩,Z2353,Z3405,(R (R Z5144 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z6547 u98 98),Z1058,Z1058⟩,Z2377,Z3557⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5601 u32 32) u96 96) u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1341,(R (R Z6852 u68 68) u99 99),Z1341,Z1341⟩,(R Z2671 u36 36),Z3793⟩,⟨⟨(R u79 Z550 79),Z5824,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1735 u36 36),(R (R Z7125 u94 94) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2992,(R Z4759 u102 102)⟩,⟨⟨(R u79 Z746 79),(R Z6136 u99 99),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2153,(R Z7765 u98 98),Z2153,Z2153⟩,(R u118 Z3220 118),(R (R Z4991 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5281 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z6616,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2443 79) 127),Z3637⟩,⟨⟨(R u104 Z383 104),(R Z5678 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1397,(R Z6936 u98 98),Z1397,Z1397⟩,(R u118 (R (R Z2800 u102 102) u114 114) 118),Z3866⟩,⟨⟨(R u108 Z607 108),(R Z5914 u98 98),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1919 u102 102),(R Z7333 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3056 127),(R Z4831 u106 106)⟩,⟨⟨(R u79 Z788 79),Z6280,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 (R u100 Z2285 100) 108),(R u127 Z3260 127),Z5035⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5368 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1265,(R Z6716 u68 68),Z1265,Z1265⟩,(R u49 Z2515 49),Z3686⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1443 u96 96),(R Z6988 u94 94),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u127 (R u87 Z2850 87) 127),(R Z4225 u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z6016 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z7577,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u108 Z3113 108),(R Z4873 u102 102)⟩,⟨⟨(R Z940 u23 23),Z6419,(R Z940 u23 23),(R Z940 u23 23)⟩,Z2339,Z3320,Z5084⟩⟩,⟨⟨⟨Z267,Z5414,Z267,Z267⟩,⟨Z1298,(R Z6789 u68 68),Z1298,Z1298⟩,(R u49 Z2595 49),Z3742⟩,⟨⟨Z496,(R Z5792 u102 102),Z496,Z496⟩,⟨Z1518,Z7095,Z1518,Z1518⟩,(R u113 Z2952 113),(R (R Z4548 u32 32) u96 96)⟩,⟨⟨Z708,Z6072,Z708,Z708⟩,⟨Z2107,(R Z7656 u99 99),Z2107,Z2107⟩,(R u127 Z3166 127),(R Z4928 u102 102)⟩,⟨⟨Z979,(R Z6484 u116 116),Z979,Z979⟩,Z2357,Z3434,(R (R Z5158 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18532 ok18532)
