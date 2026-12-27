import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s25690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214597963792) (lf 57349) (lf 57349)) (node (lf 56628003266567) (lf 963864884029063212) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973286983) (lf 990896932791222314) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 123156241842248) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 864793387868880954) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 122609103372362) (lf 16175079633) (lf 16175079633)) (node (lf 16846250171) (lf 7305739413381651562546) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237127) (lf 113254932742160) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 936823495659749384) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 6789149491433807593480) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7969939304621831503942) (lf 3162371) (lf 3162371))) (node (node (lf 121508719763613) (lf 1135001672419213352) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 936830092729516052) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 1204363) (lf 1135014318951071772) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 8043708252224643252268) (lf 2751766537) (lf 2751766537)) (node (lf 13893197963) (lf 1004421476105519154) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 7305757420083579682852) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049483) (lf 1135030264486920288) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686701) (lf 9298140903429819285568) (lf 7583686701) (lf 7583686701)) (node (lf 5973368853) (lf 990907373118521426) (lf 5973368853) (lf 5973368853)) (node (lf 139105067049149) (lf 9003001997752602951730) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14563942549) (lf 783712100156768284) (lf 14563942549) (lf 14563942549)) (node (lf 135802102669479) (lf 1004392886252634124) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 7748461248061741924360) (lf 8389402717) (lf 8389402717)) (node (lf 3260685) (lf 8117540285406610391122) (lf 3260685) (lf 3260685))) (node (node (lf 1319067) (lf 113254932578344) (lf 1319067) (lf 1319067)) (node (lf 139100905906333) (lf 1099000914557960212) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547813) (lf 9002776801278559600660) (lf 16443547813) (lf 16443547813)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 131954482479144) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 7896071250339426730030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 1004411581171810364) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023655) (lf 9002947946860493013028) (lf 2023655) (lf 2023655))) (node (node (lf 927837190347636870) (lf 117653515862032) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583834129) (lf 8855446074954330406990) (lf 7583834129) (lf 7583834129)) (node (lf 65426781003847) (lf 120959097733212) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138689183988937637950) (lf 936849884811231288) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 85766739230748) (lf 6107144219) (lf 6107144219)) (node (lf 1581241) (lf 972882532268441612) (lf 1581241) (lf 1581241)) (node (lf 778319) (lf 8117504215927661133832) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 2214830097) (lf 963875879145439272) (lf 2214830097) (lf 2214830097)) (node (lf 4362575929) (lf 1004418176631062564) (lf 4362575929) (lf 4362575929)) (node (lf 1974501) (lf 9002839851673342902292) (lf 1974501) (lf 1974501)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 131954482479156) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 1080969471201902644) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412361) (lf 1004418178912763974) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105561) (lf 7969930279830390702118) (lf 2105561) (lf 2105561))) (node (node (lf 12013723795) (lf 95662343831568) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 12818677855) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 6789068426640514777096) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 9002947960054632546364) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 8265123215508996046876) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 1004396185324437524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005191840) (lf 7305649320498383061004) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391803)) (node (node (lf 1351843) (lf 1080981565829988392) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 945860936248999974) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429734148749317144620) (lf 936830093601931284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 113262784528400) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 7084369473998944649260) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 860288695843356722) (lf 5436416009) (lf 5436416009)) (node (lf 7584194641) (lf 6789203550022498926628) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476787339) (lf 963883583041880142) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7896134307331279798330) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421138) (lf 945870277333106768) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 68727732084845) (lf 7674692309255023198258) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 138546787188752) (lf 14429642899) (lf 14429642899)) (node (lf 64325524299813) (lf 1004421473286946824) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 6789167505832317108232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 9003002008747719229510) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730829) (lf 864786790262095912) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1004418175557320724) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 7674584206371291693076) (lf 1925315) (lf 1925315)) (lf 3424585))) (node (node (node (lf 872488965) (lf 3489988643) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 8265123224305089069100) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832771275) (lf 1099000916571226162) (lf 14832771275) (lf 14832771275)) (node (lf 9224480056519836713138) (lf 8117414159328276348964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 837755296490422288) (lf 10537246853) (lf 10537246853)) (node (lf 4362461201) (lf 1008919572671742024) (lf 4362461201) (lf 4362461201)) (node (lf 7852417045) (lf 1098993770618060882) (lf 7852417045) (lf 7852417045)) (node (lf 1153060609606975708) (lf 7969840217733447778360) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416458889) (lf 85766739132444) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 860288693293219852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 9002839845076273135624) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 9003002015344788996178) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 131948911951912) (lf 1826977) (lf 1826977)) (node (lf 9298023808194401632412) (lf 860285396368900132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7986798631) (lf 7674647256766074994708) (lf 7986798631) (lf 7986798631)) (lf 3408215))) (node (node (node (lf 738671712145571973) (lf 981891932693938220) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8633913991695749628042) (lf 1008901980485648430) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 945859282216828988) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 8117540260117842952228) (lf 16577880247) (lf 16577880247))) (node (node (lf 5435957257) (lf 138546786926608) (lf 5435957257) (lf 5435957257)) (node (lf 32439284441139) (lf 9298140915524447191126) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 1099000919389798492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105567) (lf 8117540271112959230008) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 8264979100320919928860) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 990868890211549196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8117513223126915891208) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 6509830161) (lf 1135012667535654952) (lf 6509830161) (lf 6509830161)) (node (lf 869299194305118368) (lf 990896932388569124) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 7748479269057321205780) (lf 8255283307) (lf 8255283307)) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 107214866546746) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124849165) (lf 123151745351732) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 108858899685446) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 9002983976757023670310) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 105557411659792) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579237) (lf 860277697908342792) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 7748299118475156291592) (lf 6510288969) (lf 6510288969)) (node (lf 8657969249) (lf 9002956967253887303740) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 9298239962830412316700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 828743699524943892) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9002812825677532119052) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 1351717) (lf 1135026961187029032) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419398) (lf 990896932522786854) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1957999) (lf 9002956945263654748180) (lf 1957999) (lf 1957999)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 123158389325840) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 7600923344060025405484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081278475) (lf 1004406082942500914) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 7969795170742057713700) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 1008923977362178134) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 9298239979323086733370) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 1004421478118785104) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329235005) (lf 7674737345251296985138) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659209) (lf 981902372551442448) (lf 10134659209) (lf 10134659209)) (node (lf 93091568025198314593222676) (lf 1098983321566609416) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 7305712368694143107080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 945870278205522000) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 981880382318559272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 990896931314827284) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 9002749779680795328532) (lf 7852630117) (lf 7852630117)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 105564055535656) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 837765192095268910) (lf 102816082665643) (lf 102816082665643)) (node (lf 14765654218) (lf 936849883938816056) (lf 14765654218) (lf 14765654218)) (node (lf 13724936101522781798452) (lf 7969885242734605287460) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 94560953106448) (lf 3154255887) (lf 3154255887)) (node (lf 3020234769) (lf 1008926169741606984) (lf 3020234769) (lf 3020234769)) (node (lf 729109) (lf 990910671653404760) (lf 729109) (lf 729109)) (node (lf 1153060609204125884) (lf 7674737348549831868472) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 828750302433935496) (lf 1080949679992406044) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35737953558581) (lf 891817738975625228) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 8117414143935113560072) (lf 16980386013) (lf 16980386013)) (lf 3522845)) (node (node (lf 1826971) (lf 963870381587218472) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 860290893927120932) (lf 516155) (lf 516155)) (node (lf 1892551) (lf 6936804515414115024916) (lf 1892551) (lf 1892551)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 864791188308672564) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717199) (lf 1004421476776607804) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023669) (lf 1098968476817391652) (lf 2023669) (lf 2023669))) (node (node (lf 3422724115) (lf 837764092583575568) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 9298167939321234718810) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415303) (lf 5460866824533992112136) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 7674737350748855124028) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 8855301932278463594524) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 1098955282677751820) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 9003001974662858768392) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211569)) (node (node (lf 15100813469) (lf 131948912115752) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119008) (lf 122606553235492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 9002857866071852417044) (lf 16040943819) (lf 16040943819)) (lf 3342701))) (node (node (node (lf 9740205152083120300036) (lf 963877535526600768) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915460059301) (lf 1008919572671742004) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843385361) (lf 945866978798223434) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255135803) (lf 7969885246033140170794) (lf 8255135803) (lf 8255135803))) (node (node (lf 3557007381) (lf 864793387331960848) (lf 3557007381) (lf 3557007381)) (node (lf 33538661834773) (lf 860285394489851912) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843417) (lf 6567779555349635563528) (lf 1843417) (lf 1843417)) (node (lf 17249050849) (lf 990895279363031100) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186389) (lf 837764092583575592) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 846758100181942292) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 828739304498331660) (lf 876579) (lf 876579)) (lf 3522881)) (node (node (lf 88255274414894044026257412) (lf 783720896652492844) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 860285396771553322) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 990873289130475540) (lf 7449731119) (lf 7449731119)) (lf 107212852920336)))) (node (node (node (node (lf 1138823) (lf 927848736091652124) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 8855301941074556616748) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188947978) (lf 1004413779524010034) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16846332147) (lf 7674674287159932289060) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652990688889487364) (lf 1008926176385433690) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 1135012667535720512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1099000918584492112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852565098911132447113276) (lf 7969930286427460468786) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563860617) (lf 1080987063388209168) (lf 14563860617) (lf 14563860617)) (node (lf 65424767508531) (lf 666609717040283660) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 6936804508817045258248) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293449) (lf 9002983999846767853648) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 100059182432296) (lf 778273) (lf 778273)) (node (lf 139100906021021) (lf 81371108990996) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 7969741118750436147220) (lf 7852564517) (lf 7852564517)) (lf 3440975))) (node (node (node (lf 172037) (lf 117658683621416) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 7084369475098456277038) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 990893079467360312) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7748569349845961801764) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 102258474024976) (lf 13892706443) (lf 13892706443)) (node (lf 7583670289) (lf 8265105228598277226574) (lf 7583670289) (lf 7583670289)) (node (lf 7852498965) (lf 122610042896472) (lf 7852498965) (lf 7852498965)) (node (lf 1056863) (lf 9002902921859335503928) (lf 1056863) (lf 1056863))) (node (node (lf 972878685320429704) (lf 9297933718055750565916) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1405154423445291048) (lf 936825694683004940) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826911) (lf 9002902895471056437256) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 1564815) (lf 1080966172666970152) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 909832139095752740) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 7748461254658811691028) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 1008908577555300404) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 1098981670956818492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248985305) (lf 7674674288259443916838) (lf 17248985305) (lf 17248985305))) (node (node (lf 10134659219) (lf 1080958476085461008) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 105015977697340) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 630578721870413832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023615) (lf 7674755365147364638780) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 7896134290838605381660) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 1004392886789505044) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890961569) (lf 9002677717688710758412) (lf 123709890961569) (lf 123709890961569)) (lf 3424565)) (node (node (lf 303139) (lf 1008919572671741992) (lf 303139) (lf 303139)) (node (lf 827465) (lf 860285396503117862) (lf 827465) (lf 827465)) (node (lf 15772246187) (lf 9002902902068126203924) (lf 15772246187) (lf 15772246187)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 1135014321366990912) (lf 1812045835) (lf 1812045835)) (node (lf 846771849111306380) (lf 1135030259721961524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716465226540187664) (lf 990902981514461258) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980598971) (lf 936842188229836842) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 963875879145439248) (lf 85771907383428) (lf 85771907383428)) (node (lf 64324987412501) (lf 846751503112175624) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 7674584199774221926408) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105537) (lf 7969930297422576746566) (lf 2105537) (lf 2105537))) (node (node (lf 88521223348365) (lf 963864884028997672) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 1004411578487455764) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 8117513225325939146764) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 909832139498405930) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 7674593222366639472676) (lf 16175194287) (lf 16175194287)) (lf 107213926793232))))) (node (node (node (node (node (lf 90117) (lf 105564055535632) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553314) (lf 981879282806980652) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4899528713) (lf 1098983323848310826) (lf 4899528713) (lf 4899528713)) (node (lf 16040714415) (lf 7674611236765148987428) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 123158389325896) (lf 10403029131) (lf 10403029131)) (node (lf 103365704188044) (lf 8855301948771138011194) (lf 103365704188044) (lf 103365704188044)) (node (lf 131956429430990) (lf 1098989372571549770) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846119099) (lf 7674674294856513683506) (lf 16846119099) (lf 16846119099))) (node (node (lf 1499287) (lf 119852807815184) (lf 1499287) (lf 1499287)) (node (lf 64325255864357) (lf 945830694914506760) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 7674593206973476683784) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 8117513257211776352326) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 95661001654312) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 1004417076045676564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 6789140490831622602772) (lf 1892547) (lf 1892547)) (lf 3227975))) (node (node (node (lf 1597579) (lf 94568939094056) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 8265069181109560524844) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772377291) (lf 990896933328093234) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 7674692301558441803812) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 85764591550480) (lf 10537246859) (lf 10537246859)) (node (lf 4362461225) (lf 9298167925027583557696) (lf 4362461225) (lf 4362461225)) (node (lf 761939) (lf 1004423677276291154) (lf 761939) (lf 761939)) (node (lf 141304224719037) (lf 1098976173398786098) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416360585) (lf 85765396955164) (lf 12416360585) (lf 12416360585)) (node (lf 135801968418983) (lf 860280996711710732) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 7969822176946659196936) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 972892975481421906) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 117653515960360) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 860278799299035172) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 6789203541226405904404) (lf 1892455) (lf 1892455)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 878304193461829676) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 8265006131814288850990) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967755) (lf 909832140706365500) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023639) (lf 7969939285930133831716) (lf 2023639) (lf 2023639))) (node (node (lf 1140957193) (lf 119852807553040) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161132335144) (lf 9298167932724164952142) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 47834326425623) (lf 120953527591004) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105595) (lf 9002947957855609290808) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1080949679992504348) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 972854491702034444) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 936823496532164616) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 4362346525) (lf 981890277923356712) (lf 4362346525) (lf 4362346525)) (node (lf 4362543137) (lf 972882533879054372) (lf 4362543137) (lf 4362543137)) (node (lf 16108011748) (lf 7305757411287486660628) (lf 16108011748) (lf 16108011748)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 1135012667535654964) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434569) (lf 972886377539240006) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105529) (lf 8117504232420335550502) (lf 2105529) (lf 2105529))) (node (node (lf 14161207443) (lf 927837185984806928) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376418857106) (lf 630578720997998600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288983) (lf 6936642379230459625480) (lf 6510288983) (lf 6510288983)) (node (lf 8658067569) (lf 7969939299124273365052) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 9298140883638609985564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 860285395295158292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 738667311950757900) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440955)) (node (node (lf 1368227) (lf 1135024762163740712) (lf 1368227) (lf 1368227)) (node (lf 56630151028807) (lf 972882534013272102) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314407980) (lf 9002947938064399990804) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 117660831105040) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 7084387488397454164012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286921) (lf 1004403883919212594) (lf 5973286921) (lf 5973286921)) (node (lf 16175194321) (lf 6936777502612443775012) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624270987) (lf 1008919577168183374) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 8265105217603160948794) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 1004418179583852624) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926889558125) (lf 8117414167024857743410) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 981897974504865808) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299797) (lf 990866691188293640) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 7674611221371986198536) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 7969930299621600002122) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 95662343831592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 972882532805312532) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 7748371182666264117268) (lf 1990851) (lf 1990851)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 13086654504) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622626) (lf 9298140892434703007788) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14027415693) (lf 860290895269298232) (lf 14027415693) (lf 14027415693)) (node (lf 2007157) (lf 846766897147379748) (lf 2007157) (lf 2007157))) (node (node (lf 11610988677) (lf 864776894657298448) (lf 11610988677) (lf 11610988677)) (node (lf 7583834159) (lf 1080977167783411784) (lf 7583834159) (lf 7583834159)) (node (lf 761945) (lf 1098993765584724050) (lf 761945) (lf 761945)) (node (lf 1153060609606975676) (lf 8117414170323392626744) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563942537) (lf 963856087935942684) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 828739303625916428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 7305757404690416893960) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 1098993765584830546) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 138546787024936) (lf 1269911) (lf 1269911)) (node (lf 1135012671898615964) (lf 1004400584444756004) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6912794663) (lf 7748434233061047418900) (lf 6912794663) (lf 6912794663)) (lf 3424599))) (node (node (node (lf 1105927) (lf 1008900885470511148) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8265123225404600696878) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1004418178241675324) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781975) (lf 972867686713983012) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907356971112272592904) (lf 783720896249823248) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439150206995) (lf 8855446079352376918102) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748167) (lf 134153237332076) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 972878681830260792) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 8855274910680699322396) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 105012756578316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537232) (lf 9002956938666584981512) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162411)) (node (node (lf 6510092321) (lf 113254932742184) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 990882084351082532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 7969840197942238478356) (lf 7315742795) (lf 7315742795)) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 1008913531397734458) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477723173) (lf 131948912115764) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 1098987168514957382) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615723) (lf 9002812842170206535722) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 4832264208) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 738665112055087112) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 7969660047360073564168) (lf 15101272279) (lf 15101272279)) (node (lf 8657838145) (lf 8117540273311982485564) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 783720896249823272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 860288693830090772) (lf 35738222026805) (lf 35738222026805)) (node (lf 876647) (lf 6936804511016068513804) (lf 876647) (lf 876647)) (lf 3408193)) (node (node (lf 88255274414894044227608610) (lf 1080987063388209192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736546106405347334) (lf 1098983323579875366) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584211023) (lf 8117540251321749930004) (lf 7584211023) (lf 7584211023)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 131954482479120) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7896071249239915102252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486246157188972619) (lf 891817741525762098) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7852679219) (lf 9002812838871671652388) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 1080981571400237142) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 927847081589669952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 990906273606893648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68726792364093) (lf 7969885250431186681906) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416376981) (lf 1008923970718318608) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 1098953083654496264) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7674647250169005228040) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 9002956978249003581520) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 1008901980485435432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 990873288258060308) (lf 139101174472891) (lf 139101174472891)) (node (lf 893029) (lf 6789149498030877360148) (lf 893029) (lf 893029)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 107215269134376) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 864786790262145070) (lf 96218878664843) (lf 96218878664843)) (node (lf 13960298636) (lf 1004418177973239864) (lf 13960298636) (lf 13960298636)) (node (lf 16980549875) (lf 891802893421166628) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 95660598951952) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 1080987063388209224) (lf 7583670313) (lf 7583670313)) (node (lf 7852466197) (lf 1004423677678944344) (lf 7852466197) (lf 7852466197)) (node (lf 1056891) (lf 7748524324844804292664) (lf 1056891) (lf 1056891))) (node (node (lf 972865490509791368) (lf 1134992876326158364) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 31339772813353) (lf 891789698409218060) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 846751503984590856) (lf 15101304989) (lf 15101304989)) (lf 3359007)) (node (node (lf 1237135) (lf 1080963973643681832) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1004406082002976804) (lf 516151) (lf 516151)) (node (lf 1892519) (lf 7305739396888977145876) (lf 1892519) (lf 1892519)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 878307492130979886) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 1135007169977434164) (lf 7315234859) (lf 7315234859)) (node (lf 131405532684431) (lf 990896933999181884) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023641) (lf 6789167522324991524902) (lf 2023641) (lf 2023641))) (node (node (lf 5570207763) (lf 864785690750451728) (lf 5570207763) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 9298239996915272777818) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 6051162634893771505672) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 7969885255928744820796) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 9298023790048298139676) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 1099000914021089292) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 6789068428839538032652) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326257)) (node (node (lf 1581217) (lf 138546787188776) (lf 1581217) (lf 1581217)) (node (lf 1630403) (lf 1098983323445657636) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 7674737328758622568468) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 9195012228) (lf 981891934036115520) (lf 9195012228) (lf 9195012228)) (node (lf 95119232770189) (lf 1008923970718318644) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 972888583004946506) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599027) (lf 7674755355251759988778) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 1135009369000722448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299827) (lf 1004400582565707784) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 6789140484234552836104) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 1098981670956924988) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 864785690750451752) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 1004406080929234964) (lf 33539064504349) (lf 33539064504349)) (node (lf 13060808272824844976162) (lf 8117414146134136815628) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3547567)) (node (node (lf 94569074278532) (lf 6862972516317008347180) (lf 94569074278532) (lf 94569074278532)) (node (lf 118211393151111) (lf 1004400584847409194) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 9003001981259928535060) (lf 16175194347) (lf 16175194347)) (lf 10939072528)))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 9298023798844391161900) (lf 3825541159) (lf 3825541159)) (node (lf 12175328519692063694858) (lf 936846585403932722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16443662547) (lf 7969822192339821985828) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997286160605194) (lf 1135026965952036954) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154485289) (lf 8265069192104676802624) (lf 3154485289) (lf 3154485289)) (node (lf 6241853523) (lf 972892981051457618) (lf 6241853523) (lf 6241853523)) (node (lf 114852675792886373586534460) (lf 9002947954557074407474) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14564139159) (lf 1135030259721961488) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730989123407855638) (lf 1004384090159480844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 7305739390291907379208) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 990906274479308880) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 102258474123304) (lf 221207) (lf 221207)) (node (lf 106115557073053) (lf 122605479493652) (lf 106115557073053) (lf 106115557073053)) (node (lf 827429) (lf 9002758786880050085908) (lf 827429) (lf 827429)) (lf 3457359))) (node (node (node (lf 303109) (lf 117660831105064) (lf 303109) (lf 303109)) (node (lf 102816082649227) (lf 9297996778346138517550) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 105015709368376) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986798647) (lf 7969930278730879074340) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 105557411561488) (lf 11745222791) (lf 11745222791)) (node (lf 4362412049) (lf 9298122896727891165262) (lf 4362412049) (lf 4362412049)) (node (lf 958485) (lf 1098997069152944216) (lf 958485) (lf 958485)) (node (lf 1007727) (lf 7969903268128231079992) (lf 1007727) (lf 1007727))) (node (node (lf 972878685320413320) (lf 819740897712701468) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 945860934504169484) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 7674755336560062316552) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 1826959) (lf 1135009369000722472) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 936838888822538276) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 7969822183543728963604) (lf 16577781927) (lf 16577781927)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 107215269134388) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 1080966172666970164) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 1099000917242314812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007257) (lf 7969822193439333613606) (lf 2007257) (lf 2007257))) (node (node (lf 10403094675) (lf 1135001672419213328) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 115461539487826) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 6051198663690790535176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958111) (lf 7969930291925018607676) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 8043708243428550230044) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 860278798225293332) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709622460577) (lf 6272631652368769122316) (lf 123709622460577) (lf 123709622460577)) (lf 3424567)) (node (node (lf 319523) (lf 1080977167783411752) (lf 319523) (lf 319523)) (node (lf 598021) (lf 860288695038050342) (lf 598021) (lf 598021)) (node (lf 1126030764498567338) (lf 9002920916466635718676) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3449251))) (node (node (node (lf 2885787659) (lf 113262784528456) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237220) (lf 864791188845625398) (lf 103365704237220) (lf 103365704237220)) (node (lf 12396716473473078722576) (lf 990902975072010314) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846315739) (lf 9002947950159027896362) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 1008911876090232848) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 891787499385962504) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 7969732104954111623176) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248952545) (lf 8117504250012521594950) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 981879282806915112) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 909832138022010900) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 9002956940865608237068) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 1368103) (lf 837764092583641132) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 936842187357421610) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 7969741127546529169444) (lf 16040943823) (lf 16040943823)) (lf 95668450738192))))) (node (node (node (node (node (lf 286725) (lf 107215269134352) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1008900880973856812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 1098971775352168490) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 8117333094534983532580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 131954482479176) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9298023806540972556346) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1098989367538212938) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 7969822200036403380274) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1761431) (lf 123151745351696) (lf 1761431) (lf 1761431)) (node (lf 64325255864341) (lf 1004418174752014344) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 7969741112153366380552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 9002983994349209714758) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 819750793317302312) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 945860935041040404) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 6936714443421567451156) (lf 1892515) (lf 1892515)) (lf 3342663))) (node (node (node (lf 1597587) (lf 95668450738216) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 8043744281021662281772) (lf 3825541129) (lf 3825541129)) (node (lf 129207314800843) (lf 122607492759602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 7748479277853414228004) (lf 16846315699) (lf 16846315699))) (node (node (lf 11610988683) (lf 774704900767711248) (lf 11610988683) (lf 11610988683)) (node (lf 3154452497) (lf 9298239982621621616704) (lf 3154452497) (lf 3154452497)) (node (lf 958547) (lf 115455969452114) (lf 958547) (lf 958547)) (node (lf 141304224522429) (lf 7305757431078695960632) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14563844233) (lf 837755296490520604) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 860285394758287372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 8117396129536604045320) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 9002984000946279481426) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 119852807651368) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730668) (lf 1004393987374891044) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449927719) (lf 6936777493816350752788) (lf 7449927719) (lf 7449927719)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 878307491996762156) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 8855301942174068244526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858300559) (lf 936852082962071612) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023607) (lf 945846088949710884) (lf 2023607) (lf 2023607))) (node (node (lf 44531361882121) (lf 123151745089552) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835161132335120) (lf 8265123247394833252438) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 103367511432038939215151174) (lf 1098999268176199772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105591) (lf 7969939296925250109496) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 1134992876326256668) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 1004421473555382284) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 9002947931467330224136) (lf 1827035) (lf 1827035)) (lf 3211559)) (node (node (lf 6509830173) (lf 1008911876090232872) (lf 6509830173) (lf 6509830173)) (node (lf 8657575993) (lf 972867685841567780) (lf 8657575993) (lf 8657575993)) (node (lf 1925227) (lf 7453331363877431509012) (lf 1925227) (lf 1925227)) (lf 3162467))) (node (node (node (lf 1122313) (lf 107214598111286) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 117653516124212) (lf 7315365933) (lf 7315365933)) (node (lf 44535523123217) (lf 1004421477447696454) (lf 44535523123217) (lf 44535523123217)) (node (lf 1777849) (lf 936839989206581286) (lf 1777849) (lf 1777849))) (node (node (lf 12013756563) (lf 1008901980485435408) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 666607518017028104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401673) (lf 7305577260705321746440) (lf 5973401673) (lf 5973401673)) (node (lf 8658067553) (lf 8117513251714218213436) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 8855446047466539712540) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150619963546) (lf 801722103908155412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397715736690848) (lf 6789149493632830849036) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522875)) (node (node (lf 1400995) (lf 1008926169741606952) (lf 1400995) (lf 1400995)) (node (lf 43435608825863) (lf 972868785353195558) (lf 43435608825863) (lf 43435608825863)) (node (lf 13429788191944845590572) (lf 7969939277134040809492) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506557)))) (node (node (node (node (lf 9518673074317735018500) (lf 119859854393360) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1035927981531652258) (lf 9297996777246626889772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101460473106039095304) (lf 860290894866645042) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17248952529) (lf 7305712384087305895972) (lf 17248952529) (lf 17248952529))) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 8265123232001670463546) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 972891881539829840) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329366109) (lf 846774593728774194) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 1008919572671741968) (lf 14429642887) (lf 14429642887)) (node (lf 64324987297813) (lf 105012488142856) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 7969759126551875895304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 936859780415881290) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 927837185984806952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714816837451367415836) (lf 972858889748545556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8929278100447367282850) (lf 7969732111551181389844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 107214597963816) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9298167914032467279916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 1004406083345154104) (lf 14832722061) (lf 14832722061)) (node (lf 8389566579) (lf 9002857874867945439268) (lf 8389566579) (lf 8389566579))) (node (node (lf 11611119757) (lf 85766739034128) (lf 11611119757) (lf 11611119757)) (node (lf 7583686673) (lf 981902372551442504) (lf 7583686673) (lf 7583686673)) (node (lf 7852499033) (lf 1099000918718709842) (lf 7852499033) (lf 7852499033)) (node (lf 1153060609606779068) (lf 846777892263657528) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14564139169) (lf 981870486713860124) (lf 14564139169) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 860290892316508172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 7674692286165279014920) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 9003002018643323879512) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 864791188308672552) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 860288694903832612) (lf 1564735) (lf 1564735)) (node (lf 1958119) (lf 7969795161945964691476) (lf 1958119) (lf 1958119)) (lf 3473751))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 9298140893534214635566) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717255) (lf 972882535489667132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 9002983975657512042532) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 94561490010128) (lf 1204243) (lf 1204243)) (node (lf 63225878454323) (lf 9298167937122211463254) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415315) (lf 134148204101727) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 9002983986652628320312) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 9297996768450533867548) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 76973062479884) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 972852293551194120) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3309867)) (node (node (lf 1319069) (lf 117653516124200) (lf 1319069) (lf 1319069)) (node (lf 9445602264933595545760) (lf 105014367191076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 8117414150532183326740) (lf 7315742763) (lf 7315742763)) (lf 3244397))) (node (node (node (lf 79791760605864921497911300) (lf 107215269199936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 138546787188788) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 1099000917913403462) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389615707) (lf 7969822195638356869162) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 131948911951888) (lf 1946329107) (lf 1946329107)) (node (lf 64325255864371) (lf 860278797419986952) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272279) (lf 9002677715489687502856) (lf 15101272279) (lf 15101272279)) (node (lf 2105597) (lf 972880880853516348) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 94561490010152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1004403881905946644) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 7674674273965792755724) (lf 942183) (lf 942183)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 1135030259721961512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858438) (lf 1098969576328912934) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7584210991) (lf 972858890620960788) (lf 7584210991) (lf 7584210991)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 8043645201829859950636) (lf 2751782949) (lf 2751782949)) (node (lf 1486237360290619402) (lf 1004411580500721714) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7718199347) (lf 6936804524210208047140) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 1135024766928781398) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 1008911876090298432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 114356457824336) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 114852675792889672658288700) (lf 9002902918560800620594) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563860629) (lf 1008926169741606928) (lf 14563860629) (lf 14563860629)) (node (lf 31339772796967) (lf 1099000913752653832) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 7969795155348894924808) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 8117540284307098763344) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 1080959575597105192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 1004423673115541524) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 6936723450620822208532) (lf 7315693605) (lf 7315693605)) (lf 3342667))) (node (node (node (lf 106501) (lf 13086818344) (lf 106501) (lf 106501)) (node (lf 129204361732267) (lf 1080959575597154350) (lf 129204361732267) (lf 129204361732267)) (node (lf 14765605004) (lf 972882535221231672) (lf 14765605004) (lf 14765605004)) (node (lf 16980549861) (lf 9002902910864219226148) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 3489988624) (lf 5301985295) (lf 5301985295)) (node (lf 4362444817) (lf 1135030259721961544) (lf 4362444817) (lf 4362444817)) (node (lf 958557) (lf 118760074477656) (lf 958557) (lf 958557)) (node (lf 1056887) (lf 7969885253729721565240) (lf 1056887) (lf 1056887))) (node (node (lf 972878685320429716) (lf 774704901304713244) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35737953558569) (lf 909832137485139980) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 7674737322161552801800) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 1564823) (lf 864793387331960872) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 891817740586237988) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 7453313349478921994260) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 107214061240366) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 864793387331960884) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 105015977803836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023609) (lf 9002812839971183280166) (lf 2023609) (lf 2023609))) (node (node (lf 5570256915) (lf 94562832187408) (lf 5570256915) (lf 5570256915)) (node (lf 92487031319405306755432466) (lf 9298240000213807661152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 6789032397843495747592) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023663) (lf 8117459208518689669180) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 1008892084880998428) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 860277698713649172) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890961617) (lf 6936642381429482881036) (lf 123709890961617) (lf 123709890961617)) (lf 3162419)) (node (node (lf 1843361) (lf 963883575726948392) (lf 1843361) (lf 1843361)) (node (lf 1663171) (lf 1098968476817285156) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 7969885233938512265236) (lf 16846250187) (lf 16846250187)) (lf 3482023))) (node (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 1008926169741606964) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716473473078771784) (lf 972888576562495562) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980599019) (lf 7969930282029413957674) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 105557948629008) (lf 10537312403) (lf 10537312403)) (node (lf 29140480991253) (lf 860288693024784392) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 6936714436824497684488) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 7674755370644922777670) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 94562832187432) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 891817739512496148) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 846753703007846412) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 125355869642914) (lf 7084333445201925619756) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035945575865442498) (lf 860288695306485802) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194343) (lf 1098959680724369428) (lf 16175194343) (lf 16175194343)) (lf 13086556176)))) (node (node (node (node (lf 1335431) (lf 981891931620196380) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 981879282807144492) (lf 2751782921) (lf 2751782921)) (node (lf 14698537163) (lf 1004418177570586674) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 828752498637864996) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997285959254020) (lf 1080987066810892384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362461229) (lf 8265105220901695832128) (lf 4362461229) (lf 4362461229)) (node (lf 729171) (lf 972892974609006674) (lf 729171) (lf 729171)) (node (lf 139105067245789) (lf 9002956961756329164850) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805747849) (lf 1135039055815114768) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957927) (lf 860277698176778252) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 7453313342881852227592) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9003002014245277368400) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 105557411659816) (lf 778267) (lf 778267)) (node (lf 139101174472877) (lf 1098983322371915796) (lf 139101174472877) (lf 139101174472877)) (node (lf 2007269) (lf 6789167512429386874900) (lf 2007269) (lf 2007269)) (lf 3490127))) (node (node (node (lf 9463472261) (lf 119859854393384) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 864786790799114286) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 1098983324787834936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 8117504231320823922724) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 4832165904) (lf 13892706439) (lf 13892706439)) (node (lf 7583834153) (lf 8265123242996786741326) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262711205908) (lf 1098997064119607384) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1007711) (lf 7748569360841078079544) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 837755296490618908) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 945832893937762316) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 7969903241739952013320) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 8191210140627507527822) (lf 105557948629032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 945860936114782244) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 8117396136133673811988) (lf 15503777959) (lf 15503777959)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 13086818356) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 1135009369000722484) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092016033906830) (lf 936857580520210502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007225) (lf 828753598149492774) (lf 2007225) (lf 2007225))) (node (node (lf 12013707411) (lf 95661001654288) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 118760074371160) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 6124985639985762959368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958079) (lf 8117504244514963456060) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 8265069172313467502620) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 1004393986301149204) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005191888) (lf 6789140486433576091660) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277113)) (node (node (lf 352291) (lf 981902372551442472) (lf 352291) (lf 352291)) (node (lf 178127595175940) (lf 860290894061338662) (lf 178127595175940) (lf 178127595175940)) (node (lf 68727060930661) (lf 7748569341049868779540) (lf 68727060930661) (lf 68727060930661)) (lf 3187075))) (node (node (node (lf 5033271307) (lf 117660831105096) (lf 5033271307) (lf 5033271307)) (node (lf 95119165653132) (lf 8265105215404137693238) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 111063493083210) (lf 15101206735) (lf 15101206735)) (node (lf 16846315707) (lf 990885383758381098) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1080969471201902608) (lf 5838921751) (lf 5838921751)) (node (lf 33538930286613) (lf 1004411577682149384) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 738665112927502344) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248952513) (lf 936857581392625734) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 1008900880973791272) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311925) (lf 909808494965243924) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 9003001976861882023948) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 30239724216359) (lf 864785690750517292) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1004418177033715754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 9002758795676143108132) (lf 16040943791) (lf 16040943791)) (lf 107214061027344))))) (node (node (node (node (node (lf 90119) (lf 13086818320) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1135001672419278892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1099000916034355242) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 765702103854563364) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 138551552344136) (lf 13624254603) (lf 13624254603)) (node (lf 3154468903) (lf 1135009369000837178) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1099000918181838922) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 9002839868166017318962) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 131948912115728) (lf 12282159251) (lf 12282159251)) (node (lf 33538661720085) (lf 972852292678778888) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 9002758780282980319240) (lf 138003407855771) (lf 138003407855771)) (node (lf 3219847) (lf 990900776921169990) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 837765192095219752) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 945837291984273428) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891)) (lf 3375433))) (node (node (node (lf 7158066364012550996100) (lf 107214061027368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1098983324385181746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 7969840206738331500580) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049477) (lf 783712100156669968) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686697) (lf 981897974504865864) (lf 7583686697) (lf 7583686697)) (node (lf 679957) (lf 122609640243282) (lf 679957) (lf 679957)) (node (lf 139104664395965) (lf 7674692312553558081592) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14564139157) (lf 864776894657396764) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 1004400582834143244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 828737105475076104) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 990907373990936658) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 123151745187880) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 860280998322323492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798663) (lf 7305712375291212873748) (lf 7986798663) (lf 7986798663)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 963877534184423468) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 9298023799943902789678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 945860937725395004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880279) (lf 9002956954059747770404) (lf 16577880279) (lf 16577880279))) (node (node (lf 5435957261) (lf 131948911853584) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8855419057754612645974) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1098999263142862940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105583) (lf 9002956965054864048184) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 7084387479601361141788) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 990896930777956364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 7969939270536971042824) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 4362346513) (lf 1080969471201902632) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 1004421475165995044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 7674692292762348781588) (lf 7449976939) (lf 7449976939)) (lf 3342691))) (node (node (node (lf 40134926016521) (lf 878307492936286266) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 119852807815220) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192783) (lf 990900776048754758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153056760913395896) (lf 9002947947960004640806) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14161240211) (lf 1080959575597105168) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286643) (lf 1004384089891045384) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348809) (lf 7674512142180183867400) (lf 53332287348809) (lf 53332287348809)) (node (lf 8658067521) (lf 945859283089244220) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 9298167905236374257692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1004400583371014164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 765688909715030028) (lf 843877) (lf 843877)) (lf 3277117)) (node (node (lf 1466531) (lf 1080983764853276712) (lf 1466531) (lf 1466531)) (node (lf 12027736550504854519879) (lf 1004421475300212774) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13429788193594314358828) (lf 8117513229723985657876) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 123156241842192) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 864785691287486508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 846774592856358962) (lf 1663051) (lf 1663051)) (node (lf 140753663541456) (lf 7674647265562168016932) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624369291) (lf 1008923975214694486) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 9298167921729048674362) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 972891875097378896) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329366077) (lf 9002857882564526833714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1080977167783411728) (lf 14429905047) (lf 14429905047)) (node (lf 93091568025198314593337364) (lf 74774039224328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 6789203534629336137736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 9002947967751213940810) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 963865983540641832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187757) (lf 1004421474092253204) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 738671709997269012) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 73733) (lf 107214866432040) (lf 73733) (lf 73733)) (node (lf 90068884532266470469812234) (lf 819750793317351470) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832771213) (lf 909832140437930040) (lf 14832771213) (lf 14832771213)) (node (lf 8389566517) (lf 7674737337554715590692) (lf 8389566517) (lf 8389566517))) (node (node (lf 774704907278172292) (lf 1134992876326060048) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362444841) (lf 1008923970718318664) (lf 4362444841) (lf 4362444841)) (node (lf 958553) (lf 990910678095855704) (lf 958553) (lf 958553)) (node (lf 1139548161054572732) (lf 9002857885863061717048) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14564139145) (lf 1008892084880736284) (lf 14564139145) (lf 14564139145)) (node (lf 1515577) (lf 846753702135431180) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 7969840191345168711688) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 1098997064119713880) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 100060390408232) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1004403882979688484) (lf 532543) (lf 532543)) (node (lf 2023655) (lf 9002812830075578630164) (lf 2023655) (lf 2023655)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 878301994572759086) (lf 4764803079) (lf 4764803079)) (node (lf 4094009387) (lf 837769590141796404) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 972880879981101116) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 990882085223497764) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 819749693805658128) (lf 1543675923) (lf 1543675923)) (node (lf 92484965266054652776169490) (lf 8855446081551400173658) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748119) (lf 134155384815724) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056431) (lf 9003002001051137835064) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 864776895194464284) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 1098983321835044876) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 9002983960264349253640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326251)) (node (node (lf 12953329821) (lf 123151745351720) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 90167202013220) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 846758101054357524) (lf 7181262891) (lf 7181262891)) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 927848738507571264) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 981897974504865844) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750363153) (lf 936859779543466058) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329093) (lf 864791188308672528) (lf 1946329093) (lf 1946329093)) (node (lf 33538661834789) (lf 1004393985495842824) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777879) (lf 6125057697579801018376) (lf 1777879) (lf 1777879)) (node (lf 17249050865) (lf 9002983988851651575868) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 819749693805658152) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 860290892853379092) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 7969822179145682452492) (lf 942187) (lf 942187)) (lf 3506497)) (node (node (lf 88255274414891845003001860) (lf 1135039055815114792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504854511622) (lf 1099000915765919782) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449927727) (lf 9002983966861419020308) (lf 7449927727) (lf 7449927727)) (lf 107215269134371)))) (node (node (node (node (lf 1597573) (lf 107212853280796) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 8265006130714777223212) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246156383641610) (lf 909832140035276850) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16577896691) (lf 7305739405685070168100) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 1008926174237950042) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 1080969471201968192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 1098992666073096272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672121417788) (lf 9002920932959310135346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376969) (lf 1135026961187029008) (lf 12416376969) (lf 12416376969)) (node (lf 31339772796951) (lf 860268902083624972) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 9002812823478508863496) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 972891875969794128) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 1135002771930857512) (lf 270363) (lf 270363)) (node (lf 139100906021037) (lf 105013293449236) (lf 139100906021037) (lf 139100906021037)) (node (lf 958565) (lf 7674593213570546450452) (lf 958565) (lf 958565)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 113262784528424) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 1135002771930906670) (lf 102815948431499) (lf 102815948431499)) (node (lf 14765654156) (lf 1004421476508172344) (lf 14765654156) (lf 14765654156)) (node (lf 138554908754148) (lf 7674755351953225105444) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 100059182333968) (lf 11745222795) (lf 11745222795)) (node (lf 7583834157) (lf 8043744299713359953998) (lf 7583834157) (lf 7583834157)) (node (lf 761877) (lf 118754504335448) (lf 761877) (lf 761877)) (node (lf 1056879) (lf 891813888537444408) (lf 1056879) (lf 1056879))) (node (node (lf 972878684649324680) (lf 7084324429206577840156) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35737953542185) (lf 909804096918732812) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 7969885227341442498568) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178789)) (node (node (lf 1826967) (lf 963872580610506792) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 1004411579561197604) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 7674674278363839266836) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 963877534318641198) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 102259413696564) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 1098983325056270396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105589) (lf 7305739406784581795878) (lf 2105589) (lf 2105589))) (node (node (lf 5570453523) (lf 1008900880973791248) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 105013293342740) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 7305541231908302716936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 891816087560699964) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 1134992876326420508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 738671709124853780) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474265) (lf 7748299120674179547148) (lf 141302345474265) (lf 141302345474265)) (lf 3277107)) (node (node (lf 15101075617) (lf 981897974504865832) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 1099000915631702052) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 8117459186528457113620) (lf 16846250155) (lf 16846250155)) (lf 3277173))) (node (node (node (lf 1006739467) (lf 1080971125838446656) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 1135026961187029044) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 1004421477716131914) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980599003) (lf 8117504234619358806058) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 927847081589604368) (lf 10537312389) (lf 10537312389)) (node (lf 64324987412517) (lf 1004403881100640264) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 7305649318299359805448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 7969903275824812474438) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730843) (lf 927836086473162792) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 891794096455729172) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 891789699281633292) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 125355399856260) (lf 8855220876281263800364) (lf 125355399856260) (lf 125355399856260)) (node (lf 963883583311200390) (lf 860290894329774122) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194319) (lf 6789149506826970382372) (lf 16175194319) (lf 16175194319)) (lf 94568939094032)))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1080958476085690412) (lf 3825541157) (lf 3825541157)) (node (lf 15772278987) (lf 972882534818578482) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 9002839860469435924516) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997286160605188) (lf 1135030262339436640) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3154485265) (lf 8265123235300205346880) (lf 3154485265) (lf 3154485265)) (node (lf 7852466259) (lf 1004421478253002834) (lf 7852466259) (lf 7852466259)) (node (lf 139105067245757) (lf 9002983983354093436978) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458901) (lf 774704900767809564) (lf 12416458901) (lf 12416458901)) (node (lf 101717107859607) (lf 738667311078342668) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 7674674271766769500168) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 1098992666073202768) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 4832264232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 1098959680724262932) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876133) (lf 6936741465019331723284) (lf 1876133) (lf 1876133)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 123158389325864) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 7600923345159537033262) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 1099000916973879352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023667) (lf 936838889694953508) (lf 2023667) (lf 2023667))) (node (node (lf 13892968591) (lf 113254932480016) (lf 13892968591) (lf 13892968591)) (node (lf 7583637521) (lf 9298140911126400680014) (lf 7583637521) (lf 7583637521)) (node (lf 48934106587207) (lf 1099000919121363032) (lf 48934106587207) (lf 48934106587207)) (node (lf 974959) (lf 7969930289725995352120) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 864776894657495068) (lf 3959660571) (lf 3959660571)) (node (lf 1515703) (lf 1004418175020449804) (lf 1515703) (lf 1515703)) (node (lf 778327) (lf 7969930263337716285448) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 1318945) (lf 927847081589604392) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 945846088077295652) (lf 1581121) (lf 1581121)) (node (lf 1974503) (lf 828743702544842772) (lf 1974503) (lf 1974503)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 123158389325876) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 105557948629044) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 945864779774967878) (lf 1712209) (lf 1712209)) (node (lf 16443449529) (lf 846767996659007526) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161191059) (lf 864786790262095888) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322978) (lf 120959097626716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 6567707497755597504520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 936852083834486844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 8265105201110486532124) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 860280997248581652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8302034753247350751392) (lf 6936714439023520940044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359035)) (node (node (lf 417827) (lf 1008923970718318632) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 909818390569893926) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 7969930269934786052116) (lf 68727060930605) (lf 68727060930605)) (lf 3219847))) (node (node (node (lf 5033517067) (lf 119859854393416) (lf 5033517067) (lf 5033517067)) (node (lf 103365704237196) (lf 8265123229802647207990) (lf 103365704237196) (lf 103365704237196)) (node (lf 16174948559) (lf 111057922941002) (lf 16174948559) (lf 16174948559)) (node (lf 16846250203) (lf 6936804531906789441586) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237139) (lf 1135012667535654928) (lf 1237139) (lf 1237139)) (node (lf 64325524332597) (lf 909801897895477256) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 9002749773083725561864) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248821441) (lf 9002947965552190685254) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 1080958476085461032) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 1004413777510744084) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 6125057704176870785044) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 56628540203047) (lf 94562832252972) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 972882534281707562) (lf 5436416071) (lf 5436416071)) (node (lf 16040911055) (lf 6936741473815424745508) (lf 16040911055) (lf 16040911055)) (lf 13086654480))))))
set_option maxRecDepth 524288 in
private def p25690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79c171424983ca09221fcc3d307f10fd61e983f487ef0f4c1fb449787ae125a26bc54709ad13662a384d887970edc1e543cd876e0f321e4c3b7079115862a185609e8317dc7a045118a8a1442286c5450a19142e2a2850a8a1f1514287455f8a86157a2aec5430ab9158e2a1856287fb0f4c1fe5029867e40a2802c3d7200940e62d08fca9faf073c7eb4f6d8a8e3db27c9c1e71f253dee1dd8f7a8bcf078c2f350378976387a3d7c7c10f5d1d6e3ed875aa06b05240c5503383a60f3a818c05b205e083a147c6df051e06f21fec0630b7a0ff2817c0bb016e009a816c0170af63d3a815c583003e083a814c3bb0c8a040c19450278a761bac2a7502585620acc47e4de5895e129425d8de4892b0f5c24a4d99895e12ec6cc502383860dbc09f8166a0431f0c0b387318ee61cc2338c1430ce2121c27b45538a76154a80fc5f50be6163280ec3bb02060c9280dcdf3094e3ca280cc6c50d9a1aa224ac627092902860a380a10315405e37786aaa02b2e842538cac892b03a424a50138dde3e8c801858ca0230f542ec858c86c70ee41b1500f834206ac098474f8ed21d3a806c1a9036e04c2805cfff039a06ac0c7500981be125a803c057042140162a285470921400e2dd85b70dbd4006118836085a7077c1694fff839a04c27fec3d701be12527fdc67906c53e8e3778fa29ff30f5c24a47198f6a1c627fbc10306553fd61e985b107f13fce0f185b304190d961dc83649fe30ee433c83649fdf05240c84297877a0a5a0fcc1e10b4207e27f6c2931fd718042fe858c8dff077403d822e87a31bfc1e84fe9818e032466a4fe78dc61a527f2c10509b53f8e0d081ab02653f860ee807f045d3f760f082771fb91dee3da877a9fbf06840d5813883e701140f94fdd808a07e26a8cd49094a35427a1c5bd1e853f6e07881669fb31bfc0eb83ce9faf0e7c37983ce878f1b9c1e34fd58b260f723c0c5910f013f4e7aa87369fa33ecc37686de9f9f195433186de9f9b01fc11647558fba1d527e5c1e1008e07da153c2a7057a237a09dc5930b2e3c7a09bc137034604ea1d9c0e909310c6e1d9831a9f9300bc1ee806b0e2f1c5c3bb4fc78b3e3d3a7e2c02f07b93f0e1e9805d017e0ff27e0c59f1f7f09cc7dec0451e9d3eee013814503793ee629d855102ca3ede3dc872d8fc61cb27dac10502713ece33a86730b19083e0f1820e9e87078c7a14fb1876e1be419e83d09f5f0edc1e844598a9202fc22c4fad8ede1efe3e087be9f570e743554fa9808603640134fa78ce2050c1a44fa587721a047d1c5f30dbd3e862a283b90d061b7a7c9c62701d20b820cac6170c8216320c9c193034206527c6c5731f2617927bcc5ab00a20fb23e6c7390e2f1f7c38b474b8bf2183a381c58f0b3e386c0ec803b0e061d2c7d081f08e97167c3a54709861209ac0f847038e121c0c75447098e761c243e6859f1c3616747668ecb0b1e1a3c13585e51ef2172c75d47038b3e167476587031ade3b3425d8dbb0086060c7c680f89f43167c2ce8ecb0e0635bc70d8ecd061a0c2417b8dbb1d523a1406e8f9f8086060c07c4f9d809e01ba7cdc6790dbd3e662f18f979efa1cea7bcc4bb096a12946dd8ec91d8a037c7bc4f958efe1dd27bcc57b0af212947bc4f938f921f743e24f9183b200cc13681f09f1f172c2f04f8d897636ec25280df1d893e2e2e6825b0bc13e2634785e29f0f073409a4f85815e05bc0bc81bc9f070f742f28f818ef23df63ec87cc82ff05fc057478d850e39b23a5ce1b04c23b2a381ce1b04da00cc76681d90b1e15f42bc878d1efa3dbc0f88e851b760c2406e82e31d520d0c1a68e6d00f61734117874b0e061f2431785e48f1b15ec2bc87370e061e3425d84b5094a36ec7648ec501be125c27984f91d7601f47bfc5cb08313df60ef858f0b3e167470d8ecd04da0bdc0f84f7b8c9e043c1944f799d8a13e424b4f778f1a1f743ba4f758186348a7b9c78d0fba1cda7b8c11d022206f27b7c599061a07c27b6c64f021e136a394c7d30e513dae3c687dd0e393da632886570dbd3d9e23f8f658bee183a7b1c5f9052d336633b850c83eb167c0fa4cd399a6098412f8cd899a7334c1338cfc9ec3021405745658a8615927afc6530cc21b7a2f3c5b3063e017c10845e38bce15a42f14f5d823e3d6e08981bc9eb3172c2f240d981b603640de44598c06116214ac3bd05291ac62a4860308b91abe35786c30d613cf60f38f3c8e93152422c47138e261d223c9c7930e953d5e3ee878c8eff1c0c3bf4e018b9a172c7004f558fba1d2a002c0050006173411647818d1e17923abc10503791c3638687568e0f1c1c3c0470f8e1e1d327a9c5e51ea31e343c9c7dd0f911d163ef874485230ef4148470f8e1e1e4a3a1c7dd0e853d3e0f081f89e9b037c07c4f4b8f7a1c9e3ea87269e9304240868026820f042c08380269e8f040407f8026879f0edc1e74f458cee052c2864f4380c608427a0c54508fe107422c4f3f81ba0b826b3c26104be09346b34f3d81ba18741704f39839a040c09c41ed83b207b279bcf391e6e3cf471682e91d1d3ce679c82ff05ce0bec7094f3d85da0c0c7054f3b90b221dc4028f35855a214a42ccf3510b20aa44094f379e6e3ce679c82f30612382279cce1f05de3a1a79bce151cfe0bdc7574f3585560b043fe4f33808603e2798c1cb078d) (q (ReplayFast.packedGroup 6 0x2aa42358904920311cc23389009557241c5558469156543ce2c083f921e543d60f281e3052543ce24684dea11b189484650f19b6e3b0c1868e18a1cf06ac28850cd820a04ca3d6c08b010210ca3cdc1c9016643342a946b781661eb43d3879b0f6e10fc35b90e68793074c1e450ef82aa1a0c28650bd8dca42f2876c6f70ccd3fc61cb8ff0a1d714c437883970d5943a637285170aa1439e0e4846f0aa543963ad8762a1c738ac1108d328fcf0ddc3f34fa9810a07947d450e184ce09846ae50df9ae2097c70e50dd821e137a071c0e701c606f286dc3b9029206f286cc14906c9435e361860ea1ab180c05f845a863703f418d50d3a1863cda3b0c7610ed5425e1cc90969ff705247fd470d82921c32868c03d015d42de30190b6a19f175c12350cd887a432e3cd87bca19302b41ca8feea18f0c9432482e2a18b02b40c54fa785923e9a861c0dd05b9430608784dca17f041426e50bd8a9e1d3e3a78694a17740bc14b50b987ae0f5428550b7817e0a5a18dc63d063541ce20e90b68f3341cc3cc50b78d861b1c28790b5835a1d22859c73102d11f9e09f866f0fce05a2858c0431ec142be02180ae86930ec43af8711069203ec1638328a15b06b428750ab8b7a018c1fd5031817e40c2854c03507ba429e04c87250ef9423e1dc908ea14b00fc02a8026a1473bbc25d8dcaa09f19dc82750a1820604d284fc7b30f714276377874aa1371b3c82e42d784120b5c013470d84623fc2385c70d0e1541e609f9078a13305140a38026a0f30ddc83c509782923fc284ac6c50d9a1ab2849c7250fa1424632386dea11f19f41b1908d8c421b7a845c1cf21131bf41e741f9808e07e2843c0471e9d42163b787bf0aa5420e01a809ca103175c124507f846241740d68ff08bdf0ddc2f7507d8a4a1b942a8507b8de640ca83cc66f06951d5e2a38756a0ef1f1c3b5478b8f161ef283ac0f701ea009a3b4c7690d8141ce3d584c8a0e3052c827506f85220a5c2fe8246a0db1d043be506b836604c2834c4810e95419e0ea8560a0cb120482a5063820e0caa830c0b5087d1f8e34185108d2f139c31dc3e10c7a03f426445ef8cde04fc1d885250dca071429d87b70f721d7c39687c706960d240b381690d2e1a543f1807b0b9a184c06885e10f923d543aa8573045a0b4c31d85ef0e69417e33e814d05b60d9a82ec23105291f9e34b87318e621f9a82dc1a5036604ca82cc057041d415e2d9820ea0ab07542b150538296143a828c5eb0879413e20e850ea09b09b47c8904b9f2e1792824c6d509b9411e02081f6a08b3eb42a850438bd60f8421f504187c2103281fc05500e540f60a0866d090e13da81dc5f9052940c63018294a04f01047d150258b66401a809c27703e5400625d8cfe9fef19b427b4fed8f761eac2634fcd836604e23a7c7c70f71075e1db81d68e671d3c3994fb9808e3e8e2cf81f69f0b1c443db405580a601540de4f6f83a63eba798c6e50a4a153a3f6c5f905251d963b287c28fd703a431382e28fd3003c00d80f88fc71a542c886968fc3078c809428f877a0a3a3efc0431f091f761dd8ff68fb70ef47f647d9838a3ee23ebc1e320611f5615790248ce314f433846758cea3e8a1e3c3bd20010a9e15f82a6875f0ebc1e347d38b9e3f323e0c6fd0c1d1ed601b8f6e82ff00f40bf479d807a01ca167c1df059d08ae0ee822a845f0774117422d83ba08b22a8c53b0aa1081e0ed82068407076c101420583b608121a3c3b1068d07be0ec81ee83d707640f541f183b207c216ac1df05a90b460ef82d08ee70ebc798443d8a8210f23b8c7730ee11d963b98764833f1f040cf472f8f821cba3b4c7c10f3900363b4800c8ea71da43a947418ed21d02392c7690e491c6e3b4871a8e471ed4391479b8faa1e6a3c5c7d50f151d663ed87588f571f6c3d547898fb61e223e3c7e30fc11ece3f187b28f4b1f8c3d247618fc61d8239ac7eb0e691c463f587108f631fac3d847a78fd61e9a3cbc7eb0f2d1d7e3f5875e8f8b1f4c3eb47678fa61d9a3aec7d30eb91e863ec87a08f231f643c8471f8fb21c7a3cfc7df0f3d1d463ef87508ae71f742b947018fba1c023d1c7dd0f451b063f686c08e6b1fa436045738f8a15ca399c7c70ae5067e39a819e8e231ccc0cf400d8e220032385c70b00191c16382800c8e031c04006470983b21644384434987620d221a5c3b1069513de29e84f6898b14fc26244c78a7e131a264c53f099110fe2a0843e8a9f14ec2a7454b8a76152a2a6c53b0a9933660e5902687a3151466c41d783ae0f42803c1e3200d3f962a38fe4a02307948084ffb87723fea804c3d7201107ce0f081f29fc3173c7f043b38c4e0eca7c8c5951f213e9e1d88fa683eb07840fa4f63877a3d8a7a2c52f1e890a4e1de829285330ef414c41f783c207da22ec54908b909060f28240848b0794122424383ca090a284c5450a11109e1ea84269e7f079c79f44578a92115a22ac54908a9116e2a4845a864f0eec193432b87760caa196c3bb065912461eb849086cf0ee41b3436187720d821afc3b906bd08460f18210841b078c106421383c6084a123c1e5048d0b760f382dc85c3079c170449987ae1262249c3d70925082e0f1820a87f70f4c1fd44df8a8e137a26ec54709b9136e2a384da864b0eec192432987760ca2172c1e705c90b7e0f382de85c7) (ReplayFast.packedGroup 6 0x7bc39b87430eaa0b4c2b686110c2a081c59d804b00a22cc409a83b9077a132c1fd8ff90afe00841244229896212ec5a0865f169d080e06882f50b3600ec25384b7096212ec59d8b4716822d3c30d82030cbe2ca2101c317062a085c0f787370e861d547ab82d3059e15bc2b68203040e08a402580511662132c1fb8491087213cc27c841b16692c465888b63096e12ec6118bbd184d2c4658884b7096a12ac5ce865b17152c465af8b75096212ec5888cc50cb632ba588c4bb0962034417a8b5f0b3600ec18b81db229207bc39b8bbd19762e140978b11009a1c0403f842d19052e1618b83bb077a30f418a915096eb0c5c5c88bbd17c62e7410a84af171612945c2859b00760c5c0f78c030e6e15ac2d185ab1eae2dd426583f507f610e400d849309e613e45bd807f0835300e2cd803b062e076c30982f703de1cdc2b985cf085a2dea5afcbf716be12dc25d8c01177a300a5fbc27517452f8e17b82f517392ef61dc83b70312293e35383a692772e9c654893b165a315401d859b181a2dbc17a8a4f0e763df425384bb188e315c30d8bbd17ee447c5d1913f1886092c2bb8be31eb12ef65b78c550076166c60682f5149e1cdc7aa831703b6095c5de8c4317f30a1c3e94bbd896e10b4629493b974e32a40d381af12762c940c582ef14a60a0c1dc83b713f627f41b7893494a709ac5a5493b974e32a449d4339862a0ce2528c00b05a9293e8a08316927724ec5b184bb184e12c432d8c1e93f317342f2493b862e0ee41dd83b705de294c5de84bb096e12c45fc8315149e294449d836d015a27e25fcc59b00762fe48a9826b03e21cec7be8c2ea2ab0dc44fe5153999630ec32f8cb4985f172c8a94bf997f2447c6418c730cbe30ba5fccc01085a2fe28a9d15318062fd432f8bfea2a71794343913f0aee161c31b8c3d0cca32ea5dec59b00762d7c5d1913f04962e5c2e285770b0e07c439d8f7d0f0217945f18b9c94a70bbc18b83b9077a294a5d3cca9174e2eb45de8b55097612c45e9865f1785294e1a28a52977b32a458e8ba7175a049c5e18043093a12ac8a94a53850e28c251bc31703b61b4c36583bb077a18ac34786ab146e3e340ff8a52974f2c741dc83b7174e455c8aa8bbd094e2d540c183a6a2ab455c5d383b9076e45541d381891791455e8ab8ba8974f2ea45d3915797620b9c18b831507760edc1e08a50974f2ea48ab8bbd062e0c541dc83bb077a0edc8aa8bc90d4e06245e983a305da09d45d35155896e2d540219154a2af12942518bd30d4e2f228a9cbbd1792037c8a9493b87720eec1db8a4f14a20dbc49d515583063d328a9c18501f11c4e389877ca22316c48884ba7974e45461438a2ea29f2f4c25d8b54a28f0ef41db82fd228d45361398ba2a2971d0c1025147878228ca654d1431952451a8a2c5cd0bc132a687e84a7097645146545149842a0c5a8a3d0fd170a45142528b9ca28b0ee41dd90c4a2870ee41dd90c2a28308540f7513f87720ef4892513d84da07b20f5c1eb22773e5c2f05139844207b289bc29f056a291289acb23223e2cd2899c7cf0e46448218bc3bb062e0ef47f95131836a069c09c51158d264452895d12b03dd44be20180c3166144b60f6912b8e7e1dec1ee49f1919a27c415489fca253332c25a8cc092d725ac1548972a24f186c7fe5125810a0922891c18904f5448603d8098a23f0ee41de911d8bb20244124511b8b9e105a3e6c7cd03d944662de80630425445e00c8212a22b16540f88f971eb1444e39b873f0e763d5c3918f7d082e026423585e0a20301f488051118996443e02c83faa21b01fc2e78418a21301f404e51018e7e1c8c04e50fd87720eec074862705c92e8e1dc83bd174528d653082a9146943ee0da81a70261431630e82de94bb0dbc52e4feda12602725f5c07b01392fa6061809897c71a1c31b4be1868a173437f4bdd8cb604e238fc71f0e752f6e04c800700d12f660c28f32927b24fc49e837112892e8e042824096b7132c7fe463189960c662d883fa862f0ee41dd831717b20b7c7c990c30c3a2f845ad84a917d50c5e3188ba321fa0eec18b83b714a226641de83188c630c5c1dd83bd076e18c45f58fb909762d6a576c3b907760b7c16e85790f8b004c0fb4631a1f629444cc8319854628ba18bc31706322f8c318812309622d6a318d10117462bb411083bb0772069c18c83b7062e06d409990c317b22bb432e8beb0c2644045d18599005a2f8c862899b133a07bc39e87c50c6212b4343837117d22f740c383a68633199418bc3b7218a2f6c36586d92212199c27884ef09c22fac8808ba307720eec25d84a5096a2d6c861812517b22bb418b8319044626744d18fed134d44265ed91011746087c88390c50d96069c32d8be32212269c2b0849d17c214a4885c61b201144265f190c509d2267a883c1b5034e441632d81349fdb3fb466c51019f7244040da81a7220719942cf9047026544067dc81b5034e43fe2cf81f7008204c2862d0c517b243fc5d190fb17d60be47dc8b5aa1ff43145ec90fd85d20bdc5ed865d17d543ee8628bd9036a069c81c85a116b607dc175804117b643e632f8132a1ef01042d081f6a18b0ee41dd82df05ba430c2bc861d00262d6c0fb8beb061a2e8a555c37d075d2a060d281ad2189295e5408a5f06e2295a540c37506fa2a02480caab1202))) (q (q (ReplayFast.packedGroup 6 0x5b28e5c1870869460e601913ca30325d415c88bca27b1f548c091829f870ff47e18290a26f0fe405d82909c6b4714031913c9c1b00041ee4467918e22fc15bc46711890a8689b82b705720a8446f4d6380be08424d9c9b3066226a2677c225043633ba6adcd5b1ac5361e71a8d8705f238328dcd1b9056e0ae447a51b5810646d28dfc42f0ac1099e1338e32a34746fc15c82a1056622ca3ead1a30faa0adc15c88baa39314ac35451c7a38e101c2058cf8a38f33ec2048e3aa38b018c10751c399f608746fd4d639c0e09446b151ab816e46aa6adc26704a6356a8e0cb7519fd1e9e3d38cf8a37f46fc463829b11cd46fe14f82b1132946f603084d307f50d3e1a782e2a37727441588906a373241c15a8a96a26f44dc47e829d11cd468e8d187d5118d460e50c918312fd46de72082ed1c1d385e70b8cf2a36b05d40574e2f880238ba8d8d1b10816100467b5085839642128d9c975057e23528d8ccfb080638c23d3c4031c5d1e1e1f0904109921e9c3c351af80c63fd270bc4031c2d46b64bb91ad12e91e2e3c58552a35b0f844bc51ab810a0a427d6ccd91f5a1dca842c6eb210a1dca8d4d1a9055a0aac46951a993ea0b04465409f8e46035204dc09f0006026a8d3c55509051c5e0178716a34b01647fa51a3856a0ac44e35183857623628c0d18111a60af44585181857e0b044b9471780da1c5c7e249f7855227da506d18106fa0dac506518194160dd450d4071805e1df438d8070a2df01641fc513d8c0646526afc4472329098e6af826504c6358a6afcd5f04ce38aa7e3c0471f8d2c8e18e916f164501a6016806883d716540f542298c2a08a286bc6cf21ad0b5e0f382d69f07164c7c1400999520022588c5152301208e01a8b108d6f119435b479b88d21e6a3fbc8230fed410e28c918297c700cc89e4b8587722f8a0ecc1d917093d662c98f5897c309645f0446388c6410a81ec51d2079458e2cd9162a33b096c8ce51a18dfa3eba875c67921d51c361cb870ca0fb071483e504f8a56413a838c52d20e11f4e0ee87d28f6b07643da47738dd61dca8cfc0411f8d158e23e85629e8b15147a24823854a0a7c41147f78fe60a6c3fb4dfd874a0eac0a483669aff37f425d8d7ea33b01ec2e6822ca33741bc1205199808e43ce0c380f8a183036407c4aa78c9e4302487c5ad0b5e1b7a19cc21705d20ce2485c08501020a52481c90b1562240c2348aa69203243c480490b921611bc2328abc92172454230890a9a6f1b543678629203d2b0620483ff1a6d24660d581a30319042600d810921e5243e487891908ca11c45604919921e24342318918a32f1744213490f88de11b4230890ea32b16d41fc519380ba06f254dca9b08ca2a526d3cda705ea0c3474d4da79bc60bdc6d447cd8f9a0bdc17a8dd88f9b369c1868e9480d308643e68068a3234234171518f85920c3a839c5fb0b19158e294841d20e6158c0d081a50a1e46363678748a31702cc23585eb087d46260428246a30f1b1c36786a898071be46015185839e0f328c1c14122fd46062718671213e15328bfc1c502d145f664390dd180d45ee30982d298ef0c3417c8baa810f17142e5808718ed2c5e30e8b16a2f345e45d58307182145e617a82f117653fc61188ff0a2ef00ac7ce4bb78a8e15245db5175836e06a40994fd39fa63f828b9c0dd01f145c60c190aea2df006c170516d81d604d28b5c4a518c11c563a1871497f307741278bf8a2d302141225167a2ce0ba417d8c10a2cf30b41778c0aa2cb148455f512b807644aa8b1c03b07b9021e2a28549010e109a640cb8907662d9a27acc8109ea329a8b0c0c72241450621d9140a2bf3d5c596515d830e150c2a28f52a2b7049c5d74bb7974a0ff45db47698ed210fa8acc5470a922fbc1fe8c6ca2af18748a9c0dd05c545460498434949f166c5274b318c3a2cc28a0c0510b560faa89fc5470a9230ba24cc5870931444e13f81f8a1bb15142a48f9b812217642134f538d4e14da66fc61d05c533162a385450765315e143820498a7127459f8c478a8e151461e4c438c36401261ec0df09250ece1eb83b2985f01641fb4c238d0605541b24c0383a60d047d74be38dde3e6a5dec05104092e462d98b22970b09b43da4b7596ea0bdc17c8cda96eb337c1868cf096bf01f42e59112968f19dc2844b3b87420a0a59ac4391659035603e809880f3035403c8700823704b408d81bc96630d341714b2d80fa172c20b46ff8b9a096c37f4b23863a08423a2c6790d551c1610387450e092c5e18e82e0962310041ee4a538c9e4372527c03b03e124ee03e85cb1ea6105a114c0d705de0b5411481f080132c9400482ef05d22cb459482cf024e2d1c2558b408e7308540f6400980122cb41678b470b3600ec18b84a31676186c2558b41024e2d6c5948b31062a085c2d5805103de081c3a28738859f0ee41db8187149d002632e8a530076166c0f887371eaa1d5416791351eae1d0c18b8b29062a085c00482d30ade15b43088615040e2cec003893a80130c5c005800901ae081c59d856b0c3624ee80484f308310b3e18b83451fc22cd416783151652049c5a084ab093a2d1c59d865f8c36106e27c9008859f0b44167856f001608ba114c7550e6d080e49d8ba719520c5c0da81a70076166c5888b25162e0bd40688203164608a45948315042e) (ReplayFast.packedGroup 6 0x49fe063803524fd4a0601780c9081249fe2a0853b08ee1e7c3bb927d9faa333291fc535247d49ee37983caa4f313f424b84930c8e42fa39cc59b0e7101b6014806ca4a313bc92845cf83ba173a4fbc1cb13ed49de020805700e549d6319863520e549ce1dd86450dbd49c62e085bf0b1949be32584dca4db05b420287cca19f0d548674d15a11a0b7a688cd1508023442935c019016e08447b1461f8c46187c36f52698c8e1b7c31184dea4cf458c3d08474a4cb09c40fa52639fea16c48fc80631ec549862d9821088f711ec3d0c7a10ef130de30c86170dbd1d862d08636868f1d841a3474f8dea1d2a2a5c6e50a4218bc337874f0a9530d661b8c350379497e320863f0b1943b608181d50c8a40a419f813522ae43b292ec33f0fb9496e06a8f6b1659496637686a8a4af178c849809aa4ab024c3698203030a060c3565253831a024c10152518c861372247c48f0a2126569288995118e0aa44e3521d8b721b7a90ac1710505483690e8434950f295c5434fe39fc6063275cd2151d7128d651a920ca4a3494416082ab116549464c482ad117507460e885332499493e85582970c064802926c6f709e215820a3c0f701ea0ef481781bd028e41d2430c85b05822182925d0f5004e40bc02b8296a493005400e8072950f2a641b58a86a48f0f5421a5245820604c2921c3d5086146e630d8490a2ab45548dc8a0ea2ab45548dc88d4a2ab0b048dc8a1e941b16048fc49fb941a27ec8aa8a06a4830164039523f87421aba83dc39d20f548f62e085bf1f6548ee0ea84f10dee159291cc5b10b8548de1108be2a4670f4c9195235924e27241bb89b492d30dc44b451c593da147c49748238b26208a830c5f120c10426323810897c716545f150538cee414a7fdc5bd238938d61cc8ffa946f164451b45b78b6e38d2919c5b50b1948c63cf87caa25701648ca511b9bca12c424e8de89d8f015c7634e698b3644aa723ce691c8e3642734c4a50976362a399c7d10bc5173e2e787330fa516b62d6859f0b8536666cc8e6880ff01fc88d506da0da293a917c1e503c209ea916cdc1094a36e2915ca4f20da458a763c5b7041d352e25d84a71d8d33a66a58ce9094a33b26a5c4bb094e352a723c4a71c8d48a614591f69e573d1c09c407180e23f12791cf23093a12bc7954f239e5e1294791504b84da412a6b0c4031ac103a631380e8a44f1b542da810d2401379e2528de6a44b08c40a4839506c91d9683e876520f1463e3ac918ea44722a447f4fe989be21c2549c469152535b67f48d6d0186347a910c4651569487e3f58a52840f0144103521da23a09f2541c37d150522a645488ab06ee23c290dc37306ea254a90cc389151d22a61b883831151485e1838de295070dd45414f4b9e961542074c0e9092d48562018d28a4271e9c1818eff9dfe100c6a25211874e09ea54dc46f1535483e2cd912ca3ab01448ea520da41a237251aca3505820ab4519520d91da0aac474520b83aa1592904ca9b11f5481e13d83cf010a0684901438d8d260e328ecc6cf0daa47623c5c5cb03d510363c5840ca40b3a6c1778e409d13388c74482f71dc1254630e82e09287250c5308a8306e62542901c6cf04ea0d8c77cc5d304912b065608d3f08063be2900c5b507e947fe1788e86a3fb2a944a88377150539fe7578db105f239fa4a6c36b06f60df44a651fb83ca078413e51bb8b261c5a4a1d1bb12860dbc52d51bb86f60dac4a542138dba1b3c36d86c70425020e0418081037946068c091ba917f231423088bea3f301741fc51f78ba609128fac2c906351436247850ca3e702340de4213a006084a837c019017641ba870c2531bfd437e87090dea3e31b3c36386aaa3df300c46551ed9a0608846fc50cb88c20f848658552a3d716b42e150cba19641823ccc0b508c21e628f4c4810ac947061108d048fc314848e0432d8dba1b3c36d86d5203e1f840f281e70659042e19483270216083a8f3c2151b350cb68f3832c8e63149c39851e783560d9a8f2c1e303ce0c9a8f1c5d322d141ce2ff9072a3c318cc35451df871224da7ddcf471f75043626d84d7021a0fe2708c3d707a6135a426c4e70f31212e425884d0b1925ae17c8e10853b052c0c6429ba30617e4601829d12d60a6a8eec0c103790a7660191830bf20a7225ec62f01e212f28bfd17f0a99408623084e9038a148c81051db811209128ecc5110356137a3ccc0fd0f311cc634a873102cd1e661f0863d0f3147061be8fac9acf12145294d5b9ace356a829c52f20a54086810854c919725ac14e829b91960abc14d88de9197234c15188ca853b25ac45888b3053a22ea4b5c96b05620aec15289f492d725ac15a829f131146ce087832ca35703f426351a9a35641ba6d3cda71c82362417c8e0ea2ff3edc8bf416d82da47028c0d1b305664602822c5290ab91e663cc843e9b0f14941c18fac9433143c284814f1ff127de37590450ee52366374854a8f9b1f346c342a1854246a446c89f71431475e2309084a39b47346a151d58b560fba8e9c2870fa547460aa814d092d01a60268068a39f0324483514ba2961cda896c03b225947362018efc8f0f03f43c34f4b9e96032a5dec5ab17792dd668f84031d610d3e072834e8387070c1c183ae8e3f1ecc3b541978066026c38f81ec82db07a45ba8ced05ea345a0b5c16b032e)) (q (ReplayFast.packedGroup 6 0xfcc210845f091a113c36a86cf089a439c26d444f88be0fcc22781b30965113e22f8421091a0fcc26d86cd089e12ce20e8748889f06b4227851087e7108429e853f0a76117c1f98423158a2ac425c84b309b61b1448a84710c1e2b3a25cc423099d12ce29e853b0a7e0414562448d89b2135c0d986d508b50fce1f9842108be482c37b83f3884201d423a85410a7a14fc29d845f158a2af4558850b07e60fc426a867f034a06e405c844f017e24545258471159e12342198043007a4332246c53b0a7a225c29f8ac507ae14e4013848d01be163425c8675096610cc29b80ad053e28a233fc5410a7a14ec55e845f099e1d2429f8ac50a1613541f8889707ae01d429c841f0b1a188c56d86f50dbe49cc4f283bd062e29fc0fe8a4a899f14f429d8ab10a822af42fb84ce8a1714ec29e8541157a14fc56283d70842117c285845b0daa42fa285c53b0a7a225c2a08abd0a7e2b14210807508be06cc93784dd0daa191c22a8457883e1632210c53d0a76108c210853f09de2b12210cac70846108403a853f0a76227428583d70cfe115c566889f1559115e563842108be222c2958456911710845638423113a142c33f85f70a7e14ec2658acb155d19fe29f853b08be1d2422a81ad0996413c566450b913a2b1c211842100ea14ec22f8b5b0cfe0f4c2858749111606b444f86770a21142e56384210846227422f850b0a762b542958ab495ab108422f8ac708462274285853b15aa11c4295891a95ab108456385f70846227422f850b0a7614ac56a4b5b88be142c29f853b0a562b3244ec42308ea14fc29d862f09de29ca407c881101e11c444e4afb8a7e14ec5394aeb88aa17dc565c91308e22b2a22bc45508ae1b3c856450b8a12142c36790b495bf2d7c7c847e382aa1f8a563c4230a76150429f84ef15712ab62459072911711543a484cb07e206b42ab85108cff476422a45578cf619fc2c644218842155c20e853f0a76150455c842388be48ea210c4eb0aae1074211842100ea11d42a085390a76222c3308ac715be2ab42528ca0955b0f545564ac7896a11d2556c50309163012267c4cf159d155e21084ef0a7a14fc29d845f158a155c56389118df641522abc53d0a7e244455644218a7a14fc29d845f08422bac5628557155a2bec563891188e2244257dc53d0a7e15047b28ab695d7150429f853b0a52107455c45598e822f8a210c4ed1eee2d6c2ac8421011e109c23a853d0a762ac420484bb094a2bac2658afa95d706b422f845b0bee2b6e29e853b15b515667bb84750a7a14ec2ac8aeb1562102425d84a515f72e7c5814aeb9eee150429e853b0ab22af40d2845f0996116c2fb8adb959e2ac4267c471122910867bb85410a7a14ec57584210996117c26781b90dba116a267cf770842133c26583d508ea14f429c853b037a022c276889709762ac429c83ff08122ddc57d80df214910869188f7716b60f5403a84750a8214f429c853b085a129456d8b3d09da225c55e85af0842499c26f8f49007e2c0c0628914a4cf134c22781bca46311d4252847509762e1a7bbc4750a8214ec294852b083a2b0c3178a70980b243c2c645af8b5e191c2c64b5b88462d6a5e7c6ef0c1d2d6e2a0853d0a76107c575c4eb1579000e2a0853d00052b9625a8cb089672e4c2598cb0897312b425c8b8c95c300d40ec8f7707b91ed60928b988b1f0fd48b78b0709962c0a23bc93b0c5e3e42001c7830efe1e443ba841500060f720ecc5410a7a4a1203ac475180a15e403a859f0b1e1dd43be87b51eae1d0423b8b0f15d6168c2528aff160613e4216900915c6076457244778eee1e7c2a0853b08ed163e2c78fc5161e2bac01d8fd48f6b1ed425a8b0a8f6b1dd43bf85790a8214fc25284af096a12ec6588ca117262d6c9338c6680eb11d4602859f00ea1dd48b184bb095e2d5c0928bc480eb129403a8f570b4615e43da8125095e12d46588c9d083631d23dac59f0f6a12ec5ab47b580ea18249184075979e129493f916324621dd43be8f570e821dfc652928300ea1ed45cc407595c215f42bd85410a7a14e401f80df004e01d420a927d18fd4a0e2a0853f009601641f48c68a4fb023c0458f708f6b0ae43da4bcf8b3e2f3a602c57d0af615e429c8409080e0ffc6028b0718c62b748d28059094a327425d84b5171a4024658803f01be13f401380b91ee130162bc8575180a2bec2528b0309960fec00d8ff8980b301425d812516ed30162ba910f0996129425d8b9f824a2e1a2d1c5410a7a172c2094477819211da23acc05173e00e494185410a7649f465e85a30b1e0f743bb879f08ea1824666527d980a12c45cf45a3980a2e7c2d184b7198d168e6028b9f2506129c65585410a7a14fc29d927d0eea1ddc3bf879f08ea181c2d18c6b09962abc2948aac8b47150429f83e70b46170a942c07d082949f66028b9f250600e493e5283980a2e7c204840707fe2c4c65e8c6b0b62443c26584a719554a0606f80268abb1bec2ae5267809e0fa2602cc0517aa499c5898409019249fe2a0853b22c61e8423b5267a50a30145ea859b0a8214ec8b192310eee1e7c23b82b9057e44b2918c5410a76499a602d28324fe2d44602919f25022c4a602c5410a76092c1398c05199a173430485930bc248c423a52838812101c9418b12a4ff4a04589927f250b101c941c1251979) (ReplayFast.packedGroup 6 0x16961dc83b70f9227e420cc687074d0b465f082ef1eaa1cdc7c841eb968200d404e8bff03fe32ec2c982d102b207ac626815b22262e2a0f5c25b062e0ee41db83a70d0e27e40f587c885a3096c18b8beb0e3a07ae7aa80f3850e467204ec09d006a00ec5a0914d178502761688c4d077a0ee488e8c7303fe32ec2c980f303d62d0404e90391785027603e826f0b960bbc7c8904d0e6e1cfc7ab8723083202742798377221608a464d41eb85a231341de83b9223a31cc2e58317229a2e8c5e1824b05de4454657821503d618242178c8c81e70b4462683bd077244746398b8b01a20bc407980930a1f453410140f3968209bc03e815b01e50b461de83b9223a07fc65d8bf705a20eb4353843485a307fc65d83bd077244746398bf716820b445c581b50372069c0d783b702b20634353865d186a143c12583a48a1f0bac068807d006a03ce04e87210e5203ca1d6c3b9076e0e9a168c1ff19761b4c0d782cf0a1e32bc88584a3193507fe2c9831703b62b741dc83ad077a129425d84b519362e2c65790fd01be307c3098ab3146e2f0c01d82d1189a07fc5ff911d17ee31cc5a085cb00fa203c7c8826d209a1cdc39f86890d163d5c2b98723165a16ac2d485a5013202cc3b441ff946e2f0c01d84bb171612d465784a51936037c87e8c1f1566184c2c9831703b6173412b81f10e6e3d543aa857303fe45ec0058287045907fe18b81ff233a2b1a168ca37178600ec25d8b8b096a32bc2528c9b01be43f460f8ab30c2618ac2c9831703b61b4c1dc86cb077a0da4347826b0e121aac39b873b0eaa3df47ac8c73223e2ffc2e6834505a215cc0ff8a3a946f129464d84bb1716037c25a8caf146e2b1e5ec8b40946f12ec5c584b5195e129464d80df2332313434790fd183e164c1378a3718e6447c5ff89f90f262f8251bc4bb171612d465784a51936037c8cc8c4d04de43f460f8ab30c26172c51b4ab385ee0bcc5e1919918992abe7ee8c4c955b151c8484aa9885e0a0a54ed08d05c92a2e01f928094fb0c5c10e8ae88f4b1e943dc4a4b8dfa0f2a524c39d24f528662ba85810c6d257e120808923e50b46309834505a1244e27d8490901f165440749059a9648b244fc57f0b0e0b8c085400980122c7244ec26f1ab9225e0c38282911f18247c748819d8a129c6dd480f806609b456f47b38c8a0ca23d4c59522762f8a04fc09f0e7d1d8e1de83b711951d2601f90c102e63dc230bd09317d518060ee807b0e0117fe06185388acb151c2a484228ac7015c3ce455f8abe33246218ca3093a196c659455f897612945ca8c47194514e68538fc48a5f3c142528f00899f133c6d784a51b55133e25d84a71d3912e62cd840b225912ce8a581ec891b463c3b1448b9ff602fc8d744758a4a071485e44578a3619c2228c7b30f5111361de86010dbd01d622f923b00e9108e2d883f487e714ac55e415382a6122a03ac53b0a8201d455483f3084510960078ff4884701d426791a5113d108608283f1839a04ca0cad0b30d2901d60ca86cb0d8e1b0c03a85391ed106561f880750c561af429e8539033a066435c853f0a76108c5628891111e10844af8a7301e211341b48731159a19dc93a86330c6a1a9c2288a19224e109456b819488a319dc93a86330c6a1a9c1e88a19035e10940cac1950dbd1136211853f07e214ec210895f14e603c429e8ac500ea14e42268ad916e2449c22b902908a2037408e8f3312262be40628b2e88af14f429d853f158a29f479e8c0f05922a2c0aac1550d060d8a228c6452052040c30e915302aa1f8c7d08451037911361bd9033153910861f884230a7614fc29c80750a7a2b14448888f039a108422686370c3214ec29f842307e214f48388ac488a7167431b4421829619dc93a863520a63d142978425224e06540c7818d0dbe3f7492a43f1884214f429d83f1156210841f8853d0a7624542388f67159d0fc61f881a508be13b42b2442187e206e429c84210366117c20e84ef0c861b7c26d84fb086110861f881b30daa114c27784dc87e30fc41f9c65b00e90fc603a83f307e21b54210844f8c363f92210c6d51c2201d4227859d20e50fc61f980750a72117c3a4845b08420fc4227859d07aa115a227c53d0a76117c905889687e7117c1f984b2884330dc30d8617036a136a1f9c44d00ea117c210861b0daa38442fd85ff07e61632226c59d00e9108636a848d09b6113425c43f38bee14ec2b1880e80eb117c21083f300ea41141f980750a52117c21083f300ea1b0c23a855f0342113c287448b829e009a227c4af094a12d464e84f9196101d621085410a7601d4554844f113d0436245810c889f16c4227410d8c8e0432227c53b0a8201d4554853f15721084227858f8c860432285c4a51939113e24284070812163a03ac3f3084201d429c853b08be113c1eb850b091622744409073149613541f885570b1a109422c8749149206e436f89050dea0ab45594a4ba0e6115422d8425036649bc2c6489d8842227444fc40707fe318a44ec4070a160fc422784d507e60f5c21080750a722b742048b070cfe170c445c6f50dbe49242ab467f8bee47aa285c3f3084214fc29d8aaf083a142c2d8910f099d142e29f853b08be2baa227c3f3083a113a267c40708122c1a227c53f0a76113c1f9847516b618bc53944b9835606cc8c68510889f)))) (q (q (ReplayFast.packedGroup 6 0x17ac23580b30a82149c0b487e7032a1cac2ee875f0f2e1cd4316907920a2462c2d385ce8dd321dc40287fd10de11ac43a81c91086205444c86e910f241f43ecc7b90e5a14941ea83d7109610ca374c8770dd21ff4437846b07aa10c421985130a56024c43981410fb203c443048998ffa120a435cb4710e5212e049816910ce1f8c439885b0712410a423c38910c1210e0e48877057221143fe886f08d60f5405688430a2610d2421c0ad0dd20f542a887b90f8e10d429a852d10b621e4439866d0c5e3f9c1b4837504fe08c4433482783aa4932410c1c11033074440a47fd8c061ff2406c8670cda1f8c439469787c21a5c27386b68ffb0f4c1ea80bf08b91fc63f882bb05461ff23f8c7f50552209a12acbe10fe2422c1b6880d04aa210c423884907ae354440c86651042402a40cc3d31031212600f801700e5211e1eb881c9087162c2bd863690430f4c1eb84a51e06100c0928d48903b3c842528f2c9033100c78447f987ae1d9a1b6c3d709d213943b3889084ab0f54218845f0dde1ab433c80230b12203484a836d09d2206412386af178640b432d8eeb1c2239243fc825504d639f23fcc8490ff2210c42381c916210db643a836d103302b4923436d90d6162c2bd85890b060f5c425836d1dca2b7424e84a71dd604946e6480d9786162c2bd85890b060f5440688990a36228421a80ad1022212c7eb82b510e920365e183d50a42145444d8435015a203442482b51fae21ca3f8cbe107aa0f5c40f87f10a4214544108b4710391fc65f0881f0fe211bc27483d307aa2ffc78a8efb17ee206422ac5f708a92ffe5f0881f0fe20724274846f0a9a1ef43938025002e0f4c1eb8bff1e06129c07c8dd697ff11fc40c80b3103e11bc0e483d5080645440654bf787c213bc40d4be18df641925e1c14b21712b761e98ed5080634c214fc805108a0a7c429488b88fe1152358c0bf0d610f4666f87eb01ca0f421e5c33d0795068e19e86450652068c7d843278c8a0c9c2d9810a9063188c24845b9867e4282087d13f11160ef45e1883117c216e437a86df021e2ffa2dcc5b915ba45bc7a190b68b4b073486d410f9e862b7441885a50bae043a5cfc8d50576283a087c8310b4a2fdc1de913f021d16963f6848b0529043e2458f43021e2e7c123835906ba169252ec38303d525360f5894d14b90a760e6829c97c3222c5e18be117ed30167618e4105f63b825ffd0b723492fde85590b7185d2f864188be1017e46925f0cf6320ba2e547a14bc3911616c48d2910f216e02fc3019025230641745ca4b9f802249021a3c66f068d2e563b387eb20512e2e6e78e2b061a3bca5b8cb7106120b325b8cb711b220bcc6c04b7185e20c2c7094b5b8dbe140c5af47a18f4211e25aac231074e0a0a445cb5b1116300c153488b96aa16c4887883100b201cc009913f07a62b542e087670dea222c5af4b5596b601640398041007e0c5c10d8215175a2d5409784b101392d6e60189950dea20c45ad860e96bf187c24b4b5b88fe46925a0c9bd0552262a57cd11d08692bae4c982a913892b7e1ca903495bb16e4327910e95b73dc40c64ad99e3212ec6ef4ad79bc6129c7894ad58b72190c8874ab38bae0d5412448318bee44aa3f9c8310fe60aa44124aa5810647724b4c99d116a0aa44c148cd93fa233415d896c91db25a45308ab311d92a466f78d8d05ee36b24b4c96911d20afc4ce4969857a0b0445a491d923a0aec552494ba3fa25a44a58383152125a61b789689597276c23489ea8f2745143c987d2958f390c2538d8c8c6718cc31a858c95670aec4d44aaf839a051c09a4a51a14612c42578dd0948b0ef405b808f037928ee1c48a84946f1b3c14947458de61d124a3c9471bda12bc6fa4947896212ec7974241848a09042eb8362927b00d41ee48fd84ca3e22473cf7d0bc5203e32184da84a3094401a91608b53161c2d442a7854e203c15282a311f9203e47382bb14891e363c68e5a8ed30a0c042827a845f0d14528822e856739a48b182b320d91d9e082864309de136a394cf9522c51c8685590d48dff040c6b1468b8c9e46ca344c4f901d116a611a87da86370dd41648fa721ca0c6a2d2c1bd02520ca22b9c441235d10662e0925e875b08447f9805b05290e3622083f885a30bdc184830d1b490b3616682f5060e3a3a166cdd105de36ba165c64524b905a609f837702d1096637c90328457487c7bd42298aee161c31b41ff83fe232416089c883ff0af415f88fe83d724f44a6921b128d027665a83b9077607fc65d809d218a307a04ec1ff197607ac04e8bc30b42080602281f6813b08a47aa8737013a2ffc2c9803b04ae08040f8422983d602745ff81ff197608a45e185a1155e173418b8259068a0a1c115422983d6024c04e8bff0b2607a401d8257040608040f8873d0ece08a40ac8183030a31346578345071908a604e8bff04ae164c01d820103e21cec7be81eb012607a410181ff197627e412b8687075a31341a2869304523f846578c9b0cbe31ca100c1ff197606d40dc81a7035e0ba432e8c3483d702745ff85cd0b260c5c5a0803504b601ec0f58bc3059605645f5871d0e463d5439f86ff233a08040f842cb813a2ffc5a081eb17860b44626807b04b600d42e68593062e0ee41db85a51eaa1bfc8ce820108324132100c1db059a0b2c2b982010e01) (q (ReplayFast.packedGroup 6 0x19e41cb90168f973c3c3478ed88f7b1e2422884568f13121c8d546e99af212946be436d900e11a4239887b0b9e221214fc5f12195065627086e90f7a13840ca829f0f120db23dec4e306d91e2627288828e6b07340c58733835604d2393c3e120c10db61b6889124761204449880b05820ab439a436d89d221f20cac7270e6606541b6881a8ea31274774436d8a660db20cac733032a1d442c5857b07ae1f2c3de8789095e127431b8ee88f97138c29a881e8f7b138c450478984b200341be84e310bd1d4629984e5102d1cd60b188568e671c9c0ca87350f1205643a88733070614c444a47898e6a06543c48259001a0e0c2728531110d1e260ca81590ea3009400b83d70ea11cd60ac8727032a009400b83d706da1cd43a8c4b1093a03e46e4473589c60964006837b10bd0db61b6887c8e670964006472789c21ba2389c163109d1c4620087cc8dd30f4c1eb8254832b009400b83d7032a43cc2d341958b1615ec0ca46e383621b7a337c21f043637ea31cc14906bd122629f853d091117b603981648a5f29744a644639806003221ec84902c910c674282f71d9910460168595227607b20b2c165100e20d41f2c2bb054a058c42a43b5818601f42c98538840f0da41e083c9001905960b28206876320ec1f0883685a315ec2c185c2840f0f4c1eb82070cba0b44201852e85a30f5c6a384a51a9d081e1e991b10b36081c1ea82d10806088477b8eb510560c0418182e905f637547828e931da6455c1a68343076239c2168c3d32362166c10383d51a7a348c10f82d106020c0c17482fb19d6353c6888d2f22ae0d341a18d0d076309347e981ec85a30f4c8d8821f10550a7e37b9066840f00bc01d8cfa832b1a9c31b41658af6005c0fb413f8b263f1207ed1c3042a470207dc59b03d903be36686c30ccd033e2d5820681972ef43899162816337bc2538f24801b058c79d816310a62014058813f10f20ed41e983d507ae1bbc16881950a2614d42958531102a21cc43a81c1028214f42f6800d086611fc437886d08c61edc3cb8711087e03ec1f088710a8e137c36686d501f90036402813f10f2005c01181950a6a181c049842f015e1ba4125886f10da04fc43c853110ea17b429588730a7a14d440a81410382144c168816310a602c41da87ef07a6118c3db87b90f7a1e5c388872d0e4e10fc21e816501960f9420880cf01de019400687332399065609f887905a2058c429880501620ed41e983d507ae0ec49238195086221cc049887508be11fc29e81c90a2a21bc436829f09d220542a6814122fe1edc1b487970e22425421f80fb07c23fa214fc163053d169e270911a827f18e409f85a68b9f11fc374413f8cde21d409f88150a26145c2e746398cde21d440285ed88be11cc23488770dd221ba2d3c13f102a058c14f866f10ea1b9440281c90aa21edc371866f10ea20140e4816310a61b9429d85ed076a0f541eb82d108661cd423f863910de21b43a890cb0b4d0a7e056829e8ea313842718e1110e11ba61e983d508a919be09f88188bdb0f541eb866f10190b460b1885307a60f542f485ed0be221dc445886e827f0b4443a81c50dca0f541eb86e90fc6219c09f83770cde05a442d46e985a221d41eb88730b4e153e29281c50dca138c81e909f0a9d0b4616886e390ee20140b18f3485a3120491d42cd85a20b32370c3d307ae14ec29f8541111a222427682548cdb20bc3f1883c8c5b0f541eb88690fc621fa2f5c45f0e9517761c9825882c7300c0b145899fb2120a1d8c3d507ae2d1a161c1a52075095608284d881fb49cc321886310e2138c07e8f850a99058e0b18607100a1ff443780b3050a0f5415c8875039211a41d88435012621b412a8845015a205416188790dca14942ee42c389d20f541eb86870586146443542c388d20724059854d0f7a1c9c06580670bd60b0c2f187510f9509560b182b910ea0f541d888050ffa21bc43684e9086a024c011801707ae092c0578159178621cc316887904aa14540c185891be2129c7934589849611a40e480b30af6008c2c480170a9a1ef439380cb04ca0984129806515ba0e647a782471c0918b65e1887301261ff44378469039202cc37285170bbb17747a545eb87a6100c78345cf978621ca1d8c7fd10de20140b182b910ea11a40e483b10a6a14b443c887321d21eec3c485eb0b9e21b22f5c80510da177603388328763144c3fe886f100a058c15c887508d2072440a83b10e96427437088790fb215421d8c513100a10bc1d880c302c60ae443a886d100a07243fe886f08d2118c3dd878910ea21b43fe886f100a11a42e7c4e90ffa21bc1eb90410b4f1d9c43844638a2613a42a643b190da1ff4437880502c60ae443a8469039202cc00f801707a620cc039806719ae032c39384010f7a153215cc6fb20d10656240924282c72014374882110ee0f540b184350a5214cc2988873102a21e40a0866d108e1b8c430816981e218bc39841638dd220144108877057221143fe886f0166024c056816910f243ac433881510da1ff44378877027e0ec42a083d307ae216c1b980f102c61cac3cb871108c603ec43884eb09b105a643b88050572211405688150dd2024c41087fd10de0a141ea83d70dc605a443387e310e6216c0a0851f0cda0e24317819482d3205443b880506ee04fc33783b10dc6) (ReplayFast.packedGroup 6 0x21862a1854514522b441c38a7490bf150c2a4851b1586488448d485d90ae216442d85430a8a152428d890290b7150c2a38545159a121c56848598a2a15142a4885908d2459242cc521122d215e28986d10d921ab242acbc722b62d62429cb6d0cca2e3a428c01900e5213e61282f9199d212e656830d178121264248ba116b20bdc5b3484998ee30a417a8bd6908f0cfc16585b320b2083c09b8f390fd1211631785270d29210e1b88fac90830aa415d8992907f3fec55347f398060db414287f2907b0c346d148038cee472238fc6430ccd147e28f871e8fe720f43f982a3100520f61b68285054a1fca41dc1af034e494a41cc7f1026520de53284e314d101860309192828315242a2854313aa27744ef814120422732386c0910bb20912246c1cd201e062a187c30f03a2277a187c9a31fae270441c81cd061e0cbc19889b102060b2c8149157212e16cc319823d20b22f72187c1cd224e3d144ee89a31fae270431580eb0a6a1c343b68759061e0de41b58979219226da187c30f058e38d481489b7091a26c241ac185050512362468fa6906738b417c8e0a8ee702f4013470d8ee60de41b58979136e1c344c782a911810ad615a88bc8e3f05047fb871f038511ae7fd8459235d0ade23582b6905f0984907409f84be030c016809f246d20b66a684091e2d20ae2e080250aae055a412c59500d120862d981e30b3a195c7b48c37103f175c2c645b58b66170a1eac5b524390ec61ea83b0801b00345574633801a18ca40dc00d2175106600684188b5300342d44819801a2a2a2abc00d0aad16be00685ae82a700340a94817801a492a40ac00d2131204e006923c9023003492f4147801a051a406c00d20c5202e006927090130034795432d801a0cb2403c00d1a6d200600690748fff00347d447fd801a3faa16bc00d05ad1fee00690a48faf00343eb47f9801a407a3edc00d0fb51fde0068fd08feb00347d94107801a041a3f8c00d1e8d009e00680268b1b00342c643438706070c83b83428fcf00341de890b1f7643423dec68d0bc51e66145827d05351e26385917a8f0f164c7e4446388c610ca371c1af0dc514be1df852e8eb70e5c83f473986d22dc2086c58102191c4e01d87388afb02142be45ed89ce17b207dc03b01f50f2e37c83ca8dc3188c48946bfa29229f2359c6fd0e95123e27890ec829f053c24743c5810a0f1203ac07517011a6e03a8b008d3301d4649467180ea306a336c075186118f603a8bfa8c5b01d45dd45fd80ea2ce22f8c075192917ae03a8c6e8b9f01d464445a780ea325a2c5c07518b9161603a8c8e8b070034142836d205d15f690191e28af7092c8c0429f89ce0a7a28ec36b243513268188fc288c710dc296842688a301d4622443f806a2faa21ed22f0fee0db21f2c10524a10db61b681e303ca1fb42be85850b850f5e7078e1905d636221eac4510ce10f4e31e87bc87874384715436d980621443fd82bb10490d262fe829886871a6c359869885a3132c855419586c60d7c2eb916882cb3e541ee40b19bca169c0584163958202ce2058407080234d2012c00d0cfa1a0493840238a3a149c2918ad0803f0ddc5314017854e2652006c463002e003416087fe802f065421e801f002e13c4006846d0049005e00b801f032a10f4011834301660494097865b204e43c2012c4711021008e33284030785007e3fc801f0046162c01283d707aa1f8c17184f30a260034059819510fa18b4294888306da23643dd875b23ea40a44324023832a10f427888830ff2005c0ca843d10fa21fc243836d01660f5c3328ebc803f490c00bc195087a13c4006860709061ff442c8462801b003416884c91002118c21f8809100e005c00f80730686117c0ca83d70ece202c31e8786801b0d24168800d054a0aec389400d86920f9400b801f00e600340ca85ea801b132400b801f00e60d0c0ca816506920b442c18211016615ec01183d307aa2bd46808af71a3a07f432d85c30c163ae47af8d270b2e0ac415d879302c600346848ab314950d0e0ca816501660f4c33283431a350d26168882d0fea20d41eb87670692300c41d883f001a1a5c21f883689930b440ca83d700ca05943b384f109922104416883b0b9e20fa2f6c5f10f31173e41a87f50d2e173c41b44c9803e0b442c182110bda13241f288068bdb065403285eb8cca0592264c21d01660f4c2018e56887f1ff43f843c584ea433a1e1c0b307a61024758434387fe347a168c195003e005c16885ed0c8a0cfc81482cb08c60f4c1eb8a53016606542c5802509e240ac2fc83c311060b8c42e83430fc21f9c4438c3317090f0e1e1833f01660f5c32d890487870cfc09283c307a602cc32d84a51d710f0e05983d307ae3acc2018d20876318f43c44349832a007c00b8814840f10bc0c5419b83aa14c492640b388c602cc3fa85eb057a204a059c195002e007c406807302ca1fc43fe86e1078a0f0c197820707aa0f5c15d88370ece13c423280b3076220ec41f86b70d2e154c41687b70c8a1e5c21f86bf0d761324262819b090e0d2433645eb8dea065400b801f101a01cc0b287f10ffa0f141e183d70fea20243b384f1044a202c40883e10bd6103240ac07309e20592406c835101a058c81582cb10ca0ccc42e480d866e2172402c64506551fbe1c891848fcf21f4243862c8fb3))) (q (q (ReplayFast.packedGroup 6 0xcae1738fb90da206c419583fd06ca409c2cf81f503ee21bc125800f002601144348cdf18da2e846568b53180e2c5402780d302b612a6300871d087d0ff67e0822705ce3ee4813859f03ea07dc437824b001e21a41d9917d16a62c54667830f07690ece32e814086570b9c0a0865d18b50b9e7dc85470a8a0cac1d982e686570b1c608830b16cd0b9e173830b0952312a173cfb9094a2e220a0c14105ce30fc2a28547058e302c1d984a518650bbe010824685cf06dc0d491050b3a05041638c0b0c3a079c011855f0da206dc0d886d722ba3cf48ab83fd06550b1e0a081b703520b1c17982f105de0b9c32e8baf204e04e416382f105de0bcc32d82e790c22e82163c2c7028206dc0d482e701d60be428a8c2d22f2316c87b90f88a2b0b9c17c8141037606dc0d481b10a2a30fc6218c330cb6128461a45ffa4c2003c0fb451585ce0be407582c70a2a409c2cf81f524ca3f740fb824b001e21a442485ff16a521260db81a921f117fe075886f109e301c58a830f0b2601ec2ff451581d60b1c42442e7858e050428a885d16da0b9c424c65d10910b9e36d81bb204e167c0fa926515ce3f74173829516c22c6c143821d018622ca42ec0230abe457442e88611f72211c7dc8c4710cb127c5e048619f722f5a42ec2f70046157c8ae8141187e0b1c091885d0046157c8ae8127197e333c1308855844212e2423c14110a914565b988470a2a3ee45d948478282197461641418282167c7e5832f036e21ac0a0430f962a100c63642e78b3e1b6c0dd8b5d16e616cc13881f7052a003c107414182820b9c32d830f10c10b9e0a0859d065e008c2af86d1036e06c436b82e722ba4794194832b0c3a455c1fec5b30b1a0d9432d823d108d0c3e2708141065e06dc0d4859d026a050419780230abe1b440db81b10dae0b9c8ae91e506520cac30e91570b661634423823d06c9050643f8141065e1b5c36481250ccd050643f8141061e21ea1cdc32f07350c3e1818223162905060a0887f188e21e40a0887f061e0374011855f10fa0cbc18182fb22b2316c0c383fd036e06a443943fd8046157c0928bd9162a333c5a9826d0806483a187c86510ce30a20a0c65b065e06dc0d4916d10fa0cbc36b81b7110a0cac2d991e50b3a0ca430e858d0046157c62186d10a8e06c40a08bc717822d645db915d01ba455c25f8bb317b20d945e88b21047209bc4bc41418a8e152419786d7036e221419583fd0652187417d84530046157c62185470d4e21b46288c41189612fc18781411255221619781b703520b9c09a487d865e008c2af887d10da21fc353888506020ba44418b66910b0cbc43e886d0046157c43f86a716b20bac5d588838c3a114a43fc87f17ae0c145ac487f86020c0c5d0487d865e1b5c0db81fb0656076c011855f0a86151417388650aca21f418182fb185231b462d80dd218616ac2cd818705c20d3429b8ccf0c22301c34385cd04ae3e3243ec2e710f7311c43ccbc110ef12945eb4875807e03e2439c0f9007e04e2173c32f0046157c79e915d22ce2eac1738bb2826303ac09848718442483a437c039005e2b9a436c86d10de2db417d8b7290df0c041838c2c90db2ebc5ac82fd176521ae0d490fe90d3151c2a483f690cf0c0c5d5486585da0ba45eb441184c2088420848638802100c5844861978e0c045c7485f86820e9a28ac51518b60bbc614485d962a0bdc57944998932109a28bc5171259216e8ab818c90b32c245778b05097e3de242bcbe716120864907451585ee0c2460844f59406281428b8a06895b15142a388490766212c5c4449b8a8e151461283b3194d0f3e1438792873706dc0d4813883f3098465c4191847a0e8a011c4a30046310c25b84ab17120e6c64f40238046144c36886c90d51008e0c885430a8a008c0fc85150a36259a0fcc5450a86008c4b1852112c1064625b81910a8e15142518b89237207e21cfc5470a8a03340698493195907e625a8ba0832307e40c8818304963f1c289843521ba356a1cdcc470cb612d465641f987360f3c28d81f90a261b443648543035206c40c680ad145a13d43548c43096e2e221cdc1f90322150c623839b07420e7c27a8a05142e126c619833712f9126e32e8665195a12b464f439b988e06441e7851b03f2150c516885b14f20e6c24d8c3310ae049c64f4857895a215a24dc54315460cdc4f643cf83f206442898543035206c42a28a29015a43241cd83a1031a29d454f83cf066e27921e7c5450a8629d4568862f188e0f3c24d8c3310af197465643cf837606dc0d481b1079e30d432d8c3e879f15142a18a75151a0cfc09390c314fe0b2461041f9832215142908515079e215c0fc885914560e6c550485987420e7c50a48578a8e151456483a114490f3e53b83a1140507e6271851503220da40fc83a10a8a152451083cf23ae28721e7c545066e25ea0fcc4e30a2a14840c883690a8a2164842833713d1064628981a9036215140c880ad10ae07e41e785210a2a28aa1e7c1b10a2606a40c7885703f2217429085150d9206a42a28a7706f20f3c550485d988e128c62541f9894607e227ac5430a8e15145138487145107e642e88570a2606a40d8818f188e064405685431896322c430842b09ea1a4c516826b096a2f040fc8cac90bb215c28981a90362063c6238191015a216442e8c4b10be) (ReplayFast.packedGroup 6 0x423a02ac02300a90a3e011828e84a3008c3ef41f9804619d20efc023200506f60118fce8377008c3fb41b780463da20d8c0231f4906a60118f5e8263008c7ae40d980463d6a069c02301b1034601186de819b008c0de40879022199a011c0d1004612a45ac849b036d008e2a4813101a2021c8d280cd006a034c2cd802316f20ffc25083dc8047008c2af8c470b36021c01a80d3093606c41ee877d0e82293c7c8826903524574628849d189506c62a48131234a03341ff840718c906a624d8c471e45021e0688131010e2c6c62981251689021e06880cd0262034c2a48479234a021c5bf8b7907fe10ec0d48e690566458a0d4c47901a22dfc066813116b2467c7e081b104962e6c5b081a90b2618241e740878262049404384a9036d021e09881250246008c2af85450a86061429b8687188e15248d280cd01a6021c203849d1cd2087c61940878076033465c808718ca07e41ff8f82836f03442d0849d178d06c6098849f0db606ec7e08294835312a45d240d1894e12ec068865b096206c2068c1df007206a40db8fd50eea12ec6438cad01a20caa0efc039035203340db8fd50efa1c9425d840f08f2077c8be825116a5077e23c90dd007206a406681b71faa1df43928c4317fa094459f41b789760b1c66740d181a2033425d854902624694636843b0352034c3bf87551eae45040db8bef03be0b4a163cc43194d06de2b7856d036d077e1899024836f105c00383ea836332fc6218c9e8353033409885470a920ffc2038c2f18ca196c25d8c6c819b03340d88b830352196c25d8c988363126c0d440cd835204c4097849b0cb6121c36885490a8e30bc20283db019a31b425d8b78819b04c40db85470dae15142a480cd187e40545a98ba1073e3314802849318520ca42c3802103be40942138bef190e16ac028821b062a01f438240cd8262034c0db85470dae15142a484bb094a214c58d8b890c023314802849303be0ca42c380cd004240942138b5d16fe014418a807d0f1106a620281a9106e32fa0d4c405036206ec0db81a909222e3c2568c3520722f1c10f86c90352008c2af840509222e3c8ae84870a92151c0988c2f18ca12b41e681b1037606dc61a8c511886327c16383e107822702256c1230261124620284908953409c09844919886129c64f4487880a04c406980230a8606a40d88487065e04bc091834110a632445348a5f0da23eb45a2836902b6062c4a0448782621b2436b84870cce049424884a7094a2e82248c1310dae1b242438667024a15242a38c2f080a034c0db85450952331424984910652033401086110b0e409421385651742214c5bc8b830c022d745bf86d103be0c540288b1b22f600d425645658a92151c0988c2f01a600e425d8c6d193230fc6148bef190e1b440ef831500a22d4c16984ad80fa1c2a254ccad09762e22243c4051886034c2a385450cb6327c532848714cd10162548401080912a60988549234a12b424e879e893f015c82b449b824a04c21d9cf971f1d0e6e23989d8861f16042bc85c2858f151c2a2854913ae121c4ea41318262196c1cd413182620ecc62384a8826304c424d82c7065e40342b28c47061e100c8b54131858e04c4111849e89370b1c098822301a6196c24d8e6887670b1c197900c87370e6c1634131858e0cbc0db81a902720b1c19781b7035204c41d985a10cb621da3cfcc4318c11dde4fe8fad140912863be874104be293a163c2c70cca1282368c023085e157a23cc023085a157a159c77d0eee1d043cf8a4f05660ac423c42c7858e1b4241bc4a50976327c6238b8e8da30ecc5e38b090936088424fc0d31cd10b1e25082c7093e197458a449f836e06a40998c47093e2c12300c5470a8a32022d0cbc1188e2d62256c4b1095e2e8424e8c4719590b1e163840581a6150c2a38836858f101416344a1836e06a409881bb036e06a40d884a1186a2db46238c330cb6129461f43b39f720ecc80644a9962a129458244a1836e06a427081388937159443182c718c90ece7dc81b70352199409942e7933e050652f82bb11d5034e06990270282034c7dc917481a7034c0a0c66502810b1e2b2840b15f9034e06980230abe06dc0d484a10266061c25483b309360b1c06e80f9001e12bc4348c6c858f12a417382c68937128425482e709360b9c1d9886517ad126e24d82c787660b1c614849f1839126e06980230abe06dc0d48133030e050406e8bd901f2003c5c883b3058e12b424e849a895b1684256849d167d16862578bee895b218c8b183b50eea08643bf8858895312840698141058e008c2af8c21178e12a45c7818701ba2f6407c8cb9168a003c13688691722319443188568943050425084ad02462e3a256c4a107661684256849f174116860918140894312a41d982e70942212a254c3b3197e0c345e343b584da483a069c3b301a60ed42548bd718b60c1c2d0849d197d16865d08127028112a6069814109522ecc1868b73095e049c628451580ae2e42037c02d009a086403744a981a60c2418584af108d0ff6026821d00dd0ed606982e7178232b41848c4a85cf12146218c470959034e16382e701a6310c195ccc51851034e17382c7065630a460e8c1121ee16845798fb9058e2d9c01580d303ea07dc125800f008a21a45938c1502b6100c02784a917e6437460c83b51849)) (q (ReplayFast.packedGroup 6 0x2a443f3896b1c9919d682f83670d021632326c1d307d5192627c8f9a8b133e6c29584368af7129c25d8d7a81c7038c7fc45479ab212946ab43538d4a03420bac35302ea0ea21fcc4b709763b3a1e5c3d507f10f0e32686490b190b46142836d077a08ec1a987f101990ac62ea80d0855f07342a342659202369a037c06f04c7092c0fa4253a3f20a5a127c88d08120ffc695424d9a32100c752415f8e1a10ca065c11502420332057c6ed0d5501be21e824b049e01bc12683c3010a032c0af80af04ca098c1298cf484c7093c03780cb02be0abc0578265216e102c20187471c42498c2d883f509d6120a057c24f02be092c12680cb07860214037843d015e33f4129c26304a646a2057c24b049e01bc12683c3010a032c0af82af216e102c20187471c66498c2d88ff5090647e48de800f20de156c19580ae855f092c065824f02be42dc2c48f63034a422415a4263835a222c868415f849609341e1808500de093c1de843d05120a2c131867502be0abc4598cf50816100c3a38e2105a2129c71242af82be092c12783bd049a0f0c14482630cea0a2c042806f087a09944598cfd0816100c3a38e3305a2129c722415f849609341e180850af616cc0af908b015e003c1e5821082bf01bc0af824b087a093c12683c3010a0a2414588b319ea15ec0658e2b0b260ef41318675055e00e423f83dd235e1df4710871b22ed057e125824f077a09341e1828904c619d4065806f04ca15ec15a908b085e393c0af8929056222b22b2c211102a041c06640cb849a0f0c042824f077a092c45080cb007a159485b90d103a224047b181ad034a105a359c01b102d159612680cb007a0f0c042824f087a092c144828b0ac9032e450824f019622fc359889b056922fe12790b712023f643ea48a180de388c1328e3e81970f0c037824f0516228430786b30dde226c15780cb19ea22fc71140cb84ca33f471f80c90195226e037889a91b3164c3d08fc4914301bc2bd889b9136099467a84091c45226e67e84091c7d224e904846111ed1d1e0378e4b04ca389a1e1c06f11260f0a33ac06f1b1e09946c24263810a2284857425d90da3622126c06f04c5032e484838111e901be130825d049a39bc12f8d75049e092c03780cb216e19d469984030812102c76b8edf1dda16c41fc9263237a47e4007906f09063d842ad832a8ceb469476b83ff08023b7c776842f024a3bc425b8dce819702141de843d05120a2c4598d330b660214201840b1dae3bb416891bd1dce09442538dce80df098412e824d1cde097c6ba824f050a092c33a90b71cbe085444d80cb1a6616249318ed7177a1d1c38c806e91373b7c72f8215216e0a142cd80cb1a6601340648716819746940658ed68ceb02141de843d05120a2c45990e31cd2021444d88a10b4219d245fc0c91179222e217888a8b1316248aa48b3807a159602b90d1039a159233ac6751b9d2286042825102f2017c169489b815e42bc0098dcf17160c0417a8ead162e3a3215ac2b5055f0abc15888f4913307343ab48959d5e0c346d842b5856a26f216dc2db0b1920de41b8ee0911b3b442018d2c911700f40d2858301ea063a442c8110375094e01e90d10fe212b2127c25304ca223444282630496093c703916923c62f344454253911a2214131824b1c56094c6ff916923c62ec44454893849e099470348918252045c066488d84be0984126825d110a092c7378c551aea478c8b4888b8bae06f2444c0131055221e1828e2c823304ac08c80cc910b092c4658a4b234521fe06e802690fb1bb443dc7f50d5121e62ab883290ef1fcc05787f11f0d21ce14982a090df1b1436a860e90db0c041828e408d231a4c3488f1e90d70a9415d8a3290d3239415188fa8f7b3e5c3de48678b2a16646fa486580660352431c6d90d96199a430c08f01160f6a42ec5f30c1d216670d82151cb5215e71d8f1905ee3a62429ce19042a3962427cc03002d212e46288bd09ce2302424c21b043e37e2423c8e111ea0a8c45e4837861a371a415c39f05c1007600d801d003216fc41548338baa109a234c8bd08d2272a410ca9311e90d761ae8248903f0a9415d8a408f131e244ff47ff8772009406847fb9006055a0a8c151004d1fde06886a907720e9a3f3ca91061a0bd474f47df8fbe0c041748da88fbf36dc17a8e828f3f0bd41808e848f1328142738a008e9322fc232846f13b11c2e2048221105d01c611280708e0b00a45f446f1834a41aa36fc3bb02060332166c2cd10663612086c3f5021a3e6a36dd01108651b5e26a84fb09fa03440118d5e8ac31bc429885608da3160c14c46c980be016c066467589763bca30fc3eb02de0332308c64309de199a300c601094612d46f446019bce37ca2d2c08d0199073e0e781490722062a030c3b7034610141cf881e8047008c03045a1804620821eac02307a915b60118d148acb008c3f3455f804629122a4c0231549151e0118ada8a8b008c5ad454380462d7a256c0230b490036011800c8237008c08d44a98046257a250c02315391136011844c8937008c3a44491804649a2243c0232321051e01181468107008c04144798046187a21dc023186d105e011903e880b008c93943eb804643021edc0231ee10f3e011890e873f008c846432b8046436a169c0230ffd038e01180e2858f008c3fd42b38046) (ReplayFast.packedGroup 6 0x255e017803919c1227625784b11b8109ae2e985d7036d09a6135895704d23872135c95704d62272556c3091d4d10c604e80ef125610c2553cec305ee3862552c6c920ad227e82b801b113d2a8e32b8651037610ec22944d98c321a7422944319d9a10c4202830d073e0b8406e8dba89af3db47a184d709b216ec6b14aa18816100468d4a9f843e33ea54ec59d0b69225644a8e148dfb1bf48c240e181c20b8a4abcd6b1c2a09b4756494f92ae2a641c4894e89ff10dc21984ff1065255e1be837b12ad2a1e52b8a8714d920de18492168e7320dc711457f8976390224ac4950c010d262bf900706910b3639c82cc8b1316242194511830205dc066415382a61442510c02701c3038451047e7a27a3d8c46546018c021f9a388c7110d0124b65aa827c81cb254430e80e501c224b416f4a9380de087c9074a9184fa0a0c1cb911c951b1c341c7911c856317441584a8b9066465c2024a7f89f2124a40ac2f30612383a1c5c40510290dfe1c5837f14c529f60dd83a694ef28ac1714491a092124253acff901611b6e2bf85770db52816349816124ad24e62bf85770b851926291852112ad119e2198649086d0e6e2518f24856f119c5658467056e0e6a2dec7fd052d13267fd85bd09911c3e3e9870f221904362c0810c8fff1bd43ff44bd8a4e12f2422c3891089051e0e6814686f30de449c417584ea05d240dd0f5103516a62bb85a88fb71fcc3ed42c580de0b124fbca0513ed214e50288528e270714798467b80de1c4a0a7c67b029d077e0fd81de8a7300bc29c4169871205a23c9c5930f251ea613687a894cf039c93c454b86ea152a183c1cd1fc50b6e18383091b8105360a682da8f9b12ac3e645db8fe6176a532c27508651f3625787cc93b312742588db88db7161c36d485990b2276212ec25d21e1297677084bb1b8d29566db84bb1d85109e21384328df71bec9054847908e0a9415d8a3c90a300444284a539c5e38ea192c32923ca041a15ac2b503c60c92522c6f50c1600740684a3b84fa28ac1244a339a3e088470c4a2b84fa0d34141480da3ca203226dc47909b528a6442863310c5289e1cb824885b710f416d8364944b396c10e8d229443039406649f7862e087457a493f927e273c4fb89bc943b03548498f8e940f281c50e8e3b05d23a6250ec8b305d20ffc7494a07880e38bc17484011d21281610d831690a7214c18b4889911207da494c92913a60e0c4de410985ba042416f42139df2006410942db84720b6c1b1401f803e2952501c51d1475176e3fc85da9403023412449ff9282297c1c18a6c93fb14bc91a49dd87ca041427791a50271276675f8eb51c360ffc90749d78aae1fe4068464b8c9603424eac813037924d6503893513f924e649c91df143527364e58cf3043a37da356c6ef0d59272e10a8221043e3402429c215175921264248852936f09343478eb88cdf19bc42c49b19a46088470d49af8362202a49ac383126924e61be837b127126868998f8a91c31b3447049959db61004768434f8dbe0d3c80e49458c3a1fe241fc1fb041a077e18b81de8d1720fc345493f93a6273c292892887030de449f838112890026004820293270b846fe498f8a4614844994491892249bc2c649538bf23b1a4a6c8110ffd24b61dc80cc921710f431986aa91b313bc90045018812236223dc47b1279109e2138501086d1e863d08fd49167101c45943c3877616341e1839f021521de2eb80d084d309a46b8426b84d609b46b5486d933e26f419889ae8bdb268c4cc8983134e17b44d0464f939a138c4e7450782060eec3278a530922034407381ab09be141c24b438780323fd2121d26b04850e1620491ba86f30de41c2838712a51f561ff8e688b4b21bc194425d84ba21b41818de287530ea417683051b510ea66f182eb1d350ad61e1832884c7074c8d0406f80de300c3ea425f8366179c14b406f9806098c3f9806f0496232c1de85f90b7e1bd42e088771ab60ad412f8653035202dc1d490cf0dfe0a240e685a4856b170437a85bf0caa06ec3ff83a484bf098c125806f119621dc6ad82b50dea16fc2fc83bd12163d8c2d086670c221914927900704bd242e0d281b3017604e409a803f00e521de2fc83bd121645c443b8665125a263c4a6903a90ef17e44859171077a264c43b89632075264e0d281b301761e74099498f81761e74378487790ee00f409b40b7877a0a5c14981a9016e433a496c3bd125a0a4a26ac4d501a125ae37d81d523d1176e2ed858c92c70f140de43a98b7e1ffc0dd83a892bf165c2cd85931ca11f362588df284bf097c669416d8f9a100c0b6494d878a021491481a8925b0f140d4492b8daa1b1c33349138b6249ba487c3b901a21d1e0d8874692071b640da84dc91c3176c2d7482d905a102c2038d4286cf19f41b34261880e347a12fc40304be100c6b082611aed22fe69384031d6d22ce1ff8e3086ab175c1aa48ad86a210121aac3550485228623c8ff8825b04b4093818c9137008c1fd4267844a086c682425f84be099a1a9c6a106a50d463668351065122361de8293052a016c40a488b80b60842359c0190d650be670f8e0905f2360a40bc6ed08090db62fc828506da0ef437a881101a120560ef821086430c840684601896e18023f3c6010976406a3a3c67d0b191ace00786b28c972ab4325858c8d03))))) (q (q (q (ReplayFast.packedGroup 6 0x42c32987f304d2182c3ff80dd0cb613c427080b704c6092c37a82cb0ada02b43f987ff0c0e093479b85ee84d30374085865b09e2098c04186f50596183c7b2874b11b211a44368155a42625a206ec9d7159102de13180b71f8e1f9a05bc0dd04c6182c0af865b09e213bc37a82cb0fe62b240aa88130d5602dc46541558ca61fcc3ff84e10b8216fc0aa81a9037201bc1e98f410f110556270855700de0f4a06ec6f5129d020e0aa8fb902aa0374041828304fa09a407a80f7072a061c40d8af884d32b24041810b09de13c406e826305060da40aa865309c21bd43f4831904d2183c126845f1652251457a42698106042c27880dd04c60a0c2e085f70bf2182c3de8266849b17042df87f30ffe29f20aac0dd04c6042c27884ef0b7e196c2e080830dea403c37890fb02aa07347ff848d113603fc7b1824d04cd055687d86f101ba098c08584f109de196c2e086f502aa1bf47b18fa3001e004c1338319049b190448284790bee182c3de415581ba098c08584ef0b7e196c2e080830dea0b2c3f989a705063e8c0078013063224147c9849302aa147206ec10b0ca613c427085bf0cb6170404182cb0fe61d8c4c0908704c603743ff81a90376155c1d2826921a613d206ec60b21be2082041c9d7010602b4041810b0cb6194c2e085bf04c61bd43f986fd0086093413a8f331e9a036c06e8675100e0e9c3078813085e1fda126c10b0cb617042df84f109de098c37a87f3134e27347b383f508d224a412688bf1d72385c4db830913551bf6085865b09de098c37a82cb0de23d8c564896904ce24147c9816d1ece108a041c15f0ec6020c0e6893f01ea03dc0c181150c3e1bf42c188ca927f020c3f9893e81071d8c0af89810242020a49fc0a31ffd15ee45086008a8f15ec2a3492f8a4e24ba494c929127d298e0568a299f720a0a512c0c324b527fe061809a93f727ec18282ed1b4927ee4fd8dd08a3b27fc543852f117e26dc542851d14c527fe6d884bb1d5d27ee1758e8e934f1fd4355498184c61f9e37887e692f711fc211497987fe102467b40a38152028c3f84083822a020c857497181ba121a4b7cf751add253e14d860e90ef2a8443b8d2292270ffc67243d392de26044b8897b07a625e2320cff91209081e103818e89230d6424845db8c82176a3dec6070f7a11a45ba48298dea1fcc3ff84868bdf26ac4cd89a7105217bc49147bd80de27343de90131f9609c42c98d6d129e255c4d0891293ef08944fb4945818625124fbc21b19ba12ec683477787fe34e227ac9fb09ea1dda4d7c5cd03e125ae67584bb1a9d253e66a821d1ac9251645d90851189244e684821d1ca521de2018eb4909710ac75d4847929e27fa415c4291d9120864e68d6d11611d265d18877231114964108a9488d31d2423445179f020f7226dc2f30616368a196c5250a2d099e42389f6821725ac0854251922616342d784da83e3165489d81f08217057c09b8365226209442d985c1065a042c106860b2076203c4d742518fe616fc2e08251026e0cb41b28f6304c644c47ef82671f722b24436884b1056006c06e83fb2362058c4b4860b06060ba44a2482b9f7220ac1fd8adb001e073407c482b90da170437a87f32362058c4b4860b06060ba4415894595463a7a425c5bf0b820944218464f8c9e0c0c1768cf08c9f345c1748cfe89cb3bbc2528ee28863139432742678b7e1bd41b28f6304c604dc0af824b1f722b244258ecb04ce386c4b4860b145210c2425c1371f722b242df85c104a20d947b182631096193c2748aea86cf0d9c13a836284cf099c6918e5b009a2a7a133c26714491d964d389ab12461d944cd410b8b821fcc2df86f50e9e21bc3078ff30216251433349af8dea1fcc0778667080a10644d7820c945302742e086f50fe6181c21d8a2910152a7e76583859d7e03241c24a29813a194440782b11cda1e343c98eba93ef2d0445e49df843e089467c49d7808a3e8a4d7c2350759206e2fc881a8f7b349c10e8e5c8df716543de81ec83af483c70d41578036055a0afc6fb02be075c89e46fb82be120437d815e8d0b13640db464b917a26f416089d08923175c342444f820a192c24886d5089e48ca4bbcaa71d0511a623489ce82bf300c0af913c901f079455144e589d213944ef415f86ca057c81d91ee865b1fcc37a90290c8a199c8ab861d135d09463f986f5026e04147da8643101e18440d3861b13ae442a0afc7f30b821bd40af83bb059640a43228667128a16820afc137065a0d94128897702be11fc037878882bf1d3c0af49778fe61bd40828fb5101e18440d3826b0c36202a3c4c97d12de25e445889750d2e25da2edc6cd0c7e176a128c1e5008602145d187f104a10d960d28fcc865b460c09b8fc7159216cc37f8139039a06940f18c031fbe1bd42e087892076083481486450cce455c30e87ff004a0d9419683aa8f130a6c3c481371f8e2b242d986ff027207342e086f513ee078c60185a101de10145148ff28f1304dc7e38ac913ee2a7c037829b0dea078c7e385a101de1844333840508323fcc11e90d30f112b6e2d8889a959724ac2ce91ea94530e8c1d5823d1451181606883cf0c0917be2f78712953f26c454f8225136102f622d80bd20ad2b264e689cb19dd0eb62d983ac82af00640ab86c89583167c2da4aaf82163fca035c02f00d5) (q (ReplayFast.packedGroup 6 0x44641ec8603078a021413a898122e236ba4c0c06501d606a409b47af8ac6345a0cfce8f00e2384c2638d170442067c74f86651d0e3cdc1e483c11339131e8149024833f01bc03888551c2501e63d7819f00f2131a254c4a91d451c664328e968953030c0388e13044201bc01692370e7e1c643918bda80e301c40fa824b04ee09c47518d691cd6409c68b80290186448438e8f5501e6467472a82850bdd01c603889d71ad101c603890271a2d01ee0928e9e80e33a3c03d8e871d46030c11285930b3e247425480708bdf17bc82b44a98806170c2d88e9480f7409c68b807b0816199474f407b9f72409c68b8ea313023a3c8098d6903ea49941258e6b00f6030c254498193ae36bc8138d171d4635a4137815b0b263f143be872513fd25ee2c9840901b905fe01e91b510a205fc20b492392460e241c1899c9247248c1be89268ffb1bcc377913c8d931b24930438187ba3f141c044db89b647fc6e043a18ffa3be20c9c3a112f602b491f9039032525ee0568b3a92f3435c80b4969807a105a4a7d10b201219cc354494d8172032a475c033220223aa4a5d0cf0ba603424a4c03f026925167fc824c928304440a3493f8af215d459148a9896222a249bc0412481235603788d512ea0afc15d8a1f1496283a48fc1d509da1582452c91f114a0aec60189368c0b0ac430249358a6a0e8a497c06f241d24a62008a92924b182c0db491d86d20cbc1e08a4b11750e362d8838c92170a6c1e988ca86b31834305835891d700cc0f640d3822a03dc07a81cd03ca23ac00c8089028e034a479c6930bc923ae12382450b0612b2470c6e90d61064e29a819291bb004c00d8072912b014c0604321a16e180c19048818a6a1aba3efc5d7048912461cf849101a11b8e40188330d5103660b880d88c97192c8f6469d93b22202327c59520962f8a310c4530d3a06da254c5930a710f362d6827c86bb2a4421a408d811a1b8c2eb835c82a31e240a883cd0812193a1e6ceb905ee0ffc7404151a42625da069c11503ca034c065815109510d3e19d901d0fba1b14310834f07990dfe2018dd286f30de41bf43198632058a24ccd4519f20bdc68943d79c060a1c6fc437f86fe24d2073c7df07ad023e073808f0a0a1262435c86b11290e0601a8cd086ff0dfc1c048d980de27c245fd03b11160a4a459c53b0a7e150455c48af93be28ca408c98f125e27b2226c633102211320a6c021029a0922454c49d1b1521ae4358968912b22d447482a311b9222669880c31ae5221e7148e8b05d23aaa40ec2db22a63cda3d3c5c110391e264bc87a68e8b434c16d43678cfa0d9a2dec7f30b790e4e1c987448b531fcc2d445d38ba61e2243fc1e710fd15960f1856480c31be403048738daa238241bcaed111120860d78a44903b1bd44a6461f8086187a40ac8b314a5201e376890a8c9b0edc326480185b63cfc79b47e7853621ca3c4c28d23b50c2e3fe829485b70b6c3c4830b110e3612185c2ff05fa364216dc89505b6387c1858d828f7b1ef460282ff0606388a3decc05155a3862074c23101d11e2618082fb060637423b9cd29094a34823aec9fb1cfd1d4636a86d089ab488c45488f306de22ba0ffc1ff123a27ba22cd1af08b21352323c6471fc91cf60bd817100a91ce605c845a8bdb08cc2f646fd8936062a1ecd11920620f62374d24f017602fc1fb46758fb6417c2f643d987b246bc2ba91368c97087410a8cf88bdf003c7d145ed8b060a420b6c16d06e648622a3c3d91ff514be31789d28a3b12bc3a8435988f20d62239c64b08e6241c15e88f48a2f001c29c44f59aa2030c37444d5a1563db488c449386d62492246ca6d14be29a46c3894088e70afc15d8a9688db252c4fe81ff057e22a21ecd031235e1f6c506829087a7160c14a41eb91d6297c1608a6a803f007c0f5852f1405007e297801f03d50e6e45e89d108e6273a1b0c46f08da231a05cc0b90ee5042e085915302ab0554744435b82fa05cc0664359a01213ec26a826286733c5425a8f1885df430c79f862521b109a6066835b01c1098e23c8ffc849b098c25a84ab073503a661180e90499098e40e84af093a3ca2126c36106be188c8e8416d92ce0dd44a44155902a4812085c739106e39041858d8881bb145c2f040b79336248c1b7899c8107175c1ac82ef094101a613185c101061bd4165810b09de13c432d80dd049a01a47e58fa310da1bc487d80131ec602dc7c988a10bee182c23483a90bd902de2a38ce912d2030c45d8331116d01a612680dd0216196c32984f109de02dc131824b0b8216fc04182cb0fe60a0c13e81550c161ffc0b681bb074221b41de81b9062e43ec88f83d90fd2430c18c845d0bda193c897840300d22ed20b6c10b0ca61fcc1658083016e098c32d80dd049a055430587ff04fa0a0c37a886d074e05b47b182330de202ec400416d839a44740b691cb21f505b688e865b09e213bc0d4856d0bae2acc500808915b6032c22e816d0bd9055627886f50c1e3d943a588d908d20554133424d8216196c2e0808315923f2c4fb40dd8216196c05b826301061bd416587f301ba093440986ab24b2404c43682750fda10bc27884ef0dea2f3c7b288d908d2484c2f6424d93ae0374049810b09de02dc131824b01060b2c134824d062e32a45d3886d01f61cf43ae833915e2100c4bd8c12849b) (ReplayFast.packedGroup 6 0x181c306860b1bea043c11b849f0ac6409493b88dd1ab23644103833f1b81081e5ce821f040e1ea46f785cd0b9636846ed8289023210a4283857a846f37d43038d9b046e376c102823a846f182c6fa810f1bb2366c2c982370477409c6c8423790a216ac028806f0fe6085401d84b3050a0a1c6d085d90f4e0922103ca93021e10046ec41e785d201c20e7c38710f106560d983291115063e82b8068831b010c7d141858dea199a0a4c0df17b104ce1a28a308183030407fc3bd076e005a072c6bf0246214a060c76301823ee409186bf01c9030607f80c110c503fe18b81fb024a049c03440e58496181c06086dd0d96024c3078ba712be03ec39d8f7d085e10ac8948f8f0bc6320c3468c78818340e432d865d2262197432d80432482240c04e885308621b2c0d391bf247502a6146827c814722a456340a1815a118a045c1cd0772052404580b9014204cc256813500aa0d0432a80a3039a05241dc8417007a2b7c89e40a38fe61ffc2fb85f910a20302050c08b01721fcc05080a3026e1954054829b0ffd02a605c80a10116028c09b83412279028e04580b9014203fc0d980e5039a16e408b902501de24ac05183910732061414c89930c7e02a20c2c08b0172039408b80a3072224ac0e685b9204a02840d987f3030a00440c687a7047a232a0c6c939052e09120c2c08b0172039408b80a301420e4449581b3039a1fcc3f882d1047e1e9c15040a3822e1fcc051873481cb02e40e6808b0cba04d405085b9036616741dc87f301ca38d450c829b154504b6454830105d212746d540a1839a1fcc1ca8adf0142029c3f8411b8112252a080cf8f00fa3fb205cc0b9022612b408080f701ea160c1dc8fa302360e5441a83b90172044c25680f701ea160c080811b039a432208dc0890ba61f7c0de410181720cfc07b80f5022612b42c1834102360e5446540b98772052408083db0172073404580f501ee034c040886108690406080808b1e72046c1ca815e820307341dc8149011603d407b80d3017202140448237055e057a069c7f3058e202205cc0f701ea022c0a483b9039a1fcc0c380d3023604b41b18f931e7a0b84323892b030a063405c832b15b604040f3845c830b06140c380f701ea05241dc81cd0fe6160c11d86fd101106360c3811b030a03dc0a483b9039a1fcc0c6832b0dfa1fc411b815e831b0d940448894825b0ee436780ef0cfa188208dc14905de0d7a069c0f701ea022c0a481cd05963ce436f8583093d02a63f9829b0259022e0e687f301a602a419580a3039e2b7c329808b023604b63ff82a082371fcc05481cd0656034c0518adf0535022e277808b01a60ee40a480a90fe6073419580a315be2b6c86a811b047a08ec231411b85360a52054c0d3023604b405480bf031a1be4150418d81a6046c09680a9017e0ecc150412d81521fcc2fb818c8153034c08d808b0fe602a437a829b10ba1e9a054c1cd01a60524054818f0722046c89e40a9811614b4054818907721eb421984ff232e06a2054c1cd01a605240c580a90772199420b86f082370e5454040d3811605241dc87f301ea03dc06580b901a614b40c2812d011603dc0a483b9019603d42c1811b039a18e41778aa5059504b67cd843281a7022c07b81490772032c07a85830fe602e408d8115039a3fbc8648549032a016c16582ef1e7e161c069411b8306061c21b408b82920ee43f9811b078a046c23f81cd0292081c1c8808b072a0a82045c11b09e2022c27788e0823713c40a483b90906046c092812701ea03dc06580690b661f5a08dc4f1090605241dc81cd025a0cac08c86df023604041e3d26100d104b609684f109060f1c4288894878f1fcc2fc818d8ca61ffa096c6650de1022e0a483b9039a1fcc2158429025a063409280f501ee032c2c180b901160304241805b00d10f1607a80f712990ece1a087ee86bb34a417b8d0e83cf079c88f809114410aae2eb91bd0376155c24882b4845b001c025822d050a083a10bd09b078d07be0498282833f06940d98948819306940d9813480f716640168303044607ba038c19f1caa0aac064819f1caa01c4709807b0133458c3be87410cf501ee04c8e9b080e01ea064c0991d36067c72a80711c2636bc0648d170962133c74f812f22223a1c74a821706021f52064c0991d36067c0648e548557345c04c8e9b019303240388e1300de209475142058b2a01bc1d9867a81333a8c0388e13033e395433d873b1efa1cfc39187370e863d5410a806f00760f1421584291ad23a8407984a3095612dc7358e9d1d3e36bc1ec85e30c9e15ac1fd81611d1e12a404c8007040a0a141558a8d0e1a0d7447f44a9833e39540388e13042a030c1568d17177a444474a43fb8cf61cfc391803b0b360854037809b21060ab400384b287b301bc293809b0186049468b43c580e2384c0cf8e550cf61cec7be87371eae01bc74b8f59078a10bc75084b70d26149c28d8daf1d1e44340c18e6b04ea22921e2c0711c26067c72a867b0e763df4037859b1d2e3e3c39f87230e6e3d5c3a182151ad20f1404f8b2d055a345c21c8bbd234a3a520cfc19f1ad2131c2548d1680db013c201806c878b35a403887191c25067e3d7819f00e2384c110892e833f067c61384031d2a0f147fd848b0b6e258c14a43c588063a5403185b307f646bc0cf8c271ef6))) (q (q (ReplayFast.packedGroup 6 0x3152099c763001203041a740e5844e002409980c101c904ce1138009034e06bc099827b040601bc049818b114a0c5c1dc83bd076e0a1c07989f513e63d541b787370cf62ec2099c1b500120c5c1dd83bd050e32a40998b6f1856303418a82eb145d04ce18b828707720ef40ed8b6b18120bc409941db862e0eec1de83b70782451c51c831516c5039613f876280130c5c0fd800901ca167c0da80ff81fe411c034409d836a2fc404e8bf481cb0ef41db8017077a0ee40728203012609f488e860703b6197488341db862e453c1c0820516f612ec64140e58406024c072843507720edc1d283b9076e24d2072c3bd076e0a8436e86cb0c1e0ee4214883b0745027618b83bb077a0edc10d83a080133ee406086d307721b2c1de83b70012027428986a9241a0e9204ec0e500de03041de83b70526181c0ed88d904fa089c04e8b4b163a1e2c89a41db8012450c06081da852700240609143077a0edc51a81db813a2c9458e82f7169d027601a800901ca01bc8a180c1062e076c1dc83bd076e257c149818707460e9c13e8687223a02745e98ba9179a2ee430985cb1eb224ec03e8f8d1f061f3c21c83e30e462ed438291a515d102761db83b9030e0e9c343806f22860c5c33d873f0e761c8c7be839110ca3d640618b0d19960494257809c872301bc1de83b718fa305c64185e305ee181c51a42938da60ee436e86cb0db20ef41db87f70d522f240ac83a511d609f488e8c788013030418b83b90dba0ef4149800907222f2433d87371eaa33040798af918010e8618a8985135a0aa445b43918956196c04e438781e61d347aa87230f9210fc29385e4801300240608202836b06d40d38fb922050e0e2e680dc8703332c25d8b9686ff16cc55743639b9a128c6e44201840209fa1a7c22704fd01b6061821d069e1c54036436189ae13221a7c04f0b56087462b42d38b9a0b4a1a2c6e101610cae10e91ba8617291c4e482a511fd0bbe25d87cd096e3cb216ac2d508120dfa16ac91319cd08be34785910b9a27e43e48f550eaa184c11742d38c1225ea01bc42f1b8d00ae01b8d89005633e2168c06f173e25d2167c6cf085a14348cb41b98182187a08dc1b902350b160f283a0855f164c7c7429983a60d3a11ec6d30479020e361808285270b3c342426981820b4a109c28b0425082e108858103c615d4185820a848b1674551423f913e3fca06ec59301b901860f28060847b189413440838d9e020a11dc43d134d08962ce880e83db18cc92c4117924627244d5837b126500de016803719cd027e1418a2704f901161b0839a8017002c08b8ced008a08ec6c8821d03d9011608b8ced00de01146fa8593013e35640618224813f045c676823b1b22167c0378045047a37d42c983dd0ef23df47de809f1f8209dc6f18da11ba21734479842f1be508ee0378871008b01146f7840b047508f6017823a808b01146f18df50c1208f40058117239e33b204fc11719da37d40f98609047d011600580451b22027c0f6cac11b35027e08b8ced03da087404f41ed808a364408b8ced0b3e002c20192391bb1027e0228d911bea045c676859f009a027c2c9871701863efc6ac409f813e01146c8811719da167c6cd8da1050e087400585ad0b860a4c2d882451315027e0228d9100162b02022c045022e33b414c892e808b027c6ed811719da00bc6fa84031bb216c40228d59085e37cc03781ed0533088c3328dc083db172c2c981ed0e6e1cec7ab8f7d1eb2180428d84cb082610e41fa40459bea045c022409f822e33b404f84031bb216c422083f50852132c300409f822e33b46fa91630efa1d0421592371ab101fe220916e808b027c676400b822e33b40228d591bea01fc6f9800b1b22027c3858ddb0852378a005c6071bea01bc0228d59022e33b401480c3032e36842c9800b116209c46e8891d1b820a64112c5170e2d002e3038df500de01146ac811719da00a406181971b4208741128d9b1b8216cc9328dd100160a6620586651bdd002e0228d591bea164c08b8ced018600a403786070702037429c87750efa1de42b7800b0eaa1c943a98f7d0136178c1c4837707060b541628071050a0c74106407f8c0e37d403780451ab2045c67680290186065c6d08a051ba201fc9328d90832f164c4d0407f8b26030c0378221246e065c39d852711cd011614c8d910b3e37d41578ddb0b960114037811719da181c01785931f1e3d3c7df87c901ba09dc6d08f551eae100c6e8807f1bb22fe421c91af1b350abe14c8d91008a37d408b8ced0c0e167c7a7823f0856378a14cc11719da08840378867005a07b439d8f7d1bea181c3858f8f1bc610ac6ed42458806376211fc593049608f401780dd0b9a3684139870b1b2108f6204823b822e33b2103c1a9037a057a0d1c6b300e505d6133804124ee23740ba4117822e08ea0bac81b08e5045e0378117040e378c0878dd921aa0ffc24f91e7241d045e2cd803b040e378c8d28dd907fe045c6ed83dd0ef23df4037888f1be9045e1038de3234a37641ff81e900de24bc10f82151b82366c09481170a2a127c81281a30abe48ac166803b0b36378c1ee87791efa24bc10a8d9b00de37d4304914501ba178c6d085c50d0e0a2436f8175084d081e103830f11ba213c0878c031bb20f9423984011bde13c47fc84830c0208de21486b0840f) (ReplayFast.packedGroup 6 0x27447443a1861e18fc0c2439f8ca2114c2ce86570c3219fc06842f983aa158217ac2f9073e002c17a8070873f0bdc41e400980122242069c00901a50e6e004873c872300244b4417f801205fa1c5c0090d910e06004860486b300241ac432180120c821bcc0091249036600480d886df002424842638012098a1adc00906b50d9e004882886c700244b84251801209421afc00915490916004824486a7002445040e1801203821a7c00915b5055e0048156844b0024112426b801209aa195c0090a21038e00480e285630024158431780120e2a18ac00913a90c4e004835285e3002444d40cb8012032a08cc00902310b3e00483ca858f002444c42b780121b5a155c00911090a86004856480470024011429f80121682149c00907a90a3e004856c851b00242a242798012150a0d4c009035109a600484a0847b002424d42298012121a10bc00908f107f6004843a83f3002420b41e580120faa0efc0090ead06f600483da837700241634055801201520dbc00903f1063e00481bc82a700240dd4131801206da06dc0090261034600480d0819b002406640b581b61bd47b2874f247602d40ef80b524761bd47b2874f21ae07944c48153107e28e4325818f1f4610941f241e583ca02d491d86f50c1e3d9486b82a5138a07244df81fd13820f8439384e7053e1e5c35b86b50f6e1314251854c83fb00243f985c10ff217cc37a83e509de1d9c7fa844f0c4e003c274899d1f46215a0f2c74f04cd054e19f815283bf469424f83e50596063c4d682a51471063e0c78a3d1482290c34b8a3e831f063c15289bf138a1a5c4de418f903e270205ad23b0dea183c2f48f650e9e23d446f88fb11ee02d40c791a5093e0f9416588f9109a23ba0c7c74f0dea23d445d90d7031e054c46f88bb0cca0cfc41f88ef03fa102c730418f8e9e1bd446f88bb21ae054c19f883f11de07f46814153915e05367d1800f031d036e37a8f652476036c449852481b72a6c292408580120a2c2d0401f801208f40ef804322e616741359029010a085c13a83c904e6089c0f28a1901f21fa422982450422037c06d814d0c320d9c301828d06da007c167826907b6054c0ea8ac90452204415b88870ec908a6217923b0a6d077e0ef800903ca021401e87f111062864114865b0b3a114c12281350c3206842be836d0b8508f60568217810a08a48c4808b216243440efc65b026d062e25b818a82070c0c005404587360114462847113d5016e1659029067e040c02d91570cb6195c10b813680b7077c02d8259227a002481482cb0206198410b833f0c8a1fcc2e0823d22a6202c3fc86f1047e06a42eb8294847b002414d839e842f002446e82e3090e254c18741df80b6096419f8645030a44f2081c05b04b219143f9829b0ffe44f202dcc0302060cfc02d808b06a20eac14d881680b7002408182cb20520cfc1d283a30dda14d40e6823d035a016c0ef86cf042e121c46e924483bf002437686450fe610140ef828f0d5207b42fd854910b508f600486ed01c208f48f04217801222b44b84207a0520cfc32286f709e2123c33382d908a5080e15d88da83f7002410341f38d9a1d1a0f7c011004217b20ebc06f1362075a030c5f91f62018416141a78bf23be2099c009079d03963548677129d007e00f80e506f1033e004812b082d02f625784b100150266601886a810709bc3c0406b861e16f400b40518bee435405e403780d6338c01b8dcf00a249dc2b18d851aaa09b4141810f1b8610046e5812f0cb636c416d821f12d901460358ce3006e015c3ce927705060b441a088d4806f36540358ce3006e04bc6e5810f1b8601448138d8480a3100404c40379b2a01ac6718db1043604cc6c2867b0e6e1d0c0f781f31b8600246c2867b0e6e01442d581a71b9636c410d8743019e0c546d28c571b3e0c4c01b82830536020c0d441a788020f2413340379b62086c6c2867b0e6e1d0c06783151b4a0c4c01b8f9306c500de6e78db1043607ec6e380371496069a0fdc3ff105d00de13383ff006d07ce035810f19c5053621e858d049219f40a641ef9b2a0a1485b8bbd234a370a099c06b204e338a035c43d00ca04cc6c2806b0806102c2048dc31b96371c2d886650b3e076c03485c283b700242cf86650b622b042db90ab09163d0c7fd860d09a240ec15581a880d701bc6e785931f8a1df438d872503b635540618705000e01aa0edcdcf0b263f143be871b005e04cc6c2806f0ef23df40ed83fd1b29076e6e781f304e6367c8a28607158106d6026832a835f095c8a241a79b9e155421784831aaa10e42148be31b8a457c39b41339b9e01bc38582211b8e03ec25c87371b963d5c0d381af026637320d7c06f044212e40d78dca834f373c3858dc700de088425c8dcb01f61cec7be8607055e371421481a6835f12d432d800a834f196c6e6818b896a002a099cdcf0aaa10a421784831b8a2cd46aa40ff846219d2072c23106be06b410b40c1885e09fa04ac0950e0102761b988f0801300240728763013a03fc04980c10a1d03fe18b81fb145204cc141859f01fd02763b1827f01260304654809d040504ce0da81ef040503960d3818b0266039418b8287036a2e5c8a38c3a834f03940048c54831704cc072822700120c5c1dc81a7035e0ef41db820300de024c0c58279114a0a1c4f989f506de)) (q (ReplayFast.packedGroup 6 0x442c3b38ab681b7008c06d861b02963ff206dc07f039e03ac29487e303a22d1c28480db0d9a13b47f241cf88fa05920a5c6430749036e011862b0d7a15040ce81990d7214fc4ac8abb039e2a2203fc07f03c2209a03fc16504aa120c152853d0a76150455e822f00461af40ce81990d7229c403f8ac3143205a4277858f23f2257428282c680ff15cc377867705260b3c8fc807f0fd201a40a580da854b0f9411742558046095420e910a84ab0594220822f00f60952136c59d0b5d08be29e853f0a7622cc20e8ac483c310a40b241cf86ee1cc20b2c4330046073c03a84370cbe173c24e816483b7195c22984d9026618ca0e7c0230962059632d8584827f31d40698cb6821301bc04740d38a822cb47ab87c90f2a1d04392859504da2f8c43282bf1f1d023e0ec8f6b221100ce047803309562d22019c0d3166600cc58c813f007e042209fc5b10bfa008c2ce808f09c200cc58c85c30cba0d643058069044a0d82084c0d324822cca069c033163204245718123023a00fc04783df00461fcc270849d167a449c30d80df14ce167485f81df0836034c04488728213023c20080331632008c01783bb0f0a1c6c7ce9039163e088c32e8b2a81af185406b8488811f2d0c03dc65b004500ce01184b10cb62d0a011c13f039e05940478033096a129408481db19862d24650818d179601ec39b877f1eae0eec2d18c67004631ea03dc07b024e30e209fc1cf006612d4084813f03b5073e0b2808f006610bc2148b4d166e172c2d187951eae1d043e484bb1632023c5a68033094a12bc59e8b4301be073c58f9199165e01bc3c041cf811e00cc0938b2b024a01ec5714165811e00cc2f885fd02ca12bc25d858500ea0494093869b031a10b4336862d0bd6168c7b9807a82cb0ecc34c408f8066023c0b284b50d31059604780330be212942e784af0b0a0594316826d097601d406f81cf0bd61a2453f867109960bdc2c5922b08060a920e7c5410701059601984bb03c2023c01985f1094a173c25785850b22024c2a0853d00ea037c0b2804708a209bc347893b0bd613e43448a7f0ce2132c179822f0c7a119c39c90d50bee47c45268ad3055a245a0b2c0df2331023e019816503b60594047803305e2073a1c0cb2d0f2a1d042c8826d08ed0bc62c88541006a12ec2578b8d01be0bc42148c75165a24ec92d83b50f2a1a3c15f8741189e03ec8cc8bc485e309b41378bc52332313a0e7c4af0a1505960b281cf0aaa0e04019808f0b22150425284bb078a0eac1e58429077a0bc45be43cb8aaa317c5c383cb0a6a150429e853b085214ac638891512c2025c49d43cb8aaa14ec55a8403024a2c0a1d5c5410852132c2688449088e134c6388b8706b624ec125826d04de2efc6248047062619341d543c58a7a14fc29d8acd0a562b121e0c5410a7e47521dec165039e15541c083bd0aaa14fc29d83c0877b098c22583bc878313bc3768acc877b032c27e84ef18790e062a0853d0a760fcc56141cf876600cc047859102121294650813f006a15041c0840318ce008c0e78c7a870300d457083dd18f61dd4011877f0776319a0b2c3b30066023c2c880930702042401a84a5194210d40118c67024a2c2c201816507750e0601984ef0aaa18bc57d42f180de24ea047c033011e12bc65b408f80660e0463483bd194a132c25d84b517323ff46618c3d0b0213f409082f08047132c22083f71166023c2ad8022877b129401943818702100c587803309761ed21d9c4b500650e06019859715c2129463f8ca5070212d466143818a7a14ec2aa84f91561098e10b82632012133427d80d0854b049434d41db895e2b9209fc1251615042625a84bb1725012e42089c5054a290a019cccd009600cc5ea81db0b4e012c09f8c8502120e045a880c3036a0f021c0c13f0766321209fc109009600cc5ea85a31eae1dd409f81db926e2c4a084c04b00662f5449b8b130b3e07842d385410b2600bc2058cbd0cca076c034806f021232142e585a31eae1f240e78b51085e331c479901318b1073e0378a24821316c43298661237a20142a0853b08820e3415883f5039e003c2c684cb09d60e043148a2301fe042210cc2190b450ed659682199ea20aba025cc6b009600cc5ea859f0806411c589404b80662f5410c8b1300961dfc3ba83b516a20ee601a8fd4809701042a0853f07d2012c03943b584322c4c0198bd50a8214fc0c6800b076a1dd43bf83e900961e721dac0391fa908662a0853f009e0fa43bf8775027d00ce019821918d6100c39483ba84330ee45a880330b2a169c1de83b515c2086464283c18ae62fb21dec3b916a209b4019802d0a820ef46428b2d24b61e540338558877b00cc2d8840b197a169c220842907ea331c26584a319550eee2a0853f009e100c1f443b98b4e0eec39b8f570b460ee21ddc033005a16541dbc06f227100ce58983b716a200cc13685950b4e1af42a0819d03321ae41dd8429190a2cb449d87950e4a1d048848169149d0eee66383bb095632f21ddc125096e002a1dbc5a7076e0ee62158c84876f00f42a0853d0a7e172c209878f0e0e49043ce8c6b0096015c1f785ab17d90ece21585a6874b13b47f290bf03aa1bdc41382b724750e8e9078cf285d31fcc2c18233074504b6891827c814721ac34e80a3025a0ba43cf8dac87471fc4066409d9156) (ReplayFast.packedGroup 6 0x14842a887b70f6244f437a87f30536101433485c10b7e0094206855714160f7c50a8457028613dc6b38a12836313a416841ab833a120489e407b890201ea0d0c06f0406286a0ced13d0e9e232a0ccc6510562000a0bcc06f043e07c4693416d88121dda0b4c6310996006c330835282cf3c6c3478f1c816f02dc21a4165902606a20aec1a10e65055e025886911890516023876100fe03e209ac71104cd048611b8482820f1fcc0828fb51fca04d402c88511031038e07180b080c3267c4e9837d1379007600e86f50fe6182c03081070fda3d8c0d681a5072201a40fd8655004a1d22083c5bf0ac607ec366814500b6222a030d1ef003b1bd43f980ad0b7e182c00e8003044a194437a81b1036e275c083401d803a182c05280ab015a10ac23f842f0dea01842b1879d0346225460182cb0242199c41080088243275c3f985c1083219542ed823904ea1d14435406193ae018409086450caa053e7f9806882431bd43f985c10b7e21ec06887ff2102041e13d8c03074d01864eb86f50fe617042df887b00c21ffc333810704f622fc19e83a6820f1fcc37a80d1046a202c311824c80c317043f98419046a176a00ec6f5085e1fcc2e085bf10f6182c05280ab015a19940d48653004a155c00e806913ae033c0308211075a055c11a880b0c46048430040618b7e1bd43f981070f6601841b79210819f083411f83c2803b182c0d4879d003a033a0a2c6f50fe617e414a87ff0e9104ce37a80690266018c3668316827f090c12341338b821bd4034866702370a7c2a3411380a61172053cd8d09763932024c0a700910426515826882070c0408140b79ece20ca04ec36901ca02dc4a182bf057a0272072d13d002e08c413d40b7816e03944938373136903961bd8492804318741a68b3100420b1206dc59d0266170a06bc3230b76084400d826881a7111c1fa40c18fe61fe203fc19300fe1fcc7eb829b227a01e640981308003000403c409780021b02047c6a30d3e0342040c87f064901fe03f8881030e02040c987fd01ca049c12640819102064c3fe8fd7032601fc0c390190d52020407a80f7121502060b887f302360d5486780191282032c0af407f80de064c7eb913d0ffa07d4466829b11020e643f98813035201d406881fb05a22b54147871080f7235c15d897c80eb204c20240338f9a0bbc0c58dea804f192455a852712a9008e089811f0371000e2ce81fd0b190006001807b196e008c2ce80010b62170c0118657000601ec2c286070c161fcc09881fd10161754037821918e90006000800300f6318a001c4b1000601d401980df004e01fc0bc8f32804f00cc3f980df00860004040802700ba12ac2c5842f18cd01fe019807f035606e203fc0230c36077c7fe407580ea00cc217808e800700cc24e84ab0b9e10bc65040018066025c215842f00f600043c187910006100465b85a318e9000e001807f18e9000e3c187910a8214f40018569082501fe2558c7a800300cc04b842b00f6150429e853f07760f0403f840107d20f9c00380010ace0f743ba8f57082a2bfc2b18bde812f01ec01985850be2100404b85eb085a12ac34c40978a8214fc2c985a300063d5c1f487751c1901fe0198b070ac62f92019c03302ca10a403f84b7018201ec658407f804601fc04b80c180fe023e25884ab172500ce21a808f0a5200cc04781650a8214f423e853312b500ce047816500461af42a0853d033a066435c80330d4e11f455f816914dd00ce0b2808f0aaa01fc019802301822df45c681d9093a3d5c5c3847d0eea186c24b8b991046006c7fa8b76818300cc0ad84b1189d023e0e780d300fe008c0478b87093a025e32d8b8c811f023c069853f0a7603c43b38a72811f034c04b852b02ca10a40608033006a150429d895d12ce036c23f89650bbe053c04784a718e1034e04b80230c3614ac0b2842900fe00cc06b8b7d1732034c3b08b5681af12c404b80230c3614ac0b28429027e042406b413f8ec2008a084c0330046196c09f40d78046196c5e2409782ce150429d80c1028a059423f895d0066243404b810902ba181c03f80230c561af40ce81990d72035c56187310a4e129c65040d7a1de150429d80230d0e178c53883d10f9203c45b287a301ae2e1a0b3c14502ca10d4011850306f1057603f803302b605845c9410980fe0424019414582ca10d420e848282132e640ae8cc2818303040b2847f02b2008c29e853b021210a42968535159e2b440a784b10cb600cc01a8cb7028a31d20a7c07f006600d45be8b99028b177c047410982ca03043f9807f0046246421a8441045e107c084826d09b904260b280c1045e1104222844300fe246401182c7028a190c32c828d09bd036e03f8023173212c432d8cb68183030429e853b0a822af403f816508520a72060c53d0a76150455e852d086901fe06080230c36114c0f0807f0a5610d2060c07f086a078403f87e3006600d40608109004601fc638849d0cb631d2060c1e10a56144c06d807f01d6059401980230c561af40ce81990d7214ec0b681670e561cbc3af87e50d2a2a3c1a5891b044e025c516852b04fa03043b0814f233105b60f0852d0a56036c29d816d14b2036c0f0852d0a7614ac0b6837714f1078606d81cf8a7a14ec2a08abd02ca245423f8acf057e279206dc0230a8214f429f81cf01b6)))) (q (q (ReplayFast.packedGroup 6 0xb2c02981250b821bd43f98087074220042ec834910d5031e46e803f00e60e6c07c4093807e01cc0298435023a08f202cc123007e01cc092809315960162049c939007e01cc02981bd10a2120c2134031818e25da002c06900f6092c0028cd51a4e00c413a82731496346467981010126021413341018076181c694868f1f321c22018cd0900f6001466a85cd0b26092c30391450f9e1dec080809300610406125860701ba458c4ab818d19e5024e32d8029003a0982018cd290ee612d425d8d2502920002002c0690c0e040468481dd049616cc01a80931a4e09f42c98005228a17340cb8fb90f9233847aa822d0061040601a80690c0e04041388d191a4e050c23f860d0c1646bc68d829f1a5223f43e7877b1faa12d441184bb0ee6349409982630001050e08082711a32292c0498d6d028a22ac45182a3114e08c484e84d48203024c1418cf3049601a404981011806050a080cd270b3600d403486070126347421a84330b96040423f860d0c161ea406e817901e246bc09f8aa100021dcc1318132828703bc2d980910bb205647f98a3b10d60ad42ce814282b3176404887f30bf208c41d38bcf0dde11fc21480030dc505161388d1902b63ee40004113844a199a086c07d093d0416363920681e7409c04a405980b2044a06fc105020e1372065d03921ee04da02ec4cb187a13f4318805d0195026e06f861b0289013e2d884cb0c620fd400d8ff90af2188c33f81a8809b0bfc17e800a805301ec027824b009a386c38180291a4603cc07d873b1efa1cdc3a18ecb00ca026c42786070902300c2f182af02ae3aec290882a81e70194337409b9cb600a46918285216e2ef48d28eb4810748ec480404f8052348c381804f00cb127c03e85b4809f01bc01480831a4501360148d230e06411a014c04f00ca2b0472d804d043a3b2c1c2804f005203cc139809a81e7013c01487031f79026e4258ecb1cda1734032804f15821e342c9806f00521f4c3878f55085e1f24764851b0bc90196027802f00de00a4032860702663f0476583831cd900a6014804f80ca04cc0eb402980de3b2c014806502bd00a66b7806512de013c75a80f31cda09c475485b100521c0c0ac80d501363aec0b090111d92043421484391d7e1824280415980520194392877d02663f520a3c10d202103ce01481972242181c38e8f55158203cc72d404f809e01944b784030f0d04ce69184090806051c75f8eb50c1604ca0a3c703080648e475a414386ba33ca09fc5b303c60912077c5b30dfd03b60b8817b019903660b68efe812b0a0c03d4031806203b404a40d384ae26ba063c30303cd031676f868d1db9030e332807c812f02b413e4041807a01041414083a04e043c42c407d8e9e00742df86f50bf21fcc03e825f062a195432e818f0ffe020c45f85d7101604fc10b8c03012e073405881471f7202ec06c8282812f0e9c1418fb90161020e19f807d8b821bd42fc87f300fa191403a8405030a186431b407d8b8216fc2fc87f3117e0894077836d046a06ac81281a3033e0a5a03bc4ef1ff101b681380078436087c6bf40058c2e4512000cdbf000e00046db8005085e354a002c005006a164c00380011b6e01b4303860b0c1a01bc21484811b6a01f450e8f8f01861f243e78ce11eae1c8c46e8f7f221213cc0ac82791ea62412036c07719c20014069807b1b0609c42cf8ac11b3a48e46c9806d1b6501de08783e5010601dc6dd4083861e237432d864080ef36cc2008067980611ca002c093000e00046db843d1b6209bc03b8d83000a3384033808312720c3c12c82a7021e36cc04b8dbb080248ac0ed82da812f08dc8d34083812601dc0338d831b6209bc07d87370e7e3d5c3bd80831b76208c44e8db30b3a48e2041c007000236dc8d3843908522cb46da406794960a0c0334005800a01de6d8826f0b26001c0008db7085236d403e85cb204e338406187050a721c9420587d11b76196c041800a800f36f40c584ab0cb636ea000c0011b7d00160698d82800318240008d53000a36746df800719c201ec1398d83028620bc10a85631b25001e6df80051b3a00046a9870b1f82360a002c00719c236fc2c985cd00de17843e48f55028603740028285050e127c6c9400780de00bc1698dbe8003000467080c5081200d40038db31b7e1e840da8439235e364a003cdbf0002338402780c508121e1a000c0350126117c5b48dbf0b2601bc06381971b3a050c49e80dd08f61e8485487750efa1de42b585710b8e172421c800700ee1dfc3928f7d234a119c04d85e31b6636e40e286e507da130404b84c3097e00020a1c3ff021e36ca069c06f044212e49078dbb0812100c6db8db30cb616c448284cb01a605a203dcc0300cf019c3fe913d11961fcc14d807f0b8216fc4098075055604c44468191015d019e0ce913d00de019c03d81b100ce067489e88cb0fe60a6c0a1805b05a2068403281ab8dea17042df81fb117e07cc2eb813e83431bac0e5845f00de10341ef83e508fe46b20a1c0670dd6072c0ce845f0aa61f0c3b8806f03420aec290814300b6233a0a1c3350386210c452808b11a1019e0ce845f227a01bc50d897311a606ac50b86e5039214842a887bb0f5606c416880670286282422f806f081a0f7c1f2847f142618ec508414380de234c4b9806703620724372819d08be) (q (ReplayFast.packedGroup 6 0xcfc40184330c221c8454540638dda04ac8558f4300c616dc18b8679172904ae03c8ac1061e058c332812b072e04d41ce88ec826b03643c4815106060c348a98000825701e40b1866501b21e241278309149223b203cc12b00ea16cc03c807b213a41647fd87f30dde170443e823b026a144c2f78369016a02cc06c87890a6221ac0ab83031f5901e63f986330be601e2095c15d02b601d4377807f0cb625e40af806910a2237401e817f025607e43ec87fa82bf19940aec0750dde183c3f988130b7e170403a86ef0be618cc04381ed100e0cbc2898369180602d42fc923b02ae13a47d640798fe601e20adc0750fe61bbc7b2874b0c1e17cc2fa8633100610cc8cb80111f462a4403d40758c161fcc377801d00ea059403e83150042053a0acc0b91ffd022e010803d2482022a0a5c0bd15b1051e05c83068007195c001413d8eb6099a078d1c71f8903a62d8814681bf02e443a408b88b610ac22e40718a5e267a022c0df13de01c4498808b137207444f589d1008a13a42a589a881bf056c038c9a901d201c44f080df13d6138c46380f113de1b941c4854f0c5e05744f38475090a1f8c35d840f083a1e6c4ed40f181d201c44f080df13d6138c29188c7038217744e38cd900de0dec3dc897f0e5a005c7ed813d1fe103a603889e101be27ac2718523137226a407881591806271a06fcc0309e2271c06f82f9040e26ca06fc8270a26300c4e384f103aa26a406f856113dd037e1bd80f10dce070c317876d0ede1dac1a187590e5e1f1c188816b108a19ac3d4407180e2075460184ed138e03a44f787670c86121406f832f0a3e052c4f340e9923e01c64f5816113de057c4d484ef0ece190c07481d300e103a60788523138e01bc0ac897f1372005c1cb80e882c305844d4415f82be27aa0b0c9eb0ece12140ae815f89d227420aec7130f4a12f20adc07f126105668118fb719b105160078019041220320a1d07b11d904d63fa86f31f55041614181050f8104ce2c382d9049104a63f986550ffd046605c83f0822b14742724109a04a14548144107a002336a038c3e50682041a018c977006246da005c2f500160c0c038404d809a1d72023c047071503de5418108818b031477040b980f63ee405c80f584f6060c13e40b99f7201ec07a80f7039a02e4174816f242902e608a8119030602e457c411994c601ea08acfb900f603d45ec8896821f431c3ee410994c20dc452d41038c5e036206bc6c501ad04062ca81ae81f300d407c404d809a136a016c02d076d03e612d819680e30bb41828d808017002c03882eb05e9038e1c783c8819b399473c91d31e19025601484b1000100de18082fb006d01b645c89b5058226e202ac437071a10d2023c31f0512033200ac0f7002a011c03d804301f224b4023807b00860a0c13e80111566025402a806d0dea182c202401580f6010c023827d05060254036801500221bbc1cb81a700e9015601f804301c601b403d80470022003c1418437024e061c19d827d05060404515823100aa1a2c18c41018db610dc1d382490b121a84352832081c7038c07cc06d03a63ec2071c06d008e00fc0218013001e038c07c80690646415c3cc836681f3038c03d80470086004c1878a7681e716d43ed40e3807e038c0368047001e3dec079847311da005c18c86e90cb60542079c0e300da00fc034800f20ae169408a807c81c701b481480950dea038c305836281c701ec023804314550256036902900f6011c0218a2b20520c3c8a9406d980601ec0238043001e0a0c13e809501ee005c11883a724c209f485b819b00d9031e376869f0c6a113204ac03f001e0f1c03d8043008e09f4141803f0022003c093807d15660254051c18f0bee465204ac3e5031e182c18c826680db120c2c440598d9a0d441b1832880ab01ec118826680430084330865700aa00cc01086c70cc2198c00486f7090601540648429021e117202ac03f00e61fa41cd80f280430084004830f127223743f98059104e076c036812300a901b63f98009061e24e402c882703b60754010885111ba1c7c03681ad03760322036c009061e07543f98939104e076c11e80e280b30024241902700b2036c1cf869f012901660048021061e237402a812300b21c7c214894480ab29d4058803307ca184424b8129056d008600484f109060084301884e80432374004830f00ee196c09284f1035200843418679011614dc3004021801213c424188dd061e0b8c8149025216e213a004c6f511ba015400484e10cb613bc32986650042182c0d483530c0216fc2e087f30aae144c37a860b06a616fc3f985c1121e0d9c8149027014601b448240a385ea024e0818e4680db409403689a51332266c1d889a28043002442886f51eca1bd442e874f084e225408c40098042170482388510fe601f404985f70be6182c44a84270011024e32a85c10b7e1bd40c7890f2102016e13e807a8043409c03d805b00aa17043f98c0300fa09f4049892b0ff2008430d80a2812709f42e08065059601f4601805511ba16fc37a82250226042456a81350131016e8138283012601540ae80c910a2237402d90250dea01f48cd91f704820acc1704093a04e0a0403d4055807e01cc08e805510a216fc37a87f30126031c3288199056217dc3058426818f031c12c8123007e01cc049902700ae) (ReplayFast.packedGroup 6 0x166c03d824b0c0e483c07491cd08d60332001c02f0076016c060818900f609d40148003007a092c3038d4319ce342c69f80430b9a196c0f891730931016e03d80c104ea00bc01480030496181c270805b1a86339c685842d0b9a00ec69d80dd040a02cc681814908b1016e03d802f04962152017c029000600f403d8d89005e1d3c002805b0866023c88e834d10d600c409391c7000100be01e8e3f005201ec13a842d005e380a01ec07b04ee028a017c5cd00f6092c303843304ee33e471b802f018900a6001807b0496181c004827704ea00a471f8d891c060494216807d1c6e127c1eb8792805301ec004818904ea00f49208003085a00a46f0803902460494760807d06060262014c00900f6166c01e824b0c0e03a43e887410cf601cc2b187e91b2d000e03d8003001200f4920827704ea00ac21684bb005200e678f8efd0cba196c76089291e2d00a603d824b0976166c004860701d21f4425887410cf6158c0148e668057002401e92411c0638fc2e6803900f6092c30380dd097602f440a400381d601ec1258607018209dc13a802b085a000c71f8e371c063804062c79301ba0a141eb8ffb0f11000e30384bb018a350c6a28d0b0cba000c18080d2818b166c03d824b0c0e0884016920f0e763df40748f1f0cb620b2050c0a1018903a67c781011ce50306051874f001203047f980e900d1030606080e98cca170437a80091eca016c219800101d2058a060c6450b820024034810720ae006400d836700b604cc06040a3a04e1d3c051814c820f01a41938ff28147409c0028fb91f46003c86b80010146036425d82d4800b0014038c65d0cb601f487b814c800b1fcc02d8009000a1874135880a800b21bc0024067837e072c7d788ba80c31b6c2314041839a0b1c1a7400198060002013c0c31496468413882c28003000403380c304cd00060338001004e05d4034402784ce019c03e807b00021fb41188f6305ce196c0d9806911ba049408782dd0015000603382670572041c03382670bf21fcc0b2807100ce041c37a84e104ce17e402082e70002042445e89bd10da273c03081c7080a148433490bc8003019c13381070b66048437f8001004d042637a87f3066e0ccc47a8a9514f6072429084050cd242f40128a5680e3046c4e9404180e2046c3178140804f009c423806709c2099c2468109008218bc08d41218bf204fa08dca9905762422084c5f91d9e3abc29b83a70d0606a2020c9bd13a61f844e7400180ce099c2fc807b0172056400081750ac6068c1fc804104fa0a24195410784ce01f403340f9846228dc91240db85920cc41b58347155502f632d8e40814f02f4053822101f102f606d812f017a04246cc40db842a036a041c45f010503e605e896a81b7036c053812f043a041a06dd0370001029e05e80a681ab13cc8e2832d0a3224ca068c7bd135502863488166813f02e442f409b9c8235141118ec28123005443f408f951a2992045c0bd0d0101be8fd85b30f32027c0a94051840209ea014c0510cb6197401489d70cde196c32e8c0313ae21bc03e8069007a49043ee886d11ba21ac4a88a0680a3007402887e70cba1be47b7405180a2197432d859d026e00d406491eb0115014681c865100a201742ce806f23d6023c141406f8cae014402e80db0c32114a02ec3791f721fcc30c827d0bae202a028c0150cba196c2ce842b003a47ac2e180350b6211740d681a503f20d9201ac483085e209a002c65d0cb601a403e837e8007000c002805100b9000e32d8003000a3354693803510ee16742d885c30c16046c03440039a4e0014001843480bb10dc002c005085e01bc69240059a4e347c03d8609015a0014022805d13ae33ca02ec59d0b6a272a001c4291a4a000c2ce80910cb6017443b406f8956196c014400380de10ac66a85931a12173400183871a01000e2ce81e30b6603bc04d858d0c3a000c2ce86d5053609f419485fe813717542e881308123019c30680690c161fcc2d9819880bb1104074403587721de47be877d0e4a00d42148d1d00de035415782bf0746196c0148095093a026c69040519ada347c028805d0c12349a02ec0d100b9014668f8cd51ada349c219860901f2017468486db01220144483865b080e00a202ec12100ba0014034807b01de061c1ad817d02e609fc144835e80bb241c20383ff0052346c02e877280a30014034807b014203bc1ad848b00a1048600080d1097634a2068c65b0129027e02c8063067e3fca031c063067e0162031c13d00b215e49308f4307ca1954332801b00c60a2c189894480c70164930801b001e04f41ce85c1127e167c0c983d3206209f48c3842f0a621fa4031826503d5016609e839d00b2018c2e0847280b3027c2cf814304fa04f409a85b302560a2c376864501a20c4c37f902900b21fac300409f8b3e050c13e813d026a15e42bb85b303264094109809f24c2358c7a186ed0b82054433381392032075409041518036194c03b83130fd2180204fd117013d050e09e8275003a04ac818819b090504f68f881350b3e15dc141827b224a0a2409e8bcf0af2054449f8023059a050a0a8d27b103a23b209ec6af0b3e2aa209ac397026a47c41c9813c826b0e5c357859f1552018a095c5790dda415c7f9832700360b8c33c83970d55018e2d986ed00c621442b19059204a))) (q (q (ReplayFast.packedGroup 6 0x5e2df822500e209f2008c0030c161704007845f0b7e1bd400c80110cca194c0d484f109de00ec01788c5118222e44618067162100460018075001e00644648c03003a002430585c10b7e01ec00b832f031e04a419f802f1172004445a88b711860e9c04f831b0842230200ccc0300060074004860b00ea170400785bf00f600a41858019002e0cbc0c78129067e00bc00889b5013226b44e183a7013e0c6c21089c0802f000c00e800900f6005c322814e8033000c00e80090c1617042df86f50cca194c01d803f00d1003e6018019004a003c020c6f5000601d403e85c10b7e182c0d4802f00f6007413e800900d20a241198283125a03bc19580b6801f000c3058019004a01f42e08653003a002403481f7001e004c930836701de1eca012c01900060074004860b0dea0094202814e804b0074004860b0b8216fc37a86cd004a053401f8ac88033000c00e80090c1601d4601807b0cca030c32e818f025200441d3801904fa3ee40a384210689006600180750c1604a403d801d0186063c0088c03074e21ac2e085bf005e195432e86650002002437a926515660dbc04680190112083c07e809f008249b2008c27f0506004484040038dea000c3a58f650002010c60180b505460aec471846124762392021c6f51eca000c91d846880531bd41548029000601740004029808601f422f80288087000415489830552016c03c8997003a01940e385bf0dea01ec2e0860b0012012c0a6827d044e089408980430c8a08e44c280db130d012e30585c108be071c15485bf077e0cbc0c783af005e1dbc4c887bf21d2012a032c3bf10d60dec1be892100fe265a02dc2a9077e016c4c1404b8902012a02ec45f08ca1d2c7b2898c80531704332865b000201e427784f10b7e000c00e860b001201a40d486ff005e20c40ac80290a6e13d202dc05d06fa016a02ec4f1038e0aa42df84ef00021bd42e0865300f2278c4cb89ed0bf211bc0d4803b005e26ec58889e880b713c415485bf0dea138434380010cca1704329805b0bf21d3c0d4803b003a00bc00480690dfe05641d388110a6e222202dc15708de152c00189870c1600ea003c291052a082c36a8080800b001432e9027000e039a002c14b0006237418780770009001e003807a802300447d1405782c60002029c0b10fd6022a027c7f3018d010e3f98086807f1fcc067403d8fe6094201dc7f3121d00e63f98838804b1fcc012400d8fe6003201bc7f30c6500be3f98556805b1fcc404402b8fe61632014c0d513d20cb44f24017803a061402e8136800f23744288003000e0494091803f022221fc08e81f900ae014c0148017100a0c3c17240178006038c1ab801712561b42014c0031e7a455c14c87dd06ae1d4400b4007800e196c00388dd12a2167403282ca800f23740a580050c4e01da002cad7094a12ec6ee4003800600244eb8007005a00140154007805a000c0048005005207a40a58563025e001c52a402d800600a401b802e800700b40028029000601ec457864b018616cc106831d02aa04144354005805219740028071115d001600280290cba196c03e849f13ae212201bc18d014500a60148003007200ec32e865b1496025403e803710d500ee03d8029049600e40a580030182483c03c8a5d0cca292c0568116807300a401c865b007636242588e3a807701ec00180050b3a09cc0284039805200b4015c57f1b1100a6001807b0052028c1414029805600a432d813b00f604940c6824b00721f3c3e8877b0e8203ec7208cf91f8a12943c4804f1c7100e6001807b0496181c15785e3014210b43e5402b80f600a4092865b031a092c71f8f1f241e4734252804f1e2100a6021818d00f6092c0148e3f1e2e483c416840124823bf2014c593005210b4021818d000601ec125860700560abc3e787d10ef61d0407d803b0ed200e201dc0f119f100e671d924108aa01f444a849d1c72299c0de402b80f6092c71b8f0b241e12e42008d3b24823bd2014c043031a00a403d824b1c7a3c5490784b9080235049208efa805300e4014865d031500a6014802b0a26000c01e80a10d5e275c01d403d800601ec014802b0a26196c86b855d0d5a02b44084039805200ac289800300f600e4525803d0cb6435c2ae807d0d5a055c056898e807b00e4015818d0052144c00180a10d5e00ee00180d08073144c001865d0d5e02e40148911102100a60168029007200ec01e8123044212d46a2403d805a00e401d8513096a12ac19c8125013500ee32e802f115d00e625b84ab0316196c6ef4029805a00a425b8d88805300b401788af0cba00a2017c123024a0434424402d93ae00ae03d80a300060a0a014c4b51c81000e060802b00f6000c05580291e3600b46a19241096a00e2016c07b0496088425c8f17096a196c78f4029805600ec03d82750006092c303802d005200bc685822109721bec73a865b1cf500be30385cd082212d42558d450cb634fa014cd41005239da016c02b00f609d40018607005a39dc08087d10e82158c33d8e62805b00b432d8125031500b646e84b709563e7c6ef402b80f609d4001803d0496181c71f8e3d1c06164c8a287cf0ef600b40158d89024a12ac71d402d9c7e164c67c8fc5096a02f48e340298b9a1042001c07b018209d401780290b36000c110802d0e6e1cec7aa8f7d085a) (ReplayFast.packedGroup 5 0x3e0018c03000a01fc0ff800d0012002c0038fb914a100360028c03000601ec1ca80f915820392005c65d0001002647680f706ea0df403682bf11e10016000865d00f6000c60180050016002449682710b3e003a004c005000201ec0058009000e000c60180330caa0c4c1e6807b11da0e5c9328052801700140048007000201ec141827f046a198c7d1859f0026002c8f880af0ce6097c01e8a748017001403d80030012300c13f8231000e11b452840059806000c00289d701390016000865d00060024003800114a200cc03d8277085e0cbc0538947000a052a004c0151e9a300c000807b0cba19547dc8009216e02fc011800c8013000408f8001000e0cfc00592270011002e0018c0300023ee404e865d000e045400380010246015c7dc86550cba0054601800b03c90036037892c801701ec126842f125a02a418940099e8616c485b8252800f199400040058c120112000cc03000a000c4768007216e01ec0f782cb001207fc376800b0c2200342788483120200042118011204e3ee42cf85ad106e0ea45ba401184ba00c43f48090801b001c4958297035a06940648365002a07e2005c003001207fc0028007216e01ec2d4865b009e00dc065809d050616c401a800101062652004c00500f6001c34380090b3a196c065800b0192005407f892d074e007c028400b80121674003800300d500263438005000623b400390b700f60c3c0418009034a07541488297090608c42d683a70215002600390b700f607bc001830f13ba23b43178009204e237406f8ff901261902004c9dd0846000400180d9006a120c2788009002a00b2002c00311da001c85b807f03fe002c0068661017218440e880830002120c211800502050036005800712560a5c0d980bb0019002e03f80030b3a0c3c31b400780062b04601800700062a72003c07b002e09f4005801501ea02943f485b3000e49840488010801701ec00b827d003202940054019800601ec02c85b48017000c03d801911da005c00e800b04fa0e9c05582d724c2006c18782e0803b025c03d4017800623b400c807b0b6608cc11a823105160a2413a80170056018c496801d0016035c16f80e1028a060402a822b0929007600a80ed02f6017c1504019800601ec12c88ed003203943b4827b010a207416d8f370e8a18fc00a814510fd00660018ac0802f000c18740118c8a0652007c30f01e5002691d84f1004204da001c0110186000c601804080071bd40018075002201f432985c10b7e182c0d4802f003a01ec061800900d200641b78017001e009c1388fb9009a267401488b48033182c01d807b04fa40ec0ca87c50451)) (q (ReplayFast.packedGroup 2 0xc0038c03001600cc0008005001e0044006807f03fe0024528818102ee011c03d80050006001c601800b001e01fc0ff800d001229440568011046642dc009802100c1004e019818100f6004411980490071004603d80f5025a00ca007c005000e000403d800f04e23ee4813801120b60a42008c5e70231) (ReplayFast.packedGroup 0 0xc42780050172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25690 : (runProg 6 (evenMask 217) (s25690,get4 s25690 0) p25690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h42 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4000 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z5334 u90 90),Z936,Z936⟩,⟨(R u34 Z1820 34),Z6334,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u127 Z2850 127),Z7194,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4574 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1127 u118 118),(R Z5653 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z2070 102),(R Z6624 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z3165 127),Z7569,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4860 u72 72) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1302,Z6003,Z1302,Z1302⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩,⟨⟨Z713,(R Z5207 u84 84),Z713,Z713⟩,⟨Z1515,Z6143,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z7040,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z982 24),Z5392,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1901 102),Z6432,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),Z7239,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z281,Z4720,Z281,Z281⟩,⟨(R u24 Z1186 24),Z5746,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2140 42),Z6659,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3213,Z7629,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z604 76),(R Z5058 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1376,Z6036,Z1376,Z1376⟩,⟨(R u42 Z2360 42),Z6823,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3376,Z7833,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5227 u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1546,Z6168,Z1546,Z1546⟩,⟨(R u113 Z2576 113),Z7081,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4244 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5458,Z1070,Z1070⟩,⟨Z2004,Z6500,Z2004,Z2004⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7277,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4778 u72 72) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u24 Z1202 24),Z5832,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2203,(R Z6694 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3247 63),(R Z7671 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5105 u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z6082,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6865,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u15 Z760 15),(R Z5262 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u24 Z1617 24),Z6212,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u124 (R u116 Z2684 116) 124),Z7117,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4412 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z5539 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2035,Z6580,Z2035,Z2035⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7378,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4803 u72 72) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z5947 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨Z3264,Z7717,Z3264,Z3264⟩⟩,⟨⟨Z691,Z5183,Z691,Z691⟩,⟨Z1495,Z6112,Z1495,Z1495⟩,⟨Z2503,Z6908,Z2503,Z2503⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5300 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1770,Z6270,Z1770,Z1770⟩,⟨(R Z2776 u38 38),(R Z7156 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z5341,Z960,Z960⟩,⟨(R u34 Z1831 34),Z6402,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u24 Z2875 24),Z7215,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5681,Z1167,Z1167⟩,⟨(R Z2109 u33 33),Z6631,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3182,Z7581,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4867 u72 72) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1306,Z6012,Z1306,Z1306⟩,⟨Z2342,Z6781,Z2342,Z2342⟩,⟨Z3322,Z7793,Z3322,Z3322⟩⟩,⟨⟨Z717,(R Z5211 u84 84),Z717,Z717⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z7046,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4197 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,Z5408,Z1037,Z1037⟩,⟨(R u102 Z1952 102),Z6448,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2961,Z7244,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z291 102),(R Z4756 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1190 24),(R Z5764 u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2146 42),Z6670,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3224 u118 118),Z7638,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5063 u84 84) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1390,Z6054,Z1390,Z1390⟩,⟨(R u102 Z2376 102),Z6828,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3417,Z7839,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5232 u84 84) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1550,Z6182,Z1550,Z1550⟩,⟨(R u49 Z2609 49),Z7100,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3718⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4296,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1075,(R Z5469 u100 100),Z1075,Z1075⟩,⟨Z2010,Z6511,Z2010,Z2010⟩,⟨(R u127 Z3057 127),Z7283,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4783 u72 72) u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1236,Z5856,Z1236,Z1236⟩,⟨Z2214,Z6700,Z2214,Z2214⟩,⟨(R u127 Z3251 127),Z7678,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5134,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z6087,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6870,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3506⟩,⟨⟨(R u15 Z767 15),(R Z5267 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1653 u88 88),Z6218,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),Z7122,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4476 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1093,(R (R Z5547 u90 90) u100 100),Z1093,Z1093⟩,⟨Z2039,(R Z6595 u118 118),Z2039,Z2039⟩,⟨Z3124,Z7391,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4815 u72 72) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1290,Z5962,Z1290,Z1290⟩,⟨(R u42 Z2253 42),Z6742,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3272 63),Z7722,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,Z5191,Z695,Z695⟩,⟨Z1500,Z6121,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6970,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3613⟩,⟨⟨Z864,(R Z5306 u84 84),Z864,Z864⟩,⟨(R Z1787 u33 33),Z6278,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2806,Z7162,Z2806,Z2806⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5365,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1886,Z6408,Z1886,Z1886⟩,⟨Z2912,Z7222,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z4680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5706,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z6636,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3196,Z7598,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z593 76),(R Z4889 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1314,Z6026,Z1314,Z1314⟩,⟨Z2347,Z6809,Z2347,Z2347⟩,⟨Z3327,(R Z7821 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z721,(R Z5217 u84 84),Z721,Z721⟩,⟨Z1529,Z6154,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z7052,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4210 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5419 u90 90),Z1051,Z1051⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6467,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R Z2987 u60 60),Z7260,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4768 u72 72) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1194 24),(R Z5779 u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u42 (R u34 Z2151 34) 42),Z6675,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨(R Z3229 u118 118),Z7653,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5070 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1395,Z6066,Z1395,Z1395⟩,⟨(R u102 Z2388 102),Z6835,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3458⟩,⟨⟨(R u79 Z750 79),(R Z5241 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6190,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7107,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),(R Z5510 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2019,Z6516,Z2019,Z2019⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7292 u118 118),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4787 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1257,Z5865,Z1257,Z1257⟩,⟨Z2223,Z6713,Z2223,Z2223⟩,⟨(R u127 Z3255 127),Z7698,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5145,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,Z6099,Z1480,Z1480⟩,⟨Z2478,Z6880,Z2478,Z2478⟩,Z3546⟩,⟨⟨(R u79 Z788 79),(R (R Z5274 u84 84) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1657 u88 88),(R Z6228 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),Z7127,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3817⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4532,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1107,(R Z5562 u90 90),Z1107,Z1107⟩,⟨Z2049,Z6607,Z2049,Z2049⟩,⟨(R u63 Z3140 63),Z7456,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4838 u72 72),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1294,Z5978,Z1294,Z1294⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6751,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u127 Z3293 127),(R Z7728 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z703,(R Z5196 u84 84),Z703,Z703⟩,⟨Z1504,Z6127,Z1504,Z1504⟩,⟨(R u49 Z2520 49),(R Z6980 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3619⟩,⟨⟨Z889,(R Z5313 u90 90),Z889,Z889⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z7168 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z5370,Z973,Z973⟩,⟨(R (R Z1896 u33 33) u38 38),Z6420,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2943 113),Z7231,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4696,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,(R Z5716 u100 100),Z1181,Z1181⟩,⟨Z2135,Z6652,Z2135,Z2135⟩,⟨Z3202,Z7613,Z3202,Z3202⟩⟩,⟨⟨(R u76 Z600 76),(R Z4898 u72 72),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1345,Z6031,Z1345,Z1345⟩,⟨Z2352,Z6818,Z2352,Z2352⟩,⟨Z3357,Z7826,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5222 u84 84) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1536,(R Z6163 u118 118),Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z7063,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4230 u84 84),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1058,Z5432,Z1058,Z1058⟩,⟨Z1977,Z6479,Z1977,Z1977⟩,⟨Z3018,Z7272,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4772 u72 72) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),Z5824,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u42 Z2155 42),(R Z6684 u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3235 63),Z7659,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z616 76),Z5087,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6075,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2401,Z6855,Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u79 Z754 79),(R Z5255 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6202,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z7112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,(R Z5528 u90 90),Z1085,Z1085⟩,⟨Z2027,Z6531,Z2027,Z2027⟩,⟨(R u124 Z3109 124),Z7336,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4796 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5911,Z1274,Z1274⟩,⟨Z2237,(R Z6729 u118 118),Z2237,Z2237⟩,⟨(R u127 Z3259 127),Z7705,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z5166,Z671,Z671⟩,⟨Z1491,Z6104,Z1491,Z1491⟩,⟨Z2493,Z6900,Z2493,Z2493⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 (R u34 Z1726 34) 42),Z6242,(R u42 (R u34 Z1726 34) 42),(R u42 (R u34 Z1726 34) 42)⟩,⟨(R u113 Z2745 113),Z7144,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4552,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1123 u88 88),(R Z5583 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2053 u38 38),Z6614,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3154 127),(R Z7472 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4853 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1298,Z5987,Z1298,Z1298⟩,⟨Z2326,Z6757,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7777,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z708,(R Z5202 u84 84),Z708,Z708⟩,⟨Z1511,Z6136,Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z7023,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3635⟩,⟨⟨(R Z915 u90 90),(R Z5327 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1814 u100 100),Z6318,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2841 127),Z7181,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3988 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4006 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z939,(R Z5335 u90 90),Z939,Z939⟩,⟨(R u34 Z1822 34),Z6346,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2852 127),Z7195,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4576 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5660,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6626,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z3166 127),Z7571,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4863 u72 72) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1303,Z6007,Z1303,Z1303⟩,⟨Z2338,Z6772,Z2338,Z2338⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩,⟨⟨Z714,(R (R Z5208 u84 84) u90 90),Z714,Z714⟩,⟨Z1516,Z6144,Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z7041,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4190 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z5393,Z984,Z984⟩,⟨(R u102 Z1905 102),Z6434,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),Z7241,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4751 u72 72) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1187 24),Z5749,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 (R u34 Z2141 34) 42),Z6660,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨Z3216,(R Z7632 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5059 u84 84) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1382,Z6042,Z1382,Z1382⟩,⟨(R u42 Z2361 42),Z6824,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3378,(R Z7835 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5229 u84 84) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u90 90),Z6170,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,Z7095,Z2594,Z2594⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1071,Z5460,Z1071,Z1071⟩,⟨Z2006,Z6502,Z2006,Z2006⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7278,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4779 u72 72) u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1204 24),Z5834,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2204,(R Z6695 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3248 127),Z7672,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5112 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z6083,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6867 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3498⟩,⟨⟨(R u15 Z761 15),(R Z5263 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u24 Z1623 24),Z6214,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z7119,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R Z5541 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2036,Z6583,Z2036,Z2036⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7379,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4805 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z5955,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2243 42),Z6737,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3266 63),Z7718,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,Z5186,Z692,Z692⟩,⟨Z1496,Z6118,Z1496,Z1496⟩,⟨Z2504,(R Z6915 u118 118),Z2504,Z2504⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5302 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1771,Z6274,Z1771,Z1771⟩,⟨(R Z2777 u38 38),Z7157,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4028 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z5352,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u34 Z1833 34),Z6404,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2891 116),Z7216,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z5694,Z1168,Z1168⟩,⟨Z2121,Z6632,Z2121,Z2121⟩,⟨Z3188,Z7584,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),(R Z4878 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1307,Z6015,Z1307,Z1307⟩,⟨Z2343,Z6786,Z2343,Z2343⟩,⟨Z3323,Z7798,Z3323,Z3323⟩⟩,⟨⟨Z718,(R (R Z5212 u84 84) u100 100),Z718,Z718⟩,⟨Z1520,Z6150,Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z7047,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4200 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1045,Z5411,Z1045,Z1045⟩,⟨(R u102 Z1954 102),Z6450,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2965,(R Z7246 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z292 102),(R Z4757 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1191 24),(R Z5765 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 (R u34 Z2147 34) 42),Z6671,(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨(R Z3225 u118 118),Z7639,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z609 76),(R Z5067 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1392,Z6055,Z1392,Z1392⟩,⟨(R u102 Z2382 102),Z6830,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3451,(R Z7842 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5234 u84 84) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1552 u90 90),Z6184,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2610 49),Z7101,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4298,Z88,Z88⟩,⟨Z1076,Z5499,Z1076,Z1076⟩,⟨Z2013,Z6512,Z2013,Z2013⟩,⟨(R u127 Z3061 127),(R Z7285 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z375,(R Z4784 u72 72),Z375,Z375⟩,⟨Z1241,Z5857,Z1241,Z1241⟩,⟨Z2217,(R Z6710 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3252 127),(R Z7680 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5135,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z6094 u118 118),Z1471,Z1471⟩,⟨Z2475,Z6873,Z2475,Z2475⟩,Z3517⟩,⟨⟨(R u15 Z768 15),(R (R Z5269 u84 84) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1654 u88 88),Z6219,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z7123,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3811⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4500,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1094,(R (R Z5548 u90 90) u100 100),Z1094,Z1094⟩,⟨Z2040,Z6599,Z2040,Z2040⟩,⟨(R u63 Z3126 63),Z7422,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R (R (R Z4816 u72 72) u90 90) u100 100),Z459,Z459⟩,⟨Z1291,Z5963,Z1291,Z1291⟩,⟨(R u124 Z2274 124),Z6743,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3274 63),Z7723,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,(R Z5193 u84 84),Z696,Z696⟩,⟨Z1501,Z6122,Z1501,Z1501⟩,⟨(R u49 Z2514 49),Z6971,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3615⟩,⟨⟨Z886,(R Z5307 u84 84),Z886,Z886⟩,⟨(R Z1788 u33 33),Z6290,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u63 Z2814 63),Z7163,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4040 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5367,Z969,Z969⟩,⟨(R (R Z1892 u33 33) u38 38),Z6414,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2921 49),Z7226,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z4684,Z247,Z247⟩,⟨(R Z1177 u88 88),(R Z5709 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),Z6639,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3197,Z7600,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z594 76),(R Z4890 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1341,Z6027,Z1341,Z1341⟩,⟨Z2348,Z6811,Z2348,Z2348⟩,⟨Z3328,Z7822,Z3328,Z3328⟩⟩,⟨⟨Z722,(R Z5218 u84 84),Z722,Z722⟩,⟨Z1530,Z6155,Z1530,Z1530⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7056,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4212 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1052,(R Z5420 u90 90),Z1052,Z1052⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6472,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u124 Z2992 124),(R Z7263 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4769 u72 72) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R Z5783 u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 Z2152 42),Z6676,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3232 63),Z7654,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z5072 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1396,Z6067,Z1396,Z1396⟩,⟨(R u102 Z2389 102),(R Z6837 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R Z5244 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7109,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1080 24),(R Z5520 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2022,Z6518,Z2022,Z2022⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7295,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4788 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1259,Z5867,Z1259,Z1259⟩,⟨Z2224,Z6714,Z2224,Z2224⟩,⟨(R u127 Z3256 127),Z7700,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5147,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z6100,Z1481,Z1481⟩,⟨Z2479,Z6889,Z2479,Z2479⟩,Z3551⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5276 u84 84) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6230,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z7138,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4536,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1108,(R Z5573 u90 90),Z1108,Z1108⟩,⟨Z2050,Z6610,Z2050,Z2050⟩,⟨(R u127 Z3151 127),Z7461,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4848 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1295,Z5980,Z1295,Z1295⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨(R u127 Z3294 127),(R Z7732 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,(R Z5197 u84 84),Z704,Z704⟩,⟨Z1506,Z6128,Z1506,Z1506⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6988,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3620⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5315,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1809,Z6300,Z1809,Z1809⟩,⟨(R u127 Z2834 127),Z7169,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),Z5372,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1897 u33 33),Z6423,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2946 113),Z7233,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4708,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1183 24),Z5728,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u42 Z2137 42),Z6654,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3203,Z7617,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z601 76),(R Z4900 u72 72),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1364,Z6032,Z1364,Z1364⟩,⟨(R u42 Z2354 42),Z6820,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3359,(R Z7828 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5223 u84 84) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1540,(R Z6164 u118 118),Z1540,Z1540⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7067,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4232 u84 84),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1063,Z5453,Z1063,Z1063⟩,⟨Z1978,(R Z6486 u118 118),Z1978,Z1978⟩,⟨(R u63 Z3036 63),Z7273,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4773 u72 72) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),Z5827,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 (R u34 Z2156 34) 42),Z6686,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨(R u63 Z3238 63),Z7662,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5102 u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u76 Z1426 76),Z6078,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6856,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3491⟩,⟨⟨(R u79 Z755 79),(R Z5257 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6207,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z7113,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4380 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z5529 u90 90),Z1086,Z1086⟩,⟨Z2028,Z6532,Z2028,Z2028⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7338,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4798 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z5931,Z1280,Z1280⟩,⟨Z2238,Z6731,Z2238,Z2238⟩,⟨(R u127 Z3260 127),Z7713,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z5167,Z688,Z688⟩,⟨Z1492,Z6106,Z1492,Z1492⟩,⟨Z2498,Z6902,Z2498,Z2498⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 (R u34 Z1727 34) 42),Z6246,(R u42 (R u34 Z1727 34) 42),(R u42 (R u34 Z1727 34) 42)⟩,⟨(R Z2750 u118 118),Z7151,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4560 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5598 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2056 u38 38),Z6615,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3162 127),Z7473,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4855 u72 72),Z512,Z512⟩,⟨Z1299,Z5995,Z1299,Z1299⟩,⟨Z2327,Z6759,Z2327,Z2327⟩,⟨(R u127 Z3298 127),Z7778,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R Z5203 u84 84),Z709,Z709⟩,⟨Z1512,Z6138,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z7026,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3639⟩,⟨⟨Z917,(R Z5328 u90 90),Z917,Z917⟩,⟨(R Z1815 u100 100),Z6323,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),Z7183,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4008 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5336 u90 90),Z940,Z940⟩,⟨Z1827,Z6347,Z1827,Z1827⟩,⟨Z2855,Z7198,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),(R Z4580 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5662,Z1129,Z1129⟩,⟨Z2083,Z6627,Z2083,Z2083⟩,⟨Z3175,Z7573,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4864 u72 72) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1304,Z6008,Z1304,Z1304⟩,⟨Z2339,Z6774,Z2339,Z2339⟩,⟨Z3319,Z7790,Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z5209 u84 84),Z715,Z715⟩,⟨Z1517,Z6146,Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z7042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z987 24),Z5403,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1911,(R Z6444 u118 118),Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z7242,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4752 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1188 24),Z5751,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z6667 u118 118),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨Z3219,Z7634,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z606 76),(R Z5061 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨Z2364,Z6825,Z2364,Z2364⟩,⟨Z3380,Z7836,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5230 u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1548 u90 90),Z6172,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2607 49),Z7096,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,Z5461,Z1072,Z1072⟩,⟨Z2007,Z6507,Z2007,Z2007⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7281 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z366,(R (R Z4780 u72 72) u84 84),Z366,Z366⟩,⟨(R u24 Z1206 24),Z5853,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2210,Z6698,Z2210,Z2210⟩,⟨(R u127 Z3249 127),Z7673,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5114 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z6084,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6868,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩,⟨⟨(R u15 Z762 15),(R Z5264 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u24 Z1624 24),Z6215,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2700,Z7120,Z2700,Z2700⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R Z4432 u100 100),Z141,Z141⟩,⟨(R u24 Z1091 24),(R (R Z5545 u90 90) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2037,Z6584,Z2037,Z2037⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7381 u118 118),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4809 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,Z5959,Z1287,Z1287⟩,⟨(R u42 Z2244 42),Z6739,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3267 63),Z7719,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z5187,Z693,Z693⟩,⟨Z1497,Z6119,Z1497,Z1497⟩,⟨Z2505,Z6920,Z2505,Z2505⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1772,Z6275,Z1772,Z1772⟩,⟨(R Z2778 u38 38),Z7158,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4032 u72 72),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z965 u84 84),Z5362,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1843 u52 52),Z6406,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2902 116),Z7218,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,Z5698,Z1171,Z1171⟩,⟨Z2125,Z6634,Z2125,Z2125⟩,⟨Z3194,(R Z7586 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R Z4879 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1308,(R Z6022 u118 118),Z1308,Z1308⟩,⟨Z2344,Z6788,Z2344,Z2344⟩,⟨Z3324,(R Z7801 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z719,(R Z5214 u84 84),Z719,Z719⟩,⟨Z1525,Z6151,Z1525,Z1525⟩,⟨(R u113 Z2540 113),Z7048,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4204 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5414,Z1046,Z1046⟩,⟨(R u102 Z1959 102),Z6452,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u42 Z2971 42),Z7247,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4758 u72 72) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1192 24),(R Z5774 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2148 42),Z6672,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R Z3227 u118 118),(R Z7641 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z610 76),(R Z5068 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1393,Z6058,Z1393,Z1393⟩,⟨(R u102 Z2383 102),Z6832,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3452,Z7845,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z5236 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z6186,Z1553,Z1553⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7102,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4300,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1077 24),Z5502,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2015,Z6514,Z2015,Z2015⟩,⟨(R u127 Z3062 127),Z7286,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R (R Z4785 u72 72) u90 90),Z406,Z406⟩,⟨Z1242,Z5859,Z1242,Z1242⟩,⟨Z2218,(R Z6711 u118 118),Z2218,Z2218⟩,⟨(R u127 Z3253 127),Z7681,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5137,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R Z6095 u118 118),Z1478,Z1478⟩,⟨Z2476,(R Z6876 u118 118),Z2476,Z2476⟩,Z3524⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5271 u84 84) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1655,(R Z6226 u118 118),Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z7124,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩⟩,⟨⟨⟨Z164,(R Z4516 u100 100),Z164,Z164⟩,⟨Z1095,(R (R Z5550 u90 90) u100 100),Z1095,Z1095⟩,⟨Z2047,Z6600,Z2047,Z2047⟩,⟨(R u63 Z3127 63),Z7429,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4823 u72 72) u90 90),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1292,Z5966,Z1292,Z1292⟩,⟨(R u76 Z2275 76),Z6747,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7725 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z697,(R (R Z5194 u84 84) u90 90),Z697,Z697⟩,⟨Z1502,Z6124,Z1502,Z1502⟩,⟨(R u49 Z2515 49),Z6975,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3616⟩,⟨⟨Z887,(R Z5309 u84 84),Z887,Z887⟩,⟨(R Z1789 u33 33),Z6291,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u63 Z2815 63),(R Z7165 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z971 24),Z5368,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6416,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2932 49),Z7227,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4692,Z249,Z249⟩,⟨(R Z1179 u88 88),(R Z5713 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6647 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3200,Z7604,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z595 76),(R Z4894 u72 72),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1343,Z6028,Z1343,Z1343⟩,⟨(R u42 Z2349 42),Z6813,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3351,Z7823,Z3351,Z3351⟩⟩,⟨⟨Z723,(R Z5219 u84 84),Z723,Z723⟩,⟨Z1534,Z6156,Z1534,Z1534⟩,⟨(R u49 Z2548 49),Z7057,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4216 u84 84) u100 100),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1053,(R Z5428 u90 90),Z1053,Z1053⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6474,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u124 Z3002 124),Z7264,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R Z5785 u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 (R u34 Z2153 34) 42),(R Z6682 u118 118),(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨(R u63 Z3233 63),Z7655,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z5074 u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1399,Z6070,Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6849,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3465⟩,⟨⟨(R u79 Z752 79),(R Z5247 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6198,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z7110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4332 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R Z5521 u90 90),Z1081,Z1081⟩,⟨Z2024,(R Z6526 u118 118),Z2024,Z2024⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7331,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4789 u72 72) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1260,Z5870,Z1260,Z1260⟩,⟨Z2229,Z6719,Z2229,Z2229⟩,⟨(R u127 Z3257 127),Z7701,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5153 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,Z6102,Z1482,Z1482⟩,⟨Z2491,Z6890,Z2491,Z2491⟩,Z3553⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5286 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6231,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z7140,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩⟩,⟨⟨⟨Z194,Z4540,Z194,Z194⟩,⟨Z1110,(R Z5577 u90 90),Z1110,Z1110⟩,⟨(R Z2051 u38 38),Z6611,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3152 127),Z7469,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4849 u72 72) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1296,Z5982,Z1296,Z1296⟩,⟨Z2300,Z6753,Z2300,Z2300⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7769,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z705,(R (R Z5198 u84 84) u100 100),Z705,Z705⟩,⟨Z1507,Z6134,Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z6990 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5316,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1812 u100 100),Z6302,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7172 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z3984 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z976 24),(R Z5377 u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1899 102),Z6428,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R Z7236 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4710,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1184 24),Z5739,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 (R u34 Z2138 34) 42),Z6655,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨Z3209,Z7622,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z602 76),(R Z4902 u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1369,Z6034,Z1369,Z1369⟩,⟨(R u42 Z2355 42),Z6821,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3372,Z7829,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5224 u84 84) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1541,Z6166,Z1541,Z1541⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7070,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4236 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R Z5454 u100 100),Z1064,Z1064⟩,⟨Z2001,Z6490,Z2001,Z2001⟩,⟨(R u63 Z3037 63),Z7274,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4774 u72 72) u84 84) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),Z5828,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2159 42),Z6687,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3239 63),Z7667,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z5103 u90 90),Z618,Z618⟩,⟨(R u124 Z1427 124),Z6079,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6858,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨(R u79 Z757 79),(R (R Z5258 u84 84) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6210,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z7114,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4384 u90 90) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z5531 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2029,Z6575,Z2029,Z2029⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7341 u118 118),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4799 u72 72) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z5935,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,Z6732,Z2240,Z2240⟩,⟨(R u127 Z3261 127),Z7714,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z5168,Z689,Z689⟩,⟨Z1493,Z6108,Z1493,Z1493⟩,⟨Z2501,Z6905,Z2501,Z2501⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5298 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6250,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2764,Z7152,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4568 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5639,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u102 Z2058 102),(R Z6622 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3163 127),(R Z7484 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4856 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1300,Z5996,Z1300,Z1300⟩,⟨Z2328,(R Z6762 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3299 127),(R Z7780 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z5204 u84 84),Z710,Z710⟩,⟨Z1513,Z6139,Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z7033,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3641⟩,⟨⟨Z922,(R Z5329 u90 90),Z922,Z922⟩,⟨Z1817,Z6328,Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z7187,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4012 u72 72) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R Z5339 u90 90),Z941,Z941⟩,⟨(R u34 Z1829 34),Z6348,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2859,(R Z7200 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R Z4588 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R Z5671 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2084 42),Z6628,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3177,Z7577,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4865 u72 72) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1305,Z6011,Z1305,Z1305⟩,⟨Z2340,Z6778,Z2340,Z2340⟩,⟨Z3320,(R Z7792 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z716,(R Z5210 u84 84),Z716,Z716⟩,⟨Z1518,Z6147,Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z7044,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4196 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z1923,Z6446,Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z7243,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z290,(R Z4753 u72 72),Z290,Z290⟩,⟨(R u24 Z1189 24),(R Z5763 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z6668 u118 118),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨Z3222,Z7636,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z607 76),(R Z5062 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1389,Z6052,Z1389,Z1389⟩,⟨(R u42 Z2367 42),(R Z6827 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3395,(R Z7838 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5231 u84 84) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),Z6174,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2608 49),Z7098,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,Z5463,Z1074,Z1074⟩,⟨Z2009,Z6510,Z2009,Z2009⟩,⟨(R u127 Z3056 127),Z7282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4781 u72 72) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1235,Z5854,Z1235,Z1235⟩,⟨Z2212,Z6699,Z2212,Z2212⟩,⟨(R u127 Z3250 127),Z7677,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5127,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,Z6086,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6869,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨(R u15 Z766 15),(R Z5265 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1629,Z6216,Z1629,Z1629⟩,⟨(R u49 Z2701 49),Z7121,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3774⟩⟩,⟨⟨⟨Z160,Z4472,Z160,Z160⟩,⟨(R u24 Z1092 24),(R (R Z5546 u90 90) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2038,Z6587,Z2038,Z2038⟩,⟨(R u124 Z3120 124),Z7382,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4810 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1289,Z5960,Z1289,Z1289⟩,⟨Z2247,Z6741,Z2247,Z2247⟩,⟨(R u63 Z3268 63),(R Z7721 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,Z5189,Z694,Z694⟩,⟨Z1499,Z6120,Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z6944 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u33 33),Z6276,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2779 u38 38),Z7159,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5363 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6407,Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u118 118),Z7220,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4678,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,Z5704,Z1174,Z1174⟩,⟨Z2128,Z6635,Z2128,Z2128⟩,⟨Z3195,Z7587,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4880 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1311,(R Z6023 u118 118),Z1311,Z1311⟩,⟨Z2345,Z6806,Z2345,Z2345⟩,⟨Z3326,Z7802,Z3326,Z3326⟩⟩,⟨⟨Z720,(R Z5216 u84 84),Z720,Z720⟩,⟨Z1528,Z6152,Z1528,Z1528⟩,⟨Z2541,(R Z7051 u118 118),Z2541,Z2541⟩,Z3663⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4208 u84 84),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1048,(R Z5418 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1965 102),Z6462,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u42 Z2984 42),Z7258,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4767 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1193 24),(R Z5775 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u42 (R u34 Z2150 34) 42),Z6674,(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨(R Z3228 u118 118),Z7642,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5069 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1394,Z6059,Z1394,Z1394⟩,⟨Z2384,Z6834,Z2384,Z2384⟩,⟨Z3456,(R Z7848 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5237 u84 84) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7106,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4320,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1078 24),(R Z5509 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2016,Z6515,Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R Z7288 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4786 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1256,Z5863,Z1256,Z1256⟩,⟨Z2219,(R Z6712 u118 118),Z2219,Z2219⟩,⟨(R u127 Z3254 127),Z7684,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5138 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,Z6098,Z1479,Z1479⟩,⟨Z2477,Z6877,Z2477,Z2477⟩,Z3525⟩,⟨⟨(R u79 Z787 79),(R (R Z5273 u84 84) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z6227 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),(R Z7126 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3816⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4524,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1096,(R Z5561 u90 90),Z1096,Z1096⟩,⟨Z2048,Z6603,Z2048,Z2048⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4827 u72 72),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1293,Z5968,Z1293,Z1293⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6748,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u127 Z3292 127),Z7726,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R Z5195 u84 84),Z702,Z702⟩,⟨Z1503,Z6126,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6977,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3618⟩,⟨⟨Z888,(R Z5311 u84 84),Z888,Z888⟩,⟨(R Z1791 u33 33),Z6292,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u63 Z2824 63),Z7166,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z5369,Z972,Z972⟩,⟨(R (R Z1894 u33 33) u38 38),Z6418,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2940 113),Z7229,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,Z4694,Z261,Z261⟩,⟨(R Z1180 u88 88),(R Z5714 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),Z6651,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3201,Z7611,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z599 76),(R Z4897 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1344,Z6030,Z1344,Z1344⟩,⟨Z2351,Z6817,Z2351,Z2351⟩,⟨Z3352,(R Z7825 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z5221 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1535,(R Z6162 u118 118),Z1535,Z1535⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7061,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4224 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,(R Z5430 u90 90),Z1057,Z1057⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6476,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7265,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4771 u72 72) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1197 24),Z5823,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 (R u34 Z2154 34) 42),(R Z6683 u118 118),(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨(R u63 Z3234 63),(R Z7658 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z615 76),Z5077,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1405,Z6071,Z1405,Z1405⟩,⟨(R Z2397 u106 106),Z6851,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3488⟩,⟨⟨(R u79 Z753 79),(R Z5252 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6200,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z7111,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4348,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,(R (R Z5522 u90 90) u100 100),Z1083,Z1083⟩,⟨Z2025,Z6530,Z2025,Z2025⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7334,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4795 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5883,Z1273,Z1273⟩,⟨Z2236,Z6722,Z2236,Z2236⟩,⟨(R u127 Z3258 127),(R Z7703 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R Z5156 u100 100),Z669,Z669⟩,⟨Z1490,Z6103,Z1490,Z1490⟩,⟨Z2492,Z6895,Z2492,Z2492⟩,Z3559⟩,⟨⟨(R u79 Z794 79),(R Z5287 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6232,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z7141,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4544,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R Z5580 u90 90),Z1119,Z1119⟩,⟨(R Z2052 u38 38),Z6612,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3153 127),Z7470,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4851 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1297,Z5984,Z1297,Z1297⟩,⟨Z2318,Z6755,Z2318,Z2318⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7771,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z707,(R Z5200 u84 84),Z707,Z707⟩,⟨Z1510,Z6135,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z7007 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5324,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u100 100),Z6306,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2840 127),Z7176,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4176,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z981 24),(R Z5379 u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1900 102),Z6430,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),Z7237,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4718,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1185 24),Z5743,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2139 42),Z6656,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3210,Z7626,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z603 76),(R Z5057 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1375,Z6035,Z1375,Z1375⟩,⟨Z2358,Z6822,Z2358,Z2358⟩,⟨Z3375,(R Z7832 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,Z6167,Z1542,Z1542⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7071,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4240 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1069,Z5456,Z1069,Z1069⟩,⟨Z2002,Z6492,Z2002,Z2002⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7276 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4776 u72 72) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),Z5831,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2191,Z6688,Z2191,Z2191⟩,⟨(R u63 Z3241 63),Z7668,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5104 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z6080,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6864,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨Z758,(R Z5260 u84 84),Z758,Z758⟩,⟨Z1606,Z6211,Z1606,Z1606⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z7116 u118 118),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4408 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R (R Z5532 u90 90) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2030,Z6579,Z2030,Z2030⟩,⟨(R u124 Z3113 124),(R Z7351 u118 118),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4802 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z5939,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6735,Z2241,Z2241⟩,⟨(R u127 Z3263 127),(R Z7716 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,Z5179,Z690,Z690⟩,⟨Z1494,Z6110,Z1494,Z1494⟩,⟨Z2502,Z6906,Z2502,Z2502⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z6263,Z1765,Z1765⟩,⟨Z2768,Z7153,Z2768,Z2768⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4572 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5643,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u102 Z2059 102),(R Z6623 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3164 127),Z7567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4858 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1301,Z5999,Z1301,Z1301⟩,⟨Z2329,Z6763,Z2329,Z2329⟩,⟨(R u127 Z3300 127),Z7781,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,(R Z5205 u84 84),Z711,Z711⟩,⟨Z1514,Z6140,Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z7037,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3642⟩,⟨⟨Z935,(R (R Z5330 u90 90) u100 100),Z935,Z935⟩,⟨(R u34 Z1819 34),Z6330,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u127 Z2849 127),Z7191,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25690 ok25690)
