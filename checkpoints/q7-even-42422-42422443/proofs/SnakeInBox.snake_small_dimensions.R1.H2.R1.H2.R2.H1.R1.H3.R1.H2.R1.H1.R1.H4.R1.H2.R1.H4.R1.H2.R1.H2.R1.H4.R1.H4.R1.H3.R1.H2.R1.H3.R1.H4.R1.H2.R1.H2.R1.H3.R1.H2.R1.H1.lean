import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 109960827076624) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 963880284305670208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 81373255860236) (lf 16846332147) (lf 16846332147))) (node (node (lf 1188963496839159812) (lf 963859940656201752) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 9150422813661565763608) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151175) (lf 8855446079352376918102) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 7231925398996240449556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971768328) (lf 927843788759089210) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 8264979100320919928860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 860280998322323492) (lf 138553499295962) (lf 138553499295962)) (node (lf 9482761497348356702400) (lf 7748524314949199642662) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 87971199090824) (lf 1135024766928781398) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564855) (lf 8265069182209072152622) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 945864786217418822) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 8560280145480326545468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 9150512881256066826256) (lf 10805780625) (lf 10805780625)) (node (lf 13893165199) (lf 8265105220901695832128) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 6567806579146423091212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 878307490923020316) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 1080973871933161496) (lf 11745452199) (lf 11745452199)) (node (lf 6510272537) (lf 860277697908342792) (lf 6510272537) (lf 6510272537)) (node (lf 1153060609606975708) (lf 9002893894868871446548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 981891934036115520) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695606) (lf 1080973872201596956) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408145) (lf 8117414167024857743410) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 14093639762) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 9003056050843736145988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 927831143100301328) (lf 4630814725) (lf 4630814725)) (node (lf 1315106069256880132) (lf 900805697581842456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131956429357200) (lf 138551887888460) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577781943) (lf 7305757406889440149516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946263557) (lf 1135014318951071772) (lf 1946263557) (lf 1946263557)) (node (lf 32439284424723) (lf 8265105198911463276568) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139083) (lf 105012756152332) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 1098968476816965668) (lf 2105535) (lf 2105535))) (node (node (lf 86321931657349) (lf 131954818441328) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 9298140883638609985564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 12819251250) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 909834881834975288) (lf 3260709) (lf 3260709))) (node (node (lf 121506840682645) (lf 7084252365015470014480) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 1135007169977614390) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 6051162634893771505672) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 9003056064037875679324) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 8855220865286147522584) (lf 1368201) (lf 1368201)) (node (lf 7852499027) (lf 1008919572671742028) (lf 7852499027) (lf 7852499027)) (node (lf 140754200461544) (lf 8560280119092047478796) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 5301985295) (lf 5301985295)) (node (lf 12684927125) (lf 900815593455075356) (lf 12684927125) (lf 12684927125)) (node (lf 51133398229021) (lf 882786897200971796) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 765703199876530214) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 138551552344140) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 9297996778346138517550) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 14966816828) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 1098999263142838328) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 9297942718657935556624) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1117002671233892410) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 990866690986672136) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 1008916277358231568) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 1117002671636545600) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 7231862344203410636812) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004103) (lf 1008895936929988632) (lf 13490004103) (lf 13490004103)) (node (lf 2885984269) (lf 7600923333064909127704) (lf 2885984269) (lf 2885984269)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619388) (lf 945837291111645204) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731940489) (lf 1080966176089964602) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 900825489059872796) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 882795693293994020) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 6936777505910978658346) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 8265105211006091182126) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 13289119814) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 9003056046445689634876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 9150548910053085855760) (lf 15100813457) (lf 15100813457)) (node (lf 16174932169) (lf 8855446067257749012544) (lf 16174932169) (lf 16174932169)) (node (lf 1135043461982863588) (lf 7231925394598193938444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 927831143905607708) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 963853888912982040) (lf 16040452263) (lf 16040452263)) (node (lf 991257) (lf 891787499385962504) (lf 991257) (lf 991257)) (node (lf 1139548161054572732) (lf 115458653700116) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 1080971125838446656) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 963856087936237596) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 105014769418282) (lf 843877) (lf 843877)) (node (lf 3522835) (lf 9002893911361545863218) (lf 3522835) (lf 3522835))) (node (node (lf 85837127663781805736280084) (lf 6862873421732043227152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 7600923349557583544374) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081641) (lf 1044956066809110620) (lf 16712081641) (lf 16712081641)) (node (lf 3244363) (lf 120959567364166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 981891930814890000) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8855139800492854706200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7718199315) (lf 1080981571735781462) (lf 7718199315) (lf 7718199315)) (node (lf 8121131113) (lf 103363488743436) (lf 8121131113) (lf 8121131113))) (node (node (lf 86321394720901) (lf 878307492130979886) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856883) (lf 8265123213309972791320) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 7748515306650433257508) (lf 2056383) (lf 2056383))) (node (node (lf 702645114753925252) (lf 113262784528460) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 9150666010240467468316) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 108858027065400) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 13153894456) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 8264843985735028801552) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 9298167919530025418806) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 8117197971152999383048) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 1908901) (lf 7084369463003828371480) (lf 1908901) (lf 1908901)) (node (lf 7852417045) (lf 1117010363385823308) (lf 7852417045) (lf 7852417045)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 109963377139766) (lf 11745222795) (lf 11745222795)) (node (lf 103366039732372) (lf 8855220867485170778140) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510321693) (lf 945860935041040404) (lf 6510321693) (lf 6510321693)) (node (lf 8657969217) (lf 891803990382542886) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 1008919577168183374) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 9150449847353957941294) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099005867796758692) (lf 945863686705791044) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359031) (lf 7453367414664683094076) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614215221262) (lf 9150404794865009737744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 1135009369000869946) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 7748515291257270468616) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 927820693310636048) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 981890277923455040) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 6272640659568023879692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490069641) (lf 1116999920173121560) (lf 13490069641) (lf 13490069641)) (node (lf 164929563033612) (lf 8855301930079440338968) (lf 164929563033612) (lf 164929563033612)) (node (lf 999917328870719638) (lf 9150666044325327929434) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498824769596) (lf 1098959680723943444) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1187977) (lf 109964250579008) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161190) (lf 8855301932278463594524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935))) (node (node (lf 10537361547) (lf 1080987066810892384) (lf 10537361547) (lf 10537361547)) (node (lf 12953559201) (lf 8855446057362144362542) (lf 12953559201) (lf 12953559201)) (node (lf 1621361843598311524) (lf 990902975072010314) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178821) (lf 7748542345840383574084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 9150593946049359642640) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 9298239982621621616704) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 846753699786588172) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 981891931620196380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581231) (lf 1116976278525280280) (lf 1581231) (lf 1581231)) (node (lf 67626206978123) (lf 12818907144) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 134150351650836) (lf 1007727) (lf 1007727))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1116978477548535836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 891806191083634730) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 134152364916786) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 7600743184681767469072) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 109963377213494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 15570821224) (lf 7181262891) (lf 7181262891)) (node (lf 3490125) (lf 9002956974950468698186) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 1116999919636250640) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 6862972505321892069400) (lf 11745419399) (lf 11745419399)) (node (lf 981902380672499858) (lf 1080983770759037018) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 107761535320076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771571798154) (lf 927848737299611694) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308986035) (lf 8855446045267516456984) (lf 16308986035) (lf 16308986035)) (node (lf 6510321755) (lf 14966423564) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 111061680865316) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 119859854393420) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 8264961095818015064110) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 127556167467064) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 990902974870536248) (lf 3375405) (lf 3375405))) (node (node (lf 6936696433977169445004) (lf 6862972500923845558288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 864793388137316410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194287) (lf 7231790284410349322248) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 109964250251288) (lf 13356032135) (lf 13356032135)) (node (lf 3959808043) (lf 8264961083723387158552) (lf 3959808043) (lf 3959808043)) (node (lf 958533) (lf 1080987063388209228) (lf 958533) (lf 958533)) (node (lf 16980599019) (lf 7748371182666264117268) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1008906383028650038) (lf 13892968591) (lf 13892968591)) (node (lf 134153036398740) (lf 900819991501651996) (lf 134153036398740) (lf 134153036398740)) (node (lf 8389369933) (lf 990873288258060308) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 7748479278952925855782) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825410057) (lf 1117005970372755534) (lf 3825410057) (lf 3825410057)) (node (lf 16980091037) (lf 963880283097710638) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 9002893916859104002108) (lf 3211577) (lf 3211577))) (node (node (lf 1564833) (lf 8855274904083629555728) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 8855446063959214129210) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952553) (lf 120955406614536) (lf 17248952553) (lf 17248952553)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 7896134284241535614992) (lf 10805813401) (lf 10805813401)) (node (lf 13893198023) (lf 1135012667535753280) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 7305658327697637818380) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885787659) (lf 819744752848519196) (lf 2885787659) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 927851484602286104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794711) (lf 9298276037806919712880) (lf 794711) (lf 794711)) (node (lf 141304224719069) (lf 7748515297854340235284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422773267) (lf 927848738507571264) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 927851484870721564) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 11006631972) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 127554758180906) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 1135030262339436640) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 9298239972726016966702) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 990907373118521426) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 878307490117713936) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 9298275985030361579536) (lf 1368227) (lf 1368227)) (node (lf 131956429406408) (lf 119860189937740) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712130743) (lf 1044912086343680012) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957189) (lf 1080971123422527516) (lf 1140957189) (lf 1140957189)) (node (lf 1974465) (lf 8855364980474223640600) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 860268902083624972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 882795691481956388) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 113263120769102) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 8855401011470265925660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 11409285162) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1044938474622779448) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230797) (lf 8855121781696298680336) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1117002670965456950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 16376127604) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 120960372670546) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 878287699444989976) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 7600842268271616311320) (lf 100617059360903) (lf 100617059360903)) (node (lf 680005) (lf 1135030264822464608) (lf 680005) (lf 680005)) (node (lf 1153058410315284712) (lf 7748542315054057996300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140973579) (lf 1008913530592428078) (lf 1140973579) (lf 1140973579)) (node (lf 16443220147) (lf 9298239960631389061144) (lf 16443220147) (lf 16443220147)) (node (lf 6241869901) (lf 105013293023252) (lf 6241869901) (lf 6241869901)) (node (lf 8658067577) (lf 127554355527716) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429659287) (lf 131954482479180) (lf 14429659287) (lf 14429659287)) (node (lf 8389140541) (lf 837765193303277614) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 882808887433527356) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 14093533240) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 7895990169053459496976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012103) (lf 9298023806540972556346) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 9739988966106397196292) (lf 927825091356811288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 837753098675372056) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241689621) (lf 1135039055815114828) (lf 6241689621) (lf 6241689621)) (node (lf 16846315707) (lf 7305658332095684329492) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 864793393975787578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 7084387479601361141788) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218715) (lf 9932890132) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018049) (lf 7305793449980110340134) (lf 17249018049) (lf 17249018049))) (node (node (lf 720660063086346376) (lf 1008923975214694486) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516151) (lf 1135017068938100782) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 13154115652) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 111063291478076) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 7600923328666862616592) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 9298239979323086733370) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219)) (lf 3441009))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 927851484065415184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688581) (lf 981894682815184960) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122371432583) (lf 963877532842246168) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 9297996766251510611992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7986667591) (lf 9150593984532266614870) (lf 7986667591) (lf 7986667591)) (node (lf 2072701) (lf 7748434233061047418900) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 963877535123947578) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 860285396368900132) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1008926174237950042) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 8855364992568851546158) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1004418178912763974) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 120958896275516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 12953329817) (lf 9298086833846011674640) (lf 12953329817) (lf 12953329817)) (node (lf 16040714383) (lf 9150548936441364922432) (lf 16040714383) (lf 16040714383)) (node (lf 16980582645) (lf 6936741460621285212172) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 109964250284060) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 1117002668952191000) (lf 11745452175) (lf 11745452175)) (node (lf 8120885273) (lf 738665112055087112) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609606975676) (lf 7748542319452104507412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013707411) (lf 1008911880586788928) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262908952) (lf 1117002669220626460) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 17248821469) (lf 1004418176765280294) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 7748515314347014651954) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 5756068777307456864272) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 14966997074) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 134153572876356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 927848735286345744) (lf 9463472261) (lf 9463472261)) (node (lf 1351813) (lf 702645109854011416) (lf 1351813) (lf 1351813)) (node (lf 6107619411) (lf 1117005970708299854) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 7748479264659274694668) (lf 16577650871) (lf 16577650871))) (node (node (lf 5167620109) (lf 819750800632234030) (lf 5167620109) (lf 5167620109)) (node (lf 63225878437907) (lf 8855401009271242670104) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733373595) (lf 882810539720867852) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 7231970443788607258660) (lf 2056439) (lf 2056439))) (node (node (lf 10537345173) (lf 136352865214584) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 8855446047466539712540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 105015977410616) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 945863679390810168) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638221) (lf 900805697044971536) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 9150512902146787754038) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 630578718380752904) (lf 7584211047) (lf 7584211047)) (node (lf 3408215) (lf 134155988795496) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 837759151089598488) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 9150368770466037219352) (lf 1908903) (lf 1908903)) (node (lf 6241804309) (lf 1117005965339246668) (lf 6241804309) (lf 6241804309)) (node (lf 2056315) (lf 120955675049996) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 864791194952532022) (lf 9731956875) (lf 9731956875)) (node (lf 16443220133) (lf 783712102170083356) (lf 16443220133) (lf 16443220133)) (node (lf 68725718605853) (lf 1004410478975811604) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 6936741474914936373286) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 963883583041880142) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 900825490267832366) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 891820484734795844) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 15570108472) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 1135017069743407162) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 9127264264) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 1080973871396290576) (lf 6509830173) (lf 6509830173)) (node (lf 1495237412451287052) (lf 1135017070146060352) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268778629) (lf 1008889885857701912) (lf 10268778629) (lf 10268778629)) (node (lf 4093992973) (lf 7896071238244798824472) (lf 4093992973) (lf 4093992973)) (node (lf 135804116164759) (lf 9298276023513268551766) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658288700) (lf 990873288056438804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805715085) (lf 1116994973108994106) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 864776895462899740) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295900) (lf 891817740586237988) (lf 138553499295900) (lf 138553499295900)) (node (lf 3293443) (lf 846770192461004842) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 1117012567442522202) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268288241696) (lf 8855401021365870575662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 13288333382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506497) (lf 134153036005436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 9298122862643030704144) (lf 15101075617) (lf 15101075617)) (node (lf 13893181585) (lf 9150593972437638709312) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 8117369110137863028748) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 981868287690899480) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967193) (lf 945860934235734024) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609204125884) (lf 9002956945263654748180) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013756563) (lf 1116998268757737507) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 981870486714155036) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 7748542335944778924082) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 7084234350616960499728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357748953282) (lf 8265006136212335362102) (lf 125357748953282) (lf 125357748953282)) (node (lf 16175145161) (lf 14764728412) (lf 16175145161) (lf 16175145161)) (node (lf 3293515) (lf 127556637229126) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 1008895936393117712) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 9150287705672744402968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 1117010368754810966) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 9002857861673805905932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 109962841055278) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 8855419023669752184856) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 1044940126306500620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 107763145932836) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 117658683621452) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 9298239962830412316700) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 115461539381304) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1098986069003108408) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 9150666024534118629430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194347) (lf 76974940848136) (lf 16175194347) (lf 16175194347)) (lf 3342681))) (node (node (node (lf 13355835527) (lf 109961363611672) (lf 13355835527) (lf 13355835527)) (node (lf 1908873) (lf 900819991233216536) (lf 1908873) (lf 1908873)) (node (lf 761925) (lf 1008926169741606988) (lf 761925) (lf 761925)) (node (lf 8255332411) (lf 134149814779916) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 100066497495094) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513444) (lf 9150368772665060474908) (lf 134153036513444) (lf 134153036513444)) (node (lf 68725987057741) (lf 945837291984273428) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657838145) (lf 945847186716295206) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677893641) (lf 1008919579315667022) (lf 1677893641) (lf 1677893641)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7748515319844572790844) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 7084387473004291375120) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 9298086856935755857978) (lf 58829174317131) (lf 58829174317131)) (node (lf 202318730371176) (lf 107761266884616) (lf 202318730371176) (lf 202318730371176)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 1008885487811264528) (lf 4362346513) (lf 4362346513)) (node (lf 12322848423038629232654) (lf 1008911876090331200) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2007157) (lf 747674507715854348) (lf 2007157) (lf 2007157))) (node (node (lf 13490135177) (lf 1134996726496591896) (lf 13490135177) (lf 13490135177)) (node (lf 164930771042316) (lf 9150449835259330035736) (lf 164930771042316) (lf 164930771042316)) (node (lf 1108007568553951382) (lf 9150666047623862812768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 7231970434992514236436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 105564055633984) (lf 1319057) (lf 1319057)) (node (lf 1107989974220161174) (lf 9150449837458353291292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778319) (lf 990882084351082532) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 108863060230186) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 1080987068958376032) (lf 12550643867) (lf 12550643867)) (node (lf 17248559293) (lf 9150593962542034059310) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098150) (lf 13557555274) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195205) (lf 111063828348996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 9298167898639304491024) (lf 352291) (lf 352291)) (node (lf 16175079625) (lf 9298276011418640646208) (lf 16175079625) (lf 16175079625)) (node (lf 16712130803) (lf 882782497342423052) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 1008895937198424092) (lf 1155085) (lf 1155085)) (node (lf 1433745) (lf 1134990677303197720) (lf 1433745) (lf 1433745)) (node (lf 51133398212635) (lf 9127583752) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 91270471270436) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1134992876326453276) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 945860936517435434) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 882808885621522488) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 7895891089861657165840) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 927851486615552054) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 15570108511) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 120959835799626) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 1134996725959720976) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 7084333434206809341976) (lf 15503581351) (lf 15503581351)) (node (lf 1089988771729391762) (lf 1117012567778066522) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 9002893890470824935436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85771370446980) (lf 963865988708352046) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 9150593950447406153752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 860277698713649172) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958079) (lf 115459727441956) (lf 1958079) (lf 1958079))) (node (node (lf 10268893331) (lf 123156241842252) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 9150404811357684154414) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1564728) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 13556596792) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 7084333429808762830864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 7600923351756606799930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 7748299118475156291592) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 83567984271384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 8855256894083166552088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565269) (lf 1117015860944044108) (lf 565269) (lf 565269)) (node (lf 16980599003) (lf 8560027921910960783380) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 1080963977066709046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 819740899189112860) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 1004423673115541524) (lf 6241755165) (lf 6241755165)) (node (lf 17249050817) (lf 8117414160427787976742) (lf 17249050817) (lf 17249050817))) (node (node (lf 84122774184073) (lf 1135020366734786638) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671898730652) (lf 1008916279371497518) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 1044942878508122180) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 7453376421863937851452) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 9297996761853464100880) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 9150593969139103825978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 127552476479496) (lf 1974505) (lf 1974505)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 8043708236831480463376) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 8265069192104676802624) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 8117315066942334484492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 963880281621315608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 991319) (lf 860264503768612872) (lf 991319) (lf 991319)) (node (lf 141304224719037) (lf 8117450179329202356244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 963875884313002048) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 963880281889751068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 14966620196) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 134151828045866) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 1135030264486920288) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 9298276001523035996206) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 1004423677276291154) (lf 16712016103) (lf 16712016103)) (node (lf 3211591) (lf 120959433146436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 109962102702096) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 123159128375440) (lf 123158724870220) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577880279) (lf 9395699724) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946296333) (lf 1116982328255512604) (lf 1946296333) (lf 1946296333)) (node (lf 1974417) (lf 9150512885654113337368) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 860277698176778252) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 990882084149461028) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 117661167542358) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 9150548916650155622428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 12616958008) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730843) (lf 9150269686876188377104) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 1135017069474971702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 9003002015344788996178) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 783709901133471768) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 7895990173451506008088) (lf 127005875364007) (lf 127005875364007)) (node (lf 958547) (lf 1117024662405972080) (lf 958547) (lf 958547)) (node (lf 140754200477940) (lf 111060070252556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140973575) (lf 1080959579020197934) (lf 1140973575) (lf 1140973575)) (node (lf 12013838485) (lf 9298275989428408090648) (lf 12013838485) (lf 12013838485)) (node (lf 8389369947) (lf 81370236256276) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 9003056033251550101540) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 136350381572172) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 8264979110216524578862) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 891816086688284732) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 1098993765584617528) (lf 3408175) (lf 3408175))) (node (node (lf 8117414157133615890572) (lf 8264925050528321617936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512009) (lf 109963645648954) (lf 13490512009) (lf 13490512009)) (node (lf 16040714415) (lf 93467615510536) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 1188959098322862084) (lf 927825091357073432) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 8043618169236979400728) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852498965) (lf 1135043453861691468) (lf 7852498965) (lf 7852498965)) (node (lf 16846250203) (lf 91269397528596) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224988445433233416) (lf 878307492936286266) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 900822190524940316) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709890977949) (lf 14966489108) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 8560172046994641551398) (lf 17248952545) (lf 17248952545))) (node (node (lf 87971199107220) (lf 1008923977362178134) (lf 87971199107220) (lf 87971199107220)) (node (lf 516143) (lf 1008901980485681198) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 8117513251714218213436) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 8265006115321614434320) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 9298276008120105762874) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 7453151215494289850380) (lf 7718199347) (lf 7718199347)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 963880281084444688) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 1008916280579457088) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 738667308461096972) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268778631) (lf 981891931351760920) (lf 10268778631) (lf 10268778631)) (node (lf 8633913991695749628042) (lf 900825488791437336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038389123694614) (lf 9298167937122211463254) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727732084797) (lf 846758097833099284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1187983) (lf 1008908582051905594) (lf 1187983) (lf 1187983)) (node (lf 93696104730988573316399126) (lf 9150422815860589019164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135030266232520860) (lf 105014366765092) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 1946378251) (lf 1008926176385433690) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 9150512897748741242926) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 990900776048754758) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 9003002003250161090620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 15100813465) (lf 8265105194513416765456) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092016033906830) (lf 8265123235300205346880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 93467883945996) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 89620667269148) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 1135017067461705752) (lf 16040452267) (lf 16040452267)) (node (lf 991329) (lf 882810539452432392) (lf 991329) (lf 991329)) (node (lf 9445872513900345000124) (lf 111060607123476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161191059) (lf 1008913531800387648) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058732695576) (lf 1135017067730141212) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15101304993) (lf 12819152934) (lf 15101304993) (lf 15101304993)) (node (lf 3490065) (lf 8560172053591711318066) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 6420151563962208682000) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 900825490804703286) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 1098993770618060882) (lf 15638241481) (lf 15638241481)) (node (lf 3162443) (lf 111063962566726) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 963877532305375248) (lf 10000343173) (lf 10000343173)) (node (lf 1876133) (lf 7895909108658213191704) (lf 1876133) (lf 1876133)) (node (lf 7718264915) (lf 1135020369217814606) (lf 7718264915) (lf 7718264915)) (node (lf 9150697582724241866934) (lf 8117414146134136815628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000833945388945089052676) (lf 837765199141748782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920813158002606098) (lf 9150548914451132366872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 7748479277853414228004) (lf 2056431) (lf 2056431))) (node (node (lf 10268876933) (lf 138551888470140) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 9150593952646429409308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 107764957872184) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 990899676335603768) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682637) (lf 702640711807500304) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 8855446061760190873654) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 6936606350433440595976) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 878304192119652376) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 9297942723055982067736) (lf 15637733513) (lf 15637733513)) (node (lf 7852417093) (lf 1135020364117164108) (lf 7852417093) (lf 7852417093)) (node (lf 8389615723) (lf 9003001976861882023948) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956871) (lf 878307492667850806) (lf 9731956871) (lf 9731956871)) (node (lf 16443220117) (lf 7600842270470639566876) (lf 16443220117) (lf 16443220117)) (node (lf 6510321741) (lf 891817739512496148) (lf 6510321741) (lf 6510321741)) (node (lf 8658034753) (lf 93469628776486) (lf 8658034753) (lf 8658034753))) (node (node (lf 7896026202252887867526) (lf 981897979403911246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 7600923345159537033262) (lf 12685107357) (lf 12685107357)) (node (lf 16443547813) (lf 1004411581708681284) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 16375513144) (lf 3195187) (lf 3195187))) (node (node (lf 188431) (lf 900819990696345616) (lf 188431) (lf 188431)) (node (lf 1044945627757707400) (lf 1080966172667117626) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317723713640) (lf 103363220307976) (lf 202317723713640) (lf 202317723713640)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1117002668415320080) (lf 2214797329) (lf 2214797329)) (node (lf 1495245658989871116) (lf 927847081589702720) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16846315699) (lf 8117306059743079727116) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490004101) (lf 1008913529116033048) (lf 13490004101) (lf 13490004101)) (node (lf 4093943821) (lf 8043645190834743672856) (lf 4093943821) (lf 4093943821)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 1044916484390191124) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10805715085) (lf 1135009371618508858) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 7600923335263932383260) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 891802892548751396) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 11408965674) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 9150548926545760272430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 14966898758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 7453376426261984362564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 8265006124671490523280) (lf 8265123208911926280208) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16175079631) (lf 9298167925027583557696) (lf 16175079631) (lf 16175079631)) (node (lf 8121147479) (lf 8560090967907697573900) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 1008889885857775640) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248956272664) (lf 945830694914506760) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1056891) (lf 9003001981259928535060) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 1116998271643877440) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1008892084881031196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 882798991828877354) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 9002956961756329164850) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 900803498021683216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 109964384813188) (lf 8855301946572114755638) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712016073) (lf 14967079004) (lf 16712016073) (lf 16712016073)) (node (lf 3342667) (lf 134153707094086) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 9297861658262689251352) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 1135024767264325718) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 7453367388276404027404) (lf 8121131065) (lf 8121131065))) (node (node (lf 702640716170477700) (lf 95668450983982) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308953267) (lf 9150566928849641881624) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 12818939916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 9002893903664964468772) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 117660831105100) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 115455096930360) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 945864778902454328) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 9298276005921082507318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 6051198663690790535176) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 109962102767640) (lf 11208417415) (lf 11208417415)) (node (lf 127554490237064) (lf 819738700165857304) (lf 127554490237064) (lf 127554490237064)) (node (lf 958557) (lf 1117012562409111628) (lf 958557) (lf 958557)) (node (lf 8255135803) (lf 738671706507608084) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 107214598144054) (lf 11745222791) (lf 11745222791)) (node (lf 134153036513428) (lf 9297942725255005323292) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555702301) (lf 1004418175557320724) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050873) (lf 990883183661088806) (lf 17249050873) (lf 17249050873))) (node (node (lf 3825410069) (lf 1080977171206242382) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 109962840342574) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 1004418178778546244) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 8117450201319434911804) (lf 3506487) (lf 3506487))) (node (node (lf 1319063) (lf 900822189719633936) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 8265105217603160948794) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194345) (lf 111059801817096) (lf 16175194345) (lf 16175194345)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 6509830161) (lf 1116971880478769168) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 1080969471202000960) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 6936723446222775697420) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7379382255801213173892) (lf 1135014318682636312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 164930770993164) (lf 9298023787849274884120) (lf 164930770993164) (lf 164930770993164)) (node (lf 1108007568553853078) (lf 9298240000213807661152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245757) (lf 7748479269057321205780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 107215269232704) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 9298023790048298139676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 1044940127917113380) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 111062083518506) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 1117015863829921888) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 9298167915131978907694) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361844068098148) (lf 13556768842) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293509) (lf 8117513256112264724548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 837759150552727568) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 9150666003643397701648) (lf 417827) (lf 417827)) (node (lf 15101141137) (lf 113263120072780) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 909804095509299212) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957195) (lf 1008913529384468508) (lf 1140957195) (lf 1140957195)) (node (lf 1974447) (lf 7896134288639582126104) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961290) (lf 14966390792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974959) (lf 93469494558756) (lf 974959) (lf 974959))) (node (node (lf 1946329107) (lf 13423108172) (lf 1946329107) (lf 1946329107)) (node (lf 138001394393267) (lf 8855364982673246896156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 1044940128319766570) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 945859281344233528) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230805) (lf 8043465042451602014224) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1008916279908368438) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 15571083368) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 127556905664586) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 702645107102547992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 900815593186639896) (lf 12282290311) (lf 12282290311)) (node (lf 1089990970752647314) (lf 1080987069293920352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283625) (lf 7453376395475658784780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85771571798148) (lf 981891932828155950) (lf 85771571798148) (lf 85771571798148)) (node (lf 12685041829) (lf 9298167903037351002136) (lf 12685041829) (lf 12685041829)) (node (lf 68725987057755) (lf 738671709124853780) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 9002956954059747770404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893319) (lf 123158389325900) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 7084387489496965791790) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 134153237332024) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 1098989367538040888) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939732) (lf 900815592649768976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512069) (lf 8265006138411358617658) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 81372987424776) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 1122313) (lf 89620398833688) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 9297978751853001097240) (lf 102816082649227) (lf 102816082649227)) (node (lf 958485) (lf 1135030259721961548) (lf 958485) (lf 958485)) (node (lf 16980598971) (lf 90169885884436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 1116999922186387510) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 1044940126843371540) (lf 8389369885) (lf 8389369885)) (node (lf 17249018097) (lf 103365233573926) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 1135020368882270286) (lf 88520954912905) (lf 88520954912905)) (node (lf 532543) (lf 1080973873409556526) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (node (lf 3309881) (lf 108864268189756) (lf 3309881) (lf 3309881))) (node (node (lf 1269911) (lf 900825488254566416) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 6051198665889813790732) (lf 2105585) (lf 2105585)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 8265069165716397735952) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 9150512907644345892928) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 8560036924712169029644) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 878304192388087836) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 981894680130830360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 712729) (lf 860268901815189512) (lf 712729) (lf 712729)) (node (lf 141304224522429) (lf 8560172037099036901396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 82814444134824463330082835) (lf 963877535526600768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 981894680399265820) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 1098983323445657636) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7231970451485188653106) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 1135039058432458864) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 7084387493895012302902) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 1044950575089516626) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 9003002007648207601732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 89619861962768) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 131955221397648) (lf 131954818023500) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880247) (lf 1098955282677432332) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 1116999920441557020) (lf 42333143965709) (lf 42333143965709)) (node (lf 131954281660560) (lf 9298086838244058185752) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 1004393985764278284) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1044925280483213348) (lf 2105583) (lf 2105583))) (node (node (lf 10268876947) (lf 119860190535770) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 9298122869240100470812) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 945860937054306354) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1098981670956531768) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 9297843639466133225488) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 1008906378532192310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764498567338) (lf 16376389748) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227987) (lf 134154512400466) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4764803079) (lf 783715955561054232) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 8043564126041450856472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 679957) (lf 1135039060915486832) (lf 679957) (lf 679957)) (node (lf 136905708437736) (lf 115458116829196) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3154255887) (lf 1116988376039227438) (lf 3154255887) (lf 3154255887)) (node (lf 16443138213) (lf 6862972507520915324956) (lf 16443138213) (lf 16443138213)) (node (lf 6241869853) (lf 860290892853379092) (lf 6241869853) (lf 6241869853)) (node (lf 8658067553) (lf 134151425392676) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 136352529055820) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 8855274920576303972398) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 12819333180) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 1044956066809086008) (lf 3457327) (lf 3457327))) (node (node (lf 270363) (lf 8855220860888101011472) (lf 270363) (lf 270363)) (node (lf 15638012101) (lf 1008916280176803898) (lf 15638012101) (lf 15638012101)) (node (lf 8855513644349823500462) (lf 7231925392399170682888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))) (node (node (node (lf 1188963496369373188) (lf 927848735823216664) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 837765199679471754) (lf 8264979098121896673304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852302357) (lf 9150548944137946316878) (lf 7852302357) (lf 7852302357)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784716) (lf 102265520750650) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 837755297698627612) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1098983322371915796) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 107763280150566) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122707067016) (lf 1080981571400237142) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581247) (lf 1080959575597350958) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 115461338054716) (lf 3473723) (lf 3473723))) (node (node (lf 1237135) (lf 9150449830861283524624) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 109964048302144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395719213236274) (lf 8117234002149041668108) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 981894679593959440) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 1080973874617516096) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 6936714439023520940044) (lf 16577880275) (lf 16577880275))) (node (node (lf 110511187370119) (lf 1008889885857439768) (lf 110511187370119) (lf 110511187370119)) (node (lf 4093992997) (lf 864774696439644184) (lf 4093992997) (lf 4093992997)) (node (lf 135804116164807) (lf 9150666042126304673878) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 882786895388934164) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731940489) (lf 1008913531397734458) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 882810541331480612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 801734195918815274) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 1080983768276009050) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 9298086850338686091310) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1044943972181205062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 127555966140476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 8855401004873196158992) (lf 12953329809) (lf 12953329809)) (node (lf 15101190345) (lf 9150566950839874437184) (lf 15101190345) (lf 15101190345)) (node (lf 16980549861) (lf 6936777489418304241676) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 107212853313564) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 927825091357147160) (lf 11745419407) (lf 11745419407)) (node (lf 794649) (lf 882780300131205128) (lf 794649) (lf 794649)) (node (lf 1153060609606779068) (lf 8117513229723985657876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 927827290380402716) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522833) (lf 107764085456946) (lf 3522833) (lf 3522833))) (node (node (lf 85837127537679366701088780) (lf 6715299469142098378768) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 1099000918718709842) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195211) (lf 8117513257211776352326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 981874338628845584) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1008923977697722454) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 8560136003903971360780) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 864786796906020910) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 9298122867041077215256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 945860934504169484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 103365099356196) (lf 2056415) (lf 2056415))) (node (node (lf 10537312389) (lf 113260637044812) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 9298167905236374257692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 107758515421240) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1044942872669356088) (lf 3162407) (lf 3162407))) (node (node (lf 121508719763613) (lf 7600761199080276983824) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 9150593966940080570422) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 7231754255613330292744) (lf 7584210991) (lf 7584210991)) (lf 3473751))) (node (node (node (lf 13355786375) (lf 864780748853870616) (lf 13355786375) (lf 13355786375)) (node (lf 1351817) (lf 6863008534118911098904) (lf 1351817) (lf 1351817)) (node (lf 5570600981) (lf 1008923970718318668) (lf 5570600981) (lf 5570600981)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 109963377033251) (lf 13892722831) (lf 13892722831)) (node (lf 16443023509) (lf 8264925057125391384604) (lf 16443023509) (lf 16443023509)) (node (lf 8389402717) (lf 891794096455729172) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 882796790993584166) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 981897981551394894) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 8265006131814288850990) (lf 16980091067) (lf 16980091067)) (node (lf 15369543845) (lf 909834883244310596) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 7305793462074738245692) (lf 3326259) (lf 3326259))) (node (node (lf 516111) (lf 8264961079325340647440) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 1116994970222952506) (lf 1663051) (lf 1663051)) (node (lf 202318730371182) (lf 7305793433487435923464) (lf 202318730371182) (lf 202318730371182)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 1135017066924834832) (lf 4362346521) (lf 4362346521)) (node (lf 1495245658989821964) (lf 963875879145537600) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268844169) (lf 1080971123154092056) (lf 10268844169) (lf 10268844169)) (node (lf 164930771042340) (lf 8265006119719660945432) (lf 164930771042340) (lf 164930771042340)) (node (lf 1108007568553951430) (lf 9298167939321234718810) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675216444) (lf 9932570644) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1187981) (lf 109964049014848) (lf 1187981) (lf 1187981)) (node (lf 855784546461073558) (lf 8265006121918684200988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778331) (lf 945860936114782244) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 103365502009386) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 9298122879135705120814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621357445551800420) (lf 1099000917913403462) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 8855446040869469945872) (lf 303139) (lf 303139)) (node (lf 15101190289) (lf 9150666030031676768320) (lf 15101190289) (lf 15101190289)) (node (lf 8121147447) (lf 97865930522636) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 981874339434151964) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1080947480969445400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 1044909887320743944) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 127553281785876) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 1116999922857476160) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1080949679992700956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 891817740988891178) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 127555295051826) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736230924) (lf 684626313297985552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 9298023804341949300790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 1099000919389798492) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391821) (lf 115462277578826) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 1080953530431176720) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 6715398552731947221016) (lf 12282355879) (lf 12282355879)) (node (lf 1089990970954113218) (lf 1008926176720978010) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121032761) (lf 7748515293456293724172) (lf 8121032761) (lf 8121032761))) (node (node (lf 79174300680324) (lf 107214061273134) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 9298140881439586730008) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 9396019212) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 108862657576996) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 119857706909772) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 7084369475098456277038) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 120952655151160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 13288128568) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730829) (lf 9297861653864642740240) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 900825491073138746) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 6936642379230459625480) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 109961363873816) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 7600878297068635340824) (lf 1400875) (lf 1400875)) (node (lf 761877) (lf 1135026961187029068) (lf 761877) (lf 761877)) (node (lf 16980599027) (lf 7231862348601457147924) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 963870386754863158) (lf 13892706439) (lf 13892706439)) (node (lf 134152365310100) (lf 7084369465202851627036) (lf 134152365310100) (lf 134152365310100)) (node (lf 68725987057693) (lf 990896931314827284) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 11140530214) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825475609) (lf 1080977173353726030) (lf 3825475609) (lf 3825475609)) (node (lf 139101174472861) (lf 927851486078681134) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 990899682979577924) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 107764756545596) (lf 3178809) (lf 3178809))) (node (node (lf 1319055) (lf 8264979093723850162192) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 9298122885732774887482) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 9002956938666584981512) (lf 1974511) (lf 1974511)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 6510092321) (lf 1134986279256686608) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 1116998268757835840) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389599349) (lf 7231871351402665394188) (lf 8389599349) (lf 8389599349))) (node (node (lf 1138699) (lf 783715955829489692) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 109961363947544) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 103364025614356) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 927847087293972544) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 109961632383004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 12819136548) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 120957688315946) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 9150666020136072118318) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 14966931530) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 115461874925636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 9298239956233342550032) (lf 1351843) (lf 1351843)) (node (lf 16174882961) (lf 117661166649420) (lf 16174882961) (lf 16174882961)) (node (lf 16712130775) (lf 990868890009927692) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143932939) (lf 1080953531236483100) (lf 42333143932939) (lf 42333143932939)) (node (lf 1581201) (lf 8265069170114444247064) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 97867541135396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946361877) (lf 13423370316) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 8265105201110486532124) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 12819185706) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 990895278289027128) (lf 3473695) (lf 3473695))) (node (node (lf 103914386186381) (lf 8264825971336519286800) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504854511682) (lf 1080973873946427446) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1099005865245966440) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 134153975529546) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 734172511369134104) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 783709903146827800) (lf 15503646887) (lf 15503646887)) (node (lf 761939) (lf 1117015866312949856) (lf 761939) (lf 761939)) (node (lf 1153058410315284712) (lf 108861046964236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 12685041813) (lf 9150666008041444212760) (lf 12685041813) (lf 12685041813)) (node (lf 53332555816989) (lf 860280997248581652) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 120957285662756) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 131952334995532) (lf 12282175639) (lf 12282175639)) (node (lf 4362575901) (lf 900822191732899886) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 882810542942093372) (lf 7047258149) (lf 7047258149)) (node (lf 3506477) (lf 990907372917112888) (lf 3506477) (lf 3506477))) (node (node (lf 8117414157133615939724) (lf 783705505100316688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 90169080578056) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 107212584878104) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 7084387477402337886232) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852499013) (lf 1117024657037197388) (lf 7852499013) (lf 7852499013)) (node (lf 16846315739) (lf 7231871355800711905300) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 1135007172595253302) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 9297978754052024352796) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718491165) (lf 1044916484390510612) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018081) (lf 9002857875967457067046) (lf 17249018081) (lf 17249018081))) (node (node (lf 720660063086346376) (lf 981902379597906006) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516155) (lf 1117002670428586030) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 13154902084) (lf 16577798375) (lf 16577798375)) (node (lf 3326265) (lf 7748542341442337062972) (lf 3326265) (lf 3326265))) (node (node (lf 1269903) (lf 864770298393133072) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 9150666026733141884986) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 666609714423037964) (lf 1990771) (lf 1990771)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 8855364976076177129488) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 9298086860234290741312) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 91268860657676) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1008916277895102488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967255) (lf 666607518017028104) (lf 8120967255) (lf 8120967255)) (node (lf 139104664395965) (lf 107762072190996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659219) (lf 981890282822516800) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 1008916278163537948) (lf 66524816023577) (lf 66524816023577)) (node (lf 8657838173) (lf 882796792805621798) (lf 8657838173) (lf 8657838173)) (node (lf 3375377) (lf 7748479285549995622450) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1135043456478969976) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 900822192269770806) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1044950569250971730) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 127556503011396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 107212048007184) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 131956429406352) (lf 136352864600140) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781975) (lf 7231970430594467725324) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167521805) (lf 1134996726765027356) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 8043744270026546003992) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 765688908842614796) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 11006312484) (lf 2105567) (lf 2105567))) (node (node (lf 10537312403) (lf 123158725681248) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 8265123215508996046876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1044940128856637490) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 891820483057057848) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 6420169578360718196752) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 1116992771199696950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 127558113624156) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4765048839) (lf 783709902542848024) (lf 4765048839) (lf 4765048839)) (node (lf 1368229) (lf 8264925054926368129048) (lf 1368229) (lf 1368229)) (node (lf 6241804357) (lf 1135043458961997944) (lf 6241804357) (lf 6241804357)) (node (lf 140754200477928) (lf 9002956940865608237068) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 7084333436405832597532) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605901) (lf 882810540257738772) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067521) (lf 6567806593440074252326) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 138549404860492) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 9150422825756193669166) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 12617244732) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 14764703800) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 9150368766067990708240) (lf 270351) (lf 270351)) (node (lf 13490495625) (lf 1080973874214862906) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 846751500763332616) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 1188963496839159814) (lf 963853888912646168) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1053944579064422562) (lf 8855274908481676066840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 9150593980134220103758) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 93468420816916) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784712) (lf 107214866579514) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633159703) (lf 7896044218846057807900) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218653) (lf 1099000914557960212) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 9002893904764476096550) (lf 17248821441) (lf 17248821441))) (node (node (lf 87971199107208) (lf 1117010368419266646) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564859) (lf 1116988373153185838) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 9002956967253887303740) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 9298023783451228373008) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 927851487286640704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 8559955859918876213260) (lf 16577896691) (lf 16577896691)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p31779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe841e844978a32125a24ac5190929124e28c8492861f0e04187431387020c4a169c23d05a50a1611d828487a70e841e943cf87420f3a1e5c3a107950f361d083cc87ff0e8c1ff44018746100222ac3a508a9123e28c848e89231464248439586fa0e52293c5150a4d133628b84cc8993145c26444c78a2e131a265c5170995423e1d090bca0ef0e948475001847641da7fec5191ff93fce1c090009dff01347f94e7d80a238b273bce771cfa11cc77f476b90161daa862c2a3014e0a02861c5830af61962860c22502fd42fe032807107c942f6038858507a542ee11e86750cde0b4a076c0ed01d200aa85cc3810c72055c18950b788b611d42388e9888a70e942294e7788ea11c473b50b588d23e52859c20b0fc606a4399c78f0e6542c60c6866d088612da857c67506812b0613b83408763011c1d845cd8952129424d8ac08b9717342e5854ea15b0e040ab830e9013202c40450ab854209fa854cea108ba3e62853cead1f3a119c7dd50a58d761b0c35044538c1e114a845d08b16260d2c58250a3844a05ea229c12f08a54286549834b1501427e1d185bb0a9d42760248e1ca137145411286f10a4d0d0e1bf8342a13307ac0fa8176a12f0894293474f8f021d3a1d9c05307654256846821903ea0752849c12508a94246169802b04ea066c1a2508f8a2e1464227457f8b0615fc36a42c5846a0b12846c21902ed422e1a8835717ad42261d2812508a5421e33a8342a02f1bbc80b50858de60e52841c3a508a542062b7805d0b2201f483fc7ef0e331f5438c479986fa088c1b683948eb31e643ac507d81ba0a7a1a2c37f068941ee1bf8675068941e60c981d6a0ef16ec0578282a0eb13fc22050738aaa1642838c5d90baa153a837c3e5083e0f4a836ca0101762c5a835ca3101762d12834c4a30942315a833c17102d637da832ce631cb6100c72850638d861ae432f50618db61a2a7cdc407080a3e6a82fc37f0c0218141a047958faa1e522f8c1eb03ea05fa2f6c5f10bda1b5282ec4091b95416e1be86ff04560e5282cc6f30d4d415e2e3837b01ba0a7282ac6db0cce137c34685e720a7205440b87f6871b1b741ba821706b20e32828c5c70bcd0e2e36f838aa09f14343738520a09b40bc37686d4a09705c40b58e868ec7203c3b141819d96156c7d1417d82fa07b40c0430186f20c02824c7150f25407e1ba901ea08f00d41d45045814a0ff2821c19503220ff2820c5191fce00ac0c78202a07f1e0c81ec8210eb140ee2868521034e40e63ec872d902e1cb281bc223206b05640bf50338bd240c63cc87b2a05f19c4337854e81ab16cc2ee40d181a2004406a502d814a0ffa815c1e301f940a633984fd0d4d409e0c484b8a04b029420050238a1a085c80f852120431e2c3efc7e10fbd407e10b838ea03b01243a4802aa037055c111817ea0330dfc33e90178b961b521d7c51706fe19fc36a41db80a20eba0ecc1d903d6076a80ac5570481404e2b9805f07794046110817ea01f01ec806c73f0e2b204438a500b808604240665009821e033a330c6750da9197633086bb0cb9401e0219005820e033a801c21902f54006321816306251e963d2880f0e793ffe0ba817304053ff6321816309253fee40a88170e411cae3f9872a9fdb194c32a86d49e4b01341d74e1d8146032a6ffc3a30b7602bc1ff40079d0a0b8c7484005800e00147fe47498242047c101424981ea01dc06e87491bfe09241cf802d01aa0ecc01980310ac639d476e81cb08da3b5a6ffc249006a00cc76542499c3a092401a80311d3e0b9c16d825f1f463d247938efd0c963fb23dec5710f7a16443a3cdff0e8d092601a80311ff609247924749806600bc3a48e0e8d57146c2ed8424875b0e7c1d646a98d521ae43554ffd8bf20b127a3c15702ed3c9617382691f413bee3a587a18faa1e82124c2db1e8e001c002800104d2097c79282491df53fee1348e9c8f3320843fa47058e0a1e623dec007000215c41254749805a1d243f687bc9c2f1e646ffc80f0fd51ef601a802f0f7a385a3a4c7491bfd1d36407874c9ff31e6c3d3477782b2080a388c7110eed3fde2b783ba9c53097c70a4e1d805a1fb62b38ff48e131c243f64e1784be385a6ffc02f04be09a470e479b8e121e6a3dec035005e00c46fc8e331c520b9c7f6864b1ca51eae3d488070f791d961cf83b08e9300bc0188007000a00043d582691bfe0b9c71c8e6904930bd42fc8249058a1d2440887649feb0e7c1d94e299bf20b6c7144ff38ac20e7c1ee83ae9c5b0e7c2b183b28f5709a471682db1bfd1c3638687aa9fe31d543fe872e9e8f09a47a34fed800e000417a83231fda09227f7c80f0e8d3fb63a3880f0edd3fae0808fe98fba1c8e3fe87229fcf05740b0802a9fcb057c0ad802a9fc705540a9802a9fc3037407f41e783ce078c33483310d1a3f7e3bc882110253f761ba838c81ef02ec07b4fdb84720aac13e4ac5894e129424c8ac49fb3115c2358f429ea307b40fa81d69e833d047a284051ea13d0620384091e813f5e5588c73094231a27eac21902ae05fa7e9cf53080a3d227e8c47708be3d6a7e7ce4908123e0a7e6c64f02e22ac27e5c6c10d72064c1a14fc980d201b41014fc782ae05f27e2c04d0765373622c846b1d4d37066e08dcd005e00cc6fa4dcd9b82373401c8dbe9b8300c401b803d1b81) (ReplayFast.packedGroup 6 0x467c19851b184e2415a8d7c19303a946b636d91ab840e02ec41151a98e521ee28d3c1510c621f928d2c07501fd468e39981aaa3431cc43bf519f8ef61d6a882c1870cd244140d5519d831212da0c5c18b065d1c7638e8796a3371ac434651998b22465e3848792a32b1b243535193808a209c0155191808e0eb28c7c58107a1463639681aaa317065427d81d6a20f0a0413e85bb220d462680b880a834f04dc0d351878f9e1f628c2c7810971460e7ee81ab23031cc43c5517f81be03f28bec5c501be208a8bdc7df077944fe0c3913ea2f31d642f35177831e0644015513f86aa44fa8bac603211145ce1018307055d45c63918734a2df1f3c3da516d8dfe149a83dc19320f545ae1da8416a2d3171c3d991678fea179a8b2c5c70fba1fec2f351638d761b0c35351618dbe0d6489a515f8de219d4353515d8e3e17141f4915b8f66105231dc63b0da945661f491578b921052304c6090da945562e4829ca2a716448a8c7090e7d453e33e8344a29b19cc27c86a6a29703742e38822a293061c1a681aaa1eb0d6c87a50a9a15203f28a3c0dd01f9451627786dd0779450e1379056a283061c89fc66906611dde28c8776a27b1b7c89dcfdd0d1a44e63f98784a26f1e0425b5135842602fc8875133828204ec015513184e20cc2810c217204144be2e3910ca25b02ec893510d8dd24432895c1e3221d44a63a28796a24f037413880fd20ae449681e871ea24719b41f484b8a2433f9418a511f81c2105a88ec2070176446e06e85c722331b6c411511789de40e288ac67f099940e610580bb218e40e43ee81e30e4603f286cc5c521b1444e06e910ea2230124066510f9fba437c07e510da1ce442e86885e6a2131b6c27b81890cce0fa434690eb0971441e0cf84caa20b1a34399c7331039440e0c6866d066144060d590ffa04e03f287ec1ef03fa05e287dc157062943e6137829c9fd73fac1de502ba05606aa87bd0df1fb943d636f8fdca1e7065426550f18b8a1052877c58507a143b633384b8a1d71e0440d5039841640e2872c6db21ca431a867c6691016171c13887f5207a1de4867829c83cf19a434681e7102643a681e829c8bd7067c33f84ca8bcb17ac35785e4a1cf082487150e58fb21f743f987fb21c1438e3748fdca1c31a3435885e6a1bf1c943c550dd9fba0a543aa8788a1b71bac7ee5039a18e40e40d550218dd63f7481083bca1b3037c20a50d78ff617a286ac1870355434e33984caa1a31e3440050cf83c60cc2866c1890cce110c25b50cb877a42c63ef87fea1571c9c07f50a98f661c7a848c5c9053d41f607f90538e4e17a2823c1ab20770404813c7230e5d408e33384b6a02f414c34650158fe61f9a7fbc1fd02fd3fae34687f30fb12b0610a80bf1fd60ef2413c06100c6080a385c70b0e6d20967f590c68fcb07a43f2482381fa179c393c727100120861e08494903f199c3e8481781be03fa40ac23d21212046105903a901f42dc854480b8db64142403c375204503de10380f6900b143c858480387062b023fec671202d1f8611c90aa8fab0dec83e438b86ea0e2a1cbc397208d1f4628790268f1f0e647fb4521845e40521c7c375071d0a761bd829c84e708cc13943f387360fca225c2131fc10ef62868520876f0e641db430387320ef2126c379060508c6118824c849708c4125429f86f60a7a14cc37b05310c161bc8304865b0ddc196429b86f60a6a120c22f04810b1e11a82c687130dd41c4438786ea0e1a1d4c39707510ee61cc83b887770e641dd43bf87320efa1cec39d089512e628784b8882b144c20a44b58a1e12d2394c78f0e5104763c7811c8f1b1e3c3c647618f1e1d82393c78f0e4d07a63f081e88e631f8439847b18fc21ec23dbc7e10f6d1e063f087d08e4b1f84392400d8f0200323a2c7810e891c763c0871c8e371e0438d47678f021d9a385c7d50e151fee3fe87fa8ebb1ff43ae47558ffa1d522fec80b0bf91f1640587c48fe7205c40a47cf902e1f3a3d7c8170f5d1dee40b877a8ea7205c3a9473b90421cea387c8210e1d1f3641087cc8f8320843e047b390421eca3bcc8210ef11da641087688fd31fcc40247c98fe61f223b9c7f30ee51ea640387a88ee320443b8452f901e14ba381c80f0e051ade41386b68fcf208c35b47e5904a1ada39dc81f0d6d17f640185fc8a5f1f9429747398fd214ba39bc7e70a5d07a639c81e88e6b1cdc0f447298e7607a2387c73503d10476394811c801b1c3c006470b8e160032383c70700191c0e381800ca19301447fa432b86ee0caa197c377065d0cc61bb8330896f143c25b44858a221212209c5130825105e289841687df0e6c1f743f187360fc21f6c39b07d937362398dcca18b08ec86250af86fe42ba1d8c39f076142161be9084a12f145484b4fc5873e3f121d9c39f0765427e11d909ea10f0dfc8435093874a424a863c215209d407e375901ea0870e8c821504587464112812c3a3204940b61d1902ca0270e6480941db873e076a792c39f1e490abe1c182ae884b146c212427d847609f2140c23b050109fe11d827ea17b0e8c7e244c58a2e13121d5c39f07550ff61d183fc87f70e8c1fd431187020c4218ac38106290c5e1c08316889f0e94227434786fe0d1a1a0c37f06810cfe1bf833e84bb08e412e428384760a0a7edc0a71fb511461d2845087a3)) (q (ReplayFast.packedGroup 6 0x49de03a9276a4f3043c91f52778b1208fc93ac065048e09b2234c46919bd49ce03d907f0b1d49c63278590a4db15bc2c751f18c06420a894c17124413496120912907510196692826300c945465d2831d181141ce2a182849faf0dfc1c0925305a618146d240659a4a097c0324797806a1e5c3c9871b0e1201f418e90729b730dfc1c083831a2b09fc936827c812f1c6469a406580ca025c68a85570aaa341a68acd730aba345204bc0971a4935466a890729a5734ac1438d569b3b0a1c6954d8986fe0e046c0c12305a534fe82887590fa934060208d01048134d602e807c9a6700f40b4921e9a031cfc384924099cb01740b4807c812f025c6d849a781460a1204bc09704c232c204bd2711b12025c68b478f8a76097204bc56f00ba00cc04b852087330dfc1c182358b7602bc14240978e7a1d0c39f87050e321c24181807d09461642032cd2524e20e041c180970a62154429985350ace15842b1825d00ae006400d8065196236e41bf838105a635040ff86cf046a17e424a90830f1e0e6422d8d80873319241bf8383050a15bc4d385911a020e643f5478f88b636721ccc56f07321c14297878f0b6210441ff8d9299a745442c749a78ade16443f888738e8a15ee0198520812f349404b86cf24e207fc24a838107063fd4007801300a2011c12e8c9d0a7a420c22e8caa81333f5c63391f11551025e04c8d25012e15ea1d9cab102f334cc5df4097a1920ecc1d583dd24e205e404b925310e605ac4d3925308ba36024d3d25300ba120403e8d9d1a1e1c5439f852090e733a42408ce4812f025c0bcc0330062334a04bd27107560f7403a817924e6120423f809719ea334c2ab887302e23362439c49b2101025e02e839906fe0e0c0b58a7914ae21cc03e87150e7e269c69f81150e0e09c404b827d1a69269e4d385211a3a343c301908300263fd2939c6c10d9e33940b5849b0cbe2ac27ebc47f1fae127c2518aaca2a714ec1ff4d3386320c7460b457b9a4a0e041c18d330af634f612e800f1fe934ce03a8d3302f307fc0f890c902f134ce04c86cf1a4a49c40ff8495155205ac0b886c10d9e197c66c8c691cfa354204cc0991a4934be2ab91530a41342e806807c9a07128c2558a24994328a44dd84a11461269e2a9864921011c0e28980e103d1045e4d3831b1355026693881ff06fe0e04367838307663fd40078011002600b40288047009a097429d853d0ad60a1424a9083013232e422e8cc681331b3c0ff84951a061c0c1cc8d0b0132045c1448ca09a17420c22e8d329a0734bc1448d0a8e07334c1448cd6822f01741bf838105a6045c6808d0304660454381816b0e2601f208bc05d06fe0e04169822f24e61c143818303022e045423f90831a7949ce38980bf00f549c61c0838324df1614038825c9aa33544327864d1b6d35466a886491aa949b629d801904b949ae00c80cca4d31d141205181a30206a2933c17100f949962b090c8a4c710646ff43b78ade0eda812c4bb2049498603383d087e302742d883f0a4bf0f7c1d8525d839e0dfc1be925b8d3e0dca3f4c5631f8918663a087e90c312d3e5a7831d14a549661ee83aaa4af180c31452558ac20eaa929c37f07024946097860f05a52eb6617831d1759493e1c1837d249b17cc15e524b94ee09c4529524986fe0e0c923c0a304f949162b7805d0605490e2b183b0a48315bc839523f87060df415e523d8af20f4291dc26b0cbd48e636086cf0cbd48de0888094a46b1b04367865aa4670f842b083b0a463180c849522f86ee19a439d522d8ed21e0a915c6e9221f084c8875229842e08544fc46098c1a1822913c6690d19489605e8207035546962c491a507c9455e0709156a44705640bc52218066156c90fc07d201a090290ec19f0cfe132290dc6f70cb5038e07180e50055486637b9214830b437c1c740b7816e06140d55217830e19a41975215843e149a909c21522fd45061ae82712281484627781aaa41f13dc882520d8e8a1ce2905cadb150244161aa9104a4133f9401582cb0625481e2e285e6a03b028c11d901ca40b18bc18e8650a407378c900c16b1d1d468610591a0849b18bc12651ffa3fe3d8c3268fc2a3ff19243278f64a0d32a7c8348c46a3fb129455151fb82c6125a8fcc6671fd547de8fb8c4b09562a6a8fbc49f09422a8a8fac18f03a147ce8328f9b1f6547c62558fd6825b04b40948202a3df47bc27584ef148547be55984ed149947b61ef9190a3d7064c1b281d0a3d31b7c33384df2275479e1bf8193040547960c98344a3c7087484251e1849e0aba86dc2170f06436a8efc34b220709c488151dd837e1d228ecc33123b23f728edc21704e20d2c336818d21b60cc48ecc77b0f0946668cc83a88ea3171c1a5827105261d443aa903d0f120a740ef90e2a07f40fc14e507b86d241ea8ebc21721b547560c99086a3a719b48cf51a1830e19b426b8331234206aa8e8c2070db6473e05e914aa2cf1cec8b3502b840e1c94398902aa39b037c1039145a28a3fa67f480fca3971b9c10a917ca2e345c407e51c98086032a81dd03b0349471e02d8230a38b082c8a251c38cce1a328e0d1a1035146fe0228094a37b056c18750ab81ba42ac40551bb82c612528dcc159092946de27390e4a36b037c06e8b8483cf09c40f34feb8dba3faa8d9c3a50746131a8cfc27120ae) (ReplayFast.packedGroup 6 0x3ede7d18fb7080a39aa978c34523ca066c06952ef806a016c6ce92eda43e01ea975c21b03a14ba620d902ca5cf019c1e75197a32e0ea2156c2ad04fd4b960c78130a30b1b7c8c251998aaa46628fcc4d523f134fe2e38d3e9a03155468052118db61a42889c20b2421433e1a990ce9907084c88945cd8b9a320a95dc21525754a9626b92a48cc30dfc33052e38ae2340a381c37b0e0545660709158a247063489152e18426451a96fc35d222d433626e90cca5b3157496c52c782be4b1a96ec35721cd4aa627992a899df0104677521786aa485a8f1c36b23c543d610490f4a317087c8c552db844a40d2401c67d10051e663798798a5b301041d452d783260d1a96ac555072d46ee32191baa5a715d42bb86d4a5a318bc180410d8042004c08681c501994b3e0ca84c8a59b01bc1e652cb83ea07b40e952c980d6080a963c2550629104e06f8412a58b129c55240e584360394101488384720e842c2902e91032204441854ea5870824109820f13454b065c980dd1461320e5628ad3158a127464152bf8b7602bc27e8400a57b174c2a752bb81ba3fa486348078dd6201a95cc6db0bcd4ade06f85c5082d45b6115916ca56b181431452b3815a130c20052b181460a0a957c6bd0d8a1a8232bc6ed0cad4ab626990c6a30b137c33391c323d2206c0ee9184a55708741ca4d6d88ba11d42398d6d1afd4a960c4820b035545261049148a53b0c6c18c8ad2a1ff082405d80df21fe45221f5c7050a5e0fac6be527d89aa2aca6c1cc4b0932315a6b6d27f1ad9349e05182a104f91e863d0874299cb00c46724d2380a61fb2669ccd30481348601e8240997b15bc2b88d831a4e49fc65e8d2308b234826c1c56f0ae2116c23a8d831a4532f62b7857124fe348c22e8ced0fd232f26c1d28119f5348e28c851b1a46423c6c14cbd8a32146c65e521f9fde1c4a125c05b0b221d1c12551a981460a026dec71b0f4536be019805b243d366e087843e904b08544124d6185663872676cced19f64a046d18d9b1ac20a3468d82e708b636f26cdc5150a2e4a7221dc111087533ce28a8517254a49f2676cced1b3633cc2368cfe9b3733b46cd928108ae11b46d34d65a3521052690c5190a3615c42b78d21211e35926c7d2811ad9349e28c851b1a4e423c6c74d9b99da4a046cd845b1b5d33b66768e7d1b5a11ac6bd52a98a2a145c26e84e918d54a9e150825c99db33cc93f845719d949f63f4851503e607ec28b8e7d24f94a9634f8500a547017c2b983baa543043c21d529f88760aec21c529d839a140a94dc5150a2e140a94cc3710d454a5e28b851b07fa0fec94ac0110a663fd2949c4170d5e0ef2948d1390d114a3e1898315059a095c2a7528d81c2455281fc0e10b9240fa945c1cb01a14a2637485c504264a1e86b838ea50b1b9c86390b10bd14a0e3748388a1af435c3c452818a32145c662527f8c0641da93ec1d10a0533160928450997b33148478cbca3071bc427f9214a25713dc05e82070db60d6c8959182a4f719fc0cf8344a2771b7c333913aa1df01c4877525d86ce421a92dc6f50cbd19863778660a32f465c2c74d038aaa49c2650cd031941494e02f824aa49f0a246ed51fb8af20f3a802c67309893f5e2dd84009b8f14040ca850a9b4b14042858195099936762b8805b049535f62b7805d077535ce33a86a29adf15c48e34d698ade16426abc6c30d76354631386a29a8b190c8fd4d2b8a6614c420c83cf1a3b00641ff4cef807200cc6e34ce98c0612ec8494cc38dd60ef265cc55d00820902163c2c71972330a66fc55b0bf2090416287630e79330e6618cdf06fe0df423a8d7d08de33a46b74cb9858e33bc2398cb899fb43d4387c70f0f0533be235847319de49742388cfc9a1f08248c14d07821e0342674c1cf24b5337617a8d52858f0b1c6ab847319b90b1e6668d17058e35da66bc2f5064532ee0b5807c858f11cc65d400b80160b1a65dd249050e335a406c78d10193296372838e88d314cc2a1862880f30dfc1c0807908d232ec6528d1d0c0a0b4c663c01300424022652c07924a611a468784651a0d326e1ec85ae88d3326c16d9253194a11a46b44ca588fa11946744c9b85ba0b6c03c9253193633f42338da49937341c16e8d7c80f301e42ae8d7680f3494c6a88ca500f2326c66384671971326e2398c9a999700640674cc1802600840664c9ba4a633a464d837f070218141698cab8042004c0674c9b88ca33f203ccd5100f2043c65c407980ca330407a8ca5008234ac92982410e861c6403c8c9b08ce041c6554c9b80ca010407a82410e861c6403c8ccb04d6326a660c10f198132966a88d2b1ae6330c66f924f01ea00f40328d4504821d0c38c8079020e329203cc05b02d201e26a8cd890a860b5c6a88cc31aae3f5c6ce4d5185be494c6a84a4f86360c7c5274fd786fe0e0c4d34d5188e211646d24d4b8be616ba695cd2b0082352c16f85210e7e1c2403285710b1235426a5cd2b047e494c1bf83811a9633a465c846519fa1814169801300423f5c8028c9c9faf01942c4824700ea09b26a5cd2b08fa494c6a58467198d352e032925308ce3f5c00980211a964014655805b1a6549de0098021021e0332695ccc324ee148401e8cdf24920b5c695527799860e0c1be873f0e1249dc652927d0bbe49ea93ec0650ae2163a93dc1070579))) (q (q (ReplayFast.packedGroup 6 0x6be9fe82b7035e4c2698493a789524fda742d3b3274d06be15982bb0d8a1af43518d510d4e4ff428193ff099e0adc36591491d0a4f74845878b26661cc40d780c318e6129c5584e85856e4ff48a482b305761b1435e86a31aa21a9c28193ff099e16fc37293031d0a4f8aa02c4a915593a163ff88010fbe1e341de90e325ba3a12787ce491e1e0a247635403965a50062538a42a7ff187c36986c50da21af4365927b271a067c92e823b272e16d416e92bd003217749c992d304d94ff621a935897a30d445e853fb8da61b449dfc12d08a128f618f8a3ca763005401180d2a6b34d648fe538784e24a329acc2bb05661af43658229085e448c9d584f9270e4d649968c4ba76212a424e8c4aa6eb1b1435e9374a6b31b2c2be935927594a768a493dd0dca3f725e3d29d178e0c7c53853878da61b4498a48e591ca4efa753cea708ca3a6a1cbc55d072d47f68fe9387153d4fe6374838ea7ef129454753c386360c7c53648e5a7860c7c47253f5894e2a4a999d33314954fce1ab8386a16342c42f24bc5978a0c6456853f1824605229f7c239046e09b29f6c36726e64fb411e92bca7db0d9c16893729d0b0d2c580475182d63a12060cb9319262d145f986e90bc609c43a8829b051e03049f5c5711a5d4fa6311865aa7cf1ba42f190d121c54f9652f8ac923be29f2947d36b251d4dce8579373210d4f768a493dd27ca4e3484591d721c6324a9f2caf5178e0d5c8eb53e38dd2179a9eec387071e1ba49ee53e189562a5a9efc4f318e14f761ab8b48a7b70e841cf83e4a2934ecc1078209148d06a6334818703521a3257acaf50632292a0d7d149035e04dc5404bc7a53a2f1a5d1ca8106322e8a9eccb4522922fca9dfd3bf11212f3656d831917994f5e27583bca3e707d40fe80b11fc50cbe2d9841b07f507860f0832ea0cb13dc5094f9ba0ca47cc7cd84091f254f5602f8230a7a707b429353d189f643ca9e0c6e527814f3e06f80dd17014f369a89068a797083c10289c0a7931fcc34340f9a04e03e29e3c12f08a94f1627c86a0a76b055c9da538b828642324f4c2c927160d0a1dfc05f077d278e0218094822f27a408b831f063a278a4f4c9fd13760c644f443c9879201ca9c3c4a9270d2e362508b8c971312ac2518b889943059c65053458d8a1b2c9a24a3d947e0c6c51e4a6794ee0c6c53353c391ca0c6c43053c18db230b29dfc92f063223d29dec5410a8e17729ddc12502914ee62028e9ea76f1b8c3728c28979729cc18d8a90975b2f2c5d653b580da4e4a9d9c2170416084451f5209a58e48229d8ca9b09362a8a9d7d1bb20d14d962af9364a75b15f41e553ab8452149a9d0c53127414ea600e8019001e09547f28072a3ef0c7c6215069a3ee41a29a8d35726a14e9e5478205161d4e9637286e918b541be837857d07c92dc624f8b70a7471b4c36286d10d7a4b4c9b293a18a6617729cfc6df192d4e762a59082a6e314fc9b853938da61b1436886bd27254e6e050809f04054e661b982e8a72f16d414053958156080a9c9c57f04b94dde7f1937700554e4616a8346a71f08640a1909503aa022c042818f032200ac11b823d05d14e36164925d271707d41895389801e00640695387894e315a9c2c04901a64e0e0108148a70308ec11e891f260e23e29bfc5b504fd4df630f92aea6f7018c0b2537980963872404c36505a22022472c869063a23929bbc13d02ed4dd627f83710d4d448e29e85430bb91f9e28991230cda1f9a9b4c19326d148be9178782a6e7066c14053718a8a17729b4c6c506ca47949b481d0a6df0f04247536d83260d941648342a6d708e411e8310a6d316d48d452998d8a1af494c5367a45e19a41aa88130d15433628890cd0cce1f9e3e787e6a6cb15d42d752bd8bae4af29b1c2d106854bde7bc92f71edd3aa675484591d3d4d868dc92e725b54d76127935ca6bf01240a4535d859a0c429adc6bd0d96187432c53598926123c0b083cea6af0e941d0848ea6ab08f41d2860f0a9d4d4e2d6865ea6a33f9c24a534f818645229a6c20b13814cb624a932d091d4d2e0538280a693448c9a3d16f22b14d1626681f5092d06a639981a8a6431b6430b9320a68713b40d65341826e06b299fc4fd21e54cf6199827ea67713dc0d687330d214ce6392877ea66f008400d80f2a66b058c18b50b3a1660ef2999c4a716894cc602e92451b7a01ea997c4a918b52f2e18f831917954cb60ae8454a1ab030c27690d4a6570fa4206532983ea0c5a383c7150e0d4356105835121a94c9e1c5913923854c9602e92fd24d94c8e3a48164a64313c43484fd39fa638ea1dfc573077d4c7e0cf819708a94c7602080391ca14c6e0b18314a633006c04a5317806600e46e552538ae6494a7dacfb51cce10147cf5315825a1152989c1892346470a988c33305dd06b60d681dd035d354636286bd1aa14c3e54b8bfd063e30fa986c33306e52ede6038bb706322a82768cecb1c1e1014768530ba6062b5c2538c92a6132a4c2538c2aa60f067c1a353059da23b2c2018ed6872f016c1cb53038952129456851fd894e47f2935c00f24d54bce00892f2a6031af436586250b46196297fc1cf01a14bf683f807aa5f7093c18a5049849e43ea1cbc03500f641241cb480983260d0a3fcc8090ff14be63ca92d4a5ef101472452f58146033a979c0190129) (ReplayFast.packedGroup 6 0x1a228d1c2dd06851a2e8d1868aa8fb3fcc8a48ffca8f7518c2a783f5099551e60cf867f068551de1118394a8eb20743c68fdc904318dc4104bc5978a30a2a39c5390a9618a2a38c55f0c5151be2b183aaa8db512430185ff03fe124a0ccc199005551ae376865aa28740f48a1546983ee1332a33c673099944560cf9114a8cb0db41ca54638cee19ec2a75461802a009c0a4538380224e0aa2fc2bb01a1000e289850f000516c63a287ca813b144c287809d0b620fcaa2ec36524f5516e00d8148a8b30f5c1d647a58f4a0fca3c8c049019d0fbe05280ce80071e7438287a90f220fbc00183a8a8af072c88851c7814a00aa1dbc5130a220eda1dcc05d0771404632785948107020c80847978ae2016c3c887971fde471a9f2c0e127c9515630d86212579514e1c086390da93f5e0578fd6a89b01c4a26545186e21aa2a27c0150046033a7e4cfc904b951362c283cea383061c8e0913ea897182c30386d49fbf3f7c19854498c0217fc36a5447840e0d7405d81aaa88b199c26d8686a887084ca20c3591fb950fe09f814701d950f6109834b1fb942460709090a87718d4319854ea8731ac434454378b8e1f52a1ac6f9286106161098184a0fb084c06f86e90b8a41f2a19c5a724b506160c280fea8630dac955542b8b3250aaa17c6730cde1b0c32b8621265a0f0c817542d87ee1092a15c5a1205d50a637686a08103122403783d080ff18dc24a40018102000403f542786ca4792a12c5610ec9508e1e593ad2843160436a541f81c25032a0ed2d30b5d506e2b38764a8331bdc293541784720abaa0ad001055d504e10993bca82301ac1e6540f84263f72a06c5c70bce1d6414f540b84e24fa29f2c5c922ae4f9414f5409830a03f2a03c603089d501629e85aea80717149de50f7a1ee04029ffc0df24554ff633491d8a7ef181416953f5840e0d7405d9312a7e301441d653ed8b6e0fea0f0c7870f061dac3bc81e10601167e13081768b2f167c2cb902ea3b30d2c13886e90b8e4fb414e81df03c647629f6c75b207a1dec3c1833103ba438a9f4d28d22ae4f963db875ea2171ba48858388a7c30fa42e286db09be199c2f087ff0f021edc25c841583c61052975cdc725d6142a9e5c6e70dba30c29cec55d27394dc60e59370a7831b8c9e053b7841a4f2a9aec6e1276d4cfe31e935ca23f172488f42ad8b6a0ab2404c67910114c6e339933ea5d3190c98d51d58b664ba28b9c36923a935962898d64a0df0e0c8b94d83a7b641ba623cc471b054f7e63b8c7109562aba623c4a5188d3c6676c8f191ccd203e40790b708e611647554d258aba010469253dd89322b0a865c6e72196179a9dad3b527f14f661468e24a79b155c02e900ea78f3afc71d82891e194ef687193b5a1a24f8a113c22706da421276ac4591da94ece17893f105d54e9e2ab8fc2a73b155476c53758aae15747cf537180924eea9b4c19f24b9311e24d8c46a6b3311c24e8a9e897f0d3425f534fa7c230fa9a2c31b14dd3c661448f18a49f372c9278dd6a6671af436593e8a01f00cc8078240a6073b2c78882871edd4a767f1817e9bdf11642388deea5334a647d1845b1f2d4a6622c84711f793c0e02e805b1e05452630793c6a1af0ba434f82ee9fe32a5c742c4a9187d323631385688a9b35445848351179d039e8a48e848183044407392990c460acc9ba82bb0d963234060854d26e132361b8821b0286426408781d081cf1af436593e901cd2bd637490d721cd039e15d82b30d8a1af407393710182023c64682b30576039c9b880c10442023c57a810f08724e842818ff126fe40d49de93a126e205fc0be8155028a432483791f30aea03527f8c6c50d7a0d9c9ff86a295eb0acc15d80e726e2030404782210d8a1af421a93a315ea1a9c35082e305ca09b49da817695eb08849de937109f22bd49bf810f065e05fc0be814523e535461ab834b15f52bd636286bd06ce1a8c2f8817d05be4972073c6c50d7a2bd404780e7191b1a9c3508a3d85ca05f225fc1871a1d039e159842f147a4dfc57a808f0442039c087841b083e323425f83a50d8a140c2f884cc991b02c40ce8502975308dc121802a897f1b14281817d027a051425f85f102fe13349ce8fe2897f1b4c3bb84bf268928f62e98367147a35449cb802527d92bd6217842b23f9153600b83a10a9a009421593cc947b1b1435e836724f6140c35340c1820a0302400d3a7182d06be18e8ba88183044406041a7947a2bd2060c2bb05660adc9fe81af06920d9c1b888010d3e03046468b0f182613cc0d340c18b7e1b2c94e87890ff603047f884e509d2500a7f8d3e327be2d0a060d0210d964a743c487fb0f0a1d4c3c1903d0f161cc42df80c10efb501463940c181821df49a78df11ebe05c4523480186e20d9c1a482b3056e1b1435e86a1099e20040d38c8da74e4fd20d3ce8517aa2c3c6098b67151e061c0618271034e3fc414948018d7a1b1435084cf05760adc365929d0f161e2439887fb204220049998c7301864f62400d3030b7e4f8a3bec4a914f906be9fe935905760acc15b86c50d7a16fc35186a7099e06bc10d902926d210ac19793090efa200481084a721411df698184a50ef920066468c7f17e631cc1f4834b1ef11df640093e28ebb1df43ae928c90031fd440087790f1a4f94107831f27f14da69b482df23a9)) (q (ReplayFast.packedGroup 6 0x24842188933122a07d4494892507420e9424c891c8f6b24a448c8925086224cc49788c909a60fa48ac93490f6a1ecc47d87cf0fae1f44450907b04de4fa23e8c7d10d5a5392494d555107324bc15e801f002e00a4012887710723faa48ac3a3074a519a41cd545124a20e410a892f11920e8c1d280bf228e549438f82710f6623ec8ac953290d3085407e4431922a21a44948431114224bc4648fb32a4e24849f087d70f6645647f5c919085224427d9cfb30d063fac2578500a7c33ecc49284eb0dba4f841de54c1842a3fa67f483bc9fd73ecc492891509d653041d183a51242445447d953906a63faaa9ccfb3124a21a449493e1842a20e421b891083cf0d4c0f34869a7c2133c49788c90b8e3ecc49290cb122a21a49f0cfb3124a10c44509527124213549f0810f2aa154d62e390caa7c324bc46485c72a9a20e27d9cfb30d065514a9a955527c13ece7d9891510d310c4450839f07460e9475481cb02863f4c0b788689f67245421888a127b6248426f83a31f660fa448c9535884e2442a60c3a3074a19a4a9a4431aaae5304a9c9559086224a2a9cc92504161b7448a84f7125e23241d183a512320ef43eb87d90f661fcc8ac8921222a54e447d54c1aaae249410586dd122a13dc0d08683004a0e7c00b83a3074a20e40668f9b077a141c3ec91150e5a530447d5559922a24bc46491d1107210ac4885557922a555caa28928aaaf24bc46491d11072555621a8910aaa713e4802492f856624baaa8c39f07463e6c48a554f8e461f741de554d842a432aaa5d027254939361f480bd1c9955260f58394925f0ac4497500587460e94802554789ea139c45a516fa1e245bc3e8554588662442a60c0bd298154de16482ea925f0ad4497491d892224729f0c915123224a41cf83a312661b6ca9b93db27c224841f48f92aa6f245441c8025002e0e8c1d288a1019a13dc05e91051cb623ec1f49532a7c324a436d88391232037c9ed89210cce0fa426f90f10f6a1fcc2388686925f54c421e9545122a54c448c89290b8a20e449793e12a6e1ffc2f3553781be1c943db80fd21e202f41f4953711414f861cf83a1040e0834450886901260f948c1858912664f84a9bc92127b713eca93515d81be10148789031240d24be06f86e10db624bc49985ad23064f6c4508075040e54dc07f915d12415516a98843eaa8716b49ed554187420e94a9fc159092146968d285e8aa7b0894a0c553b8c6e4d5aa9cc355244d393672c84591c9954de1d183a5263619cc45084c5099e13e448a8925017a2092a98c5db2a6154d647d86672a674454490553187420e8c0788424aa5f07d40f681d4aa5b3e0ca95ced7050e3c5aa94c2712a49549e0ca91b2aa4b484c892928caa47043c0128017019d548637d92148d5703c4355551f8432050c0ea551d856a0a02a8dc18f027e0752a8cc60b089d4c4698882f0aa2f08648f3551589ea2cb2a89c6250cb954462838f9aaa1f082c26b90b2aa1b0d3c9134d93880a364aa85c4ef04163faaa84c5810c6e4982a83c357139d541650a84a51425184635c8610aa071bb432f4c81894e3202a80c60308a94e7636586bd0cbd4dd69ba939d1d95188630d86210a9d35ce3798d72a9ff3d0c22d8f4aa9fb11cc2388eb0a9f7116472e54f9850209f4a7bc5b9068553d62c0863707a553ce173865c9f433a7423a8fa0a9e3129460954ef9826127c60754eda56a0ba2a75c5550ae2465aa74cebd0c923b02a73c6370925539610584d70779538e27690caa527037c94940098bf2002299ac6432669538625d9148a9bf088c7a352718ae249c2a6ec1711a69499e02d9266a9b716147f9825ca46f00640089236a9b302bc2dd8280a9af512c22a54d5815210741fe4dbd9b7a34d2a69c5331a95534629e85350b5d533e2af8d4a898313049f65153898606d42814d2b9a5610643b2800f0022454c1e754cd88320f3a04bc0970e85532e30184bb08a9531e10494c727f1532631c90faa98f1e2c392821301be02ec07e50f784260d5c05d90f6a98b437c07d51cf840e473a873c34d21cd530e18c93b4a983061c1aa81aaa627138c98954778df251da92cc56124b152fe135817e8c77146431d54bd89d63faa304c60905a552ee0618d0ea9732b6c27b8a4aa96f12341e94101975a2b5a07dc0fb03be0402a5ac1f50685461e1de9187097152ce3a9875aa6c719e49b150598cea4162a58c6db244d52be0618294a16342c486354ad83ea0742a55d03122b145ee373917aa62b03c4a259314a72b09f40539394a953188c32e54a78c72197a896c207225921de48a8913005521d643b88750055529613092e8a947166c2d1854ea6474c8c101471d9c1e0a1c71240c58e3a0312a50d47305d5527e1ac834b17d152762aa85591f85397e22c84711cbd526e24d84a9158d46161f49184a93314ec29985aea82f08eca0b54978b52496aa4ac6390625524e165830ea92345dc0e8548f812605f2a46cf111d960a247284ea99d5211cc22e8f96a917083c10989b6a8d7188ca355489814a401a004c57105ea16443f58fef0ec608c400482c4a837014ca0d548789024912a1cc10f2221442e36f9439221552160ca821f09f60752402c4db1009467626e919ca90718dc24754818706176436a547f85ca05ea0ccc19d0331471e02191c6a11b05648465475a8ea) (q (ReplayFast.packedGroup 6 0x21c2428c49d10a121961ba837b125e233a430c865115625bc430897490cb219447a884890cb23d4432488d87420e8c1d28e5509023962432c8b1131e21944c4485987d23962428c01f002e00a40128875073e0e9448181491d5121364ae842711ca0fa44b847e78936351225ac4b52a761f9c494895c8fcf12d43f383a1074a12440fa83a326ae1b0c26695412a7622323f3c4b52a76152429b839f074a1f9c6e395412306214442c47e7896a213418082bf034221443f34865a3a244ac49788d490c3210c8e8912b125e2342428c3a1074a12440fa83a326ae1b0c26688510a111f9e0d083a126ae1b2c1d183a5092207f421281f50d86133443083790c565504a9d84cf00520e7c00b8891110a21f444786e10b8a1f9c43283430692442444a869f0292203a426c4b507420e9424881f507464d5c36184cd2a8254ec426888d8a02214444688bd894a2242426c4332a7621342548942909b550443844b5909a25ec42288ad096a10cc49d44b5a30626049ed89770cce133c2a485370a8a0e7c29f83a3074a25f436d8ea92532184ca228143103622043c08945096a11647c94845909a25ec49d843312fa10d4422894d117a109c4b148bd840e02f42e280df223203f44c0871f2aa61ecc4bb83e921e121362a485370a8a14fc25384a5110225fc417c93b0edb024caa1430192420c043b6882f115a21344c088bd1c8250d44d04e418a9214dc1cf83a51b8f18a494c48bd909a26042a48537073e0e9445e897f0c52185c483cf7f08b23dc245ec8bd0a9214dc2a2853f128a2204a3b890708612516253897b12764f6c2138977129a0fa44b14907929a22f44268981099e241c9ed89770cce0fa44b1842f108a084c89e48bd873e0e8c1d288bc920f08644268dc70286074245ecf7708b23da2426c5450a7e14dc2a4918312f6129c4408143230625ec252897f073e0e94311880e905f1db4490882f109a22e624c8954913b126424e888c909b24843b6882f07460e9425c884d0932127424d8501132e266c446911528ee241c1a78430909b126c1d189210eda20bc44e931b0932127449f8997130a22342219477086222e44c988bd07d225ac215884d04260e8c98d898507d225aca9888d901ba171c37488c1817e208a45ec39f07460e947958f911cb211cc2388ea305be390245cc3a3074a10a44b583e91f5d227624c88b4905f0e7c1d183a5093a22748c1955310b2229c458849b0886228c45e84350866109ca3b882f117222ac21883e90dd23e448ae8e58913b227446093db131e25844a2842712ea23d61f488e4913b126c24e889d11ea229c729c225028652b48514e4d873e0e940a190b6913b12742a48537073e0e9444e88bd0c5222440a1880e913b12e424e83a3074a240c42c850928ee4454218834f113926861ac843092670e7c1d2893310e1240e9ed839f074a239448188851267050c7544903873e0e942218e5d080a3e5a472c3a107460e947d784811f491db6481849b11c912e625c876d080a20aa472c9030602248447284a512f523961cf83a3074a23944c09553129a25dc49d8435084e2114726896291cb0d7447249039242240c49988e5873e0e9447289a11ed63c74749845b05be3dc2499d05b126539061cf83a3074a3ec42028f989bf70e7c1d28d659cbe393c22d8e529a8b127444849a1874a3512481c30112420e9448189a110563516472845908e23c7c74a82df1efd268624c849d132e2234a3b893386ae10c2481c4cf0a9214dc2a2853f12fe25ec253888128ee10c41ab85450a7e14dc2a484a7110251dc21886eb11ca240c4bb81892a1d240e10583a3074a44544818187216523961cf83a508ba11cc7b548df9f2212047c6482b873e0e841d28f6b09023d9a3b6c3a1074a39042408e428ed34604a0744b987420e8c1d28f7309023dda180c92107420e946a29357092254ecaa086bb03da2394499953b07420e9424881fd07464d5c365842512e207d436184cd131618ac0a5886106021da43c1876d0f6e1e04267882b134225748ac866707d2237c25c892f03ba1b7c1c74933924224ca687c4a9111924ce9ab83a1074a3514a9d95410d7612440f688e503fa0e8c365842503ea1b0c26685490a6e20ac49486290952221444a887d0c2e0fa47aa4929aa8212a447ac029003e009400b8874903f0fa440f486187420e94aa0953b1a8a218425488f490570e841d2849103fa0e8c9ab86cb084a07d436184cd02965504a9d8d450052007c012801710a22214430889110fa0de4252888d10e210cc8c18435111e216443a882b0b8a06241f4820701be3592428c3a1074a12440fe83a326ae1b2c21281f50d861334aa0953b0052005c25484a7131625c44cb8943230610d40a488bd12ba214409b80bd07d237ea492c0bb1a1d24861d2892108b211cc49282e505b23a0a492c92108e211641cf83a5101e0b5c7964921873e0e94490880f05ae0e7c1d28f2308b63ca2490c39f074a0b9416c8e8108ba3c8a48ec639062124660c9833e873b1444287839c81f306b410380f8922b00343d683f291cb0e5447249118e4a4b8247dc2c906220c3c36194b48f2f1e5c96a48c98c72525a450c5c70b8a21de4679531129120e636186b90cb51f462b993d48f9f0b8c17381d88f6b1b0c3514431907200a400f8025002e244421588770f6a) (ReplayFast.packedGroup 6 0x7600e843312ad21d607885db282d007641e80230a8e0ffc4a385130b8a037c45a801d1162505a00ec23d04724cd44a58027003a008c11d801503ee07f418b862b0d761b0c31c909727a20d1c4ad8875129e23f4370814f041a0ddc336818d0fc922d64a385c50a26087c41e823d047208ec47588b1055e07dc2939183243245b436b86b912be256c48983470c5e084c18d838f245e23f2458c6bd242922ae1f4916e906320c445882bd1156235c21a88ca915720c446388cd115622d2458c8cd115620c446388b111ae22d62729020916310cc46548ad8b8a085c9de48ab9062231c1a58359118a228c47048a78b5a09b244bc4ed204121760a182e89063217415b8831047222ac461823d004600544539435112e032c05d8e1f05ea38ba453c237056e008c11d8015286a032c9e3485d91ba229c254885c9157229c42e823d04724cd4469891d09462372453c23d0472229c85688c2914f088c45a88ab114e23144588799117a238444b8669030e0adc41888b90e62206c45688cf8db61a2245cc0bb288e444c267941911ad22c645e8897114e23143cc88e10cd2237415c88db0dc222d4455823704721a244098779242e22c475982f51d7d22c645a88dd0572236c37088ab114e23143cc88e10cd21a244098779117a22c445c48bd847a08dc0a1836b05d122c645388c5004608e400a8897242e44fc17a82891162387a45cc79928e63d9245ac349114e231411e823705d60ba445a88e106aa225ca1a9472916b478c3cc9460915708f411b861311560d2417548ab9156225c309823d046e0dac17548ab8c2608f411b88ab11c20db417548b1856e032a455c8a7118a184c11e823709ea0bbc09988ab0e62206ca5888ad8572236a455c1ad01862332453c23d04760d7c19f81eb06821ae41ca482b833e20aa451c23d04760d9c857489d8baa0aba447c88f08b21174743488f9d1211cc7a146918dca0612347c6910d5a1a3a446c6c30d760d7caa48342910b0d8493d488186860cfc43ec5b9235121de10b85c50fa521c6052911090c3316458f84e3189d212631a8586908b033488880432445210e238845b1f29115e236846b08ae3e6241fc4dd09ea13a4647482f8416082410389fa905708f411d867f068d1a36277868c898f133426386730a151f4e37492868ee308548a5476d89ca201a39ac5c729564f8a394c7710e7d1c1e37c86f50579152637b93528a8b0dd40c48cfc8a7f18e418a44c586c24aaa25cc363057912d605f921288633d0471b4415831213841ab94ba874b07747ef43a39ef23dbc2018f8287431c1c03e439f9c2e35a2180c6fd286100a63db878107d21054876402586ca46ba00fd3c90fb1005e00f80172a8254ec424401f87420e9400b849103da0c049ab86bb0a4e12d200bc301003e1cd4a9e854900520e7c4cd9547002e264c39483a30db607ac3b691b31309005e00b80290a920c0400f87352a7a0e7c4cd95470a7e22d42188545127e00942d384370cba0b944aa80cd09710e7e2a48301003e1cd4a9e8029116a15141cf83a5200a261422184dd1f2a11c43118fba87470c0400f87352a7a15243948029116a15141d183a52a8e10c436d876d130a46cc26281f5107251fc41584591ef51db62a48301003e1cd4a9e87d3005222d42a283a1074a110c86684831f4d1cd62a28029003e0c041d183a5111e1cd41128527213610d421984270d721314430849b12b91cd62a4883f0a89152624c854580522114456453f86020e7c1d285379b9a3a6c22e8f94805300a400f882f0602486424c876d127d00a600f80290286126418085490a6e0e7c1d2849b101e265c84d86288053007c18085490a6e0e7c1d2884312f6426c6e3401f8602152429b85450a7e1cd400f888112f600a490c88768053007c45685450a7e14dc2a48881060200a41cf8017074a052409b8dcd1d361f9e22b8e98803f0c04014801711461f9c44e887102921bdc213852703d646cc24e8029003e009400b888510fa223443a48a38fce0c0490c889c914316a41364895a2f61ffa448c0df221d223e24d8942911b0e8c1d2844307d2228c2398ea28603548c1804877895225fa432d4ff08e211647ad485184320744426c1f502f5212625388bc908712944bf47358a3a152429b85450a7e22742538880896b54ecaa08d0f132d0c0625a8735060120fe24d899688630d241ad947708611f4e1ba837b125e23622f4c6e90bd11ca62e285c712d654c446c4301860222e425a4301896a1cd44328729096a214444884330e6a258418082bf086a20fc4ac88a10db61f4c4a886670a22133c24d8509109a393485c8e5311da0d24318901520c11f4e3e9851107460e9488a93db11fe229c1bb81870cd2126c103895d2172469c47647d381be037443b473587420e9444a88e5080a39742408e568e5312d44288891086a10cc18082bf2306554c21387290e6a02fc42488f510851cd625a839f074a1cd444789668e6b12d444683e9093637ec311898a8e5314444ac883f12a2229c4a488a1040e0624221849b01be257485c88ed06f2054439a87290e461fec3e9919d0d5a0e7c1d091a4912324dc25a83a51122225420294fa912312d444880c31119228e1cf83a107460e9446f4895873e0e841d28f9709023e3a448c8a310a2059c499488f888653ec7274871893a))))) (q (q (q (ReplayFast.packedGroup 6 0x16542948592934300c465d457d8afa50824cdcefb24a5188613182ae802f005c3104997802e528a4c9c017238d263e00b947a9317005ca314199802e06624c4c0172921261600b91769303005ca15497f802e50ba2cbc0170b2d25f600b943a92f7005ca1f4977802e44824bac01728a925c600b929c92df005c8f9496b802e4a3a4b3c0171751259600b93a892c7005c9044961802e4dda4aec017271d256e00b92bc81c7005c0714959802e44ca4aac0172039254600b9070929f005c8c945cb802e172a40ac0171029253600b904c9297005c8204949802e40ba4a2c0171fc9250e00b8fe2927f005c7f3402b802e00aa2a7c0170a9d24ee89c868e926f13ec8b649339dca0a2470f49218b4e246631b925a834f0d740d3491384260e3a485c3532961210e2368842903f137c40f48fd8dbe54322f4c5c70bd1239603894da91871464a3648638b0252da42ec5571a41020e0aa80829067085ca45415b82b6524a387c6eb2795089e1ea8d2a81db005c14b801d01d906a61aa81a8834f030c99d418d870a069a013c23b004e08dc38740d7831a474a013c027046e043c48c82870516383a013c86306962394431885d004e248c113883310ce12ac496402781ae009c00e80230a8e10b448983ff122e4c6c48f84d92691218e11e823b01ae42bc43188331215218e11e823b01ae42bc461822710c5239615c885c9187009c11e823b01ae42bc25591831209217606b802723c622623b8c6e70ee120ce06b823d046e188c1754227804e08f411b885c804f009c11b823b27623c3a013c23d0476035c8578227004e230c44f422781ae4ec4419823d047642bc11b822711ca23e2419c385056e23f411e823b01ae42bc00e8023002a20cc41a48fd924203d411d82370046005447e492f830e4892494c6f1229920ce0658271106524861a8823d0476035c8578027118623e2013d05b004d23ae47c8187113d22ee2e393bc804f009c11e823b01ae42bc00e8237004600541388905117623ac47ec0cb1e1d23ae15d823d0476035c857889b047a08ec06b90af11d6007411e823b01ae42bc897890891d70adc47c48bb847a08ec06b90af003a09c444d835711f21e6445d88630956242a44cc01d10af0a5c15e4027847a08ec06b90af004e226c482885711f2230c44b88fc90af08f411d80d7215e007415b883511c20ae44844027804e215c087822784760d4411b8f0e804f215c06b80270696089c44f4027847608dc11e8f0904723b8c01380151e160bd444c82e9215a052242bc0d70046005406588eb1066227c45987991176215a48cc23704764f6475a48e18b8e1b9c8bc9056906708f411c823b06a23b8c7848e23017620dc470883305ea3cea475c0150046032c11e823b01ae42bc11b88e591863c3a449c0c31079035e06b823704761c3e787810f289d0e9633486df2a1a0e9489e40d78e1e239411e823b06b20d7406b8919113d1c3e472823d047624c4387834b06ae243448c88be8e1f08f411d801d112609c4486833f03261c3c4298027046e00541748149011e17c2449c8e5126208f411c823b1dc63c2478582f511ee23b4856899f063e224a387c23d046e1c3c47b88ed29411c3e00e88e5047624c4387890d069609c411e8f0904723b8c17a8f0a8e1f23944988213003a037407a837b047a008c11c823b002a20ac19f88eb032626340c188f7019622fc28783570176385471382f505fa1c3c1c349038cc6199c334938091ff1e0c81e878b06f6037410987d505fe07a247ac6df281e43d441648ed847a08e448e48eb847a08e411d8341067e1b0c99448e5846e08f417588bb28e5238611e823911bf0c4418786bb11bb07b41ca48318446421200ec8310566007245dd435047a08dca3b946105d1215e42b84ab1175236e0ac807e91b31b9c2e29053242521d62c4826c803b20c443a801d056a10fa46bc4e7077923561b8951e91a71b7ca21418581be0612468c4e9204123362739020919708f411d92d6918f085c86548c5918a260c26e88b2918b13a426888ae91870d2c1ab889a917b08dc11d924e90b3084c9fc40d792620d4c47c401d9062007415a80d6905307f415748238426500a06bc2b30a8e21d401183ff289e208c41488bd2306216405f80d690b320b406180d790ea08dc11d8e5b1c4a383c143885907d2210406b82b1122d035e10980d72455216611b8e0f04763894143887512ca211c9ff8858917b14e400a84f91fea3e6a42cc2b1123d20a62a3944f00460ffc427896d017e152c01382370a7208ec00a8ff51f36523422c84f9130e115442c482390ea208c15888bc904721d411b823b056220a405f8e5b1c4a383c143882312e64ffc4984823817e21d436d88c3122e171406f8823235a227a461d1610426035e06b93bd0b7e505a411c5c501be0fa49ff8823123e08349e884fb1186219a414c841106e214c2e28359221a41549de882d108e083c9e884fb1052230e35c9096917b213c4b68927133a22e606f9160803b20c41598831003a0ad443a843c803b20f4418801d11720ad44ab48b9914a22e44af86f1117a1ba4489822b28c922f6452883110ea251c2e280df235522e64188875128e22d62e280df2359007643a89470a72005400e84fb09fe253c4af8ff5056a255c2e286db046e08eca2792b9291a1fdc23887f32889) (ReplayFast.packedGroup 6 0xed400e85c706f608f411c8d3f0bce459c3ff862b09061c0c0a582ff062e125447743f18a72135c27184b9003a1b9c1f887ff20a1151e013801d12e6245c1b78363115244b448043f1842a007406e80270e4a03f41f88973122e0dbc05d88a887e3085406e872501fa1b9c3ef83bd21b24adc203849901ba171c82887f5207a415c14f83f11ff2404a29cc4e3004e214c29c836d106d14e627188410972007426b80270692475c3c1903d251a14e4138883489c7135c25c80270692138c466801d106e1e9c41691c50fba1fec40544e38972085426b801d0b8e139c86544b98972138a2a2c027003a266445983611cb112e62a284d70972009c1b588bf0db6009c1a4801d219e202c44d87f710561fcc45784db2385151600e854709ae12e4013834909c60dbc1b188b31136035c2a288ae89c7007427184d68a8f12e426b8027003a20b4420884b0a8e214c1b783690eca20d413891d927d2198c33683e727a2211a2a3c5470f4f009c00e83611cb5151e00e84e38bbe215a25cc4d70972138c420884b106a061c00e80270692433c1388853251a1d6c81e877b0f060cc4873866d106e211c2a2c4f922d9138e25c84d7040e138c05d8e5489c7135c25c84e3040e007406e80bb01fa1c7c81e90570a8a09c447c454586da009a271c01d01ba009c1a486e91c4512e626b84e30a72007406e85df004e0d2405d922b09720d7c49844b9804e007414b84b88a73177c013801d052e12e442944e39056135c271801d223a135a271c6db004e0d2400e88470cce138c8c444d7803a135c06e85450a8e14e401383490f4e231440f889f0dd6232e89a88a4903f08540138349003a207c05d91470e461f743c491c523ae24c447c86752701231600e80270692241445980bb1056081c8a389830e42062439688c5035520ee3969446903f08540138349003a02ecaa5914689af15142a38539004e20b442588351056211c26b835f004e0d2481088368a8b151440f475d84e21d748a0481f8a8e14e40138349003a20b4420884b0416061c138928d0ebe1d6c3ef877b22621ab427483bc8a8b151c29c801d0a8a25a44598271040e02ec9469125228d151600e80dd0a8e151401383490572207c45489170dd6388a40fc027069200741389525251a02ec81e90db113d151e2a387a7857215122a3c539004e0d2400e85471082212c41b91d720421e2c3db915707ce1e9c27388528f4f009c00e8369263620d48ed88468a8f009c00e85470eca1e9c4cc896906d2241413893e9251a0f9c3ad931b0ef6477c4c147a7803a037401383490dd61e9c89a89468f4f007401383490dd6320c8eb878b0e4a112c0178783207a1edc81085c922ae447c9469091080e207c25887a6903f009c1a491d70f1a1bac286801d06f61adc24190130f3a1ea426883f08ecb009c1a4801d122e24c41b488f904e24fa494683e70eb64c6c3bd9103123d151e40f883b0eca151c471483b804e0d2400e892312d21b7c641940f0f161e0c39287b7207a112c88f9091005e08e411e88f1266a25e43e888ed0e96265438c84a31a69207e0138349003a0dec40f892312d21b7c28985c9281e1e2c3c187850f6e40f43f99157251a20ec48288cb1056198c4c1873b238612cc47f483b84e2007240fc0270692233440f47a7a2ae447c946909107e21eb43d3871b0f3634d42509012903f08540138349122e207c47c882b23f2247a40fc6dd042a235c00e87d7207a4e1a2a3c23d04724cd4476891b093e24b22a2c5390a8a22dc013854706d6249a2a3c99112da151c4ce8765804e0d244664547804e0d2400e836f06d2249c48491d704e240fa2a2c84f0a7226444b68027069215144ce854711a2249a2a3c027003a0d8c48480bb2a51151649c91cc8a7320ec3b2896d103e267442788b7040e00742e48513004e0d2429c8987105624243348187017644c499c91468a73213c45b8207003a0374013834906f614e42a381890cce138c49e89270dbe23d42a2878302961cec31588ff12d623ca49ec027069200741af8909017644c4815877e927302f44ab481f8eca213c41d88b7040e25b4013801d052e02ec8a3871f207a4a3413884b912111d9641d881f002a14e421987650046032c49a8237047652342a3802307fe009c7cd869f121f11c47db481f90760ae4487802706e620ac40f490f9076009c1a482b906e620ac49c890f1d020fa44af893d11493a0600e80dd12e645844a3493d8dbe394a49cc01d01ba227c498891f040e02ec0c484e301fa409ca23490f803a03740138349131a22bc36f8e22903f007441e882d1082214c4239347103d20ee013836b289e151c01183ff003a0a5c29c8015057a10cc3b28935004e0d247cd84fb1076243c49e83e91271397e00e823b12ae242405f82711c49396e86788349cb3433c4824e55803a451c8938725121a1ffc40545a180de4b222ccc5a10b32153a729c4e327e9393e05e902a9c9b067c33f921d08a60d0a720c4eb209d388e05d910e87d3037c10980bf226a0fa407e86af22b61c7a6fdc219213207426e3c0ef005535161b8819509fa547a695c3572041343e36f8359264d342e0208d0b197133f633986a28053137c2e2802899771b6c8e14c4f8416538a5d4c6cb0d7a19622cac4eb2195164e01a924500ba1e8c382871b0fd601f425492408a53)) (q (ReplayFast.packedGroup 6 0xbba080cbad179604024a7cc1d06322f0a4a6c55b1a41251e602831b176924f649f8490815302b4054884692733b3c72b82891e2524d67028ebb034639b2498c4ef09aa2c72496c19b1207065c015448d891a463a066c04902e605d44498903019a06c43fe492786320c7c5df40e581ca4e2248fc38102ae080a48dd27b2291245e09e814501d924361fa867b28d21092336c2c906be19b2484d1c321d6408a482c27524f5240e07b88930092256406649018de213e429348ff8c2e13d434748f9844a23de0ac817a91eb0d7c82d48f392a223c607682ae91df0a84a6c48eb8832423a471c06d00d2080a46ece971bca3dd467287150e7e217476384731a463dba3f6c04b0fd9235e974845291ab06c4101445f91aa117c75584771d31117e22f84611d4123567538eac91a302ac10148cb8c721962462c21d03260d840e848bf87fe0ff42db84c8916f18dc32f48b387b612522f6c6290b4217fc30085ec8b43501431441f383e616822bec1f30af922be0f994d6915307cca8b48a383e64c8a450c1f3272918260f98608913f07cca40489b83e64efa44cc1f32839224e0f9939a911b07cca25485783e65122429c1f32845213e0f98fc8909707cca29484783e63ffa072c1f301c921060f992d28bdb07cc2f6466183e6198241ec1f323b920de0f991e6906b07cc4aa412d83e604b2416c1f3129d209e0f9906e8ffb07cc413474983e61ff22bfc1f30afd1b560f9894c8d9b07cc7f646a583e64062345c1f30e91146e0f986d4840707cc1014519830e19a4345451784324b2c0bd4515951e1264545443b92fa196a1f5c1f30b420f3a0fdd25d0c5107ce1f581f3074e07ec6d6843b039635b467d443b83f64a6c6d643eb83e60e9c41684591ada49fc1f54201828605ea0f9c20103e6145428d83df0875080641686a51af507ce10081f302fe07ec6d685150a321b3428b85cd28d61402416cd6d105a35fc67f84592502369a416cd6d08e2116c6c78ce2905700cc697481fa6b212642538a9a8fbf16742a747a7a6c6153a352c1fb19e636b22c7c2f50fa11206240901287d733b466441fb899e07ec1f5858f11aa1a923b2c31917790fae1f585150a2e1b1e3b287a718d51afe24c84a715511a961f584cf0d8e1afc28a851906e21a9431180988f4f136c63a476589ce134463745f7a4fa2aaa2c7c3eb0a2e1d9421bc4e909a22caa1f5c7a707d6145428d8d9b0fbd0fae28b851b086e0fec6cb83eb0a36145c21b83fb0a2a4a843ef43eb880635ec1ea8d8d07be32d42f985df1b6a0fac6918d1a87d732f42ab83eb0b1e17dc3f58705290e41dc6d143eb873608bc2ab858f07d61faa368c00f199510de36886c70f4e16f43ef84371b2e100c6bd4437809a14cc792843725e91f7e66884071b2d1e9e28b851b208a4a5c6bd840919a11d9628a851725522cb426c8b3e8e07037c8aa46b38bb6146c1c193148baf1b2c35e85d70ba60fc432d468d8db60d74346466d911a27a418986b911b918ae76e8e6b05123c6a2a3c2e323450fc6312861d0a9d0cae25282ff894e298a17bc39f248906ae16982d924f503de00e80f7004e0fc44298371114620d41388023002a032c11d8e2501ee0fc4429802706e2224c41640f7803a037417f80270692008c00a80f706da228c1b880cb05ee06ac465802706e21ba437588b7085a22ca17ec27101ba1d7c3c5862a8357009c07b836d11460dc4011801501960bdc0d582ff05fa151c195878a8a8f009c1a491d721c624142168908865702ec488801c85fb02ec01380f706da228c1b88023002a032c17b801d01ba061c488854685ef06ac00e80dd06f608f411c823b11d6227c47c80bb04e2151c65f8e211c2207a417e814b061e238a0d5c213040e227a07bc3f1004e03dc109820712620dac45f40f787e2007414b802705ee2434415836506be0af44c688bf031202ec498801d01ba009c1a4832b01ee01d4336878b0e6206aa336c027069208dc11c940f0dca22844cf432b931a22fc0c480bb004e0d24390872d035713740d542f787e2007406e82ff004e09c417b8187117e0dac498832b0e3e1c8c81e87890c570a74357943c865700748a380bf12bd0bde00e827101ba009c1a4854705ee14343598999233e10b44ce42f7803a0dec11e823903d2052c17b830f11ed0bde11c823b06560bdc17e8ee08a8f0074138802706921d7c3bf8545853a1ac4898432b804e0d2400e837b047a08e411d832b1dbe1dfc0f482f91e0d14e604984b3828605f21f8c2ff096610a421385390d06009c00e862b0b8e0fc42a38899042a16541b588a489670bfc29c8545085a0ae449a8027069212cc4918903042a52f2259c0270692007436f8c83097212ca2a2c5450c57007414b8027289e0af41af8e5e8a8b009c2a3854506d622622a2c02711320d7c2a24547a23a00722a2c01d219e226a29cc0270692007441e8539109e171c82a88471056396a29cc83d05fe009c1a4842d109613ac81082b9106d138e05d914489af16a432e44b989d64082259c0bf12a50fc61f88952896318dc32d4483a06e18dc91d43f1803a171c013834913324744a09854512450c5e04a826c85ff009c1a4801d09ae171c25c8539062e504c17f43178dce45a217fc4d709c614e42a390d9256e0fc425c8539042a135c373850d003a45941de84b10966) (ReplayFast.packedGroup 6 0x32026fcc4e909ce2c926fac03b1be900e601c803d1bf1057624a848f02ba532a0d4c205026e13d40d4463d862218f43144c7b98f6305c1ad8b30a0df07b40e8506180660902711c3571c45343e26f8d0e9b73083c8304989804e2622155c2ab1b7132ee26f8cba835718140d546218bb61882817c35d295d25fe4c0897e8cf319e48174f1d8dc23c72486c5d31219218e0378862a0cf0234044809101ee00aa2bfc2470afd24561cd89148ed3081c3b450618b8e530a829c3592215231e2e288c6874b0d3c1d2492586ae2492826c21525250d561aa91c0a08b13c45a34ded857603dc6f65041a9de305a7cccc1909de2c2a23cd3c10dba30ca231c46308f23e624bbd36b12ed35fe62f8aa5063e302a53ac31f063629d25e3cbc71afd1d963b28aac95532aa400b9234a07f04ac101502f85a20d02813c13d02f50e2e36f92910715408e2528c08a03b150c2dc8f690a353cae49f84929bdb172c795421184222a1a2cbc5971ecd10166e584051bd93a1e8538e87216a117a802c4e52009406628e8c46a02b04b4457500589ce13a4599500389d613b458a401f8dba007c1de4f939f262a5a7ffcfeb1ea13a06740851a9ff31bbc3534fed85de0d9c16940ad815a0ff27f5c0c7019200aa7f3c6751ecd3f9636286a69fc704fc0a3802a9fbf1b941c44fc9828a04f40154fb7a43a114c770457f80ca15fa0ebc02703ae07640228984914726144514d4386960d5c57e4d2988a6203a682cd431a520a1c6824fb38d160522635c43718d61374596443789ca10da7d8c8570c513ebe1b983af0a113a9e61b8ea7187d37d601f8df48c7f18fc2c343c38c7e0f0a7d3c0b1130a066c1b94ea7893e30ea6edcddb1bad24c60e48ea690c3218449884e9164913462688b409f2b01bc0ac83d29bb73e546ed493392663aca7d2c35921b93ad62ab8eb49e1f267c0c98bb89d6b00cc9924ea785ae3a9a38ecf0f0e3a0a2c1468eb49f2f14c429e86289e473c8c4b84f95850e3792786cf0d050e3cea7c9c4a1186d2f664a1802b0d1605ea583c5b904fd2be65ec8b0715f20d4c58a4f918b72146a7c6c28d1c753e269f695109eff09f45d688a09ef73cec1458f0c9ef3140c67e850a9eef30ec6208b1709de3dd661d902117f93dce0ac86449ed315dc3224b0786960d645834bd986ae0d741a88bd897732ee46058353179d3d9e37786a297730d641a58be28e8f1d1c3e84a6b97722a8c535831b1509183630682ea9bbf18dc0b24c3998722db461d8bfd23b62f6a5dcd15106320c7c5dc4961846e090c4b04927a3ee2a621d9c3b302f24f0c5434179924e05e26dfcdbf1bbd3d6e9c883729eab0b840be4f39804209f2796c4870a353cae2de854e9e53297c5c48b929e4701240be4f1fa69e30ea78ec6e30db232522acc5590aba3b7244cc55f0d2a2262789c3470cf20312785c63728d53c2636586bd0cb53c1e32189629d0719e433e89968d4b0dfc28d86a51d053bee33c83469dc71b0c7714d8d9b1a2282772d0c30cb218e412e4ead8b723ab2771c5bd1b4d3b8633f93069dbf18d412e419785aa0d1c0cd819712cd3aee37c88b6975b00645d64ead867209fa755c88d21053a9e1a383729d4b0dc40684ea38a62213a465c6f911953a860f983d09d3715fc4274e99917e3e6a702c6971c0936e66dc81ef269614ec4274e9587e21962749c0c106e53a2e29e90829d131fcc3474c21894e308223cc47908bd3a1e22f847d214d3a0e33c854e9cdb31647368c5e9d0318ec31f854e9cdb12ac5524c21893a28925d7cbaf18650f0e1e185868a2b1454253849d1841397e90f807c9cb7012c97a4d7f975635fc6154e59842226aa5d4c017175139562a9864b05ed031633e854e8137026c0624dd582e205b46ea4dbfa0ce05b46df4e21911a384609690829c0b1a7428d4ddfa0ce370a6dac6491c71249e4938db49b9f4ee47524db5863a2e9a003c0071b6a11e423d8f4a9b6b3d1423e8f60800f001c74384771d1536b65a684e716890f3e2be83ce9b4f190431e854e9b470a5c00e838304ea0cdc4a182029b3706642654d978a860b4a2dbc5b70a35363e716865c975b00840b2483d907a06fc0d98bac9b1b0cdc1014d7f863a2a3a6bdc35d152935b60f781fd122e05da671c17119c51236037848c99ff33fc327864d1f112d4e5a9831914c534fe01a85552649237646e8f3a9a6b25f432c4d21818602fc4e14d1b81762c2267fcf3d0c923ce24f5c9eb06a627fa004c64b0aa6002267dc3450cfa1e9a664ccc90d86540a679c67519912206051888104f92ebe5d7831d15292f2ea79948e97872f2c5e14ceda4a2495c1764995932a391a671c16d1b9d3346747846f1ebd1d463a88dde91bb23747c34ccb898e140a664c6230dda1a8a65fc2770f4f009c12287a683ab07dc0f781d4997b1b0c35c8658933f32d44cf8b08996b0d641ab8b24837307140dc820297970d64a834bc393820d744ff4bbf96420d5c6034bb5809a4bd25d6c16504052c762b7899c955325f436a49e5884a10fa4cfc35d181526762aa91969333016c2b89272932b192c725498d96c6295418f8b76930f224c06749838b521bd483188c90afe09724bcc985040525ce091802a8207042c081820292db383c2ab8e6692d3086c0c981d292bf252435049579286400a4aac9e5141a0c6c4fa4953a61a))) (q (q (ReplayFast.packedGroup 6 0x9b415c80070a1610cc0be82e105ce267c7994e3385c21aa26fbc17d000d35ee06e91609adb252435143eb83e6080c1f580eb005534fe5d88bfd063630fa690c37305ae3b8268ec37f1d56445261bc1431bf5234605388d0973b35b4157499d9126444245ccd2120d913fe27f8ee9147d13fe1ab8d7a879f0c745ce40b99c7e385472387971b89001e00385f301720f3c1368433085a0ae415d88c90cba188c17391e5228a2a6454b8a85117226b21e6c8290a7d0f2e1e583cd0a76347220bc0bb16610f3e00382b9017210cc53592e918950f2632e86251a7d02e605c85f3000e0aec1e4842d08660f3c8c98fd30a4a197413682e7082e348482182e303a10f3e2f980b9057609b40258e5b019e029432e925b0aca34fa1e4c5f3000e02e42198a9724b6127431b8c36817317cc15a826d000e0ae437d82bb0bbe13fc8fb842d01723f4c7b191931aa6105c6f18d2109f60ff49f68019017e3d241e783c8882f38cc2388f6505ce11cc6fb40b98576177c6e18bfd16da280461f8c350dca084c1c780dd017217243c587830f6e40f420b829f0ae63d244ce8f62a3ef10cc00344ff8be60ad4136800705720aec05980d10096033c052843323ee38f497f84ff03963cec8a28998a3ef0aec5fe8b6d140230fc37289129cc3399c7358e1f001238ba70dce2b1c3639840048e649a37346c4fa4bc198322f0418c8ab28ecb1d9460951e598162a9418c8bbaa3b71b7ca3a51c1985a0d2c5fa4ee986b2293269fc635238126665528359150903be0b080ee8c1b18346c043c9806a155469f89991dd103be07783c89337266c9514f91a4923e4495850df941a0c7c4d64eed81762bbe0c68aef147e0c745894dc39b8638e2489c91321be4b82709c35d06ae2eba6e1cdc31c6600d470985711c7226747194ded9e8a3d746f08ded1dd9464e7a48e3b08123d7a0cbc19706e5463e8f2927b27d93e2693d8f89068941ae7e78f6e93d727ac1ac89ff069627ca748c35306b22f4a71ecf491ebe100c7a94ded806a53aa676c35117f51a961ae83531609001e8fb80070eda47f2003d1f704da0f942148007124250cc32e94f505ce006c8f88ea8800f001c15c82b505761a9498485cd10664ba45e381170dd60cac05f91470e461f7427283bc8d4b0ecc9748098800f001c8fb86a50edb496c31b881e8d4b47f4003d1f704da0f9400386bf0d4a50cc32e863523260b8c8fc46a5800e1732027d18f152a0d4c53b4007a3ee17bc2fa83e504da0ae41e18921000e4c243be804f057609141708f3b0d4a47e41ac834b1cb603440d88cfb0eda2fd2003d2e9124247dc2f783c30bea0f9413682b9000e4c223bec77d094e12945584007857603dc1228243000e252435282e306e21a8406884cf1c7a201c8ff906a8d4b0aec07b89490d461a9c30f84cf100e1df48fc8e5b019e02946f640078d4a0d24171888f000e3a4424385011aee476a352c245111e0aec07b84870d4a33b28fccfd324c63dea8fbc5a90b5647f27f6cfed05e13cf60e68f8c9e673cf42388f32a3e7223422751e790ae51c2512d1e7144a126c5184d8185d6360417851e7894a126451451df81e61a2a8eed3f102f91ca619287290481476e25e851a8917122c70851d3a2da474608792fea33f51348cf51cd83c6388a7cacf9507c9471e02889708dfb088c37e8394891b123421251c3847645da8e0c6c30c6637b28d9c3931d5a146a7fbc1ef1fed0f161e28072a35f15e475051a7a19205f213cc279055d46962ed86ab01e250528d1c8410a9d467e97483cb259a160418a474b9b3a4bbc3a580bf25f146762ed919ca3270aec3689192a33b03c4157519b84fe4a5413e5197941202ec58f519387ca10a41e9510984ee44228c7c35906962a0a8c4c51b0afa19128bdc00f28b545e66d38310a2ef45a41f8516f821e2ed2748c47108e63a428b4c5b50b721b328aec8d724a138f671e84711c653dee7bd8e3a9e1b3c3475f4f8d9e763e3475f515b83ee0aba7edc39307223ab468a937f1fb6146c1868d8ca2ab118c16940d38146034a8a8c051284945362548c96a28b375490145e386ba1b6c06184f7035a1cbc39887fb1036466c2f15031a40e40c495b51418f121fec2f24db59b6a38f289fd08f07c942a606f90a8a2730a949cb4895912a1792899c0bf1c7544be95c86b1119d448605d92a4a2331be4955490386820d0c13a8902a22714240cf8af89b9b4fe41c787e7a6ba324a268c83f09ce13423dec7bd27d514de6e6853708de1f9a886c28d1ccd442e6208bfd06b62c5a26acc0b180a13546014cd38aae15c4669510981da2272876c499094e2b1a875cc85093a2b5286dc49d190d308e611849b093a2a4a611cc2309522a2a86ccb37093a291a572c5c70b8a2b9222dcecd08b63b227b5c47108b63daa35fc6bf18ce127455650cd81860a4a837c1f520dd071e0e381bb040542be0cc84cca07f009c0e494609e83262c2644ee3838606dc1014e878d963b8a23dc02b08c7049c81f445f9d0e117c23d84629c6b1bdca5344319e8210c485784031c69373e6e78e00a18716cc1fd50b58b661002859c727240d16de89188568b6716cc2db4f939f2630ea857cf411c6500e60208038a14f1ac489e50a385924da283bd32d0b991e863d09012a0e70cec83982d2a0e30fc47844c8199024f745684c81893a) (ReplayFast.packedGroup 6 0xaec11b8961048a0b84173843912b6150c9b1827f12de0fdc281889b08ad256e21c8e1112b610941fb857d8a06115a261c2b704420acc0be814502fe055c81a85f11fee10d4215857d09863e545e582db05c20b9c29d853d1c223e049b9850b08ad3e068ff908b120d15f61108d231d463fd222dced508b50f462be83d0880b10146f54f37a8364b4c175455998be302c18d8bba830315640c04f219e6e3c847798f8500123e0211cc23900e200aa969c56303b5434e34e90d295eb4f1c78c8af50c9618aa891ce1122463aaa8d3d24f291a24e476b805d1a15465616c8f1295eb3c64927893925522bd46b44ed3a79a3b4a24bcd43092d4106a4e8f9f0aa63e8a7aec6c123293c461438f1095eb41fc000454d8a9a421c4cf4585a5ee410457a44c39f2a161413640ad898602b257acb2d18e2304c57a8b7a9d1b43bc157919d275938e67338f9f08123efa43bc87718c5068e7ae8e8d034638e2751cea304d916be29e85350b5e469a966d1af259343bc13652bd86b20d5c5a64d978666365c99e52b79e06403a954c5570aa63b72952c5c7189d4a8e62a8b1f16e6301457ac5c715e939664198e58a53b20cc94e820d13f504c60fe81311b8d4a862048e0e99db536438e46a58d4a33b45a6529d906639645475041a042410294dc0d1038a261a72cc2151cb14a5e1ac913c976703440248bb2a52b176c21f5293813e03ca44fccc126bd1906320889ea5234b0c51f528fa68a2a228fbc5f11fee02c269ecd3d23ed4a1e27784ed142d4a064e489c509d6273a93fc57f04b9466632791989ce31164738527d8db21a1a2c2c58507c92fb65f6849d14f9134641f84d0922f07bc0fe891702f549cea7682f0a3bf1b8436d8b4c9d8b1bdc32f4b37894a126c59b4ec39d861164762518f8b5a197267dd38323be0522647c4e509b213c4647494f91da33ea072c0e50da106be0d7894ea2fb1b6c8be50739bfe463a055c0ab20e541862ad90609edb14747b651018dee22da13cc6df288103a607482789ae70d8c6b942ab83ee0aaa310c0f10c4140762678f9a92e708f44b9499181ee0aec4c8494181ee0aec4a04fa780323e9a752c20722013a562da901c91331a6c44c4cfb8c723a5265fccbf19f517b62af85ec89b70aec75244d189a2136a297c5c10b8614ba039c3d900e5384e7098aee90530b346d3831512a220a20d7c31f035d2d4e5a98b68970317145c05263a19e2c02305c1f503fa182a479c2d111e5497612982aea48b4bec0fe91e0a483093c4784f4b9fa23d2a76ac4711da948ee65580d120f60b4a91ac24f057948be21f83c10d5548ae12792e8a447134c5674d438d76350a90bc43f24130f6421251f9842a4d328fbd0bf04b9469e12e826ca32f0c4418786bb27a5456e7b086491eb944fe08b80bd15dd3e567ca817e8bc31b842f0510b87be469a86dc3dd04d9319e252849b18cd24f649e8440a0db0894231505d87aa46ea637c4dd18dd24f61ea89e4837f049449e41b3837e06cc3fe500380264c627e7c19901713cae9c193bb1e553ca610f81d0971b12a486d4b89893626ca52dcf291712296c5314b899e522e245c64fbb828e24fc0da4f6b8d62432a719c5c5143936b66d684e909ea325a451c1471145296e24f84ab14b5241e7b58906911b22347194b3f836a45ea21bc437167d3e668018f989f3b07dc0f781d09f1312a452f4f77980e31741ad8b209ee3109c89f4f6d9e3a1b743738c989b8f03ac6e3463f92b618fa7b3c4630c113d5621e93ab087118fe1e3863e836b07040da82029c67424c25e8f2d1085182e058893e869b2fcc615834d168911b6236860a9c3719cca8c4843911a422222bc45710852d0627884f309b22d026f6d14127f111b6235846d1ee131ae35d8dec867f49ec8a4833e9087210c7ce84591f75182e7c284711ed90cfe1a0833f0c164c7a59fcc6b09b213cc59f44db968e136c59f4df7804e19e419f895122b523ce16788f29bdb1b0c3658e809b8702f407d4d438d861b2c3678e809237246c9284c7ba2163dda5d9c1bd130d133682e8dea8173262c26640078172001c5d98c7b29e605f263dc26d176716a405cc0070172050c6fb4947928e315a05cc5f31b8602e22a3cc4306362eca05cc5f328be0aec63d88b9057202e4003826d0a8e15347244bd19a862f445854c7b98f617cc6e1c26d1eaa001a63dc5f304da02e40038c7b0be609b405c86ef000e10cc2818cfd05ce05f22a3c6751ece0b9c84c854698f705f41738e3290c32bc418d8b228173001c2f9945f017210cc15d88b90572267c136817d05c20b9c71f841788e2392a05cc2b91b86517c2f98007057609b415a84171172267c05c8c7b05aa0b8c2858f9b1c3653646f6886098f738fc2858fce817334fc05c82d52159105e15c841708520ad42f9826d28be001c15d8f5504da05f42f882e718f602fc0618bc319fe273263dc50b1f3653647c48af91f9e38fa20bc5f304da001c7aa82bb000e17cca2f8dc30572105c1364a13942602ec596441782fa0b9c63d91ff082e285263dc0b918f639a6326864f1cd137b61b9867f1bd9410e8218c2d06ba2c3a821c35906ae2d1a271c21509c53ba668d9021232d37b617090991eb5370ea2f85f30576177c77491931b8637b421988b89bdb3ba42f9945f2326177c6f68f33a00a545463a4ee98be6)) (q (ReplayFast.packedGroup 6 0x3cd2308d08f06210f0e06882db05c20b9c07b81f1009206c40de8143048a1b04440826904be099c3f68007057a4aac46f86b90d7a033c04f80a511262eb42de86c9091218442a783c30c7e10f2364c3e5084a10f2360c2b504be06f40e586c10d7a176c293843e8d8303dc4bd8e5b055d17de0af830e8b532fcc18e8ba088c311847a58f6088c311847ab84651e8911867e884611e850e062fb84eb244507e60e58d0683e349e4032824703e216ac1359151000d07c615d8065048e07e40f882670fda001a0f8c065048e02cc13681f11b1201e429a925e83e307c417541f9a49207c436486c103f20df449892ff0d4107c617381f083ff09ac964923e83e30e040f885a924f107c6172838103fe07c4a5f81ff0da61b04367878f1186124ca3893711eb91e3e36081f10b9a312c293843525150e063c7924907020194123837d04da0244049923f247210cc1728d05178e2b140ff86cf11651e3e032824704da041c335d00701a2050c97942858f1e0a120c5c66b0586062a96bc22925ae4eaa9c0d38102864e3e135817ca70308640a1817d20c6509c8f5808f26894dde04782bca6e7023c7fb80a71f294dae15e8f11854209b2231c1f503f23632183c46322aa3c4418388929147228c7d9447b9dea0a3470f4399847a0e64057847aa6d3171c0f3535f89e252c29accd571b4d4d5e2a7895101d14d4e36586c30d76003c0098ddea69f2eb4468534d880a05c47e94597804e188c2cb498783fa2ecc4c3804321f931ae635848ea69707bc0fe817a940b2834502849f141109d6010801104ea23c29a4c8e521dd403642e8169201a00029a3c06707ae02529a2c04325e9268602e89a0a67b023c068533b8392341a80cc26720314ce6133825f266b348c0035269a4d21e8a994d4c510b14c9ea3e85cca5cb10641f251a3804e1bb42cd85a31ad93c5607e886925393c46015825505a504ee09d92e48f6b1aec3da46518d321a4c42b91a288071b9432843a387464c14788952b050e100c78a532584a20af2991c2bd26330a9c1364cbd8d424c6465e531fa462424c33786a0823f047c0814cbd997a1a8298cc6710cde265a30cd1e30579156e2ad8619048112360fe848c915f125424886bb0d86132c4575315808a05ea245c48b040540ee10380bb20752e162e285c717094c3664b91ad16893b6ea74864f0c9a3b6a983cc1301862c3a97ec65d23f94be68d282bca5df4ba42e64ec989221732738cec908e639c2764cec908ba39ba976cec52a2625f26efc84b1bbd4b5e25e9014a5ab149c37d843ca59b54f434f865ca593098c003494f9d06253a95ec6390a9147ee8cf91baa1a30f648fd4df5807237d22f4c5e921a2475a108c2111826083c5564211842e08425e2c08f05762f12951cd93199916862af85a09fb33f647a284591ead3f9635e8fe4a4cb48f496451c782fa08948e351a78af20f64a66519b825a532a8bbc4fb2429448e88a8dff1dc1434e8419089025205ea813c0850be1406612f800691af235c48d4f9580c203ca7c2d183088104c60fb81309f030de41ba8ba49dab4444a2b92149d471714627474b9dea1d2c7b74e1184de1c72694c07b20fe35a2308c6bb0c2131862dc828095eb4af4619835d1625195e8528656955341bc450906f106d25be1b3919a8d3b31849468b7a8c0f24e478c9331249d16be0478c4a8b0b31fc9468b928b07387c2b88e668afb4bb46b7454d890e160430386448a974bf42c844c7851634da261c95902f5023e04784b3010511b635e86c50d45115e0a99026886f0a5c00e884901d20fc2110cd2905dd07ee9a594f71141020e0888221010607fc0bf40838222043c0be845724ca088481a85f104d2020c1ec92cc810707ec22b82b70be205f404182df05ca15340be822105ca05fc0ab8269056e0acc0138f8d0e3a536497b8d3f0b3645da041c45704d2020c21b44398cea1bc43514437844240d417584532531020e15d822102fe115c0be81fb04d20adc1598157206a020c21c8437253110e60be82d7069205142c490350be23fdc0b3843908da25c426190192545130e2cd85a31e121094a6c83f91e262aa41b9446d8476152c70888bd1272523402e8d0b1da910de8448607243616ba0fdc45704d20adc11082b30b1205fc0a990350be205f415d8435085616942d6846d05be47c417284c329b2131c21b85031f3616145e8936303f5130e4ad817c88db09a411082b3206a17c423682eb08a61c74a6c857c88db05f415b8221056605fc0a990350be23fdc15d846d29b2130c2bec4c70af9130e662912321a61c02236c16708da5234927893900ba342c22d446d82fa0adc11082b302fe054c81a8ff702ce0aec66291231a421a74a46846b234d115e087817d044205fc0ab90350be23fdc15984c308da115c9668ea105ce25ba236c2211a463a8c0ed445789860adc11082b302fe055c2f8817d0576115c217846d04da213c298853d0b062bd417282df1d8a09b40fd8d150e392bd611090351fee17c4159817f02ae0aec15b84c308ae10bc236826d109e25be29e8e11253111b60be817f02a640d42f88ff705b60b8417392992246148c2a6846c88af130c22b817d044209b404182b302fe055c9c98ff702ce0aec07a8439084a536457a895b85ca1c7222bc4c304420acc0be814502fe40d42f88ff70106) (q (ReplayFast.packedGroup 6 0x40567b284751d1d3bb677681169fb70b841364fb39f660af27ddc6c905793ece2ec925c812f491415e40838af600cc04b4035806a020a25ec03509793ec601a91b2922300d4488410d806a043208fc035023d3dfe01a91549ecf00d496b48a3806a228a791c0351f653c6e01a934e860f00d418340a9806a02a20d9c0350365122e01a848a91a300d44684987806a261a328c0350ca122be01a88ae98d700d46354ef1806a3f6a554c03515510f4601a83d09dc700d48cd41fb806a07ea755c03525353a8601a8f7e99f700d467d4e9b806a3eea421c03510852cfe01a8b3e911b00d444641b5806a06d274ac0351ecd3a4601a91f29d0300d48f341b9806a06e21f5c03507d5388601a91889c0b00d47554db7806a46ba6d8c0352385364e01a91689b1b00d485a41c7806a071a6bbc0351dc516ce01a85b29adf00d486145b7806a16da6b0c0352029355601a8e949a8300d47404bd9806a36324c1c0351f61252e01a8bd891c700d47024899806a2262450c0351d4120f601a883c913700d474d4893806a260a42bc03511c5040e01a81028bdb00d42f641f3806a07ca429c0351141182601a86088c7700d431d484f806a226a425c0351125211e01a8856908300d4429482d806a213a3bbc0350eed1ff601a88468f4f00d44204749806a20b2383c0350ff91b5601a87488d9b00d436a468b806a252a28dc0350d990cde01a868a840700d428d410b806a080a072c0351c41031601a81b11fc606f40f940ab806a35546a080a30f4e3574788826d235209f429d8337018a097403680ab03260392055d1a90a764e1408580ab05d10cde8d4853b014609f443e9139066e0d94085884b021e1c1a085c03504ba213c085926a97d73a445f5834b183d35760878e5a850308ec140825307e11e9e6aa80a31f2e11a495882811e22090c17187a7032635826aac035047635548b48655132e215c15291a89aab51c423480a325620a0440482b301a1354e18d8af09a83028c04780d1043208ec06780431e4534de170839495f702ec57d4d1781762c8266ec9d501762b822cfc157299242e466e822328ee0b5c2cf4cdd9192337267ac2190b3d3376a64808f24691e3e01a821911261e3a66cc2130b8a4ed2666d177182132de1038209150e023c4fb4cb18c3e189c2a74c9d806a23445ec4979806a08644bc4c8b806a05f40458bd893d308947a3492d8d4219cc98f43cb88320f2a455c4731d611e3e10c89888c4b49bc7fe908e8afb46541b940c5804e18e447d953713d2095c312861d01890cf619e8b068a9722e40478a4101862a5a270ce6b1f160a3476e44c79e360a2c7354397810a05da1c1c4e111550dfe01a906d200508d6042808b125907fe2848f9a80e70f8c03940658ba24a5201ac065048e08d41bf826d006a07fc8c8437f83fe506c01a4235806a07fc92a41af835e4a3c55d41ff806a0f7c1ee8065048e07c6691826c82731274645407b9de24edc9484079810a022c015403583fe36c46a98035027235dc1bf83831a2e01e46c98235051234da03cc03b00ca15c48cc4035806a01e46bb826705c23274171847d196d00d603c81ff1aee019401a805b072e406491f80f50a9607c403d87131fde35bc16a84c68a970b8467a847d05c636da263c06505c60b84263878f1aa9131e23e864b19b10e5e0ff807524e90b1e088826c83e3016c01a85550ae2152a03ccccd072e099c80c923f01ea35dc03282c700f232c40f8803500b615f2163c37f0706357416384c7046a364a1cbc139072e345a666c1ff1b610b1e0328cb10f2e354a0f8c06519ba350209ccccd03e20b1a08ac11502710e5e1468d5c83ff09a468b81ff01ea09ac9118d7700ca0dfc1c18ccd051232c469b823525460e5a911c0b303e209a416351f98d261a642bf51b39082197a8d0c64b1ad1441e73a82871cfd10062a18400a05b106481650cd9eda0ef283fc209194934a602e8d2895533e745545059a6fe0df280bd2b90db6405a812d28d29660a4a488d4d911422c1c9bf848d0a350bf605f891105f93f464a486a69f9f043c1e14f2d89fa452225ecfcf011e3304a8091f1097a020c0f7852508824a7c2e78f2d0849020e0ac889301053f3e29186990a153cc62f78440823f048408f8cc091db23b47984fa780464d5a231c1f708c52ece0f88bb29ec30d748664bcb8b5a2f2a066c1f1019920d60f8883498c331848834f358de23cd27aec047268d04ee0a9813a9eaf09ac964448d8d9612327a5c36320b137d61d38df49e8b03aca164e59a53a235628e8e58815704ac05540e98baa03a2065c049019606f40f888d49e87085c28e80e7011e47e2795c0111f4d20a611e88289b9b407c6e648f3847a23ca422d4611e550df61be91b28107020c422499d83e226726b6c0271ad9240e01389029e6b19cc9e24f318c72258a76fc6f70cbe38d476f47df8b4a1f7a778c205040e08244d54e8d811e11026c4c27106a24682682c6db26d12e865d086e30dca30125d0cc570dd63022562c02d01963702498c9310dd21b7c63c4931982a1b6c60c48df9f9246fa22ad063273a16f2096c2ef26224942086d0250976150ca6a8455021a04b2461d27120fe499a459c64f02e242023f6c4530f1f0bd479846d380860fba367c011014a3f3a364d0ef233a504474646c1a0b6110231fcef10f2e) (ReplayFast.packedGroup 6 0x144615d80f70b95143e716801323e1130e14b801d12a112f6152937e895b4c0c239848ba20e3a5a237d0952a5e130a001c0030fc90fb600191668787000c9b343bf800645c20f4c00303d10ee600186b6876f000c39d439d8d361a5410142c5a0de1a7c96542878b564952132c37105e108e61b8895c823f1bb465e406380c646fa08dc82f1dd234ac60589f5238a138c3ec81e32319043662c8a09163e3014081c6df01c7388c0f18924818f37e462c84f5163d028615d8bb501461b4480392a7000d01ae2af88470a9d000e0358473000612b46b380a10fd2358a050cd79095a031c6b3406b800612b46b3806b0142338467380c78ac60f5479240a180d612b405081bd018e4cf49c140c7895a06f40718d67021a12b40de808f2221028603580e3095a031c04780f70142040c0d881f312b1040e03580c7011e03dc25680490142250c4ce40a1895a359c04f80a10eee0b7c8ba87e91a5a35ac3d58d3a818f12b46b3810301464e0c0e480c7078639f46ac410381c6359c081810da35e359c2568049277635ac16f8d3b1a8e038c2568049023617ec1ce87bf0ece0b1417a811f0472347a081c0e3095a03160e480270189038e00183bf1acd01ae081806b19f1032e07180f70092032c9b893bb0a4e031435d93508197089410f93ba80d712b46b386032112038c03580cb03da2eca035c4ad1ace180c84480e301ee04940248003013e00ac035846b0f763612065c4ad1ace180c84480e3021a07d405080ca821b12b46b386032112038c1e180490006042c245877702c2122442288351a1a072469882871ab5038e0928049011e4eec81f81b1037a3fac07181610215040e081845919d504262af85791935040e256845908d607e46cc409d811e0332001c51104ca02741dc8109000632b42c98d9e8007000c0818109077202743cd83b507ca11cc086410390e60ee2001cd670c0612b40249089076e40fc9b893bb05ce0b940d88003127e040c3c84003895a0274084879b232a0ee405280a30746000a1dbc3b51ace180c84491b90d86023c918809d0f3604241f284ad028621c425e85f10995042604e84ad076e0fb40848cf704ca367c1dc80cd26e211ac6d443b787720edc38287eb0ade09942378d031a9911be256810907720edc38287eb0ade340c1f683b9095a21746c58cda87db11cc1dcc09d0f3612b46ba83b70f3a1ea469683b9200e329a1dcc79b095a02746ba83b70f3a1ea41328d6b1a5a0ee43dd879f19c10ee63cd809d1aea35c41dc8ca708de16c467043b98f3602746ba83b7095a1e743d48d2d200d000e1dc879d0f52144c28780030a560fb21dcc46b1b21027665483b9013a32ca1dcc10f095902763cd8d7907721e743d484ad1956328c6ca809d1a724bd402489a0994712b46b383ef299601246518cf8995309946d047bba6e2023ca2b410d895a359c0868cf926e2072c25e479b9ace158c7e284ac84cb11646b3845d195209941ce8cae84cb1eec3cd84591ace39f41db82651ae932be16f8e7d1a7532a62568d670fd2338264fc4bb29aa3b8a439c47310e51f2e2fa8202895b1f2c25689a188e633e2439c46b19e11eae3d5839c90bb11ac6a747cb9ace0b9c6678d1905ca0a346af47c9815a0ffc6ff82d9229d12b62568d788b2313ec0ca821f03a512b68cd84ac8a1b31aca418468895b34241ee83d51ace158c92f8d231b8212b464f8ce719ee33541dc805d0aae15bc3d187050e361fac03e84a90b2112b61ea8ccf10ba12b428687c9051a356a3e4c3b90f3f1e8c38d89a08a1b348c1ea8d0d1b7a0ee2256cd2307aa359c2b185110a1a1f2c686845d077205ac2378d110f3e344c3e4869f095a191c92b47cb87ba0f54288850d10e61e8c3e583b91b0e05ac256864f1a9121ce1ee83d50e3621cc4d08d86994711bc6d5485d9a460f741ea8d670ac6497c6578ca319520edc3d1874510b93426a378d668b63359c288850d05ce351c684864f02e215ec2d884aca35f0f5496943bf9cfa358a132c3bf077209928cdcd791cfa359a8cac3b7077232ba1cec5fb02360e726dec16b1b7936ee1ef93f09b670f549f84d2d814a028c6964d8b819a4dc21dfc5130a220efa6b3cd671af2362c6dd847527e233e2659c26b1965362e6b38dbb1af20f541ee8d8b1b660edc2a98649073d359e2388dba9a5b34b404e8d6684cb347c1328ca69ab3342469682871ab112c637b84b0a0b319fc9e843b98a2614441dc4fbb884e2ff27b9c6bf12421df24c9c27f20b2214c29d854302ae3dca2e8c64f278d130e0ea91aa8847213c7488423087a17449fd933708a1080610994088283050ca478219028207f410041b588aa0fc20a0c4b3098606d40a08219232a13ec427919b1d5125e661a8bfd1882280406f86df06b2443a0dac08f01ee003c00c8155036a255a261c4b3010a12cc10c808f25aa130c29386bd2a4245b407b88a7028205ec28b81530086264c015842501463eea0a0c08f01ee05040b989788987086404780f703fa018407584c2a357023c07b808b010a25e28cdd19109654666781807ca32b050c47c5189a282234a8b4c623231d45564cb9062914f056410c8979262a40d2356c0931796229a1c1d1ab0d5a0e0a861cfc507c942e62768d2a8ce7080c3398d6ea16b1b6c9074e0388f6380a836d1630b0e3f42154c2a90579)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57e013815f1ffd075e12a85f6819b478c8c180cd02020ad42a2873b0ef903368f191832612478c1b89183178e173425384a50ece0ecc0eb80cc8ecf1294253918323fa10ac55d877d09ca231a39dd1e323062f1c15d8e59022e02fc06e8f150e461f74984873589ca330a2a2cb53149e2d3a0ebd1e309fa460c2678f0b264e47f49848bc7094e1294566854503ae40843da90a1012e45ca2a2c2bb056604045a9842b0e6a2aea0ebd18323c6396427e84cf264e47f49848bc7022e1bac81080bf094e12941de90a10fba45cc3918f2d24264dbc55d40cd870a458c354809722e6139481090a102b208648dc817b02fe033403381d6871f061c138854481af17cc0da403581ae1cec58b80d7071e2cb43b380350956290a3b3c0d70c8e1d9c06b838f09562cb21c7c0d7071e191c3cd87678ece290a3cdc4a901ad0e3e2198b0b0f3600d496180d70dca290c18f838f0f121fec2138b27240e2cba3cdc435165a023ca0047039d06418a06bc0d728022cc42cf8b310e062c2c37c822305622c5c04985ad0d5a17c4831889a8e072cc43ce8b2f01ae1c0c3cd479d96621bd406b85f3116e1e6e24c8b2881af2cb45988b170b5a035c52186f7116e127459440d781ae10cc58b4791811e10f40c2c0930a92523c2d6918f218239f443183e481af2cbc04789c501ae2c2c109953d099e0614599929706b21ac49de4185830a023c0688b17012616b45e592cd1e221c720c2d37701af023c4e2822528ee0ae41588349165e2b8c0c28b3306c6240457e80d716551d9e5988b170446024c81a873b89362ca20c2c6ff162e109c59385c5212e133c47a905b15fa0d243349016806b2c2c01a8b310c6e50cc39d4035961600d42528b2c806b089401a8159114a23e496d8045030a0c6c5798ff325d23ff412b8f072376024c8a492e7015203ac0ce88d10161061696d8075011e27140c28b27084e2c5a39dcb2f0e07056404789c511b60ed43818b2710422c5a381c6e92061061610980df030a205c34886af0e3e2cc43d9916b11b51ade708928c8c8b02f4100464183d6213230ccc6718d2126463945dd8bba11742398de88bbb374422c8dd28aeb088c0ab817a84770ed435540d5847610bc06a43ab821e09a438e423b856e043c134929f0836107c92a826b085e174c047823b0aea265c78483ab0c063e6ca4186be8aeb4ebc78f8a6b1fa50eae2e986c51e12265c4ba86031b4908ee11d88bd278e05c443640d58566043c15d93a10aea17742da82b701aa09ac94f83ab0c32190494f86c50576460c2ee85b5187a509c6208b6d17b64ff45fe46418d8a4f448c1808f080a3f4c0b89427153a2a1454c8aa5009e461230cc10f057609a42ba85dd0b6a1c7494f8113057615d42ee85b527460adc74994191e121a7c28482d91dc117eea4186032659028615a85f305761b4444980a1036b4cd413640a1857617cc464925b0c6a028432e80f70da606d22e5c3e50ac6430a1d1c04d1dfe363a0dcc069252503ce3728200819f4494381404b8c3210cc21483d507b6172c15d800702fa423c0258011013e028c052945f056a18942448eab1aee40641d1404b8576034421483d507b6001c84783d9217e18640be84330b960aec067804b0bde17d415a862501e6121c2448d77037217ec101887d07470e8c3be461988520f541ed82bb0092001c06782bb01a2423c0de884b09120ad431245cb8be61bd430c85cb0c320f6421494f524b5186615d86d08bf716cc81645cba4b61b0c31b83d08b63490c32e406180c210922d5cb731226282204ac011003202a404a43eb8406262c6c643cb8796469c20c800f0036058494f80ad0a4a0faa2c9c2ef06ca1822295d281250e41945194527861a042a226c98b099211344c74511844a247a18bc0a323910c2e31090010d550c2620f93ac85971b2c2f782a921f50a1e7ac845d1d1d08f63208fa683a30dc404b41c5854609f204bc627012d06462f78202812f188c8c180970dde06440e8869305be3e7483791e305ba071483d88a905924afc26782b5047a0b2c1438f56859709b493f800f00ae38b49ba8f8d076610147688d331b9d08f603a8f8d022e0ecc5e38ac10dd64c220e2c6230c0a025c377819105ba0b7c8378f9d047a172c8149183056a07149938609004209f438e41c5a3564e2a0c8c09703223fe40e28cab217507160c8809705be54bc8b186d512d50646302823d012e172c3778693038a3f1410182dd03220c2c16583090372212c0038061008600aa0c8c6ef056a3d5c368923b24fe4d141364097812e1a640c84097812e074616f81d8812f181411e809720f63d2c0518e5b200e0af415082770a9e460c136859d0881025e8b1860505be54bc04b80a325ea09f400982a1062a0b4a04bcfe522c618148f180972475064681485110d26080c8f182dd057a07440c882190a4e1c7431191e3057a0b748c192bf05424c9c30282d30026008400d82830a7619149179499062d149e31182df1f3a18143498203047a460c83d936d04ee4afc6a18e2113c9074630282dd0d26144411e8cab0da2074491d82d3102a09dc02186511e21074611e935906120c2c07481b9054603c41fe8e868323478c15e82dd0a220b7c8c181d11f3a47ac8fa81911d2a478495f907520ce485c78845118c0a1af428884c325560af2289c08f0c31) (ReplayFast.packedGroup 6 0xa0c33882028adb1b749eb4381870200d2226c0d508790e0627a8c6e808f011c5598381150e0d642b68381150e11348108aac8adb011c559844d09ce2ab21c0c44d155a011c5598125155e0adc4d7838114f215ae1a991b68703113455680471566139c2268aad008e2acc0928aaf056e26bc96f803506c20e04a3c82bf0ad6295c10e8215218e42c486587db0d6217143b594350cda007c5538ab114da03c432592d1029620da1c0c44d155a011c5598125155e0adc4d792df006a085455583810cce007ca1a8617156115ae2268aad008e2acc0928aaf056e26bc96f80350b8e2384867954d04de29e4442838084170d7410584ef21961ac4a85444d889a00d454b8047156604945578427086a2a9c45a89ae889b113454382b114ae011c5598125155e113454390cf14f2143e1b0905a889b2a5c0928aaf008e2acc1ac844d135e208c2138aa6889b10d454b41c7a27607744844047952e11340e38a87024a2abc8c1803525ba1e243fd86e9084e10d45538047135d071e15b89af0a1e071c556450f824a478c01a82b7135e2abc82d8363056229e48968a56838f0494557850f15621b841588a5723c6459401a90c7225a133c0e3450f824a2abc8b482b7135e478c01a82b114ae44b453c83630d8111368b4877c83a70db482d41c79e9629e20aed173057607447f34125952e3dcc2198a96808f171406f92b91c462acc8c18034802b005402381c70ef9011e0e382b9056a011c15d801503a6024ca47862501ae04cc73e90c90bde17d421485310a66113401a815d0c325414a7891bb2a7e0564372825d024a00641ff88af099e3de41a491cd0ed1113610c8fd510590a062e88f18838f071c21981d3a3da47720e3c01508663fc20d1c0511e45011e02381a3002a0f54a26842d1e3d068e1308db302f9057650a8c1718e62dfc05d86eb06ae320a023c0d7008e516203fc26f1dc100561d19259110219742b18ff50022003c00a91010a1e348c21a80f71d8a25f471a86f7084e418c1ef85f700fe50640f588bf08aa3c442b6407fa4b2220432e8e7d1a464e7400a84270dee440471a94a90ac63fd400880130a4a01fc17483df02fa3b149a984350866057499181c682bb4964440865d1cfa348c9ce8015084e1bdc8808e352952158c7fa80110026149403f82e91d8a10d407b86350a1205746ff80ad0af905769ce8d1d06e501fe30487c923d600de68e8508802b220403f80371242005201bd259110201fc1ea905d08fe19742b18ff5002239f4691803707be03d4136815d0a760a04303415d84da0acc69e407fa4b2220432e8e7d07be05f435f4015a4b2220432e8e7d07be05f435f9259110252a421f865d0ac63fd400a8011001e348c1ef8e7d02fa4e741ea864720ba18dc03f88b70bf607d40f681fd0dae1be449e821102ba11340e9856b006a3ccc0d1876517820ef43f1878d21ea129c54341a3834624d44158de0914b493c9e381690f51220692a946f0cb917de2fb826c90fb372c6eb828d1bc921d601080a311e121ce06e92e1221e1c7c35790e890e33bf47c78deb24a6487c8cc439d81820e72436c4731d1d218e123887490bb084c1068a90909b3f7487187aa8fcf3f7487187e68cb713cc822456d9dbe09b2144ce6305123c5a1aac4f506a9096e298853b04b645e21f5c41b07d5018ea7e8e9f08ea3e8a01cc17300c500de6fa80371b8248cc01c8df5006e16c46e040399bea00dc1ef8dc0806f00e470480371cdd0e3e81e8779071d105e10190631b62196a191d3c71ef60c8c1718f6486474f1c7bd861305c240520dec623234633220bcd13f02f10166013909d014606c40de8973005622041518336800b391c2a98e310c2626540028e0705d60afc20b8dc502e24184019882b244236bc3a187410e7e1ca42b680590e321dcc3848001064640441098305245a438a20bc47123da38fa002c00510ba3a5c7188e470aa600c442640059c620b6c71384171b8a0014714441785b6105c71f83df1e6d105e173841690bb099c6e2484d918638a22a6c6cb0a9a1092425cf87221a3b623bac08512951bf682d86fd1d19018603380608edf171c06e8fe1224a0a7217ac17d004e21440218956800b05c432682f506461dbc3ba87630e3200149334845a3f23e5a393c5e50e4e370a410c18901760efa3f2cf43105e2c3a3dfc04b07c91d5e27b902f1c9e1d5a3ddc53b29a51eae37286df19311ea67008e75051239fa0e9cfe303a51e7e1d8853124c11e762a28aef02024a945e3479b97024ef23b3c03700623712312c0930be1121e15e826311390d3e84784870c490c4e1a783128e774d8c8a787de8927330470e88f0891f124c247816121a11bbe56d8a63219e2a02026c0a5009a4022308d2f51e1917de158927e873f0e7ca43459786ce33ca1e9c6530b6601aa0cdcaf903364d8c2a7827b229d0f3e7f983d30b0218421a7ca67063e0f3a189cba317ad0c1e1a784b882bf0dc42cb8cc8812f0dc404b86230cba025c31191a2812f0dc404b40cd87be436a04bd183060e478c066815f06260af4377916301ee514404b86270622095c7e84313a2c64b1c7f292fb248a07b40fe8f51106a54ba183c3070199057e066918302be0c1e27e932683ab1a4c34c820282bf0dc4013821b2a3651448b1861f271a057c18a831305be07640ea80c9060d)) (q (ReplayFast.packedGroup 6 0x22921e9c5ad0ca104c606a80f71b26166c32a865320e2105a06ac59b01aa09a409882e50c310f2e9278171278d03562d686530caa035420b413180aa166c134826b021e36c4452405580d616b402a8131056e0acc1e9862307962a544338a53219e29dc74180d50a350f2e31183cb25890f4e548862315b20f2e1ac9021075713ac023413180aa14742d684408193179433487f70fe6233a02ac5ad0192015409882b7088104c62d6806b0192015456888890692162454781310566035452f851b0cc61c0c8ec8a7c82632b4454786e9136e4504a0740558b3609ac329855f00aa04c408791d323a203dc15e94190c3602ac1e5413180aa04c41d543cb83d615f21d5c5ad0ca619547aa843d089a1a7c15b8fae8263166c32a806b085e03dc023925902623e6c20d83d282631a7c28486090bae146a02ac5ad0caa45dc90c821f05b20b940dd81cf026210bc07b80548263495421e844d020a3584754405584d216b492a826b00aa194c13183110b3601ac0988db1079610846db860b021504c692a86530caa157c2fd94070262042c5d683eb0bae1092064c0c9004e416c2cd85ad07e2364c1d58651857a188421e4619821e1c72064c06b15a2162430c862322322b5454780c9231226da064c59b004e0fc46c9806b22322a3c3118ad504d20acc52f93fd0e3a29f40648e8325e118660358ad10b12186415b82b3151e039c52f86230b8e13fc9f3461980d6291c5688589136e18643118ad48c3318648c48a8e8c330ac488e8a5e8ba7174c9044601821e3f4a25ec75125ee011a039c0f1241101ae134938f00e601ac2f984bd26664d9225ec07300d612f43dd86710a3512f603585f300e6023c07b86510173426c220406b84d63fdc2f88073011e17cc13185a1017201ac362859b05be03dc1728343249a12f444e83f080d709ac2f985a10b363fdc04780f700d636c4243817d01730b9437e407387ba1804a4780730b5a09ac81b9175044618942ce82b10286023c07b855f213a536405c86cd149e45b430c4a4f82860b9441885088d9b3e6c1728ccb0a460e52300d48f00e616b4312855f0d9a050c30082e520b6142ca9646cd8f3201ce366861f291e051409e826b1fee023c07b87df04c64934074894300e600aa367c62f08051b36a4782e50abe523c2d6862502861b34300c4cf0c52495c30084c907032d041c046cda91e16b43668f83291e16b41358143011e03dc2af814524ae142c11289710a1218942ce808f01ee157c05c86cf07ee24be6ff871c8d9b18940a1855f0c524d8c57c461b8c36130c366480d8df6425a1a6cb4518e62fcc1a6892e8807100c4068ca48a1b495c2864a438b8a178250fc5c5206643c231ed2b50c7927c68b186d493cb15747a449cb86da06f24e2c6231ae526be8598816805300a43ff92069343168ca89499d89d62b024cac34920b5263e36e84eb1fd1262e1c78782930f16b475d448fa602130a101c6f70c6e123c7b3820290a3050c428497f9f0a25f631184d692ef0374460495d9a463afa4a9c97f0c4650a246cc4cf01c522ae0a1908c80d701ac32a94ce814f029c05784248237267c063810d0236201c58448a1a4c217c445047cb8df22572263c4411e621f2a18bc4c71f15041e08383168fdb2f1c7768101022e23640d747d18f5211cca46479381a21b440a089e28ebb13d405d934089c713bc2714707a2861fd212cc00f003209644bb467b946e287c4ee89cb0eba27c233bc95305e1190659b8b4509322cea304c6770cf645522bac2230aea45b437f895105720ac447a808f291e10f40be86410e0e03dc9a58c8b028205ec0a9891101620fdc20d860921ae1422240c297003a327415743e1a9b24e5c0304091a3da02447d183e1020e19ac45543e184d639ac0488fc307c204448ff865d017e28321f0cfa304ce3b74020818107521e4c38482611e0a4b8c7b240918122099c76e4091812602441358fc2812302447d1858907b647fc6808fac81233d940488f5d07c247fc7d68fc3274e35a43f587051fde0984782901309021f4423f87ed1f791d466718750929f023c15d879d8f3a0eca33ec36511f60b249b682571f9619f44a74975844a24024b9c4f71c9d25aeaa78dc282630154098439187220af232dd0050cb63cca4a8c22b0dfe34dc4a8495d92fa197a4a8cd2312a125664dc89bd135234144d24951a0b60b8c031493d840e02f485a45118be23fdc288426584ce099249ac1410966024c60245178286145a266c4cd1be124862d69150837f00840df491f8c0a3dfa144c2891dad244e2b1910a91c320b4813825c91bf085c10a89fc8b67150c7b485b2800b001472544799c2a002471343c58dd611e20b0c16107890e5e0aa83969103154c8d048758c6a3ec2367c0230d9d1eae047888082530a847784081825202022a0c01110e905761b4815c84b7150412d479f8dd21eaa1ebc3d70f3d236e21a80d4838b029c0e248c7840a32da231c1eb08c5230e2db854e917f45ec67d48bd80463caa45acddf040507ee0fd810a915f0e146e648a981ee237a367c0190d9d22060f789868ca3157c328483b85920c3a19ac373066a0bba0d9c1b322f502062448e8b01011f2693090ef000d1da605f80c313991d9606e8ea48707171406f83828d8313c42fbd0a72779138e27191c503c620ec3ec45d1854a) (ReplayFast.packedGroup 6 0x12f62918435283608dc159810f04520adc2178111011e0aec13491010cba38d42b282e71186115417182dd29523c6c25e8aa9222653e228dc50d0982148c21a941b045210bc0478491097609a432e82e71d51143621a941b056e043c217808f0a1a29ac7e98dff0645143621a842f233e46ec2d744c1886a043c08882292832506c2669193011e09a471c81710c9e2a8a24ad18323d61a02248c4c1015a0ff419794d50216006401088b4890f4a641468ea905ca3dbc22c8f7c88bb24e478c87a9249e11747694403886a51ba101c8db085e080a1ffc1c920b50fbe0a1809687d73e5c12e43dd85762d2c1ab8c30869b17cc3df430ba9fa39bc23a8ecc850f3e34327884a82f30c6457b413185e20bbc1af92508213023c07b80f1193a4672054c175008a023c07b80a9083a252a077c955017a218458440d58bea1c02064c5bb113901ae0e781cb05d101562af858900d601542f98263021209ac06a80c9004e05e41ee813104220a1c974850d01de040408b809715de0c2c02084731a4a32e489f87430e321c9c93394dd1cf24e1470c430b861637aa077c55f00aa032401382870be604242868211026205e41ee80d500d609ac13185891bc627941f780330c3e4ba423f861310da11ac16f80ef08b2424c77583eb1e9903be013892928f23964984930b115e201c3e9878b092a1ad42df873101de3d142018fe3069a28c2185c17106163bf21f7c28708fe04c40bc83dd04d601542f9810904c6378c4f28ee71e7e00cc1f5c7a104810a1e0bc806b00aa173421380d5184617cc2c48287041e0fac0b88b8d095212743e985c518f90fae143817900d601542e6842701aa308c108826b0be616246f1831f171a127463e907d14510a1e0bc806b00aa173421380d5184608442f98589050e0c4c1f5907d1586126c56b43eb971226ea189cab509362aea143c211026205e41ee80d504d601542f9810904c60a1c185c0331b5e1574926829710e10a1e143805d1a163bf2143cef908e6116473c91751e0108460bc806b00aa10d42e6855f00aa17cc13192e902f210d408782b3026208fc064802701aa0424035850d1f1a025c4a74131826209a41358dd702e23afa098c21104d205e41ee80c9004e035402a85f30212157c131806b02620a1c926830b2306109c10f851b008e051c4bd84690c7a228c00c86d107fe3b42185c0d500d603240bc83dd042209a40988287249a0c2c0e5804907de4c14023430b84d2032406a80550be601ac38e8f8d054a025c3808e80850f043c2158047125e3b42098c1790b3a09a41ee80c9004e01542f9810900d6157c143810f086a04c402385431da2427c38e4287819205e4189821104d20f74035830b27060a1a189c26902f20f7406480d500d601542af84ff24ae3b0a185c21102f2032401380550be6042409880550be6098c06a924d01d2444413480c9021201ac2c482df0b9a200c9748f8d06161fb2143c9290de2109c1fe8ed51da2011a108c21102f20f74134886d1d710846064826904220ba406480550abe09a4939817907ba009c2f9810904c614dc8a488d722ba17ac49485bb0261084603580c900aa157c134927302f20f7401380d50be6098c34986990f4e435c658821125d2114c7384211812e39c48a4891b24a213e413b879c82f305e402a85f30abe352c2bb94d10192042403585ed189624a4996417980aa01ac8fe40c980aa17cc24380550be6098c1f592e902f20d2406a806b0c26162424882b30226043c1088287020215144a782e50bd20dc48f58baf01920c4a143c211092210ac0bc80d50be601540358589050e011c40093df095621da143c06b0422124408783dd02f201541a480d52326133c810930884231244087855f00aa098c1f592e907ba05e406a806b0c2616245e3821123260b9434f9257050d08465e382110af9125672c84950a9a38cc3e9457d900231cc3678bbc8a9b12543e992890d6a100c63f449598362a3c6158bab26ba290c3fc9204892305e403580d500aa4c242f9817900aa01ac985817900d6035472c83490b12105e8a090e287d7105c0bcc2e504d201ac02a85f30212157c13183eb25d2153424883dd086a109c07b80d102f2011c24a8f9b1bfe1f422a6c55f00aa17cc1f58109230617b428dd183086a03dc28644958d3e14320bcc0d500d609ac02a8dbf02f2480a248c0550be6121a1f5c0550be60fac1ee8487913217b21f5c0550abe0b6406a85f304c60fac07b924d090e226434f869b0d2a187c3ef91971aaa16cc26185bc890f157c02a92571d510fae2f980550abe10d46a588991f2d035615883eb090e1bfc06a4487882e0adc2f983eb01ee0154084855f0a19113665586d102ca2eca1f5c06b00aa17cc08482b704d20ac41f591e301a20db4842905b03da07bc21f85cd092a1244676854c882f015403585cc87d70fac1b683eb23c60adc068841700aa17cc158826901ee0424842905b03de10fc0988ced0ba5105e2af80550be6098c15b80f7021201ac3dd917905b2416c9d743eb8abe0154131863c87a705c443e413180aa01ac2af87df0c0631ac2e640d58be601542af86290b42109c2db40558be6166c134865500d6035407b813107e2015417283d3286204fc0a3924d01da121a1e9c89f0e3901562d680d508820154135826901aa04c41e9905b23a6))) (q (q (ReplayFast.packedGroup 6 0xacc576409b813600d41ac84eb0bed026e277835b0bed014e15d870f011e080c0738f99077a432c3ec86b10b8e1fcc029868d05662b7a029c2b316d5009e15d8023011e009c5888c3115220d748e284ef0fb2305439680c32681009e0138359204213bc2758034804f0aec5a583dd112e31e2011c18d056604642678023056e023c04d80970406044415d802700a60d940ef81711bc9077e10182b70232133c15d8023004e023c04d8097185a014c087821b06ca064c8f581df0cc61a141a182db05be13820efc2b704060aec047809b012e30b40298b671852202c3fb87f3021e0d940ef8bab0fea40f42e3837b0db600b41f6868705f6184c14d826f05160cfc6b241df924619f49b68c2b0cc6185c93e4027856e023c04d80970406083c18f831903ce0d240ef802706b2325c33e8bc883cf0adc047809b012e080c0f388bb0bee2e520f3c08f012e0aec4c88bc51722324c64a867d0dbe44f45f886b103cd0466011810f011e026c04b821b050a063408782b70566080c15d80530632077c107802d04060aec1148b91192a2fc413c82710cd21e0c3c291db0ef21d4c898832d051e046498e8cde8453080c45d8b950d822dea0efc3592381014e0298c28831b129c011c10f056e023c04d8097043608a4011818d099e0a1416282b3046d0636159808f0136025c15b83a9031a080c15d839d1522294c54a85c71016432c3fa81df261240f438182c6873b023c15d839c8753023c04d8097056e080c15d8ad115aa2a3c16282b306b2297c2fb85c71016077c80b87f50cc640f4163d0f9284d08a6047809b012e0adc0878105043600b410182bb0452133c163888915a22b5454782c505660d641b2880923d6297c7b78e9b2112202c7be87f708ca3a22163c4cf011e026c04b810f020a086c0c6836523d6009c74d82b3011e0aec163839d842e40841ac8ad92a6a2992163c2b70406023c28a418d856e023c15d804f20420acc0c68a908453023c04d8097056e043c10d8229050a0b14159823704fa40849258f16858b080c04782bb15a22b545478a7d05664ff452f428586ca41e211bc08f0136025c15d823709ce2b6211bc08f0436026c04b82b7021e08a411b83ab152908de047821711760eac5324229869241e4027409b81360766087832281370acc01694d90c02044404780472406080c15b810f013609a401694d90c023e342318ead06ca015404781cd0efa463c2658c388137068401680f5021e0acca6c8fd31e923d8c71d8f530076155404d83a8832b4dd41739040831f0bbc9888f391b2d06365298a95219e29da0b0d0cf14f902c645d879a80a730b45b390cf17a900b608880f524b208a41ea802d23fe014c7b18de31e9e3d942a98d2900662572029c22924b200b4088865d27de10ac101808f05760adc087810502260acc0c6905d035e04045e3894f0a8a171407086e70bce50343ff87f5048e1edc81e90db02c2455c9468053130a0f9c13780b10d150636101808f0b99020e87690ea805b020c0898105021e39f401682c5021606540c78229011e188c1ea82032a023b22041c02d0c46020c15b808f0406039c114842b05764c242e6930b06ae41740c693b505662b92041c1111cfa043c69181d901063a5c0b5887c83b30adc047820301ce08a421582bb008e0a140ec84cf20422a4451f8ea3151107660418229005a458c101808f1a460f5471680110c46187c83b861905663182041c02d0406348c2b1822924b2044415990db0d361a542bf808f0c460e742e686431a7900b608782b71cfa08a41ea842b24b2080c088808f005a039c28581d906920b8c11b828523de3b5c7d48fbf010637c2142c08f05762a3c5689403156d08de08880f51baa0b1a0ecc203005a0adc73e822907aa4964088808f11ba410c25384fe805b158c0169257040608a41ea808f0b9a11a4a398c6a805b044c0878e7d04520f5492c811101ea38b4691800f0022004c01681d923e211fc82e91eb21b60acc142860683b338b40088d23021e39f411483d508564964101811103b2140497582d9224603d422e82b304f907660878e7d03b225a416c92cb04520f546919259022203d4a4a90db0566345422e4229a4b2080c047946f25f908460618aee84070adc21a82b304062db42178c350b92038415d8c3d17fa1ba40478047041e36e4a0693b5277a2ec4123930f069223ec0de949e84070acc0478435081229542178a9901c2080c15d82b7150a4e945508237022208441f393e510c6287a108c4350406102415b8403046e0acc087842f02223b4420282111b5e08a2204c403021e04449a68111085e043c11b8dff0795100e10182370566043c21a82b7085e044492c826d048e5134114840327e23752201c0f5058f3d8c6f18f4f1c763afc2ab802f2662128c6944229811e0aec5428a99154229549d2941e8407100c11b810f085e044410184051bfe493a101c4c10dee08dc0878229086a10bc04782031da237fca468e0f0812030c144849109f605c45204211830208449ba42038dee08dc15980f50a1a080c8319375058e21d4807805704b9080e08286f7086a10bc07a80550406098c41c818110824ada286ce350c72015490d44c1846e043c21784031fa612f66ff93c688074964201865c846f14342608523046e146c25e85310a7618d421d82110cbd) (ReplayFast.packedGroup 6 0x20ec856815b00f227a45ce82db05061eec136410d800648ac62340ef81de04340b182b516e22dda0b1c10d02c60ad45b9410d834a058c5d08003021a055c07785df128203740ed82131c46079c03a808501163f8439187891fba0d240ef81430f1e255a0f3c1a502c62e8406e80ef021a000c0ab81db1c464e2c0efcb231636127c58f41db9812300424f8c04834b058c07782bb1409058e001810d02ae0aec0a0842d056a06940b189f5141a270c50186e504120d5c07085c91fba1e0c81e838f053e27b4123883a82c705040b3854b028217cc21681db03b24ce406e919f0576177c17980fd0e3e40f40ef829d04de091c06889390e8e058a0edc0dd0d5e17240ed41df81ba0a7c84886af03b72ffc7118b18834b27545b18b7715c22dbc66e86e506ae2242086c0ef021a03bc83482bb21be084c9878003056a2634179842d124e172406e85f30576177c05f91470e3e40f43d987d5053a447c123805f0ae608c41378fef0fd64ce40b1c26d0f2625b49368f18821b302454284a3180103be077810d085a47f2086d1fb000503be00192e904ae190c077842d26c1040e810810c81df058c0818003057603bc32192e90be63f1c8dd8ffd23f6107c20c93f1267217d4263888d1f3631ec646888282c7000c077945e8207529400140efa5d2058c0a18cf48137354462b8be1141a2ddc59191d701ba262a001c103000629ac047809b10c2050c1b8817d04ca099c0e882e88137076c535808f12aa000c0ef8103013613e453580030342023c69f80ef034a314c0ed895506ae038c1f481e88137076c081800314d6023c4aa823910c2079c1a483672042026c4a380e321fe07a69d2842d0a8d079e0ed8a6b020608e40478d3f01de000c43080d106ae39120efcba101c5076e081800314d6133c0ed823910c1076e2798d3e8207000c2ac81db10c213d42ac8a6b011e255400181db020621820edca6b0282251c0018d3f03130d6425c400394d6023c4aa80030ab2079c5848c09133e34fc05cc4f71c9e206c47f400380062d8c535808f12aa0ad460380b9126a050c1b8846f10a2133c059882502b301d40be40b980062d8c15a8c0714d6023c05c81df00062d8c535808f12aa1bc427c8d3f01de300c1128b09011e03441c18bff0bb603c4359818902b24b6c042808b04c212020c4cc0108863972001c1e714d6023c4aa80dd18122c240ed80031742251c27494c0800729ac0478c0912aa062460381db03b210b40018c031a7e067e5ff90a922b1000e001897514d5000e5848a6b011e25540ec8189180e03746048ba50c5e3e042ac86d903d230142168bff0b92000c6018d3f0c2e13d407783c301fa2f3c38f867f033e40f43d9829d22ae09bc1f38345068e348488a88f908a507a6584855914d6023c271895483cf29ac811893483130a5c53585df0b8e079c49a81410312144c535808f12aa302426a864f25090626535808f12aa08542e38d450ab2165469f40038cce062400141e794d6023c4aa81d90b8e302437080dd118234fa0efd023128d000e06e83b900061d8417c87d4834b0c6c0d28349011e0d5c1a5835915e22e7c2ac814310a219d4a1391731cb6074498841a58636239c47486e5011e255410981671fba443c3c581e301b2036c398872501f609241d081a5094a251a0d2c14115e204d40d241db9a3602ec6a941d9840e084c584418d8ade15c477c411981ba037c5b74113a696229a088c0f701a2278c3d588a6821f045c1d98bc7078a2b02082c2b524dd03d6472908e81cf3c448fb40c181ce16b406040e78182244c32e40c1818219749698563076205f2060c56103b605f491985b0816f061c0f4409b979e2f8418d8b9e813353f47d04053a5d2114c8de9082805b3dac00f4027808e04dc01a40238046080c04791fd004e023c0118f0b0406207a011c023011e080c15b80530b1216b41ec802d021e0c8c04c91bb0b9900b62158dff00a60f642d68203011e1df4016811101ea043c131805504d210147688f030302403a04cc08f0406039c15d8bc702022bbc1d984ed1129014e2158027005a080c04782b7021e041408982b30136097c02980b71bfe03043008f8d06ce2f6468a8163013103062158dff022200b401380230406023c07a894f0efa3e6c7da84051da240346e785032706428c13e40b78136014c12f82b30226041408782b70046080c04781d9129e09543be82030046014c4a7842b004e0304016811101ea1c74927948d1e3202dc768811925423b5a08cc0ad0a4e238a05bc71d201a4f343d4893905ae0f3a04dc05305660adc0118203011e026c977894e8137043c19182b3005a080c04794d90c021df2029d4a9004f0adc011808f0406039c15d80272086014c64a8b4315a230a413c878b0e6231c406184f72681014e1018023004e410c04780e700a6104404d8b0f185a4c1c60986db262613dc08c85e7202e1ffc3fb86650e621ec43a987f3016e06b420682950d1e1e944a641198b8e0acc5b340b184de0a4a04dc203277a22ec35882b316f62e5457384f7252d014e1018023004e410c04780e700a6410c5878c2d18364c1c5478c130db6171427b85e70ffe1cc49a04053856602c2013c023004e014c047820301ce026c08c820306ae22b444b8c7b0856319208cc023011e080c073802700a6026c80290cb0b8e)) (q (ReplayFast.packedGroup 6 0x23c1ac82bb056a03ac0af84b9141235ec5b9415f86b20e1461d84e71ee903ae047815f056a083c13c8783207a059c21681a716da30d4848824701d5069e04782790f0a1fcc1ac84f10d1e184c26b415f811e083c13c878b0e4a0d6415d8e8502be283405f84b922fe315c2168c4282bf0d6410782790f0a3a1409dc7f3264103ae2f980eb0369023e4a0815f011e2a8409d8c5d0356069c5909435180e2edc10783590cfa2f7c3348c3d09e244f20d3c13b18ba023c55081a7034204dc10281e7180e416c1af8bdf06aa09c41588b748357023c55081a702be06ac59081371d1e079c603905b093a0b942588c4883cf04ec62e8b2109ea1b7c01180e3141506ae09d8c5d011e2a840d3815f286a301c10781e709f606aa0f3c15f2432069a0efc055220104ee09d81a723062efc603808f15422c84102815f187a13cc06193410e5a1e141c38bb70c7251aa09dc1d3034d023e0af81a70dee023ca9e8225018204eca3b81e703be317427c869f08464a620efc15f034e04ec0a08b21011e282c10381de8277069c0af81411642023c5058c0703f6317409d90f50f1625cc61e41fb834e0504590808f1416057ca9e80c1044a1bdc27c8c3d18a202f47858c490846110c6838d65177e1a7c72141a798aa07ec62a815f034e079c24c8c4883cf1be424141a782be080c603415f834e08a4590815f180e079c61e415f98b607fc0af81d318b9057e1148b2118b61b6430b84f50462057c82d8aa10692023c50582071a2e14641af8bde846307fc62d422998b6069c0a081ff894a31520fdc4a7154106ae61e8d0f18a1069e9978aa0831f37f471b81691b9105ee04b83ef212905e68b9836903a21aa20bac0230881057e62d8b210db2185c09b81a7187904ee1a494771eed044e27a9340821f015413640cf851a3942057c1fb0592214a043c1791629016612f815b12cd00fe0248058806f17cc09d8039057603dc043826125d202bc180802100ea00dc04b810e806f099c01c808d0576177c01b92f50da63c340e481cf1d1e0f6c1ef8f4f1c7a3d2401f8d25163a3af201bc2b504ce0aec07b80390276021c0578021278e3e34a6c836504fe14cc06782b504ce4f1c7c6836504fe0dc4130813b25d202bc2348036819f033c86484310ef9021e0a18087022504ee01c8093015e00842e6411184e202fc812410f978e0ecc272810e815f0c0401082bb0dea057c01c85a7085222dc05083df0cba184c29c8e590106145435f80af06b20d9483992f6815f020c28a86bf06b212e48ed866917d900e62f982b90072005c07740a98446264a01cc2bb007203ac0108085015e02a436992ff022247b471e8ea6815f00e499c82bb0086184201cc0eb015200e411181748073008494f85cf01d60aec07b80af0072022c09d80a7128605ea01cc0a9007102be054803901d6022c05480eb00420aec07b813b03560f5c3e4853b03fe07d40fe8943031e02bc7e941ff91a254720d5c8f701d5063e3bb8ea682eb03ac04280392696008415d80f7188e229c09d80eb0116021401082bb01ee47b408d94a526720ad401b8f8d29b21a5434f83671fa6366c61c403981d60aec01c81750cd6063c033813b11a222a20c7c2bb0cd603ac0ba82bb0072011401080f70276234403c81bf188d04ee99c93c681d700848fe85f300421db2054c5f3002f47b4054818f00421bd415d8f31253e496c32e86392a12005c9a5842503564e0410c8e95193e04ec15d897f004203dc2808f4500f1005e32e8919028645d400b40a9831e008415d8f31253e03dc92d950903fe0214054842501d63f220ffd25b2a12008415d86f51e624a7c0c7934b084a418c43a865d01ee14dc0ff83f507e107fe92d865d0bfe246422741ab8a0612ec00bd0630dea21d432e82bb01ee140c48680170a15063e05082670cba063c4ad87d0831f0aec01080a125e60ad448c8f9324b6542432e85ff20063cc494f94d904fa0f847cd8425237e07dc0f791eb2106332a067c2bb25163cf2010d1ed004100de0c782f0804317cc13382b5035608a415d84330f2617bc067842d05721bec07b80ef1192197c48c865d20c621d4319823103fe022c112880d26e6021410d8c9d004205cc01b82d329524e6201bc02104f6005c01b41ff857622e407792f3200609f43118d1d03fe25e2118c141043e4bcc750900326f63e5441b4229819e10cc15c86fb01de0f2432f41ab857610cc3c985f304ce0ad42168dff045206ac04a87d08357197446482bb0df610cc2168dff0f260ae407b8f9507fa086c8bb900303563b8438e94a906e508a621980cf057203ba10dc08b044a1dd2067c433085a0ae415d807504ce0ad43c982bb097a3f4c5008c3517fa2db49e3844b04de033a104c4a9008d080e61e8c55011e42e4590938112fe2f7c1838c5c83cf0d5c9d2808f141602f46418b75070a00440478a0b274a079c0f184f31249079e04781e7141507a605e917e83cf191461e41dfa8ee0ac415c834909ea06841af81df030e079c68b876516e9079e36d80bb2209077e5ef8afb22362d5a0edc02313e9075e011801101de0af2086c96705b6075a008c0110219069612282db22f1004614b8010803b259c16a81d68023007400180112456312a0b1c1cd24290046127815b02ae412411286cb02c60044468924082c74124365824f02ae) (q (ReplayFast.packedGroup 6 0x16ce2ed93928b23174413e44959be60f7c7da40c181820f92020c5910b72125201dc03b0082383a111c223012640d22d8c21304a915367f2854c82f305e40e88d0682f345cc6834023804605e201fc023007d06960118fb281ef03dc0d2421b81ee086a2d7c0f71e811136011844c8b5703dc3e5407981ee01e22d3c0f712a5168601187928b37008c4bf45998046237a2cac0f70cf906fe07b81be8afb008c33d4577804625622b9c0f719610e4601183908ac3008c3b4455f80461f9221dc0f70875124e01184928abb03dc39d45598046493204ac023012906e601181b8833703dc0cd41d180460742165c0230595153e0118eec8553008c154454d81ee41b208fc0f7023d0dfe011837e8a9703dc645407b804601ea032c02300c9151e07b8fe2846b03dc11a454581ee1f7a29bc023158914c601192348a57008c8df452780464b5228dc0232645146607b8fc8892f03dc24b451580464c92289c0f725d9140601192f889df03dc8e344db81ee257a26bc0231cb1132e01188d4898f008c29544c1804622fa25ec0f722f1128e07b90ae8923008c610448781ee371a241c023117112060118a1288df03dc789446380461b4222ec0f71751114e07b8d40889703dc4a5444180464de221fc0f71b4d10f607b8d34886b008c5e14431804627aa1f8c0f707e110be07b85d6885b03dc2cc442b804620ba211c0232a09105607b89968813008c419419981ee0662201c0f713010ff607b897087eb008c65041178046045a1f4c0f712c50f8601192c087bb008c91443d781ee1d221e4c0f712910f1607b8944878703dc49f42bd80460af2116c02304590ee601189b88763008c4e8402b81ee00aa1d5c02313dd0ea601189f2873b008c4d4438b81ee153a1c4c023137d0e1e01189e08707008c4eb43698046274a1adc02313b50d560118a22868f008c50c43438046288219fc02314390cb60118a1a863f008c4d8431b804627e218cc02313790c1e0118a308603008c50742fd804626b217dc02313a90be60118a0885a7008c51242c78046289a162c023145d0aee0118a10856f008c50a42b38046279a14fc02314190a6e01189d8852b008c4d2428f8046277a146c023136d0a2e01189b2850b008c4dd4283804628e213dc0231381099601189a284af008c4e6425580462722126c023146908e60118a36846f008c4ee4231804626aa114c02313f5086601189fc8407008c4e341ff8046273a0fdc0230879079e011843e83bf008c4fb41d9804628ca0dac023145506ae01189fe834f008c50b419f804628b20bdc023136903de01180f682ef24ec941415fa56216d47c8414b86c23f2c2624139a62e0902092d49b02722b6a05bc377016d046e0ef84b08233008c02288be81df008c9b5408f802e023a075c54b1c9103461ac838a818f07543398f9a815b517c01b815d056a491c05681cf2672072c0be80971e1902b615d84db01a24ce44f88ff90cea0ad44d3803702f63c3204dc67f26d9015e0ab80372715005e99c809b015a177c1ac8057085a03ac00b812509722a7a00bc09b0d06005c056838501de0aec02b842d0236050c0a540578136005c056838501de1b7c1ac83890f0a1fcc34182bb253e0ad406381191c46458401a814100ad031e50093211419026e00b80ad070a03bc15d809b085a0ad4063815f117205dc5008a0d140627544e186e501c20d5c83f84150f06281c1c7892906ce27b20bbc2130232080407e86e50e462c8c3c493f282bf026c06382b5002e02b415d8cb5141e317c5928b7901761b9464140c7856a10b400b80ad070a03bc15d9183141e317c62081190dca02fc100409b802e02b41c280ef0576026c35d86c3056a057c063815d02ee2f745048b7305fa30ea0afc2b5002e02b41c28ba101de0aec08d815f02ef201c2678ff90d420b948fe814b807205f204dc017015a0e1407782bb0296046c15a8017015a0e145d080ef0576026c0afcb1f141202ec2d5409b815a0ad400b82bb0bde1984252809a82970ad400b80ad070a03bc06386d502ba0dc413f8f0c818f005c056838501de17cc62f8c591cda407c0a182190f0e00e47a381770ed609b45dd814b048e0932056c2b9015a2c2415d89f517fa02f400b80ef01a238ea056c2b9015a031c15c82bb13ea040c21682b517fe04645fe8b63017e03f40cf871f180640f40af9025270e09bca2e8bce82bf0d245dc907320b1040e10a820d03b230140a08a84818f0ae415d89f5056a2d8c056842d23062c2468d81d917fa03440cf84f3180613e473140ad802e01a68118c04802f0aec15c815f0036005c4fa8c0517fa037410a80bf131e302c24c8f0b1801005e15d82b9003617cc4be806901424ce400b80ad069230dc4648f8d06b24792056c2bb0572006c2f9897d00d202840af80ad099e145c3b640ad9eea40845048d7b18b101b605f898e80d3031c081401b92fa1bd42f9801b0cbd015e2ef8c4117fa03ac092401b8042035c26b946f0be6440421682b9056a1bd436186cb0c6a18e499c80a124fe4dd400c801b00da01a470281a70a4a20b405688e100ae0aec59f888f1ce2177469984871b9e25e20d3c2bb2a42506445c81eb1d3225e2081c99f0205057e15a815f12fa2de20afc2bb056a275415c8b630426234c1ac878b0e4a2db405f84b922fe2dcc2168b6e81d7) (ReplayFast.packedGroup 6 0xf4a0d5c383051e0a6c2b6859b070d060e15d8343068e15b42cd835481d7147426380eb23ae060c07082bb09da080a0c1c38309da0e22075c34906ae06f412b40e18f161e0c3db903d223e404c8484095820a0ae404a80e1012a041415c80eb183e0ad45b2831b01ba077c05f8c1b10d21c7c81e818302ba2f4c138829d0d5e1394a6041838572077c0828095063602fc15a8b6501ba306c43487210e5a03ac60f8b0d09da4354a608bd30dc6165c60e40eb8572041415a809516ca0c6c06e81df017e03ac60d83dd131d03ae15c8105012a03862198bfe812b0ae415a80e1012a08d45b34095856a0ae4070836901be077c05f81ab0e461f74390872d0e3e1ecc082851d042a263c94f8b6b015a03ac8268413099e0f9c04a8f9a81d74ce42f982b505720da405f821501be263c5b580ad12da001c2ef926d0fd61fbc7f7871924a6060c70f80ad056a0ae499c800701d63e340de864f16d103ae13080ea83070da405f871d12660d24130924f278e33943d483ef26862b7a070c1ab0e3e1ecc81e82b903be04142e480e1270e0a748489159223e455c13783e7046a4a7c13d82290306132c049821a84f7091c11a82b903be4ce42f980bf04f60a24683803704d90a2602f80070ae24ce42f985df12da49b43f5870509320c0a13dc05f000e15c499c85ef0bea0ae42f985df17aa30942f5927b222a3b848e8812f12da49b43f58705060611fc70241ab8572077c2ef81ab04f602fc0f4917f041a023c2198a8f126a2c3a13dc2b9045208d6219801683570ae40ef81050a3a4a7c25a8183085614e426b41838572060c049821b0fae15b40d580ad046a1b8c8b48218846b0ef426784ed0a2e09ea10dc2b505720da40ced03d0333424412380d683070ae4253823082ff02b40508282829f033c704411587de174a082c429002d03ae2f980eb07ca0ad44b740eb87b610a415a8ead03220d3c06b405d86ae077a003c5df011e05fc2f980eb1cce001c05f810503063d8c6f9817101860992003c00701d6053c0d085f31cce060c7b18df31f5600bc02e817129ba4ce438b8ed90e5644a47e18e7d1d5e045442582d91e5d053e1ea8006820b10a40c180d7020a341c0a788ab211d041600385f31cce0414a478e7d0cba47fc2b04105830612ca003c00701d7012c0a7400782fe17cc7da8e390306001c2f983e501d604120c1c17f0be601d401b8d07007210a424a8dff26723c620bfd339002a17cc7cf8d251db105ce1f2808e829f177c04793390be6341c01b8ed91f563d8c6f9805d2252172c7e1414d891605b478641218c92414a084c20d164a2f8c05d8377224e061c5bc83bf029e0534626922b177503ae20c88eb1ffa0f6485f94e1079d029e0538f48804307ec010929e814f47b46f1409d90ae151a04ac3d51cad0206315828908ee5232033c14527e2019c96d82251fee05fc28883fd012a54f484b852722da1af40018fd9109e02047a24095802e019c112814507fa025404e851127e24b6c0538799120233140018864814f07ec053852300ce08940a283fd0282182c0bf92db02ce14241fb848d02120c2487783af04da25447e782e115f203aa084c3f70a223d1435585b304da254415e40a780ce08940a283fd012a02740a0860b25b6534491e90d3014e14247a283f70d8a128a053c1410c164b6c91e8225028a0ff43cc80a70bb60af2053c0a70ab102767fb92db044a1bdc24d865d1e12486c31985f303f610941fc8414812b0894033814507fa050430593f125b6025437b849b0c46142404e81fb0bba001a04ec42f1e89025617282e700ce050468380550a2217c4112826d108a20b4150871c80cf0894022802100ce1ff422b848703f5019e0428067004207ec0b98045044a098408482bc80cf019c84b81f70282086c0ce87990a11019e09081f70d7a15e40338425012a01e2033c04500ce06642bc82350832148c37f86f10dae060c04e813302824fc41c08f9b006a077c5e888c723023f722bcc02103f5126e45085790b02197a1bcc4fb1c99077e0ef8c170c32126c60741df83be2ff430d84330579077e30c8c0f17fa186c95e8ba70c6205441bc86f703be0ad460a8621181a1e4406f85c5008e08343148c19126246b41f680350cce3332314c61b03be460c3118f35006a20846084621884e186a30cc61b0c3230542198bfc8c33177c30d8621182e186410446218c3618dc2a48bfc8c333eec30c461b9826186ca788c1703be304c5fe918f0a72188c01a84e31831186e25380468c332ff404981e70c324b6c6074619830a126c60b4185884e0612308cd071bf9006e94f801b03f5182e007801922f608941fe46098c46047a303c0bf0901180615a81748807188c37686a10806195a0d2c51b034917fe05d86e70b6917ee86c8499094e29121cbd34b072d17b613389608bd3050c41e45dd856a224a0f4c20703d1169e36e899c8b37169c2cd42f582860bd22ebcc8f0d8d164e0a190948207084c08140738bb601ca0dfc013037d152e2c982f083370d240cd4397872e152a2d8c55724d1157e41484bc871f0d441c741918bea0642215c42b1e8616c42af45598c4215620d9c1b30a55174e6fd80968ba339a46da45cfa2b6193c3268fc08ac3158401a80bb056d16e661f80bf053d16de06184808b6b20440f194c0833f0d6c0cf91030755))))) (q (q (q (ReplayFast.packedGroup 6 0x15da1c4c00107210e0e00087e6870300044264369800221721a7c0010f3d0aa600082a8869b00048664347800214c21a1c0010a350cfe0008514867b0004280432f80023db2196c0011e390406000810086370004387430980024c2a181c00119010af600082bc85ef00041dc42c780022c0a162c00114fd0aee0008bf68573000453042b580022ae2157c00117050a760008ad6853300045a1428980022b4213dc0011715095e00082c6849b0004162423980022c4211bc001185d08d60008c2884530004561421b800229ca10bc0011491083e0008b968407000412641fb800208e20f5c001046d079e0008b5c83ab000464341d180022e420e0c00115d106b60008b3483570004565419f800232420cec001192506660008a908323000459c418380022d2a0bfc001169105d600081fa82e700040ba415d80022df20a9c00118ed04660008c70820f00045f2410580022b6207fc001186103ce0008c8881d7000463c40e18002325206fc00117f1035e0008b988193000464c409d8d3e032482d800101ae027406484f929aa3f5c15782bc8193000406f80c903ce107420c817500aa027406b869f01c20af48d282af210e4afc1368093011a0224116839881c3000434f908503da1a64955883103ce1064311850309763b2206fc00103ce05d402a82671a464b92064c0010d3e07ac0f392b3013a10740648001210a0af204ec0010d321a4c2bf857301be07448c181e707f2097c86b91530382027206fc25f0d3e1a64349857f01ae211c0ea8d57213e341c38e40d78002106c19784f903cd02ce1e485bd071502b600081e681430f141874095807a193c69740579b460dca025c6230cad00e6033817c800f001c7af403789da25aa00bc86d014d005632d90f30bad001e71d84071ea5000611a80d7012a000408282b5267200dc03a8007278e3c3405980a11a0e474425980571ebe00e428f8200800f177c00b85f3006e01d40b980d70002025408282b5267217bc2fa80070c9e05c400a80bf009624e44b688b305ee0e7c0198dc108fe210c705404b815a028468391b522c212cc56d403781ae005c0008095020a0ad499c80070be6177c06f864f006e05cc6ed924f002a0d2405980ad014246d488791610dd6325a01bc04b01ae041415a933905720f7c01b80931a0e1f44116811881bf035c99c8de3006e341c9e340d78096000404a8105056a001c06b80750126037c323864f00ae1a4206fc0d7006e041c02583df00ea0ad4a6c826f000202540829339000e17cc2ef85290fe21d1406f834906ae00d47688cb901d5037e06f86eb204243dc80e803481bf084c9e780df0c0e03fc46988730e3e40f40a940d78096035c8b7834c81bf4f3c3c587830e4a40f407e80bf0d39035e0708e3b056a03cc1378095000203841a488730bbe005c2f98173020a001c32780d7002a091c0ae80df279e46d425c94a9170d03ce99c85f301c225b42ef801702e6000404a8105056a001c43e80f32022193c0b880d7002a1fbc123871902ba036c124807c82bb09bc10980fd22c21c7c391903d0fba0a6439a81538b0a52a45ca40f3a6723e32070c5df002e17cc0b98001017e0052025c105253d00e605980ad014203cc9cf8200802f005c01c8105056a012c07080d681d73b4406792f681c30d3c07a833d0321012e99c804b00720f5408282b50e3a5234238862b01ae0b6407a403987b600e202bc0df01ba46d49e784ab14b1000611a8001020a0cfc15a835b00ae095404a80eb03b243d43c587310be60ae40709091048e4a34137835701ae00e40498d07098e16dc146832302da06b2075c001020a0cfc15a835b0be60ae404a805701c24a34137938707564ce405683670e39038612a8357085640f43c190f51fba076437294a9060d015e0008095020a0ad402b815d23060eac19f835b0696502c9c383e70eb64c6c3bd819e80af08d40a9803701d6015c3c587b701c21e0c81e8001056a0d6c9c383650755054e0758001012a04142fa8355067e050415d831f041e47a48bb832c81c303ac00081052672001c2ef8de502fe038488f8235067d038600082b5046a0d6a02bc105012a00040ce82b50332038401b8183012a4ce42f785f504f208d420481432716015c0a98a3d0a9506761aa833f04f20504107831e83330d6c1c3814104f2083c14a41838bbe001c99c8de502fe447c3dc8761033105fe75a8ec681d7000404a835901c308d40ec4001812a041415a933900021f5c3f1903d0f1a0e348eb901f06920d5c070803701ae091c075835521220e1a075c0ad022903860ff8203071202b435b4001812a1bac10b851d020a0ef42678001253e131c20184a5056e13b412b400181d6025410b86eb077a133c082800105760c7c2b68517015a0d52000c51d020a4a7c01b80eb012a0ad499c80070bbe038424f85290fde1c64000819d03060e340bf91d6833b14e414a4183833a1e0a070c03701d6001c2ef80e10f461c1438d87eb000214a43278de281c30ad4075803703560254003818301c2193c80f41ab852a22ac14d4183806e03ac04a82170dd60ef426782b52672001c2ef852903561fbc0708719071a475c000817f82fe0d2443e40eb812a085c37583bd099e041415a9339000e177c25584a10a521fac38280eb006e060c0d580e1071a475c80f817f0692) (ReplayFast.packedGroup 6 0x1de10380b6801f254437f82b1045645b482d8647070a47442868077017a418c136865d077249fc44d800f003206ec1728e2d0a6e0f949ba84831b7e38ec3948e0e817b143408d8055243618cc05e9089026102f68b686ff00aa16b40ba80770b4610ec82d92590236203c0e680030c161424932890c80ef08ac135916d20b619748f691d105ca0d7c28682b1023615d475087d080c750d4172917b1dc9004e1cc85188007000c00981f909f21bc48c180630d2e1a7c03b80bd04d602cc94c8cc52126452496d8ff3096218ec9c1913906da153c19140bda95247fc2b080b39cd611c472840638166000c00981f9017a015473e86f109f2018c0de9183050e158472e84591ca102f6001801303f202cc38e86f1230610e43da86a30b2219c49c187e121f61832059c6f1000613e40098063037a460c69182e704d225444838439014f47fc845403b80764c74765409d8c5611c4a464077a306000c292801305c247b492c807703460db41a14077800613e400993f1084e432429983fb24b247b417081f906da0af407384ee80c7424c918866f0d4501766ce805b1cbd009e3d484750c55004e37880030a4a074c009806323da348c92c82f121ae0d9c136834305520d1c74a401383a6000c009925900b9004e009800309f2501c75440138026074c00184f9230623e4013807728fa188c1088d0708e6394203bc09d1a0e3f4a009c00303a60154009805d9a4647b430f8627013a09b405982bc8027000c34f8e970026460c04e8d071b9d004e0e991830025000e3789097000601740de8c4b00ba05d400186a90c4e1bc435383c90c3e458c49483c72659017602e80030d521bc48af91631fca24a482d81bd2306109c84b8d07018e01da02ec0030d52189c37886a70792416c92c946f07aa04d42a6401380ba00d2003cd0720d5000e37890970006029c08f800700061bc48c1836d0c12004c97481530179047e003800323060db417282d7214a0c4408f801282a70b648cb400780061bc48c180071a0e464c053d25923da07c2003c0271d1e0b9449682e108c203349f840038de2460c0a98003084e425c201836d1a0e004c0f490a51e6a35bc0038035008e12a405341e9802e460c68382e304c6082478883228027341c57783b30a9e0ef2001c15300061bc4350866f00260db4131813503d1004ea0d83ad27e2004c7f640038432054c00186f10d2a15fc8c1825d0542341c19140038de21a542bf815304320974158862300050866128820986da0af20f4c6f109b6097c2b44153849e45b415e413584a60af205ec6a11c36117a053c1df02a60adc1d994c71fe2109c6314077806a077c10481530ac231b45f386e909ba12fa018c03116264c6c1d78c08806301dc30d8219017a08dc03b8c2b0b32139482787dd0e461f643d786e7095e24ac07e882503d216d462780d901b600c409a85c1122a103203bc0a7077e422c1df8b13182e13cc0538bd7046e086449e8c3309f202f41e292250e5e1c8c03b8611026e426c54940779626305c2798c33043202f484d8a93270650e472282d705ca0b847158e651c1a370c2fc80770ab50efe10c8141152608348c18c33182e08dc10c80bf22fa0efc60e43c5846e086460b80a717ae078c0ee81871626460c61986db077e30742e288c0877f109c60440a7814e086460b9183162602f468384f9077b13cc73140a7982e19fc10c8c33017e0ef410f84fb21e6029c0529009009200921dec23718661b6c10c8b1315ea0c2e27b812d92e61ffc40d90e0814f13ec2788e6281332ebc53a8bcc807b099c01e83df061500f600b803d07be193c04c403d87be00f475882670ad20bbc85b8221011a0984974915d026204b447982bc807b00f41ef809927d6098473b401780ea029c2388f6500ea029c22c846b002e0e9c13380931d7e3d7c7ac8d2526e233a47e9420382fe02ec10143b9a4de09b21d7d1830772478c1d7804d291202b42ac92e4875f0dc41dc83af1ef50ee695f802320010ebe42880968167130c8fc82a101650c060808bc715de40e408b415982fa05141fe40b1811e0c041c88c5901622a940a08b250212302c374815911b254f21ccc00f003202141fe41598212075c0848c0b0602023c42c878b0e4a0e4462c80b1154a05045928067188205646e142c981b609241d04109872231640588aa502822c94180808f05622de447a912d17c502c61c88c59016223d405883af02ce0c040478c0b1afe47942ca82c9164a247496e8247049e1e0c5bc903d286d02c61d78167011e2f8c0588b250212302c8f290e70f0640f41cc849d18990426158810916f102c61c88c5901621bfca1840b197c60ebc0b38301011e302c6bf91e50dd218e45dc82bd287a0ee497d933f0f0a07f42478753016247821dcc301017e31021d7c39118b20c041d7905b23a644cc62043af875e0c041dc8b25133e02ec6838e3087730c040478c0b0772336462243b98722316415e821f075e0c040478c0b10b21e2c39280f1188202fc71d80fb08c605ac7478fcf106a3c321d7c301011e302c42c878b0e4a310405f8e3b01f64cec90041098722316418080dd011e416c1af836b02110e7e14b82bc816b02d406c820087330c0404792e92456091ca1b8b78872314740b940ef885a144a000c00101dd069600081a4871b00042be438b8002)) (q (ReplayFast.packedGroup 6 0x84c3c587850e4a1d4c07d80fd0492036406d807d0e261c543a6873f04e6148414840b589ae2a3c0738ad480471b840728003012e008c443888b09ae2a3c05a9329099e13f442c93b504020924564878b0d62078c06d83a1088e44da036c11f00961b8407280bf001a01b40018097110e222c26b8a8f14fa02d49948859276a37b4100834b04921e0c2c680db00fa0e843bc8713031614ba036c11f01ca0034027815f018e01b453b40c7801a047c027815f018e0034025811f057a013c0af86690c8e03440bb922b037613c480b85c5062506ee323842703ad0346006804b023e0af4027815f0cd206ec0e386e101ca02fc4358a8510de040c8c48fa5277a4ca4068858b0b1a15ec2e086152419071e32380108377012c08f804f06ee00340af86690376191c0e381dd884e06ba0e3c04b023e013c1bb800d02be19a40dd8427038d06ee37080e50b8a208c0dd83ec838f19a437080e5017e2a2443c887b14de084c8b08279016a4ca431781e105820b220bbc00d023e013c0af80e5017e3cec71d91d109e23d7a0afc0e5152a2b541099403157a109c058411f80961b84072811f02be000c0bb8a83034641443ac91b082ef143c0afc11f001a478c56a411f801a047c49b815f02c30ac452f415f81ca433c4058a7d0fea450c442411f8096047c0af84df0cce00a430b927d10321fec40582b114b1057e006815e823f003408f815f95920ac452e90cf0a1e29ea08fc04b001a0ac408f899520aa171c2138a54823f199c3708a5f06f6171c86783ed14fa18bc3368a7080531b6c014404b801a012c08f815f06e22b520afc00d023e0474072804b02c20d2405f8003152a084c374913521ba503c9de841703ca155c3c3878b0d6a1f1439280fb0492420408d817b158e2b3c2218484823f0394006804b02c20d240af800d009605840bb86db0692039405f811b02f6047c5468a8b09be32ec221881b12121c940f181dd01f905ee37b917682ef003402581610692031a0b0c2b106de0d84377800f15aa058452f404b801a012c88c905b15a5057e0368a92823f0394036c2130d81012e07280bf001a012c08e81bd15aa046c563806d009e20241bc844f159e110c26c8fb91cba072c1d18ea880db01b4724411d95b6000c569404b81ca012c549821301cf0d64360404b81ca02fc006804b1c9201b4063c4d70d822a3a036c2bd043e1bdc08d83a31ede01b42ca83470c724cfc29f891d02be123c0fa81fd104d01b6663844d290a3a5c22884671ef9012e34182bd01ca02fc0068359009e2a3c2ca88090dee046c2478a8b06f23a4454684431cba0e8c2268ea8801b039405f80e50ee2012c00682bd00da478c532406d81ca1dc442f885b042a15b4275806d2196169c01687d9112a439406c85c30b82154c3a98353286a031c53186150e71012e28e80ad00960e441e086ab07ce039407384e5218d039e3ec87af09ca1032025c04b023a2b1c54d887f01ca472c00682150dce047c55f84d3255a225456094c12a9a1f5c3ec81e301b2036c12486b10b8617043e687af230e12dc207855501cd04760c482b11515012e00680e5042a0e4408e87c30f8e1f043d787230ff61f5c07d85e5218e4ab472080750b12133c02592e507ce0e9c205411d81ca139408e404b8a3a01cc24f804b2636020a025cacf00962b3208ed1cb042a1b9c863889515825304aa687d903ca036406d82490d6a170c2e087530f5e0474207840d0aaa039c1f3823b0909003607280bf01ca05dc276800c82ef14740b980ad09ca03943b88a3b10aa104410a86e7218e2254560954d29821f6c3ec86b50b8617040f280d901b609243e287af081e10342aa83e701ce1aac1da83c1090a2912072c17b02ee000c18c80e504ca011c27b835d05ee08c403d85f682f705dc001831901ca099402384f71a0e030c1ae8e4906be0ac41c5417781ca099417b828d008e313c85c85c704620ac414a40e582f6071c82d817b008e000c18c823106b205dc072839c838f05ec1b2839d06d60d24023817780060c6433482bd04620bdc0bb84f126be0e9480b881d04de16fc2e2878d063e4a0c07891e10236045a0bdc047051a13940bd8319031208c4a1a84a5050905ee04b880723c608c20bbc17b0c260a2c0bb918f05f905ee14581770dee03941ce866903d20bdc36d868910361e04402917702f505de072839d0cd207a4118837505ee1b6c14286170c5a1a2440983b70b8a0bf4213831e81cb0394278804681cb08c40f481f102ee046c11881e9057a07c40bb86f7043e0a2c0e3817b09f617ac7db921d0b76431415280e4838f110c0e3417785ee07a411882850c2e05dc08b836504130d1c47d41f1919a0a320f4c3590461071e17b86db038e08c20e9cfcf03920baa0ddc62f14d1068e1588a6482a7081c82d8349208d04d61c282bc8263418c02a8838823f0ebc98d400d8dce431caa690b1017e2b043ed87d70fb21f8c8b286b50d6217142e185c129821de43e687530f5e078c0f280d901b60924206840f0736155408e80e7096e0fcc48a87ad0e1a031c39b82c3031600342fe40e78736039c1f989150e1a112439b411d845e08cc14840e7888e1114385400d8736039c3a280c70af60a441198329001a119423e811c81cf1eb41f98465096d031e3a7874504e615ec14840bd85ce043a05bc0171bc5) (q (ReplayFast.packedGroup 6 0x4f1c02686130032098c78c864b0cba0f2c01c8aa2809b097c000804d00da256c315407184be00640008f7107964b6c011404b84be0004130948f00950136036825f000218ac02682d900da097c000871c80db0064035c2a100d6416c15e406b85420af41af8128809b097c1748261000205f402682bd0542012a026c17d04be00041af8129009722940114049829e38fa00cc0190092012c15082bd02520ccc07a926f0712108420f8bd9061a0df2025c25f003205cc00583db00e200041e5802302fa47dc28c40498002012400c80010542097c15e926f04c23e3443e901b00c5012612f871c8033000400580ad08221aac15e826304c2097c025804906be002c3558019009a109200cc00b0d56012415e9139003219b49c9404d83ee07bc0fe80af0555012e927893906463c6438e804b1afa01b4315404980160ab40e28424804b045c0d7810122fa0262000c06b009a012402a8001217e009415e834704c20a9c1f28d071aee07242598cc702ca12247544025804a01aa000c04900aa097c130807d0542000401f924680fb0984024805504be002c03e845513420fc42d581a480fb0124035807d05ca01340eb886d1e9101f6035826100920b940be82d923a60ac41b6836b26924e249d783eb009101ae03e803f1a4e01f4024825f04c2341c10e801509163c3401f8ddb02d2008c87e859329be247c035407d84c201f42598d0680fb098415e82a104be376c786806382e2008a026c7e90093097c130804905e2005415e82a11e1a376c0b88d070286008a024c2611a0e07240be80231baa4052012c36b1a0d002e005802505ca0124683825f04c223bc452817d0045012e02a924f1e3235f43d1871b19ca0b943d4404980920094130804b014a07240e1839700463754668404b8092097c13088ef0a2e0f2c0114049804a097c13088ef039e073445284b30045009612f88ef0e3a0294804804d009212b2005c25f0015001e0038e390c961a92005c02511de1c7431593c70096098c78c864b00c60af419f834704c24c64927800b127215bc72a882b08fe17a47078483231e1582005c04b11de1c7416b826300c6098415e93c7052e18ac78c864b255201fc040807d0006058c2b083731c5e383c71283270bf204e498b8d2f0e7a14b43a68763001609ca040c2630cb901fe03e82270a46020203ec419015901b670b888080c723bc1318261070a18ac9e38f190c964aa438e836b00c60bcc46583210ac21dcc70787410271018e477871d06d6098c130924f056218ac9e38f190c9649bc49c856f1056018c2b08e0e80c723bc025826305623c6493789390c564f1c440864b070a1fc4388832502ce1c741c980628097098c13088ef1e324f1c92788a50cba05f40068fcc804b0294a448cc72012341c8ea804b00da01240e181b706d60af41a382632632152c35c802505de49447bf84c9080101b6052900900920bc2025c0a5201201248e882f0802b341c0248fcf007e08741b591192556050c1ff81b1027e421435d86b9056200540fe809f090e0f5c1f480c50372043c6c081d30a8614d430784970b99005692381b10286012408580150786173200ac1cb1f9e029400a952c807f00fc1b08d06807f341c0c984c50d720d146ae8d070326131435c834501460bd415891a90a86536435d905b2232087402581cb007e43cc0f990768097341c1588193098a1ae41a291a92232012c23482f080971bcc1b1867502f21a8a011c047001b0034011828900da0414272807d042e0c240de8349009501f61448097100e06641b781bd094a0a72025c00d01ca008c1448d2b033201b408280bf06c60b140c3804b1d4901b6072800d00460a2410a80bf0312263c0cc804b81ba0ac415c402381ca003405f8003020a008c14e86d90096085c683820709ee4414729835d1c920b140d588ff0c2e2064735875505b201fc7b0404b801a008c14e8003020a039405f804b126e06ac26f86670c2e49f440d87b1011e109c99582b480970034011829d000604140728369033209e41ac813b0f09008e0068003020a039405f800f057a0da40cc827906b247a43c3878b0f0a06ac3b587250ea61fcc8bf8293056a09bc2ed80f1233a4784123811b043608a40a88631060a0afc77082c509e223f2006c0e5001a008c036804b147e2a3c05a80031529012e006804b01ca008c03e8ad3148e02d44e58ad4816b1b6c27b835d025901f6006804b0046341c07280bf0006003c52594b9023a081c36d835d24160d7c724406d8046341c07280bf070a084c374914b00da000c27f940f277a105c72485c106e60c9c03e406d8dd20394011800d0169012e0728023001a1b84025806d000602d652384f301c501b602583850046341c07280bf09fe3924063837280971b840728023001a012c0368a47239e0582036c0030dc20394011806d149a473c0d1406d81ca008c05f8d070c2e39ac02a8e670c9e38ea025c02301ca003451f8a8f00062a5427f80b88047003407280bf0096047c0368023018e2a14072800d017e012c08f806d0046031c54a80b50dc2034495c87f70fe61ffc3d884f10c2e51142068a8d07ce4162068c0e5001a02fc025811f00da008c06380b50b8a109c54440c7864e0af414b86e10c8e039406387890ff6179c2f285c100f9031ea0788d310b20d24104809880fb) (ReplayFast.packedGroup 6 0xaf2043c08705e1029636d830a806f085401b4087a7ee0ba2014cc33184e00a460e407f89522d12003cf871bca001c724407d857a025c00e8e3080f705fc10182bb041e36240cf406983fe060c8ef80350b8e037410688c080bb081c10280e480970d7447f87330eb900be9ad848e804b10fc2c3401d84d2025c133829700023e1c6f28e49005e3bd402e809704ce37947248005037a00040b3816900f6153a003c0010e9500160028011003a001c012806904ce37941348f87012e004414b80010c9e14a43f58fef1b3a385410180bb00960932034c299009612940bf404b979600ae2538022804b009411c8359030500961ab807e800f00741228005000e09a41338011004a2be40158bcb01aa2bd44c1817d05b651e428284d10b9d00ae00e8001004a2be447d8435000a410c12182450856001c04b8267045a01f427f802b1bee51e4151850509a23c8c0c782ed0176184c0168086804b09a400e8f870002012c012806900f7018c74b404b84ce00746f282691f0e09140028007012e004414b800102ce2f2c06a89830096392c77b802f00b9012e000864b009501a6133801d1bca09a47c38243000a025c000822d002600943238e9705ce3c8c15183170097154c0258ef4803b000412282d5003a099c1348fdb003e0014008817d231e004e57781170202026496f8bc6800b0004122801300d20004009806304d238d4002807d1f0e009474b406382b603dc074810c804b099c6f28097052e00043b3816900ba3bd2009c00504d2025c13380110002004c00f82d5231e153c7304013800a09a404b82670022004c8c7851305ba200c57c80631bc9004e2a7807d1c9100160038269012e0044000948f1796089417382e1002609d457c800519fe1582003c24500221b2c003854900f6029415285d50bb609a413380010abe009486092db02aa027e6918d82800f01ec285800680f7091400185d904d2175422e80a5000e133c15286bd04ce00042af85731ada0d247ed817d0601001e1528097000e159c261937d0646001c2b384c304d24d6c00082a50baa157c2ec85db0d7a025c133807b004a19e484b8af91f0e379404f831700d6180c7c190990b5e134204fc0010aa6192c0258dad1de5001e15285db0d8a1af43658269012e099c000809f0cb24abc052807b062e02ac1a28af9000e3dbc7c38de50f2e3bd2055c31704d2099c00081f5062a009484c82db06822be479084771edd01ee15285db0d8a1b2c1338f5b05c2065c84c8259004b01ec2a78024814b0a9404b8322813f0a9404b85650986187c301826700d609a4052905f15f241ac04f40a58002007a04fc0011ede3e1c6f28e9708ce18fa04bcfcf04ce00440be8097013702dc747816b0045025e1338fcf02fa02066ea802280d30b5400e40418c5619349e3401f85c6043a00ec15b003a03a425e40118562004400f83590101007e008834900822ee44cf801f120a180433f809b2316050427d9485259e032c226401f8022006c04b8041133e007c0a084a91331007e0588c030cce040c047801b180a135400f86492161010600d8647000601a2008c0410022025c04780b1013e46dc602409f8162004404b808f013e2c2405a81de813f050454284a9003500460088081808202c2008c08f0036191c0088080812f006c3238011011e076c1c882f9000602c4040c3591fbe1e243fd87850fe604842f2407f86ba03fa03ec00115f223ec709406f800209b2015c269057a0004479833b059e09d465f82a3021600ac037884880e3033c765406b800202f2030ca9306b22b6a028c357152501060018172807313a481c4027992e433c5f94021807e231200dc08f02e6000c058801b001e1bfc01084c517c20ac48678b76804305cc00d800f053e000c058808f164602d461f401b82e6006c0138021057a00048ce85db04ce000c2d08f8d0072087c0a0918b03ae3f5c08d86f70d56018493083d10a5614f40204039933e120c72440218042006a013c17502e60d24013801b04d6099c15e82970002176c078919d0b423b1431986352a1210947eb909f02f615442418e671c1e1ef470f4027857a05cc001808f00020a7c60481030702208c3c28c430ea601ac8ce401b82e6000c058808f00721624028801b053e4624604401b8236015413482bd000601c4177802706ca087c37b850d1e123a54078801a804f015413482ef0b460af433b8373066a0b4424784150b7a088485e802680e3248437b811b00aa3c24421929880a300e402a826900020bc40388ec71e76379477a80511f1501c615e8173000602c4000899f06b22ee46048809028e04fc884841480730af40b980030162000413680390692267c1ac8bb91e1e087c6048809197e090c122811b0dee123c29d8849087a1b240f982e70156262201cc00104da00e46f28f871dea012c2aa941b1edd00e6000826d047e023c0b9800301621b6c01c829f1812040c2dc90dc8073000401c826c80db0004777804b1ec501ae13785b90525014602d9128809b010c2a0900880970af414b8571049500e6171865c80332e6c005cb4d17f644b41414001803201ac130804d04be0064001800100161c7401c82bd054e22f41e58471291a13bc0114039803208ac01c826104be000400583cb04c6012c011807107323fdc8fb8051089500e6130800104be)))) (q (q (ReplayFast.packedGroup 6 0x78c390872301f21cb43c484cf255e124c2e8802300620e0c615407380a2012c15e80bb00e6025c170807d82fa02f2039c06f00a2012c15e8173000202b48ce807306ce4002028c04b014a05cc05d81a1037a030406280511a0e0122028c2bd034209a404b807d0ba236fc0be8050818b068405d8173014a012c23686a90182133c0de82bd02660314024826900fa17441ab82370bfe30aa062c0010a8250e2024c4e1000209b492c8471009103061338093011a4eca025c0a50de635cc025826706da1a8c06080150e3a0ac458340c184ce0bc2025c36d014a1bcc0b980010d4619c4337804b00f71514136404b809620c4011404b814a1bcc3518d730176012c1348f8700021d44158801505b62c1c18b84791ef5012e05282690d52133c37986a30f6a33f40de8d7302e602ec00081a106a20e5415881ed003e2c1c18a80d7009616a42e892bb00f502960b980bb0342029413382e701820ac40208dbf08820b8c6ea80d6818305cc05282e7291e02ec13382bd012e02f66df8022814b029434a82d90d360d24311805502e602ec000826d00ea005c05e82bd0126023407d87210e461cb43c4802300622f1c99f80a10c4e08f2018c4ab23ae44840188c26817b0db4052c1a11a0e05cc052948f012601aa052c0bb00aa25b40008e03014a02f470382bd052e212c05fc2870f7902f63118357261102e605480b38562007a054c0bb040e03748a3838f0e3d029602a800104da081c15880750e3a09bc311801f0ede0c2203bc1a11a0d012e00a927721760bb2020c02b0f32008a015c023017200ac29c8223001a010414c817f093e0642020c02b0446010402580c9093e03ca025c223009612640ea404b8446138c24f82568083024c015948f00d60054006824d00960672015c00d003e171c0158077014a01045a381d9192e0374103832d118231d2020c0a5007e007c2e38093291e04cc035804101520c1c1f0930c815347fc2c492590bc6120405940418b8e09545a291ff0b1209a42f08707008102960a1802080ef003400f807704460b4c29c92df0c8101de37382230a7201dc8b290c7094a36b203bc1b5093e0a0a015c01f001a00ac03b801f0446029429c80a9093e0062054cb3d225a06d2052cbfb093e2fba03bc01f001a00ac03b82230a72082c582849f15fd01de867801e8057024c80d8093044600ac1d58bf3291e14e400a806b1602012e8ff80bb008f4964059402ba19e07646428bc917ea03740a891b10ebe14e403b8b46801b011c0078001018e0034683809320b62544066810f00560272023c001018e341c023809312a20334087809d20b6003c015c8f50151007e01582bd11ea007a01cc16b016d00ae15e802b0096007c01c83630c8e0294067801b14ca261c05f40a58072033c052802b003e0d841a4804b14760ae488b80e4817316b42cf8bcb01260ee406040a5894e012a015c0a50056012a052c04b014a02f4a3b82bc814b029415e804b007203444e2911928ee1b9c1c38aed14ca02ec27481370b6900e602584a50071012e09a8b670096031406580b9007220c47c440c5809604d45b3801f018a0d745739119004219b401c814302962d4430b8a5f05be0c747b240c5809604d45b3801f06b600fc72480bb15ce4464010803902863e22025c13516ce0d7c00f4039972600e402540b980962e52052c01f0579012e25280c4803f012c052801f0f3202e2067c0010c8e033a05cd1e30006039415c8a5f14760cac1a89039099e182200fc04b014a007c05c80d90a720dac37e40d981ca0ae452f856b14c902e600f804b0172039415c8a5f14ca4b7c51d40b9803e000405c801b0d5a03145c940b9803e029425280b9172a0d6c5738207017613d4882401f8096007c063c1410045007e063899522da341c267800f0096029482d895101b6007c51d80d915d5036e025828f01ca0366054804100aa0a0200fc1870cd2000410380bb208e40ac03a877f1036007c198890b04de010410740c7a2da341c267800f0002012c0528a65070e2e6c5768951030e02ec82d8153015201d400f80408097036402580c7019612a45cd40d9818e000c02580cb09522e4a06bcf0d1ef602dc7e780b08197191c00780cb1729034632380d70197188c8c7801a818f059c1958647003616b4a548987009602fe2508b8e8097129c05280bf018e012c065943515cd032e36d81a8809702fc1ad8b930196012c57340cb817e2e4c05283530002059c1b58f3b14b60c749748b50818f074405e86470036261c250827a817f029406380bf084e023a05fc00f041e1b640f5820d132a0abc0ae80bf09e245fc7fd9226818f02944ca86690952003c00d916d099e109c5c29016814b032c5af84a516b6029456e814109522942052c3b103ce03445b080a5018e2d52052c0cb16be03442528b5b16c2079c1d88995014a2d62068c0cb16be000c2528b5a8197191c0658a510002033e356801a8197032c2538b5a8197003c0018b6107622d5410981e701ce2d62063d12b16b1031605e8b9a80730af4107832b018e03144188aeb069200e205ec0bd018f0a3c15e849f09560bec14d822301c902f625280bd05fe031629c801a817b02f457581c1042a185c273802c817b129496f820e81731b8436c80d6816305c490040af865a0d3c1978c2a80cf019c0b940ab8022) (ReplayFast.packedGroup 6 0xd64018402b803202ac00b826104ce01d41cf84d700562f1c08b81010dce012c4d7899b07b6011a015c019073e02142e64019815609ac0048267011a0224130839f231e04c4a54861d003203bc03c906700560b7c2a3807d008900ae1748031059e04ac57c90091e5100661cf826704c209ac055808d0012463c01780890032014c1ed802a80a7099c1cf8547201608b438e80531e45006626b861d295204c4004826700ea0e7c174803100d604bc167812729ce013c218814d200200645f588170e4a1ffc18185c52572020a017d4a9005e23b448e853f017223ec05182df20de011657c8030803f05b432780448033006400f40b9879a007a017c02f003d0016002801e812f025c00f406380c6007a006c2970019010614b8040803b007400f402b8056007a02bc057003d02d614b838c815f096c00f401180221d5a052c4c3003d02560088eda81233e9c00f408b84ea007a043c01108b50216915801e8103245c00f407d9206007a03dd109003d01e6074801e80ef03b400f407380223b42038d33f003d01ae40a801e80cf0a9400f406584ee007a02fc0111d71016e129801e80a70a8c00f405180223b2a026c0111d7d012e0088eb280930044760404780223b3a022c0111ce5010e0088e0e807f004476e40098072098400b803f00860b5c172801104ce3b640488eb700123aca021c26700223b2c2398e74807f0f7c01c403d822e004c577403980de0b84a478023010200ce01c8e8e80630044763401987b61aaa008c23f003200f40188011047e0bac99d82ee80630064022925919de08fc13180550302090439e8fef007e00c41ec8032806308fc008804500aa0bbc17592590062006469284cd080a07346f784bb0a12000c281403f847e011400c803102e602ac15888f50dfe08ac024924e806700640188de3002237646ee858f1bcd00c601f801900d600fc0088043008a00c4026804b00660f640ba8419121d00ce11f8031008a00cc0c082410e821dcc0088263008d01360228055008a00c4019823f030209043a18719009a098c0b89198809b3d242388f64809700cc008823f006201141318055030209043a187410f2a1dcc96c80479e923c9c77e80471f450126488827f253e003c3dd40478c9a05c466b4031847e00c2021c1d31a0d00fe00c817d0162008a008c23f002200c692c8042802300c40228055007e00440238019047e0bc42d68d07002a12cc018803f002208fc1788123000200640258049028e0134168910900f5013692892988093006411f8d071f1a153c024404b80020b340299298807f00fc16f8031057a0054023c23f09c211c40388f6e808b08fc021c01900dd00fe018823f05e2006401ec001021d00c616b82d929fa00640be80312096008a018cdeb003300c4049801900ce00c600c8dbb007a0064022803f00620ac4115905b06d6109c2604031807a098400c82bd0062341c02681f9116100c615e829704d608fc01f937500ea02dc13080190062010c42580bf08f5010e1728471012100c611f93751f3e3bf401887bc807f00f400c80ab0366416a01ec0230032011403a8173016e00f4158801f007e0f6c18485cd095205bc25381bf060e052485583ef229900fe01b8022807b05cc044826100320af41ed80ad00ca03c419e827520ce151c11683368057463c9ce8436803300ac1ef801880570064049802a8063193c7cf402b8032008c135823f26ea01d405b826107b600c4015818d012a3a7a018ccb90e7e1c242398030806f50d44c38491002617ea018ce7b24e23aba015c16d1d3900668c88173005600642d08574803305cc01582250282000c11f82bd011609840ba80f1233a19dc02b82e90c0a0dfc00c402ba46e08fc0b985a1015623d4158827d0fa100661748261010a022c15e80790032021c40a86c504e9006615e8157059623444784013807a00fc1588269007e05cc05d80770056004c01882070342007c06e91470b8e1c7c8d6807d207a01ac16d9057006e463c2e8826f1dc2006201fc0bb00ee004c000826d00aa011a01ec0310342196c0188173002602ec03b807d00d6463c0578133005617fc0718c2d016a304a01bc0310176068441f85071cc500ae0d08d07002600c40b980bb034200dc27180eb09da00ac2858dc88057138c05d80eb217200ac07f403b80d6463a015c2b1005605c471d4037802600c405d800101c204641ae8dcb1c3e25cc3ab84f700b6206c34791291c75004e0b980bb0002099c01b801307be0f8c70f8e0f1cce00ec6694037815a01d405d80fb0e4a1ffc0b981a11a0e1044133800107be0f6c1f185e51c3e383c2c1803b1cae017c2d883ba802700f401b801300ea00c401f8043009602e45fa404b817603ec39287ff0002081c0d090ab2572007c2df8492807b01d405d80fb0e421cb401b8013006205cc070835d0562044c015403780ea00c405d820701f61c8c3ee803709d20d3201bc01302e600c44c382b1003e00ac2718037094203ca01bc0bb09d24aea009c0750062004c18d84e3006e43dc60c401382e601d404980170026463c30980310342410c05d80fb0e421c8c39287f30f121ffc01e92dd11a6038201ecc2d225e08d2009c031000206849778012806305cc05d8001040e0684052804b057a01441a4807300ea024c046826b231e00f4099903b01f6)) (q (ReplayFast.packedGroup 5 0x4c14c8b47168a002685580b105ce47fa003c00500820834009800104da01d4003801d00120054143401d833a42ac64b4019800a008416d814a800f00141b5835f000e2d1a00bc0050026033c37c9435116e17ea004c01f0065001e9318298800b001c0048141044a000c002839f04d209ac131808102fa17c40ac814500f202ac2a2801705ae0dcc02b8efa8013001492c8007073e09a402a826b04c605f40a2813d015616942ce801900120bac3da90fb010e4d5403d925080130064003800504d209ac0be92590012051425983670046004c00e80d3200201cc2114023800a4964134800704d605f400c8367028a12cc00e80d3200201cc01a401d800e001413584b304d2496402a8d0701390066003800504d209ac0be925900aa02ac2ce85a5001204f425985f1073e035400b82d706e611bc032833900ce114c7028086802f001c25985f1000a00c457c855d00ca4d8c2a24009800a16b40554005800e0e7c00b8003044a05041cc800904ce097c2f6817d25b63f6c055801901162be40028f3a8033099c04f40098032001c00b8141044a000c1cf80ab0126002481a815904da016c7b8803115ea066c2b180948033001c00b81850155005e003839f02e600243128539291e005c00c82e705b6008c843801d014e3cea00ec0a70039008e0038173291e006417380170a7200241cf80051e7647fc57a4019800e05cc049806e802f001c0b9948f012600ea003c007002e496413480550059005e0038001015600640128017007209b401e800104da090c12280b7000600bc8ff8ff5032a01b2003c02b000202ac1cf80190006009400b803904da09141218097000a462c0118ff5000e37541738063084e47fc080809907660d64014403d85ce026a00cc0ab002e006413480250b9a348c1f283c1015900be0198f3b23fe018200cc019002e0004136810f24b200b6024847100bd006600c802b84d2015492c805108e200fa00cc025000202ac00b839f007209b41228243012e006416e802b022a187c01e80af01220282015c2dd05ce184c1cf80970002135c00287cf20de133c1878101178e00b404c4019804a000400b826d073e025c05580390032045400e803d11f6029a00cc025003204045e38117013247fc8db84a700c10066000801704da0e7c04b80ab007223ec031802b0031009601280ab002e463c1739145004500ae1ea80071baa013a012c0ab002e16b403740198486097c0ad8077048a01c4052826912ca016403c80250121005e03a80ab002e00640158003005e045c08080990db6008c10689af03b900be0158003003202ac135800904ce0e7c04281251846) (q (ReplayFast.packedGroup 3 0x44b40d3835501864092008c1fb01be02a40c14009800a00040018109000f0014000916d099e416c8e9895101660dac1a488f5001e000c00484270026001c05a8015015200440834015858e00d408881ac802715840214009800a00048b684cf20b6254405983490036023c003c80b0fee01343f9864d2421000601580050166001c00084a5000a000400d84a700810006002800100120c1c8ff82f900820fd497482b3063a013417380328013001432380cf003600dc0724007800a02cc00b81730082129c00280410026001c8f1807e800f00140208167000e0c2400a8019003a45341068008803b009c0ce4015841a) (ReplayFast.packedGroup 1 0x50002416c1b5834911ea003c00180b3000e00442e3800b00121b84006842700d2059c02e8013075225dc5f4401384e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31779 : (runProg 6 (evenMask 217) (s31779,get4 s31779 0) p31779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h54 h84 h86 h88 h90 h92 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4859 u36 36) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R Z5711 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6899 u54 54) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4098,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z5000,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2191 44),Z5857,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3175,Z7097,Z3175,Z3175⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4482,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,Z5134,Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z6174,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3316,Z7364,Z3316,Z3316⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4692,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5484,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6578,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,Z7727,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4881,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2010 104),Z5739,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,Z6933,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),Z4148,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z5018 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2249 44),Z5962,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3224 u118 118),Z7136,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4536,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5154 u36 36),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2478 u40 40),Z6256,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3393,Z7584,Z3393,Z3393⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5594,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,(R (R Z6667 u54 54) u118 118),Z2687,Z2687⟩,⟨Z3649,Z7767,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4911 u36 36),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5760 u36 36) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3062 127),Z6983,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u22 Z264 22),Z4188,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1247,Z5043,Z1247,Z1247⟩,⟨Z2329,(R Z6054 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R Z7237 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z496,(R Z4578 u36 36),Z496,Z496⟩,⟨Z1495,Z5186,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z6442 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7644 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z710,Z4757,Z710,Z710⟩,⟨Z1796,(R Z5624 u102 102),Z1796,Z1796⟩,⟨(R u63 Z2808 63),Z6714,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,Z7850,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4963,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2142 42),(R Z5792 u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7031,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4366,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1331 90),(R Z5092 u36 36),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2357,Z6131,Z2357,Z2357⟩,⟨(R u63 Z3269 63),(R Z7295 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4620 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,Z5453,Z1529,Z1529⟩,⟨(R u113 Z2570 113),(R (R Z6528 u54 54) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,(R Z7684 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),Z4812,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5670 u36 36),Z1860,Z1860⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6825 u92 92),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4864 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,(R Z5715 u36 36),Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6907,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4106,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1082 22),Z5004,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2230,Z5861,Z2230,Z2230⟩,⟨(R Z3199 u54 54),(R Z7112 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u104 Z392 104),Z4502,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1382,(R Z5138 u36 36),Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),Z6195,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,Z7412,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),Z5495,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R (R Z6594 u54 54) u118 118),Z2647,Z2647⟩,⟨Z3617,Z7731,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4892,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2062 104),Z5747,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3012 u106 106),Z6961,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z5023 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5995,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R Z3228 u118 118),(R (R Z7161 u54 54) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4544,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5159 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6302 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3410,Z7596,Z3410,Z3410⟩⟩,⟨⟨Z694,Z4739,Z694,Z694⟩,⟨(R Z1735 u36 36),Z5600,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2691 84),Z6691,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3665,(R (R Z7792 u54 54) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4918,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2093 42),(R Z5776 u36 36),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u44 Z3085 44),(R (R Z6990 u54 54) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z284,Z4328,Z284,Z284⟩,⟨(R u90 Z1262 90),Z5047,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z7251,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4592 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1500,Z5190,Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z6459 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R (R (R Z7650 u54 54) u92 92) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z714,Z4764,Z714,Z714⟩,⟨Z1809,Z5649,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z6727,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4980,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2146 42),(R Z5805 u102 102),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4431 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5099,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u42 Z2361 42),Z6146,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3273 63),(R Z7334 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,Z4634,Z579,Z579⟩,⟨Z1536,Z5462,Z1536,Z1536⟩,⟨(R Z2593 u118 118),Z6546,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z741 15),Z4836,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5679 u102 102),Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),Z6842,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z4868 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z5720 u102 102),Z1977,Z1977⟩,⟨Z2961,Z6917,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z186 84),Z4116,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),Z5009,(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R Z2237 u108 108),Z5866,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u54 54),(R Z7117 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4516 u36 36),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1389 u92 92),Z5145,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R (R Z7451 u54 54) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z646 79),Z4710,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1646 88),Z5503,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6615,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3632,Z7742,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4899,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),Z5751,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),(R Z6971 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2303,(R (R Z6022 u54 54) u118 118),Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R (R Z7172 u54 54) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨Z1471,(R Z5163 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6315,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R Z7632 u54 54) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z702,Z4743,Z702,Z702⟩,⟨(R Z1762 u106 106),(R (R Z5608 u36 36) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z6702 u54 54) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3677,Z7807,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z949 84),Z4954,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2131 u106 106),(R Z5780 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,(R (R Z6999 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4340,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z5051,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2349 42),(R (R Z6096 u54 54) u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3260 127),(R (R Z7270 u54 54) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4604 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1508 22),Z5439,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,(R Z6482 u92 92),Z2541,Z2541⟩,⟨Z3527,(R Z7663 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z718,Z4801,Z718,Z718⟩,⟨Z1815,(R Z5654 u102 102),Z1815,Z1815⟩,⟨(R u127 Z2841 127),Z6738,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1025 22),Z4987,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5811 u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u127 Z3152 127),Z7047,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4454,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5117 u36 36),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u42 Z2365 42),Z6155,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3293 127),Z7347,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4644,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1545 90),(R Z5467 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,Z7696,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z745 79),Z4846,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,Z5702,Z1896,Z1896⟩,⟨(R u88 Z2903 88),(R (R Z6879 u54 54) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z4877,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2004 104),(R Z5724 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2987 u26 26),Z6923,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R Z5013 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5872,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3215,Z7131,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z423 1),Z4524,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,(R Z5149 u36 36),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6227 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R (R Z7486 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),Z4718,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5507,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,Z6659,Z2681,Z2681⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4903,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5756 u36 36) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3051 127),(R Z6979 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z259 22),Z4180,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5033,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z7228 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4558 u36 36),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1482,Z5180,Z1482,Z1482⟩,⟨(R u113 Z2529 113),(R (R Z6343 u54 54) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z7640 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z706,Z4748,Z706,Z706⟩,⟨(R Z1787 u36 36),(R Z5615 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z6710 u54 54) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,(R (R Z7838 u54 54) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,Z4958,Z960,Z960⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5785 u36 36),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R Z3119 u92 92),Z7010,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z302 15),Z4356,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1321 90),Z5055,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2353 42),(R Z6122 u92 92),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3265 63),(R (R Z7290 u54 54) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4612 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1515 22),(R Z5445 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2549 49),Z6495,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R (R (R Z7676 u54 54) u92 92) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z722,Z4807,Z722,Z722⟩,⟨(R u104 Z1850 104),Z5662,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2850 127),Z6769,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4089,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,(R Z4993 u102 102),Z1065,Z1065⟩,⟨(R u42 Z2154 42),(R Z5815 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3163 127),Z7059,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4470,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1349,Z5127,Z1349,Z1349⟩,⟨Z2377,(R (R Z6163 u54 54) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3297 127),Z7353,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4678,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5472 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6563 u54 54) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,(R (R Z7710 u54 54) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),Z4851,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,Z5706,Z1913,Z1913⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z4860 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1929,(R Z5712 u36 36),Z1929,Z1929⟩,⟨(R u113 Z2946 113),Z6901,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z172,Z4100,Z172,Z172⟩,⟨(R Z1074 u86 86),Z5001,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2197 44),Z5858,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3177,Z7101,Z3177,Z3177⟩⟩,⟨⟨(R u88 Z382 88),Z4492,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,Z5135,Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),Z6182,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3317,(R (R Z7368 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4694,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5485,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6580,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R (R Z7728 u54 54) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z790 79),Z4882,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2013 104),Z5741,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u90 Z3004 90),Z6935,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4152 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z5019 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2252 44),Z5963,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3225 u118 118),Z7146,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4538,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5155 u36 36),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u104 Z2494 104),Z6272,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩,⟨⟨Z689,Z4733,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2688 84),(R (R Z6668 u54 54) u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3651,(R (R Z7768 u54 54) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4912 u102 102),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u42 Z2084 42),(R Z5766 u36 36),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3063 127),Z6986,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4318,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1254,Z5044,Z1254,Z1254⟩,⟨Z2330,Z6062,Z2330,Z2330⟩,⟨(R u127 Z3253 127),Z7238,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4584 u36 36),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1496,Z5187,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z6450 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7646 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z711,(R Z4758 u36 36),Z711,Z711⟩,⟨Z1799,Z5630,Z1799,Z1799⟩,⟨(R u63 Z2811 63),(R Z6719 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3718,(R (R Z7852 u54 54) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4964,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2143 42),(R Z5794 u102 102),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3124,(R (R Z7032 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z4426,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1332 90),(R Z5093 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2358,Z6132,Z2358,Z2358⟩,⟨(R u63 Z3270 63),Z7296,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4628,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,(R Z5454 u36 36),Z1530,Z1530⟩,⟨(R u113 Z2575 113),Z6535,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R (R (R Z7685 u54 54) u92 92) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),Z4827,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1863 104),(R Z5671 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z6827 u54 54) u92 92) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z4865 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5716 u36 36),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u113 Z2955 113),Z6911,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4107,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1084 22),Z5006,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2231,Z5862,Z2231,Z2231⟩,⟨Z3200,(R Z7114 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z393 88),Z4506,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1383,(R Z5139 u102 102),Z1383,Z1383⟩,⟨(R (R Z2400 u102 102) u106 106),Z6198,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3325,(R Z7423 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),Z4704,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1629,Z5496,Z1629,Z1629⟩,⟨Z2652,(R (R Z6595 u54 54) u118 118),Z2652,Z2652⟩,⟨Z3618,(R (R Z7732 u54 54) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z794 79),Z4893,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2063 104),Z5748,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R Z5024 u102 102),Z1167,Z1167⟩,⟨(R u44 Z2261 44),Z6006,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3229 u118 118),Z7162,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4545,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,(R Z5160 u102 102),Z1468,Z1468⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7606,Z3417,Z3417⟩⟩,⟨⟨Z695,Z4740,Z695,Z695⟩,⟨(R (R Z1759 u102 102) u106 106),Z5604,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2692 84),(R (R Z6695 u54 54) u118 118),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3668,(R (R Z7794 u54 54) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z4919,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R Z5777 u36 36),Z2109,Z2109⟩,⟨Z3086,Z6991,Z3086,Z3086⟩⟩,⟨⟨(R Z294 u86 86),(R Z4330 u36 36),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),Z5048,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z6090,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R (R Z7255 u54 54) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4598 u102 102),Z512,Z512⟩,⟨(R u22 Z1502 22),Z5191,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),(R Z6470 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7651 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z715,Z4765,Z715,Z715⟩,⟨Z1812,Z5650,Z1812,Z1812⟩,⟨(R u127 Z2834 127),(R (R Z6729 u54 54) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4081 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4981 u36 36),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5807 u102 102),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u63 Z3137 63),(R (R Z7036 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4434 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5100,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2362,Z6147,Z2362,Z2362⟩,⟨(R u63 Z3274 63),(R Z7337 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4636,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1538 90),Z5463,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3575,Z7691,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),Z4838,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,Z5686,Z1874,Z1874⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z6846 u54 54) u118 118),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4872 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1999 u40 40),(R Z5721 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2965,(R Z6920 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z187 84),Z4118,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z5010,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R Z2238 u108 108),Z5869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,Z7118,Z3209,Z3209⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4518 u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1390 u92 92),Z5146,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6219,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R (R Z7459 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z647 79),Z4712,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1647 88),Z5504,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6622 u54 54) u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3633,(R (R Z7746 u54 54) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4900,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2073 104),Z5752,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3045 127),(R Z6972 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2304,(R (R Z6023 u54 54) u118 118),Z2304,Z2304⟩,⟨(R u63 Z3239 63),(R (R Z7186 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1478,(R Z5164 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6326,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7633 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z703,Z4745,Z703,Z703⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5609 u36 36),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),(R (R Z6703 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R (R Z7813 u54 54) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z4955,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2133 u106 106),(R Z5781 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,Z7000,Z3099,Z3099⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4346,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1287,Z5052,Z1287,Z1287⟩,⟨Z2350,Z6102,Z2350,Z2350⟩,⟨(R u127 Z3261 127),(R (R Z7281 u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4606 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1509 22),Z5441,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),(R (R (R Z6486 u54 54) u92 92) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3528,(R (R (R Z7665 u54 54) u92 92) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z719,Z4802,Z719,Z719⟩,⟨Z1817,Z5655,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6742,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨Z139,(R Z4085 u102 102),Z139,Z139⟩,⟨Z1049,Z4988,Z1049,Z1049⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5812 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 Z3153 127),Z7050,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4458,Z349,Z349⟩,⟨Z1341,(R Z5118 u102 102),Z1341,Z1341⟩,⟨(R u42 Z2366 42),Z6156,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3294 127),Z7349,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z593,Z4646,Z593,Z593⟩,⟨(R Z1550 u86 86),(R Z5469 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),Z6558,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,Z7697,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),Z4848,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6881 u54 54) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4878,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z5728,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,Z6928,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),(R Z5015 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5954,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3216,Z7133,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),Z4530,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5151 u36 36),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6228 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R (R Z7488 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),Z4720,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),Z6660,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3644,(R (R Z7764 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4010 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4906,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5757 u36 36) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3056 127),(R (R (R Z6980 u54 54) u92 92) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4182,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5034,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R Z7234 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,(R Z4568 u36 36),Z486,Z486⟩,⟨Z1490,Z5181,Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R (R Z7641 u54 54) u92 92) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z707,Z4749,Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z5616 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6711 u54 54) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,Z7839,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4061,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,Z4960,Z961,Z961⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5786 u36 36),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7014 u54 54) u118 118),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z305 15),Z4358,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1322 90),Z5056,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u42 Z2354 42),(R Z6123 u92 92),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3266 63),Z7291,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4614 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5450,Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z6499,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,(R Z7677 u92 92),Z3538,Z3538⟩⟩,⟨⟨Z723,Z4809,Z723,Z723⟩,⟨(R u104 Z1851 104),(R (R Z5663 u36 36) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2852 127),(R (R Z6791 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4091,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1069,Z4997,Z1069,Z1069⟩,⟨(R u42 Z2155 42),(R Z5816 u102 102),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3164 127),(R (R Z7066 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4472,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,(R Z5128 u36 36),Z1350,Z1350⟩,⟨Z2378,(R (R Z6164 u54 54) u118 118),Z2378,Z2378⟩,⟨(R u127 Z3298 127),Z7359,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4680,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5477 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6564 u54 54) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),Z4855,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z5707,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6893,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4862 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,(R Z5713 u36 36),Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R Z6905 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4104,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1075,(R Z5002 u36 36),Z1075,Z1075⟩,⟨Z2215,Z5859,Z2215,Z2215⟩,⟨Z3184,(R Z7107 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4498,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1367,Z5136,Z1367,Z1367⟩,⟨(R Z2397 u106 106),(R Z6186 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3318,(R (R Z7397 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z620 15),Z4696,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6587,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,Z7729,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4890,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2029,Z5743,Z2029,Z2029⟩,⟨(R u90 Z3006 90),(R (R Z6944 u54 54) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4154 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z5020 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5990,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3226,(R (R Z7150 u54 54) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z441 65),Z4540,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5156 u36 36),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u104 Z2495 104),(R (R Z6286 u54 54) u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3397,Z7594,Z3397,Z3397⟩⟩,⟨⟨Z692,Z4736,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2689 84),Z6670,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3661,(R (R Z7774 u54 54) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4915,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u42 Z2089 42),(R Z5767 u36 36),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3068,Z6988,Z3068,Z3068⟩⟩,⟨⟨Z269,Z4322,Z269,Z269⟩,⟨(R Z1259 u26 26),Z5045,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4588 u36 36),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1497,Z5188,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z6454 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7648 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z712,(R Z4759 u102 102),Z712,Z712⟩,⟨Z1800,Z5647,Z1800,Z1800⟩,⟨(R u63 Z2814 63),Z6720,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),Z4965,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u42 Z2144 42),(R Z5795 u102 102),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3126 63),Z7033,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4428,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),Z5094,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u42 Z2359 42),Z6134,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3271 63),(R (R Z7305 u54 54) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z562,Z4630,Z562,Z562⟩,⟨(R u90 Z1532 90),Z5456,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2576 113),Z6536,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,(R (R (R Z7687 u54 54) u92 92) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z735 15),(R Z4828 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u108 108),(R Z5677 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R Z6837 u54 54) u118 118),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4866 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5717 u102 102),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2956 113),Z6913,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4108,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1093 22),Z5007,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R Z3201 u54 54),(R Z7115 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u104 Z394 104),Z4510,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1387,Z5140,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6199,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R (R (R Z7432 u54 54) u92 92) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z5497,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,(R (R Z6596 u54 54) u118 118),Z2658,Z2658⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨Z810,Z4894,Z810,Z810⟩,⟨(R u104 Z2064 104),Z5749,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3024 63),Z6968,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R Z5025 u102 102),Z1168,Z1168⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6007,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3232 63),Z7169,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4546,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R Z5161 u102 102),Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6311,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7622,Z3452,Z3452⟩⟩,⟨⟨Z696,(R Z4741 u36 36),Z696,Z696⟩,⟨(R (R Z1760 u102 102) u106 106),Z5605,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2693 84),(R (R Z6696 u54 54) u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3670,(R (R Z7796 u54 54) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4920,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,(R Z5778 u36 36),Z2121,Z2121⟩,⟨(R u44 Z3087 44),Z6993,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1265 90),Z5049,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,(R (R Z6094 u54 54) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z7256,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4600 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u113 Z2539 113),(R Z6471 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,(R Z7654 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z716,Z4766,Z716,Z716⟩,⟨Z1813,Z5652,Z1813,Z1813⟩,⟨(R u127 Z2837 127),Z6731,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4982 u102 102),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5809 u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u63 Z3140 63),(R Z7041 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4436 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5101,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2363,Z6148,Z2363,Z2363⟩,⟨(R u127 Z3291 127),(R Z7339 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4638,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1539 90),(R (R Z5464 u36 36) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2596 49),Z6548,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,Z7693,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z743 79),(R Z4839 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5694,Z1892,Z1892⟩,⟨(R u88 Z2892 88),(R (R Z6861 u54 54) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4874 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5722 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,Z6921,Z2966,Z2966⟩⟩,⟨⟨Z189,Z4120,Z189,Z189⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z5011,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R Z2240 u108 108),Z5870,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3210,Z7122,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R Z4520 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1392 u92 92),Z5147,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6222,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,(R (R Z7466 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),Z4714,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u92 92),Z5505,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6623 u54 54) u118 118),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3639,Z7755,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4901,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2074 104),(R (R Z5753 u36 36) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3049 127),(R Z6974 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4176,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5030,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2316,(R (R Z6024 u54 54) u118 118),Z2316,Z2316⟩,⟨(R u63 Z3241 63),(R (R Z7200 u54 54) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4554 u36 36) u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1480,Z5169,Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6338,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7637 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z704,Z4746,Z704,Z704⟩,⟨Z1765,(R Z5613 u36 36),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z6704 u54 54) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,(R (R Z7815 u54 54) u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,⟨(R u84 Z951 84),(R Z4956 u36 36),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2134 u106 106),(R Z5783 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3108,Z7001,Z3108,Z3108⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4352,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1319 90),Z5053,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2351,Z6103,Z2351,Z2351⟩,⟨(R u127 Z3263 127),Z7282,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4608 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z6490 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3531,(R Z7666 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z720,(R Z4803 u36 36),Z720,Z720⟩,⟨(R u104 Z1845 104),Z5659,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2847 127),(R (R Z6746 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4086 u102 102),Z141,Z141⟩,⟨Z1063,Z4990,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5813 u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u127 Z3154 127),(R (R Z7051 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u42 Z2367 42),Z6158,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3295 127),(R (R Z7351 u54 54) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z602,Z4648,Z602,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5470 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3586,(R (R Z7703 u54 54) u118 118),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z747 79),(R Z4849 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6884,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4879,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),Z5730,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z2995 90),Z6929,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z5016 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5958,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3219,Z7134,Z3219,Z3219⟩⟩,⟨⟨Z429,Z4532,Z429,Z429⟩,⟨Z1404,(R Z5152 u36 36),Z1404,Z1404⟩,⟨Z2454,Z6230,Z2454,Z2454⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),Z4726,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2683 84),Z6662,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3645,Z7765,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4908,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5758 u36 36) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6981 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4184,Z262,Z262⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5035,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2327,Z6040,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7235 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4570 u36 36),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1491,Z5182,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6426,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7642 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z708,Z4750,Z708,Z708⟩,⟨(R Z1789 u36 36),(R Z5621 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2750 u118 118),(R (R Z6712 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3701,(R (R Z7842 u54 54) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4961,Z969,Z969⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5787 u36 36),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7025 u54 54) u118 118),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4362,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1323 90),Z5090,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u42 Z2355 42),Z6126,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3267 63),(R (R Z7292 u54 54) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4616 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1520 22),Z5451,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2551 49),(R (R Z6526 u54 54) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,(R Z7682 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z726 15),Z4810,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1856 104),(R Z5668 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2855,Z6808,Z2855,Z2855⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4092,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),Z4998,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2156 42),Z5826,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4478 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R Z5129 u102 102),Z1355,Z1355⟩,⟨Z2384,Z6166,Z2384,Z2384⟩,⟨(R u127 Z3299 127),(R (R Z7360 u54 54) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4684,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5478 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,(R (R Z7721 u54 54) u118 118),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z751 79),Z4857,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R (R Z5708 u36 36) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2935,Z6897,Z2935,Z2935⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4863 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5714 u36 36),Z1933,Z1933⟩,⟨(R u113 Z2952 113),Z6906,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z176,Z4105,Z176,Z176⟩,⟨(R u22 Z1081 22),(R Z5003 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2229,Z5860,Z2229,Z2229⟩,⟨(R Z3198 u54 54),(R Z7108 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z4500,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6194,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3319,(R Z7411 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),Z4698,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),Z5487,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6591,Z2645,Z2645⟩,⟨Z3616,(R (R Z7730 u54 54) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4891,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2061 104),Z5745,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u90 Z3009 90),Z6960,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z5021 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5991,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3227 u118 118),Z7159,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4542,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5157 u102 102),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6292,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3399,(R (R Z7595 u54 54) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z693,Z4738,Z693,Z693⟩,⟨Z1712,(R Z5599 u102 102),Z1712,Z1712⟩,⟨Z2690,Z6672,Z2690,Z2690⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z4917,Z917,Z917⟩,⟨(R u42 Z2090 42),(R Z5775 u36 36),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3071,Z6989,Z3071,Z3071⟩⟩,⟨⟨Z275,Z4326,Z275,Z275⟩,⟨(R Z1260 u26 26),Z5046,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6078,Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7246 u54 54) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4590 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6455 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7649 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z713,Z4760,Z713,Z713⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6721,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4979,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2145 42),(R Z5803 u102 102),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3127 63),(R (R Z7034 u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4429 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),Z5098,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u42 Z2360 42),Z6135,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3272 63),(R Z7333 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,Z4632,Z565,Z565⟩,⟨(R u90 Z1533 90),Z5460,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2577 113),Z6539,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3561,Z7688,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z738 15),Z4834,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,(R Z5678 u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6839,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z4867 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5719 u102 102),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u113 Z2958 113),(R (R Z6915 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4112,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),Z5008,(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R Z2236 u108 108),Z5865,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3202 u54 54),(R (R (R Z7116 u54 54) u92 92) u118 118),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4514 u36 36),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1388 u92 92),Z5144,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6210,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R (R Z7442 u54 54) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5498,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6600,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3620,(R (R Z7739 u54 54) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4898,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2065 104),Z5750,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3025 63),(R (R Z6969 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4170,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z5026 u102 102),Z1181,Z1181⟩,⟨Z2295,Z6019,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R (R Z7170 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5162 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z6314,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R (R Z7630 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z697,(R Z4742 u102 102),Z697,Z697⟩,⟨(R Z1761 u102 102),Z5607,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2694,Z6700,Z2694,Z2694⟩,⟨Z3672,(R (R Z7806 u54 54) u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4953,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2130 u106 106),(R Z5779 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u44 Z3091 44),Z6995,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4336 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z5050,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,(R (R Z6095 u54 54) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R (R Z7263 u54 54) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4602 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6479 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3525,(R (R (R Z7658 u54 54) u92 92) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z717,Z4767,Z717,Z717⟩,⟨Z1814,(R Z5653 u36 36),Z1814,Z1814⟩,⟨(R u127 Z2840 127),Z6737,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4083 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5810 u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 Z3151 127),Z7043,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4446,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5116,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2364,Z6154,Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R (R (R Z7341 u54 54) u92 92) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u44 Z584 44),Z4640,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1542,(R Z5465 u36 36),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6554,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3581,(R (R Z7695 u54 54) u118 118),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z744 79),Z4845,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5697,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6873,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R Z4875 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z5723 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2977 42),Z6922,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z194,Z4130,Z194,Z194⟩,⟨Z1129,(R (R Z5012 u36 36) u102 102),Z1129,Z1129⟩,⟨Z2241,Z5871,Z2241,Z2241⟩,⟨Z3213,(R (R Z7126 u54 54) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),Z4522,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5148 u36 36) u102 102),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6226 u54 54) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,(R (R Z7484 u54 54) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R (R Z6624 u54 54) u118 118),Z2678,Z2678⟩,⟨Z3641,(R (R Z7757 u54 54) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4902,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2075 104),(R (R Z5755 u36 36) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3050 127),(R Z6978 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z256,Z4178,Z256,Z256⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5032,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R (R Z7225 u54 54) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4556 u36 36) u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1481,Z5179,Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R (R Z6342 u54 54) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,(R Z7639 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z705,Z4747,Z705,Z705⟩,⟨(R Z1786 u36 36),(R Z5614 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,(R (R Z7817 u54 54) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,⟨(R u84 Z952 84),(R Z4957 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5784 u36 36),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R Z3118 u108 108),(R (R Z7007 u54 54) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R u90 Z1320 90),Z5054,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2352,Z6110,Z2352,Z2352⟩,⟨Z3264,(R (R Z7288 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),(R Z4610 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1514 22),(R Z5444 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),Z6494,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3533,(R Z7674 u92 92),Z3533,Z3533⟩⟩,⟨⟨Z721,(R Z4804 u102 102),Z721,Z721⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨(R u127 Z2849 127),(R (R Z6762 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨Z152,(R Z4088 u102 102),Z152,Z152⟩,⟨Z1064,Z4991,Z1064,Z1064⟩,⟨(R u42 Z2153 42),(R Z5814 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3162 127),Z7058,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4466,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1344,Z5126,Z1344,Z1344⟩,⟨Z2368,Z6159,Z2368,Z2368⟩,⟨(R u127 Z3296 127),Z7352,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4676,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5471 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6562 u54 54) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3587,Z7706,Z3587,Z3587⟩⟩,⟨⟨(R u79 Z748 79),(R Z4850 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z5705,Z1912,Z1912⟩,⟨Z2912,(R Z6889 u92 92),Z2912,Z2912⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4880,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),Z5731,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2998 90),(R (R Z6930 u54 54) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5017 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2248 44),Z5959,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3222,(R (R Z7135 u54 54) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5153 u36 36),Z1413,Z1413⟩,⟨(R u44 Z2466 44),Z6255,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3392,Z7582,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z4730,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5588 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6663,Z2684,Z2684⟩,⟨Z3647,(R (R Z7766 u54 54) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z4910,Z864,Z864⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5759 u36 36) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3061 127),Z6982,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4186,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2328,Z6043,Z2328,Z2328⟩,⟨(R u127 Z3251 127),(R (R (R Z7236 u54 54) u92 92) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4576 u36 36),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,Z5183,Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6438,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R Z7643 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z709,Z4753,Z709,Z709⟩,⟨Z1791,(R Z5623 u102 102),Z1791,Z1791⟩,⟨Z2806,Z6713,Z2806,Z2806⟩,⟨Z3706,(R (R Z7849 u54 54) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4962,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u42 Z2141 42),(R Z5788 u36 36),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7026,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),Z5091,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2356,Z6130,Z2356,Z2356⟩,⟨(R u63 Z3268 63),Z7294,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4618 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),Z5452,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2569 113),(R (R Z6527 u54 54) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,(R (R (R Z7683 u54 54) u92 92) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),Z4811,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1857 104),(R Z5669 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,(R Z6818 u92 92),Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4097,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z4999,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z7080 u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4480 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1361,Z5132,Z1361,Z1361⟩,⟨Z2390,Z6168,Z2390,Z2390⟩,⟨(R u127 Z3300 127),Z7361,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4688,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5479 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,Z7722,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z752 79),Z4858,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z5709 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z6898,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31779 ok31779)
