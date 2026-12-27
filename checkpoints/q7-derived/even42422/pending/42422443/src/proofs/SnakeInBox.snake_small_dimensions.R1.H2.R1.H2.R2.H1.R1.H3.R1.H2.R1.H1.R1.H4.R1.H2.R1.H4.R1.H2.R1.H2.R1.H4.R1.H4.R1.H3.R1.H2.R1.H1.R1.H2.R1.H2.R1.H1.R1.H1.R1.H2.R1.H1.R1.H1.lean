import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s19228 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116978477548535836) (lf 155655) (lf 155655)) (node (lf 130853629149326) (lf 129752305074196) (lf 130853629149326) (lf 130853629149326)) (lf 1876069) (lf 3522881)) (node (node (lf 13624254603) (lf 1117009263874179112) (lf 13624254603) (lf 13624254603)) (node (lf 1581121) (lf 127557442535506) (lf 1581121) (lf 1581121)) (lf 909359) (lf 864780748316999696)) (node (node (lf 3691192343) (lf 1008908577555447866) (lf 3691192343) (lf 3691192343)) (lf 13893198023) (lf 13872496543863466164280) (lf 1116971880478474256)) (node (node (lf 2214830097) (lf 1114120) (lf 2214830097) (lf 2214830097)) (lf 1126020867820241098) (lf 1056889) (lf 954868679756480536))) (node (node (node (lf 872488965) (lf 963865983540641832) (lf 872488965) (lf 872488965)) (node (lf 16376070322) (lf 129754720993336) (lf 16376070322) (lf 16376070322)) (lf 1892455) (lf 3539279)) (node (node (lf 3154255887) (lf 864786790799114286) (lf 3154255887) (lf 3154255887)) (lf 46734412161093) (lf 7718199347) (lf 102265520603176)) (node (node (lf 10330428900450345582600) (lf 981890277923455040) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 120410953392339) (lf 8389615707) (lf 1134986279256653840)) (node (node (lf 1400995) (lf 8707773004689676255240) (lf 1400995) (lf 1400995)) (lf 53332555767837) (lf 3293443) (lf 963886874261880856))) (node (node (node (lf 4764803079) (lf 102259682132008) (lf 4764803079) (lf 4764803079)) (node (lf 1107986675685277846) (lf 1802332) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 7047028777) (lf 3539297)) (node (node (lf 1224996691971784712) (lf 9298167915131978907694) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1035945575865442498) (lf 139104933028083) (lf 1116999922857476160)) (node (node (lf 1946329101) (lf 117653516157000) (lf 1946329101) (lf 1946329101)) (lf 64327672045589) (lf 139105067245805) (lf 105557411561496)) (node (node (lf 2751782921) (lf 111060070252556) (lf 2751782921) (lf 2751782921)) (lf 139103322218653) (lf 3490073) (lf 981870486713860124))) (node (node (node (lf 40134926016521) (lf 117653516124200) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711688377) (lf 108864805060676) (lf 16711688377) (lf 16711688377)) (lf 16040943819) (lf 3252619)) (node (node (lf 12013756563) (lf 1116992771199696950) (lf 12013756563) (lf 12013756563)) (lf 1053955576127045770) (lf 7986896951) (lf 927820693310210064)) (node (node (lf 990878240020267148) (lf 9298167936022699835476) (lf 990878240020267148) (lf 990878240020267148)) (lf 135804116164807) (lf 1007735) (lf 837769590141796376)) (node (node (lf 15906201741) (lf 8707854071681992327180) (lf 15906201741) (lf 15906201741)) (lf 13060808272824844976194) (lf 3227943) (lf 7822257242551085383708)))) (node (node (node (node (lf 1204357) (lf 9150548916650155622428) (lf 1204357) (lf 1204357)) (node (lf 1378164162030886930) (lf 1359910) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 7852630117) (lf 3293509)) (node (node (lf 13624369291) (lf 1008926169741606952) (lf 13624369291) (lf 13624369291)) (node (lf 140750441873568) (lf 129757136912476) (lf 140750441873568) (lf 140750441873568)) (lf 16040911055) (lf 105564055535640)) (node (node (lf 12282159251) (lf 9150548933142830039098) (lf 12282159251) (lf 12282159251)) (lf 13893165199) (lf 136905775554745) (lf 7822203192758487072784)) (node (node (lf 4362346521) (lf 134149546344456) (lf 4362346521) (lf 4362346521)) (lf 1810525) (lf 1056833) (lf 1135012667535654936))) (node (node (node (lf 4630618117) (lf 837769590141796392) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 127556503011396) (lf 1499191) (lf 1499191)) (lf 16577798375) (lf 3359067)) (node (node (lf 9731956871) (lf 95662612480046) (lf 9731956871) (lf 9731956871)) (lf 97926681115943859833552900) (lf 16577880275) (lf 10939334696)) (node (node (lf 6107389979) (lf 7822347334334842257472) (lf 6107389979) (lf 6107389979)) (lf 8929188018558074372242) (lf 16980599019) (lf 819740897712504856)) (node (node (lf 19596607492) (lf 127552476479496) (lf 19596607492) (lf 19596607492)) (lf 68725718556749) (lf 3244301) (lf 1117015860944044056))) (node (node (node (lf 13355786375) (lf 1135009369000722472) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558569) (lf 127558113624156) (lf 35737953558569) (lf 35737953558569)) (lf 136355080093924) (lf 3211625)) (node (node (lf 9731940489) (lf 9150422830154240180278) (lf 9731940489) (lf 9731940489)) (lf 57729259987013) (lf 139104933028069) (lf 116559171977288)) (node (node (lf 85837127537679366701088780) (lf 1117009263874179144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 134704470319301) (lf 141304224719069) (lf 116553870016536)) (node (node (lf 3825541129) (lf 7453367388276404027404) (lf 3825541129) (lf 3825541129)) (lf 1135030266232520860) (lf 3490077) (lf 7084333436405832597532))) (node (node (node (lf 79791760605869319544422404) (lf 138546787188776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11585104749883086422042) (lf 127556503011396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15772246187) (lf 3506553)) (node (node (lf 46731190542357) (lf 9298276005921082507318) (lf 46731190542357) (lf 46731190542357)) (lf 42336231399437) (lf 16712130775) (lf 1008885487810838544)) (node (node (lf 221199) (lf 76974940848136) (lf 221199) (lf 221199)) (lf 135254360244374) (lf 2105595) (lf 954863182198259736)) (node (node (lf 15839084684) (lf 120956211920916) (lf 15839084684) (lf 15839084684)) (lf 1876163) (lf 3359023) (lf 8265006121918684200988)))) (node (node (node (node (lf 1204359) (lf 9298167905236374257692) (lf 1204359) (lf 1204359)) (node (lf 12550824083) (lf 1392682) (lf 12550824083) (lf 12550824083)) (lf 827461) (lf 3293515)) (node (node (lf 9887797105876965343236) (lf 1135030259721961512) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 581699) (lf 134156257230956) (lf 581699) (lf 581699)) (lf 1657395038999380072) (lf 116559171977240)) (node (node (lf 14429905047) (lf 954868679756546112) (lf 14429905047) (lf 14429905047)) (lf 1687696) (lf 141303956185273) (lf 864770298124697616)) (node (node (lf 6510092321) (lf 101164197019656) (lf 6510092321) (lf 6510092321)) (lf 51133398294605) (lf 17249050817) (lf 136347495497752))) (node (node (node (lf 10000343173) (lf 927841584031383592) (lf 10000343173) (lf 10000343173)) (node (lf 11437512781245968597014) (lf 1622086) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16040911015) (lf 3539291)) (node (node (lf 13892706443) (lf 1135002771931070510) (lf 13892706443) (lf 13892706443)) (lf 1026937276495052932) (lf 16309182643) (lf 136352529055784)) (node (node (lf 14698127515) (lf 9298113881832055013440) (lf 14698127515) (lf 14698127515)) (lf 51132995625029) (lf 16846250171) (lf 85767007469592)) (node (node (lf 100617059360903) (lf 8707854069482969071624) (lf 100617059360903) (lf 100617059360903)) (lf 123709890978005) (lf 3457297) (lf 819740897712603164))) (node (node (node (lf 13355901063) (lf 954868679756480552) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136297) (lf 7305793459875714990136) (lf 66524279136297) (lf 66524279136297)) (lf 16644907236) (lf 3285391)) (node (node (lf 5570207763) (lf 7822284278442500816950) (lf 5570207763) (lf 5570207763)) (lf 1477237857281687560) (lf 16712114389) (lf 1117015863829921888)) (node (node (lf 88521223348365) (lf 1135043453861691464) (lf 88521223348365) (lf 88521223348365)) (lf 134704470204565) (lf 1153060609606975724) (lf 138546786926616)) (node (node (lf 1400875) (lf 111060070252556) (lf 1400875) (lf 1400875)) (lf 193522637217884) (lf 3490079) (lf 9297942725255005323292))) (node (node (node (lf 9664798854) (lf 123151745384488) (lf 9664798854) (lf 9664798854)) (node (lf 102816283967642) (lf 8707854102468317904964) (lf 102816283967642) (lf 102816283967642)) (lf 8389501005) (lf 3391869)) (node (node (lf 117108525670547) (lf 9150449853951027707962) (lf 117108525670547) (lf 117108525670547)) (lf 59929625468997) (lf 16577781975) (lf 7084252365015470014480)) (node (node (lf 1319063) (lf 81372987424776) (lf 1319063) (lf 1319063)) (lf 12765696388745191309338) (lf 2056431) (lf 864793387331960856)) (node (node (lf 25841409253391) (lf 7453367392674450538516) (lf 25841409253391) (lf 25841409253391)) (lf 1892547) (lf 3506487) (lf 954848888547246108)))) (node (node (node (node (lf 1335435) (lf 95662343831592) (lf 1335435) (lf 1335435)) (node (lf 16443187379) (lf 108863999754296) (lf 16443187379) (lf 16443187379)) (lf 16443613413) (lf 3359055)) (node (node (lf 10537279629) (lf 7822239238048180518958) (lf 10537279629) (lf 10537279629)) (lf 1630403) (lf 202318730346600) (lf 89620666974236)) (node (node (lf 10330320810210796666888) (lf 1135012667535720512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1728595) (lf 1121531563521933496) (lf 9150449830861283524624)) (node (node (lf 12953329809) (lf 107761266884616) (lf 12953329809) (lf 12953329809)) (lf 51133398229021) (lf 1157563659344150720) (lf 123151745384472))) (node (node (node (lf 13221666949) (lf 1116992771199516712) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 127556905664586) (lf 101717107859607) (lf 101717107859607)) (lf 9076870068535266164902) (lf 3440993)) (node (node (lf 1187857) (lf 8265096203806836424750) (lf 1187857) (lf 1187857)) (lf 56630687883271) (lf 13724936103172250681428) (lf 1116988376039227438)) (node (node (lf 14698373275) (lf 9298167925027583557696) (lf 14698373275) (lf 14698373275)) (lf 46734814781461) (lf 68727329366109) (lf 1134992876326060056)) (node (node (lf 1035923583015338118) (lf 7453151215494289850380) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 121510733455517) (lf 3293461) (lf 85767007567900))) (node (node (node (lf 13745036271621) (lf 1135012667535654952) (lf 13745036271621) (lf 13745036271621)) (node (lf 66524816023577) (lf 8560181064089500958776) (lf 66524816023577) (lf 66524816023577)) (lf 16040960235) (lf 3482023)) (node (node (lf 12013707411) (lf 100060658991158) (lf 12013707411) (lf 12013707411)) (lf 50032947060747) (lf 8121147507) (lf 819734300642705424)) (node (node (lf 720662262378037388) (lf 1135026961187029068) (lf 720662262378037388) (lf 720662262378037388)) (lf 1098999269653250196) (lf 1153060609204256988) (lf 95662612267032)) (node (node (lf 15772016811) (lf 120955675049996) (lf 15772016811) (lf 15772016811)) (lf 17248821469) (lf 3227941) (lf 9150404801462079504412))) (node (node (node (lf 5033517067) (lf 1117005965339246632) (lf 5033517067) (lf 5033517067)) (node (lf 4362559517) (lf 8560280150977884684358) (lf 4362559517) (lf 4362559517)) (lf 138554371817700) (lf 3359103)) (node (node (lf 14295474325) (lf 1135009369000837178) (lf 14295474325) (lf 14295474325)) (lf 12249124504285601153036) (lf 2039929) (lf 79169937801232)) (node (node (lf 1237135) (lf 8560054936911655288840) (lf 1237135) (lf 1237135)) (lf 138003542139083) (lf 8658067577) (lf 1116994970222805016)) (node (node (lf 96218744414351) (lf 8707773011286746021908) (lf 96218744414351) (lf 96218744414351)) (lf 1925283) (lf 3375425) (lf 927827290380402716))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 1134992876326453276) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 130853629116558) (lf 134150351650836) (lf 130853629116558) (lf 130853629116558)) (lf 7315726437) (lf 3547567)) (node (node (lf 11476787339) (lf 1135023662652096552) (lf 11476787339) (lf 11476787339)) (node (lf 1441222253865271328) (lf 129756465823826) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 7449731119) (lf 1116982327450206224)) (node (node (lf 5838675991) (lf 1116994970222952506) (lf 5838675991) (lf 5838675991)) (lf 16040714443) (lf 13872528070710259417144) (lf 1134986279256391696)) (node (node (lf 4362346525) (lf 120955406614536) (lf 4362346525) (lf 4362346525)) (lf 1126020867820241050) (lf 8658034785) (lf 981890277923356696))) (node (node (node (lf 73733) (lf 1008901980485435432) (lf 73733) (lf 73733)) (node (lf 134152768077972) (lf 111063828348996) (lf 134152768077972) (lf 134152768077972)) (lf 7047274567) (lf 3162451)) (node (node (lf 5301739535) (lf 7822284274044454305838) (lf 5301739535) (lf 5301739535)) (lf 46734412128261) (lf 16577896691) (lf 105564055535656)) (node (node (lf 1269787) (lf 1008911876090331200) (lf 1269787) (lf 1269787)) (lf 133605092925651) (lf 8389615675) (lf 9298275985030361579536)) (node (node (lf 1466531) (lf 115457848393736) (lf 1466531) (lf 1466531)) (lf 68725987057741) (lf 3318163) (lf 1008922871206674456))) (node (node (node (lf 9597689991) (lf 954865381221548072) (lf 9597689991) (lf 9597689991)) (node (lf 1107986675685179542) (lf 1900648) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 66527500509225) (lf 3162467)) (node (node (lf 1224996691971768328) (lf 7084387493895012302902) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 963883583311200390) (lf 16712114419) (lf 10939367496)) (node (node (lf 51129237020685) (lf 123151745384520) (lf 51129237020685) (lf 51129237020685)) (lf 64327135043605) (lf 139105067245789) (lf 4832165912)) (node (node (lf 7046766631) (lf 1146892) (lf 7046766631) (lf 7046766631)) (lf 139103053717661) (lf 3522841) (lf 1008892084880736284))) (node (node (node (lf 40134926082057) (lf 119852807815208) (lf 40134926082057) (lf 40134926082057)) (node (lf 136352328261814) (lf 111063828348996) (lf 136352328261814) (lf 136352328261814)) (lf 16040943787) (lf 3375481)) (node (node (lf 14161240211) (lf 1135007169977614390) (lf 14161240211) (lf 14161240211)) (lf 1053962173196812426) (lf 7986667575) (lf 954842291477086224)) (node (node (lf 990879889489035404) (lf 9298276023513268551766) (lf 990879889489035404) (lf 990879889489035404)) (lf 118211661586583) (lf 1007727) (lf 864791188308672536)) (node (node (lf 1392780) (lf 107762072190996) (lf 1392780) (lf 1392780)) (lf 1892581) (lf 3424553) (lf 864776895194464284)))) (node (node (node (node (lf 1335429) (lf 8265123215508996046876) (lf 1335429) (lf 1335429)) (node (lf 12550856883) (lf 134151559610406) (lf 12550856883) (lf 12550856883)) (lf 7315693637) (lf 3342661)) (node (node (lf 13624500363) (lf 1117012562409111592) (lf 13624500363) (lf 13624500363)) (node (lf 17181450400) (lf 134155183489116) (lf 17181450400) (lf 17181450400)) (lf 16040911023) (lf 107215269134360)) (node (node (lf 14429642899) (lf 9150593969139103825978) (lf 14429642899) (lf 14429642899)) (lf 1071970524325265550) (lf 136905775456441) (lf 9297942718657935556624)) (node (node (lf 6509830169) (lf 8560090965708674318344) (lf 6509830169) (lf 6509830169)) (lf 53332555817037) (lf 8657838145) (lf 5100863512))) (node (node (node (lf 172037) (lf 864791188308672552) (lf 172037) (lf 172037)) (node (lf 11437233557518980268054) (lf 129755526299716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15638257863) (lf 3391835)) (node (node (lf 11745239183) (lf 954858784151896110) (lf 11745239183) (lf 11745239183)) (lf 125358554259650) (lf 16577880243) (lf 13086818344)) (node (node (lf 10537361555) (lf 7896161332227578953792) (lf 10537361555) (lf 10537361555)) (lf 8929206032956583854226) (lf 16980599003) (lf 837755296490422296)) (node (node (lf 1368103) (lf 129751499767816) (lf 1368103) (lf 1368103)) (lf 51132995575837) (lf 3293453) (lf 1135030259721961496))) (node (node (node (lf 11208351879) (lf 105557948629032) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558553) (lf 129757136912476) (lf 35737953558553) (lf 35737953558553)) (lf 15638249700) (lf 3309929)) (node (node (lf 10805715085) (lf 9297996782744185028662) (lf 10805715085) (lf 10805715085)) (lf 40136939708425) (lf 139104933028053) (lf 119859854393416)) (node (node (lf 86322065875085) (lf 1135023662652096584) (lf 86322065875085) (lf 86322065875085)) (lf 117112149942421) (lf 141304224653533) (lf 119852807553048)) (node (node (lf 7046897705) (lf 107761535320076) (lf 7046897705) (lf 7046897705)) (lf 1135028616763703452) (lf 3359007) (lf 783712101901647900))) (node (node (node (lf 79174032212100) (lf 113254932774952) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816351084699) (lf 129755526299716) (lf 102816351084699) (lf 102816351084699)) (lf 9224444023324234301610) (lf 3539321)) (node (node (lf 10182981044251920580612) (lf 864793387868880954) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 59929625469003) (lf 16712130743) (lf 1116971880478343184)) (node (node (lf 188431) (lf 7453115184498247565320) (lf 188431) (lf 188431)) (lf 1108003719927611542) (lf 2105591) (lf 1008906378532012056)) (node (node (lf 15839084684) (lf 127553281785876) (lf 15839084684) (lf 15839084684)) (lf 1876131) (lf 3162419) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335431) (lf 9298275991627431346204) (lf 1335431) (lf 1335431)) (node (lf 16308986035) (lf 107764085456946) (lf 16308986035) (lf 16308986035)) (lf 15906709733) (lf 3391821)) (node (node (lf 9731940491) (lf 1135043453861691432) (lf 9731940491) (lf 9731940491)) (node (lf 614467) (lf 8707908158857985982556) (lf 614467) (lf 614467)) (lf 1657395038999380072) (lf 116561319460888)) (node (node (lf 963870385950048390) (lf 981890277923422272) (lf 963870385950048390) (lf 963870385950048390)) (lf 15034073232) (lf 1153058410315284712) (lf 864770298393133072)) (node (node (lf 10805813393) (lf 8560117987306438590472) (lf 10805813393) (lf 10805813393)) (lf 68725718605909) (lf 17249018081) (lf 138546787188760))) (node (node (node (lf 13221568645) (lf 954863182198259752) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 120959567364166) (lf 101717107957927) (lf 101717107957927)) (lf 16577781959) (lf 3318163)) (node (node (lf 11745222791) (lf 954858784151928878) (lf 11745222791) (lf 11745222791)) (lf 1026937276495052932) (lf 2007157) (lf 837765199141748782)) (node (node (lf 12550627475) (lf 8265123235300205346880) (lf 12550627475) (lf 12550627475)) (lf 64327672045651) (lf 16846119099) (lf 954848888546885656)) (node (node (lf 127005875364007) (lf 8707908112678497615880) (lf 127005875364007) (lf 127005875364007)) (lf 139103322218715) (lf 3490065) (lf 837755296490520604))) (node (node (node (lf 13356032135) (lf 981890277923356712) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136281) (lf 107764488110136) (lf 66524279136281) (lf 66524279136281)) (lf 7315742795) (lf 3375473)) (node (node (lf 5570453523) (lf 8265006136212335362102) (lf 5570453523) (lf 5570453523)) (lf 1477237857281671176) (lf 16980549861) (lf 702640708586242064)) (node (node (lf 121506840682645) (lf 1008922871206674508) (lf 121506840682645) (lf 121506840682645)) (lf 1098999269653364932) (lf 1153060609606975708) (lf 819750793317302296)) (node (node (lf 1342130966965346314) (lf 8117477196528920117260) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1585337444088905760) (lf 3522847) (lf 7084369465202851627036))) (node (node (node (lf 9664798852) (lf 136347495530536) (lf 9664798852) (lf 9664798852)) (node (lf 137451504287914) (lf 9003074065242245660740) (lf 137451504287914) (lf 137451504287914)) (lf 13429788191944845590604) (lf 3416479)) (node (node (lf 14295408787) (lf 102259682246714) (lf 14295408787) (lf 14295408787)) (lf 51132458639373) (lf 16577781943) (lf 702640711807500304)) (node (node (lf 1319055) (lf 8559955857719852957704) (lf 1319055) (lf 1319055)) (lf 121510733439179) (lf 2023663) (lf 102259682131992)) (node (node (lf 1360147563759878182) (lf 107762072190996) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1892515) (lf 3522871) (lf 1008892084880998428)))) (node (node (node (node (lf 1335443) (lf 95662612267048) (lf 1335443) (lf 1335443)) (node (lf 16443138197) (lf 111063023042616) (lf 16443138197) (lf 16443138197)) (lf 15906676933) (lf 3408207)) (node (node (lf 10537246853) (lf 9297978763947629002798) (lf 10537246853) (lf 10537246853)) (lf 1663171) (lf 202318730330216) (lf 783715955829489692)) (node (node (lf 10330428900450345598996) (lf 927847081589702720) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 50033618231379) (lf 1153058410315186360) (lf 9298023783451228373008)) (node (node (lf 15100813457) (lf 8707745983091911983112) (lf 15100813457) (lf 15100813457)) (lf 68725718605853) (lf 3162371) (lf 136347495530520))) (node (node (node (lf 882786900221427845) (lf 1135007169977434152) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 135802102669479) (lf 129755928952906) (lf 135802102669479) (lf 135802102669479)) (lf 1908841) (lf 3473761)) (node (node (lf 10035172900632860393480) (lf 9150539919346505515054) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 98531217821732469624815622) (lf 13724918087124272316500) (lf 1135002774548742190)) (node (node (lf 8043618171440365453450) (lf 9298276011418640646208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 64327135158293) (lf 8389566573) (lf 95660598951960)) (node (node (lf 1035927981061849222) (lf 81373255860236) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 139103053766813) (lf 3375385) (lf 927827290380107804))) (node (node (node (lf 40133852209157) (lf 5100863528) (lf 40133852209157) (lf 40133852209157)) (node (lf 66524279021593) (lf 120958627840056) (lf 66524279021593) (lf 66524279021593)) (lf 16846266603) (lf 3506545)) (node (node (lf 14161191059) (lf 954863182198407222) (lf 14161191059) (lf 14161191059)) (lf 99740291179273090748661770) (lf 8121147495) (lf 837748699420622864)) (node (node (lf 8117288054694580748428) (lf 1117015860944044108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1761367) (lf 1056891) (lf 954858784151683096)) (node (node (lf 12550758539) (lf 127552744914956) (lf 12550758539) (lf 12550758539)) (lf 15101304993) (lf 3260709) (lf 9297978754052024352796))) (node (node (node (lf 9597722763) (lf 1135020364117164072) (lf 9597722763) (lf 9597722763)) (node (lf 8389140539) (lf 127556905664586) (lf 8389140539) (lf 8389140539)) (lf 1957999) (lf 3383707)) (node (node (lf 14295408773) (lf 954865381221695546) (lf 14295408773) (lf 14295408773)) (lf 12249124504285601103884) (lf 66528306077753) (lf 954842291477217296)) (node (node (lf 87971266216078) (lf 101164197019656) (lf 87971266216078) (lf 87971266216078)) (lf 121510733373595) (lf 1056893) (lf 1135009369000722456)) (node (node (lf 131403384971431) (lf 115458653700116) (lf 131403384971431) (lf 131403384971431)) (lf 1990819) (lf 3440961) (lf 954848888547278876))))) (node (node (node (node (node (lf 1106053) (lf 8265096193911231774748) (lf 1106053) (lf 1106053)) (node (lf 1071952929991475342) (lf 101166210285606) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7047258181) (lf 3195205)) (node (node (lf 13624270987) (lf 1008923970718318632) (lf 13624270987) (lf 13624270987)) (node (lf 12953518240) (lf 134154512400466) (lf 12953518240) (lf 12953518240)) (lf 16040943823) (lf 13086556184)) (node (node (lf 3691175955) (lf 1135009369000869946) (lf 3691175955) (lf 3691175955)) (lf 13893197967) (lf 13872528070710125199416) (lf 783705504831881232)) (node (node (lf 6509830173) (lf 127552476479496) (lf 6509830173) (lf 6509830173)) (lf 1126020867820175514) (lf 8658034753) (lf 1008911876090232856))) (node (node (node (lf 4630585349) (lf 1116988373152940072) (lf 4630585349) (lf 4630585349)) (node (lf 16376021140) (lf 1605700) (lf 16376021140) (lf 16376021140)) (lf 7047274535) (lf 3342675)) (node (node (lf 5301985295) (lf 9150449847353957941294) (lf 5301985295) (lf 5301985295)) (lf 97926681079912863791333380) (lf 16846332147) (lf 105557613084712)) (node (node (lf 3959660571) (lf 1116998268757835840) (lf 3959660571) (lf 3959660571)) (lf 8929206034056162730178) (lf 8255135803) (lf 85764591550488)) (node (node (lf 160535408869380) (lf 8707809033486695284744) (lf 160535408869380) (lf 160535408869380)) (lf 53332555702301) (lf 3211529) (lf 1117009263874179096))) (node (node (node (lf 10134560903) (lf 1008908577555300392) (lf 10134560903) (lf 10134560903)) (node (lf 1107986125593821334) (lf 1933420) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 108807751456828358694338600) (lf 3228003)) (node (node (lf 9731956877) (lf 837769591349788726) (lf 9731956877) (lf 9731956877)) (lf 1035941177349128326) (lf 139104664576213) (lf 13086851144)) (node (node (lf 6241361941) (lf 136347495530568) (lf 6241361941) (lf 6241361941)) (lf 121510330785989) (lf 139105067180253) (lf 5100601368)) (node (node (lf 57728185999399) (lf 120955675049996) (lf 57728185999399) (lf 57728185999399)) (lf 1135030266232520916) (lf 3391773) (lf 1116978477548240924))) (node (node (node (lf 79790579942186610048679940) (lf 123151745351720) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 115461874925636) (lf 1531963) (lf 1531963)) (lf 16846250187) (lf 3424633)) (node (node (lf 14161436819) (lf 9150539923744552026166) (lf 14161436819) (lf 14161436819)) (lf 51132458688581) (lf 16712130803) (lf 963849490866044944)) (node (node (lf 270359) (lf 9298167939321234718810) (lf 270359) (lf 270359)) (lf 135254360342726) (lf 974959) (lf 100060390408216)) (node (node (lf 1933482) (lf 108861583835156) (lf 1933482) (lf 1933482)) (lf 1925349) (lf 3244331) (lf 864776895462899740)))) (node (node (node (node (lf 1597573) (lf 9298140883638609985564) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 101166210285606) (lf 12282388627) (lf 12282388627)) (lf 893029) (lf 3162439)) (node (node (lf 1155085) (lf 1135026961187029032) (lf 1155085) (lf 1155085)) (node (lf 140750441873568) (lf 129757942218856) (lf 140750441873568) (lf 140750441873568)) (lf 16040714415) (lf 10939367448)) (node (node (lf 12282159239) (lf 105558217130048) (lf 12282159239) (lf 12282159239)) (lf 15101190289) (lf 141303956283625) (lf 7084369458605781860368)) (node (node (lf 4362346513) (lf 7231952413996934955016) (lf 4362346513) (lf 4362346513)) (lf 68725987057755) (lf 17249050873) (lf 116553870278680))) (node (node (node (lf 565253) (lf 100060390408232) (lf 565253) (lf 565253)) (node (lf 11437512781245968695334) (lf 134153572876356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 15638257831) (lf 3473755)) (node (node (lf 13892722831) (lf 1008901980485648430) (lf 13892722831) (lf 13892722831)) (lf 116561454579844) (lf 16846315731) (lf 123158389325864)) (node (node (lf 10537361547) (lf 8265096213702441074752) (lf 10537361547) (lf 10537361547)) (lf 8929206034056095482002) (lf 16980598971) (lf 864776894657298456)) (node (node (lf 30239724216359) (lf 134149546344456) (lf 30239724216359) (lf 30239724216359)) (lf 68725718556701) (lf 3375377) (lf 1135043453861691416))) (node (node (node (lf 13355835527) (lf 105558217064488) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 129757942218856) (lf 66524816023607) (lf 66524816023607)) (lf 136355080093924) (lf 3178861)) (node (node (lf 10805715081) (lf 864791188845625398) (lf 10805715081) (lf 10805715081)) (lf 57729259986953) (lf 16980582645) (lf 136350381572168)) (node (node (lf 121506572230805) (lf 1117015860944044104) (lf 121506572230805) (lf 121506572230805)) (lf 134705007206597) (lf 139104664527069) (lf 123151745089560)) (node (node (lf 7046766601) (lf 8117450174931155845132) (lf 7046766601) (lf 7046766601)) (lf 1135030266232471708) (lf 3440927) (lf 783712102170083356))) (node (node (node (lf 79174032212100) (lf 116553870311464) (lf 79174032212100) (lf 79174032212100)) (node (lf 138001260109995) (lf 134153572876356) (lf 138001260109995) (lf 138001260109995)) (lf 1941613) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 864793388137316410) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 51132458688525) (lf 16577880279) (lf 1134986279256260624)) (node (node (lf 1288047087359016974) (lf 81372987424776) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 1794139) (lf 2105583) (lf 1116992771199516696)) (node (node (lf 1933452) (lf 134150351650836) (lf 1933452) (lf 1933452)) (lf 1925351) (lf 3359031) (lf 9298023790048298139676)))) (node (node (node (node (lf 1597575) (lf 819750793317302312) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 1458226) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443580645) (lf 3457357)) (node (node (lf 10537246859) (lf 7084369475098456277038) (lf 10537246859) (lf 10537246859)) (lf 680003) (lf 202317522370664) (lf 123156241842200)) (node (node (lf 31337759285257) (lf 1008911876090298432) (lf 31337759285257) (lf 31337759285257)) (lf 15034073232) (lf 9445854497302812360888) (lf 7822284257551779889168)) (node (node (lf 12953329821) (lf 8707691939896383438856) (lf 12953329821) (lf 12953329821)) (lf 51133398294557) (lf 17249018049) (lf 113254932774936))) (node (node (node (lf 10000375941) (lf 981884780365135912) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 1654858) (lf 101717107957911) (lf 101717107957911)) (lf 16577781927) (lf 3375457)) (node (node (lf 13892706439) (lf 1008901980485681198) (lf 13892706439) (lf 13892706439)) (lf 1630279) (lf 66528306159701) (lf 864786796906020910)) (node (node (lf 14698111123) (lf 9298140903429819285568) (lf 14698111123) (lf 14698111123)) (lf 51132995624981) (lf 9298289549712696230074) (lf 1008892084880637976)) (node (node (lf 819750800901554310) (lf 9003074032256896827400) (lf 819750800901554310) (lf 819750800901554310)) (lf 123709890977949) (lf 3522833) (lf 864776894657396764))) (node (node (node (lf 7305658333200028598407) (lf 1008911876090232872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953443865) (lf 8560172056890246201400) (lf 35737953443865) (lf 35737953443865)) (lf 7315742763) (lf 3441009)) (node (node (lf 10134659219) (lf 9150449851752004452406) (lf 10134659219) (lf 10134659219)) (lf 1663051) (lf 16980549845) (lf 79167521751056)) (node (node (lf 121506840682637) (lf 1135023662652096588) (lf 121506840682637) (lf 121506840682637)) (lf 1098999269653364884) (lf 1153060609606910172) (lf 864786790262095896)) (node (node (lf 12550791339) (lf 8707773006888699510796) (lf 12550791339) (lf 12550791339)) (lf 1585337444088905760) (lf 3178789) (lf 819740899189112860))) (node (node (node (lf 2885787659) (lf 138546787221544) (lf 2885787659) (lf 2885787659)) (node (lf 137451504287898) (lf 127556637229126) (lf 137451504287898) (lf 137451504287898)) (lf 16980484331) (lf 3473789)) (node (node (lf 10537312389) (lf 954865381221662778) (lf 10537312389) (lf 10537312389)) (lf 59928551661581) (lf 16577650871) (lf 864770297587630096)) (node (node (lf 1269911) (lf 91268592222216) (lf 1269911) (lf 1269911)) (lf 138003542139091) (lf 140754267586798) (lf 954865381221548056)) (node (node (lf 1360147563759878158) (lf 8707745989688981749780) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1990891) (lf 3359035) (lf 1116978477548503068)))) (node (node (node (node (lf 7158066364012550996100) (lf 927837185984806952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443187349) (lf 1507384) (lf 16443187349) (lf 16443187349)) (lf 16443547845) (lf 3457359)) (node (node (lf 702640716170477700) (lf 7084387489496965791790) (lf 702640716170477700) (lf 702640716170477700)) (lf 1728707) (lf 7852679251) (lf 85767007789084)) (node (node (lf 10330428896601853558792) (lf 954868679756578880) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102158438002440724053245970) (lf 1153058410180968632) (lf 79169938063376)) (node (node (lf 15101075617) (lf 108860778528776) (lf 15101075617) (lf 15101075617)) (lf 53332555767885) (lf 3187075) (lf 138546787221528))) (node (node (node (lf 1105927) (lf 864793387331960872) (lf 1105927) (lf 1105927)) (node (lf 828762948696850582) (lf 1720402) (lf 828762948696850582) (lf 828762948696850582)) (lf 8121032777) (lf 3490145)) (node (node (lf 1224988445433233416) (lf 9298113871936450363438) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 127008023109831) (lf 13724936101522781798484) (lf 105558217089088)) (node (node (lf 1286173) (lf 113254932774984) (lf 1286173) (lf 1286173)) (lf 64327672045637) (lf 8389501021) (lf 100059182333976)) (node (node (lf 8486322024707295297670) (lf 8707529812508821061644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139103322218709) (lf 3408153) (lf 954848888546983964))) (node (node (node (lf 22541666230281) (lf 113254932742184) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953526455) (lf 127555697705016) (lf 12953526455) (lf 12953526455)) (lf 15906726091) (lf 3539313)) (node (node (lf 12013723795) (lf 1008906378532159542) (lf 12013723795) (lf 12013723795)) (lf 1053962173398212802) (lf 8121147479) (lf 864770297587499024)) (node (node (lf 990879889489084564) (lf 1135030259721961548) (lf 990879889489084564) (lf 990879889489084564)) (lf 1540295949585891350) (lf 1056887) (lf 1116988373152940056)) (node (node (lf 15772115115) (lf 129751768203276) (lf 15772115115) (lf 15772115115)) (lf 140752589652128) (lf 3309861) (lf 837755297430192156))) (node (node (node (lf 10403029131) (lf 981901273039798312) (lf 10403029131) (lf 10403029131)) (node (lf 8389091357) (lf 129755928952906) (lf 8389091357) (lf 8389091357)) (lf 909415) (lf 89619861536784)) (node (node (lf 954848892909928580) (lf 963872580610654266) (lf 954848892909928580) (lf 954848892909928580)) (lf 1504262753983479822) (lf 113643749955258445950943288) (lf 981863889644093456)) (node (node (lf 1318945) (lf 107761266884616) (lf 1318945) (lf 1318945)) (lf 138003542139035) (lf 8658067553) (lf 105557948629016)) (node (node (lf 96218677297294) (lf 120956211920916) (lf 96218677297294) (lf 96218677297294)) (lf 1597603) (lf 3473729) (lf 981870486714155036))))) (node (node (node (node (node (lf 1138821) (lf 9298113862040845713436) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 107763280150566) (lf 1466419) (lf 1466419)) (lf 860261) (lf 3227973)) (node (node (lf 11476885643) (lf 1135024762163740712) (lf 11476885643) (lf 11476885643)) (node (lf 17181450424) (lf 127558113624156) (lf 17181450424) (lf 17181450424)) (lf 16040943791) (lf 95668450738200)) (node (node (lf 5838921751) (lf 9298113878533520130106) (lf 5838921751) (lf 5838921751)) (lf 16040714439) (lf 136905775554793) (lf 783705505100316688)) (node (node (lf 2214797329) (lf 129751499767816) (lf 2214797329) (lf 2214797329)) (lf 1126020317460381850) (lf 1056865) (lf 1116998268757737496))) (node (node (node (lf 106501) (lf 1135002771930857512) (lf 106501) (lf 106501)) (node (lf 16376070292) (lf 120959433146436) (lf 16376070292) (lf 16376070292)) (lf 16040927463) (lf 3424599)) (node (node (lf 9731956875) (lf 9298023799943902789678) (lf 9731956875) (lf 9731956875)) (lf 97926681115941660810297348) (lf 16443662547) (lf 107215269134376)) (node (node (lf 6107144219) (lf 1135012667535753280) (lf 6107144219) (lf 6107144219)) (lf 8043744303020015894674) (lf 16980599027) (lf 783712100156669976)) (node (node (lf 160535408869380) (lf 120955406614536) (lf 160535408869380) (lf 160535408869380)) (lf 68725987057693) (lf 3293449) (lf 1135023662652096536))) (node (node (node (lf 11208302727) (lf 1116994970222805032) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 1998964) (lf 1515577) (lf 1515577)) (lf 136355080093924) (lf 3342691)) (node (node (lf 9731956873) (lf 8264979114614571089974) (lf 9731956873) (lf 9731956873)) (lf 1035945575395639430) (lf 16980549875) (lf 113262784528456)) (node (node (lf 6241361933) (lf 138546787221576) (lf 6241361933) (lf 6241361933)) (lf 121510330785941) (lf 141304224719085) (lf 113254932480024)) (node (node (lf 57727112241161) (lf 101164465455116) (lf 57727112241161) (lf 57727112241161)) (lf 1008927827197329564) (lf 3473693) (lf 1134992876326158364))) (node (node (node (lf 79791760605864921497911300) (lf 136347495497768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959840811) (lf 120959433146436) (lf 3959840811) (lf 3959840811)) (lf 16846250155) (lf 3449251)) (node (node (lf 1220629) (lf 9298167919530025418806) (lf 1220629) (lf 1220629)) (lf 59928551710789) (lf 16712130791) (lf 981863889643962384)) (node (node (lf 270351) (lf 9298276029010826690656) (lf 270351) (lf 270351)) (lf 135254360342678) (lf 1720445434587955310) (lf 100060658843672)) (node (node (lf 15839084684) (lf 1212436) (lf 15839084684) (lf 15839084684)) (lf 1990885) (lf 3309867) (lf 7822284264148849655836)))) (node (node (node (node (lf 1138823) (lf 9150593952646429409308) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 120957419880486) (lf 16308953267) (lf 16308953267)) (lf 958565) (lf 3424585)) (node (node (lf 42333143965709) (lf 1117015860944044072) (lf 42333143965709) (lf 42333143965709)) (node (lf 565315) (lf 134155988795496) (lf 565315) (lf 565315)) (lf 1076488969238724782) (lf 5100822552)) (node (node (lf 14429642887) (lf 927847081589669952) (lf 14429642887) (lf 14429642887)) (lf 1835214) (lf 136905641238713) (lf 9150404794865009737744)) (node (node (lf 6509830161) (lf 7305739390291907379208) (lf 6509830161) (lf 6509830161)) (lf 53332555816989) (lf 17249050849) (lf 123151745351704))) (node (node (node (lf 9463472261) (lf 100060658843688) (lf 9463472261) (lf 9463472261)) (node (lf 11437512781245968695318) (lf 115462009143366) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16040911047) (lf 3490139)) (node (node (lf 11745222795) (lf 1116988373153153070) (lf 11745222795) (lf 11745222795)) (lf 125357547602052) (lf 16846315699) (lf 136350381572136)) (node (node (lf 12550643867) (lf 9150539929242110165056) (lf 12550643867) (lf 12550643867)) (lf 1744981) (lf 16846315707) (lf 85766739034136)) (node (node (lf 10847144912192706764806) (lf 8560280116893024223240) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68725718491165) (lf 3408145) (lf 783712100156768284))) (node (node (node (lf 11208417415) (lf 927847081589604392) (lf 11208417415) (lf 11208417415)) (node (lf 31339772715033) (lf 120958225186866) (lf 31339772715033) (lf 31339772715033)) (lf 16644907238) (lf 3244397)) (node (node (lf 720655664502898824) (lf 864791189114060854) (lf 720655664502898824) (lf 720655664502898824)) (lf 57729259970569) (lf 16712114405) (lf 136352529055816)) (node (node (lf 121506572230797) (lf 1135030259721961544) (lf 121506572230797) (lf 121506572230797)) (lf 121510330671253) (lf 9445872513900345131228) (lf 136347495235608)) (node (node (lf 10920940896786378440712) (lf 8707745985290935238668) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1843297) (lf 3473695) (lf 7822203199355556839452))) (node (node (node (lf 9195012228) (lf 119852807847976) (lf 9195012228) (lf 9195012228)) (node (lf 138001260044443) (lf 8560280149878373056580) (lf 138001260044443) (lf 138001260044443)) (lf 7315742797) (lf 3219847)) (node (node (lf 10537312403) (lf 7822284280641524072506) (lf 10537312403) (lf 10537312403)) (lf 59928551710733) (lf 16577880247) (lf 702640709391581200)) (node (node (lf 1319067) (lf 7231790284410349322248) (lf 1319067) (lf 1319067)) (lf 12765696388745191374874) (lf 2056439) (lf 1135007169977434136)) (node (node (lf 1433647) (lf 101165002326036) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3424567) (lf 85767007830044)))) (node (node (node (node (lf 1204363) (lf 864786790262095912) (lf 1204363) (lf 1204363)) (node (lf 12416606357) (lf 107764488110136) (lf 12416606357) (lf 12416606357)) (lf 15638241477) (lf 3490125)) (node (node (lf 9731940485) (lf 819750794525327406) (lf 9731940485) (lf 9731940485)) (lf 1614019) (lf 202318730346604) (lf 136352529055768)) (node (node (lf 84626873552489231146975240) (lf 1116998268757803072) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1835152) (lf 1153058410315284664) (lf 8265006115321614434320)) (node (node (lf 15100813469) (lf 7453367386077380771848) (lf 15100813469) (lf 15100813469)) (lf 68725718605901) (lf 17248821441) (lf 116553870311448))) (node (node (node (lf 13221601413) (lf 1008906378532012072) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669491) (lf 120959835799626) (lf 135802102669491) (lf 135802102669491)) (lf 15503777959) (lf 3408225)) (node (node (lf 13892968591) (lf 1135002771931103278) (lf 13892968591) (lf 13892968591)) (lf 47834058006599) (lf 68727597867093) (lf 1008901984982138926)) (node (node (lf 12550627467) (lf 9150593972437638709312) (lf 12550627467) (lf 12550627467)) (lf 64327135158341) (lf 2072701) (lf 1116978477548142616)) (node (node (lf 1035927981531652258) (lf 7231790286609372577804) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 139103053766869) (lf 3277077) (lf 85766739132444))) (node (node (node (lf 1122313) (lf 1116998268757737512) (lf 1122313) (lf 1122313)) (node (lf 66524816023593) (lf 108863999754296) (lf 66524816023593) (lf 66524816023593)) (lf 7181262891) (lf 3457393)) (node (node (lf 10403094675) (lf 9298023804341949300790) (lf 10403094675) (lf 10403094675)) (lf 50033081294923) (lf 9298276040563618513108) (lf 783705503086870544)) (node (node (lf 121506572181645) (lf 1008926169741606988) (lf 121506572181645) (lf 121506572181645)) (lf 1098995421161226388) (lf 1139548161054703836) (lf 95662343831576)) (node (node (lf 11745452171) (lf 115458116829196) (lf 11745452171) (lf 11745452171)) (lf 193522637217824) (lf 3195173) (lf 8264961085922410414108))) (node (node (node (lf 5033271307) (lf 954876376337989672) (lf 5033271307) (lf 5033271307)) (node (lf 137451504222362) (lf 129755660517446) (lf 137451504222362) (lf 137451504222362)) (lf 16980484325) (lf 3506557)) (node (node (lf 117108525670533) (lf 1008908577555415098) (lf 117108525670533) (lf 117108525670533)) (lf 59929625468941) (lf 9150697582724241866934) (lf 79169669365776)) (node (node (lf 1269903) (lf 8117315064743311228936) (lf 1269903) (lf 1269903)) (lf 121510733439131) (lf 2105473) (lf 1008908577555300376)) (node (node (lf 1360147563759845390) (lf 111060607123476) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1925315) (lf 3350935) (lf 1134992876326420508)))) (node (node (node (node (lf 1089541) (lf 954858784151683112) (lf 1089541) (lf 1089541)) (node (lf 12349489300) (lf 127555697705016) (lf 12349489300) (lf 12349489300)) (lf 1099008067021611204) (lf 3490127)) (node (node (lf 1171471) (lf 7822257252446690033710) (lf 1171471) (lf 1171471)) (lf 1613893) (lf 7852679219) (lf 95668450738216)) (node (node (lf 10330428900450345598984) (lf 963875879145537600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 102158438020455122562727954) (lf 2056315) (lf 954842291477479440)) (node (node (lf 1368227) (lf 8117477194329896861704) (lf 1368227) (lf 1368227)) (lf 68725987057749) (lf 3219847) (lf 954876376337989656))) (node (node (node (lf 2617319431) (lf 102259413696552) (lf 2617319431) (lf 2617319431)) (node (lf 1107986675685277862) (lf 134154512400466) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8121032745) (lf 3514795)) (node (node (lf 1224996691971784716) (lf 9150593962542034059310) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 118211393151111) (lf 13724936103172250566740) (lf 1008911880586788928)) (node (node (lf 6241361947) (lf 116553870311496) (lf 6241361947) (lf 6241361947)) (lf 51132995510293) (lf 114852675792889672658419804) (lf 102258474024984)) (node (node (lf 3825541159) (lf 107761535320076) (lf 3825541159) (lf 3825541159)) (lf 123709890928797) (lf 3424537) (lf 963856087935942684))) (node (node (node (lf 40133852274697) (lf 116553870278696) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622839) (lf 129754720993336) (lf 16711622839) (lf 16711622839)) (lf 15906726059) (lf 3277173)) (node (node (lf 14161207443) (lf 1135007169977581622) (lf 14161207443) (lf 14161207443)) (lf 981897982089117834) (lf 8121147447) (lf 79169937670160)) (node (node (lf 990879889489084556) (lf 1135043453861691468) (lf 990879889489084556) (lf 990879889489084556)) (lf 1540295949585793046) (lf 1056879) (lf 1135002771930857496)) (node (node (lf 8633913991695749628042) (lf 134149814779916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942181) (lf 3326245) (lf 837755297698627612))) (node (node (node (lf 11476770955) (lf 1008922871206674472) (lf 11476770955) (lf 11476770955)) (node (lf 8389140509) (lf 120960372670546) (lf 8389140509) (lf 8389140509)) (lf 909391) (lf 783715955024183312)) (node (node (lf 1237015) (lf 981886979388571706) (lf 1237015) (lf 1237015)) (lf 1504262753983447054) (lf 13872528070710259515448) (lf 1008885487810969616)) (node (node (lf 2214830105) (lf 115457848393736) (lf 2214830105) (lf 2214830105)) (lf 120410684874907) (lf 8658067521) (lf 105558217064472)) (node (node (lf 130853629149350) (lf 127553281785876) (lf 130853629149350) (lf 130853629149350)) (lf 8929278100447367282850) (lf 3506497) (lf 1008892084881031196))))))
set_option maxRecDepth 524288 in
private def p19228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd40a5460588321812147c28f0c0d197e0c28ae68cb3008c56444e18b060f4a039c25300e5074e17784e080f301e40e946578d0a1a5a328c68b0ed904160cf81048c7f0a3c576463380562b02317c58d159d180e0c68aa085770a4415d42a5851e0a92154c28f05510c7614a831c8b9b180c2e646018c0618022f9c6030be5170e30185c28b6b180c2da416d8c7e05b22e4c63f0b91185e31f86168c3f18fc30f45f78c7e18ba2d9c63f0b65170631f85c08bbf17dc2ef45ab8c6616aa323c6590cad187632c861c8c4f199c313460f8cce183a321c6730ce118ae339862a8c2719cc30945678cf6159a2cdc67b0b3518a633d86288beb19ec2fa45ed8cf617b2311c6510cbd16a633085a887c319b41f040038cda000a2e9c66d0c45159e33c856687c3190c1f045d18c8e0f820b6c5d102d9173e2e7816c8b9b174c0b645cb8b9a05b22cdc5cb02d9000e2cd8002863f0a5418f4aff852e2bfa54fc191153d0ac614b82b093a7067c4e94a95852e2a524eac29d13a92c4e0c783d49623162c56b4adb85362b6a569c19715a52b8e0248ac495770a6c57142af852e0aba4f0c29715750ab614b82ac85670a5c15942ab852e0aaa16fc29b05bd0b7614d82dc864b0a7419241bb833e06ea0dbc19f036d06f60cf81bc865b0a741964327853a0c9a0dac19f03690b1e14c82c6842b068c10a41df8342077a162c29905890b0614c82c085870a6416142e185360b82171c29b05c50cae14e832a82a70a6c0a943fd87fa2782587c19515e92c3601b8610956f067c55b435180720d42585c11b161318e42dfc6670b7d178e33385e28bdf199c2f74b0783aa09c2582c05d12f52c0e0978158960306541454435886a10b428a4aff88360aca57ec1a30a5a149c10a4afb816602bc00e42a7851e0a9a566c3f1002a06e254fc58b07a52a761de83dc93d327a40a089c494e304dc54e48cd919a0cec19b89f2919b27ec1a18a648c1b23343068743049620b2306c2550c190eee29583bb0aa523363be88cd049e212a194c29d06512986209844c947f14b413942b180660ac219fca6913fe0cfc54347638c72199633386648e7b06141d083d28d171a2c3b18741049a1cf23b1c25904a620aa345c25b04a2095c3b146858d161a1412c86a68d17096c12b868a93db10b422448d590ae1f1413c8846865312c4194476d91aa1db2360ca2d13da0ce451f432981ca0ca234bc6b10d82095434b49e187e200540dd48d591aa0954125883891ab215c12788d48edb1db43a782490f0d275606d832a93a7011c0dd49cf886a10c42ba49cd83aa09ca4e4c29d01b60ca2481c52d04e9192e492880104f2240a144c5910511191614e83288c1b1d94124877c8b4f192c31985a68bd3067c21681b68bcf18342f445e5814207da2f0c52d04ed16e60ca82848b6307fc243c48b090e0ffa2d0c5a114d20b3453045a1859e0b2c53a445788ae16844e682e713c1168622b85a105ca273a2d0c2eb08af27544e982f113910b6e2b785690a35074e149845705b6074a270c2ed05d229c20e9c07903a5115631985b8835f10dc54f4105882610b457240758b2e2b32010c18f0b0e120405082650c6a18ec33d86590b9617a433c85b10cae2bdc0fb80bf0182125c24c81d1084a00fc03a802108aa100c0e985e70bca18cc33085a10c8a178400183e1035e0414270816d0ace048c28f827695f3165c0ce828a95ef120405081f495eb164414543d58b0e0f52579c1990515052e04c80950296012c00e4af195ca16342ba4aef8a1614442ba45eb8cda17aa539c40f081a29ca302c3ff098211e22d2c5a50c092bb601282a495d717e4574c67b0bd12b9e1ea81490c6e171633985c48c33183430c4ae58a52149c1ff41b9833e06e2571c08105c12a7e0cf8a9e95c31054287844895bf049c1b84add8902126256dc08105c52b662ff863d8c7e18f256bc19105052b560d6848103ee05ac1184ad3877e0f72568c5330ae90abe01c82ae959f132c2a94acd833a0a32326c0ab02c70664067416182c205bc0b1447387c219342394acb84aa093c46741a7880e069a564c1c10b3d19be03385d70b4b19bc2d24ac7827a0db429b83ca8b3f019c28ec5a50b3e175c0d345198a3a15ac28c4ac587d20f8c162464d8c9a19b4321464f883607b2303c2a508e6181c330864e8c1313d408882408b4718242d185dd03512b0e01381a881db0cec06880ec9583103c0d44abf81da2af62ed85b78ca216da283c5070a1a15d255dc037055d2ae608184dd023e19a628186638b8218fc33440738202137c11885030bda19ec331407180e600140384ab585362ad255bc42d0472013c0dd4ab588d2022c1704ab38a6209ca558c3ff091e12942ba4a9781ae03540bd4559891a0c2a0a5c14b02a202540bd80d5152d155e2ab85690ab12a5e0cf809d003a052c0a88a968c1b19ec329459d8b3a183230ac6590c290d4614b8350955f0bac51346498b3e1922308c41715590b6e16d86110bcd2ab614b82ae86a310741a882b28c23168c3084aab81862aa631d8aa78cb216c2552c10b021e0072551c10d02120072550c0a101812a7e02981ba82a704b409882e2829b05340a9817a933b0b24167899c953b15a40ed8276953715a409782749533012c54bc04f02f52a5601b82b293b327644ee82f31511276617a82f113b1) (ReplayFast.packedGroup 6 0x12ae25784aa93b3007457d8b8492c710744f048f788be11e2034c51d00d1232e09c85330705231e2c684cb0a2d20262c98516814f029c054801c8fb70efc3ebc59315551dde58c828286bb063c5ba4269831e0f5a071c1990156038c3ed8200845b040c26e835c81c72bd4071822d01322dc457c8199051615dc14288090156232c12e83fd03561ddc3eb827d0f5609a44b347778eee242a3ebc7d70e6a2eb4407480991221f0c13e884484d310fc463422d83320ff405588cb03f62bd41348809045a1d4413e8b290e7d17462ef85d0905311c43a2422d9052161c4048185027a115c12e824703320ff413480ab01c6232c0d5808d15ea2dc45d388f70f5a1dbc3bd843f09be04941e9865f0c72039c2f78665045a13f4484c2070966089247bc47104fa1dca414c809027a066405580e31196115c12e83fd04d2023457a858716e22e9c414843f11ee27b455b842d15c20f9c0bd81bb0246004410a822501ce197a47bc1e1149920a63d6827d0ef120260cc83fd04d2038c57a88091052026439c4829813220a439b843f03c2113c526482988e21cc2404c19907fa09a407180990e49115e0cc828487fb09842ca828c84d320a422b82690afa062c0cc80ab01c601fc46581ab0342026404b8b71171a0a2c142856b04ba0ff40d788f70fb204041e986390bde08c42718561101123de13e88c90c0e040431c85ef0462138c2b0890890530664123828488af066422b82848be725ec0e68a1e88af17cc134857d0316066405588cb0356091c12e84571052066405588cb03f62ca222bc18b08ad20a647b882904fa1ec247bc963087e23da4b1c8c504fa1f5247bc57d074611c41e988e98c7218ec33286470a06159424845f38132038a134c0e311d20264134445787ae115c2f9864091d306642bb828a84d3066405588cb035609a412e828491c72a8c00e820d0481232e10187db8ada0a2a2fac101168109a60558199051615b410181af07fa0a1412385950ad6062c071807f03a206840468af5012e2dc4134881311d2257c08083a507a618e42f7823109c6258c2b0caa506d109a60c583d70c7218d42f786650bea115c41d88cb0fb6238c092843f074a1414281865f096615840738225040e09a2463c07311cd1936129864c8eef23dc3bb8bab118d115e129810109be08c20e9c45703a627645314baf888601ca5d6c43f00e52eae21e8072937705140a389ba975310f44494ba18316047a5cfc4dd09fd19360808ba081c7193457980ab0ada080c0cc8b9f15ea0764142825d13a60f8c23c81ec81bf038c06f817a945729f44eeca2b13b90b4622082d0901b0e8c1d2838b10192e9e5d383a3074e1cc25d3c79d074a1ce25d2c30b061d2e8e1d183a5073a201a19fc43f067d2e862c18b4183162d025cfc20103fa15b4245828d04ba274a5cec12f02f52e6e02f8b6c95d72bac0fa4b278a4a2c9a5b9c18d15ee162457485f905052dae0c0857b011e2dca228c56716d5113e22783e308a12e6655480be8ce3075413b462d8c2a18b22f8c587031e19c2083c10709c605b42f8822e972f02cc0d882028b9f173c05f4b9586420d9a5c3c48d170d2e4e02f811e9723165c1ee4b8f8b2e2b4a303c1850c0d256e5c6880f075e256a5c6c3a70746200230ec61d0c752e2e088836897132bec1014b87816e080a310c12f02b9173608185cd0c412e160eb82009707080c0bc824297030754466c0b711992dfe29881dd04ed2df6018867900392dee2df85fb050516f60bf80e9024216f40a44b69830a03a45b4873c96f304c41da815e96ef03a40a44b75814602fa153c60b054d19c623f80a30ce12dce2388b5496e32d3c0ea828b169305bc0b98b4896df15c45944b158b1e2c52096c12b025a00725b6c101023d2bd60cc8af48c57110403084950cda030a2e7caa70b9d186e315861a96d7194c24b468b888201843454b69961204825b3c56b0ade15525b2c58f0a5a15524e2c9c5137e0b944e04a2b85d228aa5b1c4ed0ae90bf616b848305f92d862978275095712ac2ba4649888a175e32485d682a7054c1854b5f8bfe18f41eb4b4b825e2d2a5aecb5d05e60bb45114b5d944e0ba451b4b5b88ce077a5acc53104ed2d5e29583b30aa92d5605084810ce12d4e0ea8b2902ee17825a8c0a1017d2d3e0ea85690ada09dc0bb8b28969b18ec3238aa70c6a2ba4050848115ba17940e380c0969707545a4cb290ae209da5a3c41d05652d1602f80c096872b2424b4b4187ae2c2408f4b3f806e0ab2305c5df0c152cf655483d696772ba42d64b398a4a0b5c1b84b378b82047a59acaa304852cce05282fe9663025c049801c965f0e1c1c2832107992cb601a809c965702ac594c1d504012c9e0948370964b077c0f34b2388360aaa590c13107092c7e1908380963b11fc17e4631886e0b1a2afc1270736126e2908370823304642e18630892b126c2af8494963706141e94b198b6617fa58bc0ab04012c561e08aaa95db191c24c4ae78c021972567c19b07b916f62e285bc95932a841eb45c18b8217fa555c19707b90c6e18d836e954318f432d48cd891a08023b6c48303ed1b0646686c08d2f105c155468b818219b424c4685954e171a33dc195051919e6021804502f519ce5558b128ce302fc24b866d8b6a1972333c41313d9198605180c08c0f15f41d383d28297)) (q (ReplayFast.packedGroup 6 0x24ca65ac1930132033a659cacf061d32c621782c0987f05c461f4caf8152043402a495787c6255a2b0cc850ac132b63c2817f0fd1255e1f2848e87370ebc1cd895687ef0fc41fb4a7988c20b82537c43d135e29e41658a6e80fb02b4187407b80fa01ec0bd404d809a0b12655c3a510d90e0625383809953082c4818ca782ea090263dc01701f92f261298c7a89bb13740818bc90a051956129865498f715e40bf80e9096e31ea652c3bd1721328e12e807498f331e426e8bee9943068c1224c9f884e112a64ec0130589326e1f783f5091d31ee08084df18f53266120823f021a06e2191c32306cd325e0b7828a8abb04042ae4c95899a145a1fbc3f7091d324e10582749877135461d4c91833e068c11f47638ec61402647c5710ada1542603c489180d3236109827499172a5c07e4a5f94be294c17a89c6991300d407e4c8786ce0d9408782c4990b0a7414c83649617068c14e84b107fd1cf610782408abb062c0748b0b0e7914160d0819f18511406282855d0a01320e2be83a307a1042e1b4810b06c92e860808ba0990304042be8b4098ff0ea463ec2a105f531ee5e484fe98f3160c1eb41118222091232ac43d0ca931de105822498eb05bc1c14c73877a0d62632c18b18c9198e08082530cc630ba085c10b065531c6105890298df018c4d443858416240c0ba8244845f04041174135870a0e0409a864498db10f40c88c6498d70a841d582fa98d3161c1eb499d8b0e0f422d0c5a11339316e21e8c5a98cf10f4632c587184e0f5a631c0e102f5198e331811e98c3161c5a04c5f827204cc195466f80462eec16680410cdd3176088824298b716040394c598ae215b42aa4bd5805a2f5205dcaa90175313e62780ce97cb037c1954a77935629ac1658a7682cb15c42b68be482430e245c8411d8242059408e4c57858a02cc0fe4c558ca22872618c5831861314e02981b8988b013c622466989be19a45cd45a5807e1692621c0af188530ee2b8856d187526764d4899d13313146246830e989f066c1874c4d800e003c0374c4b808e01141224c498b06311e0c583d6988b08e40dd4c4380fe07f2620cb0b07ad30fe0bc80ce987b169c0334c3b877a153a61cc199051930de02085a4986b13ec5484c338ada15cc2894c3197de0f5a617c4df0a0530b610b81588b4b00942d2463f82720e1a2d2c0670b4a18fa32ac5810ca930ae183830e8cab137c24885030cca1952614c0ab03f9309e31d8647092130960b78177019d308e0c9815898430c0c55d4c1f80920b125f4c193019d14761f383e304662fa400882148297067c0a544a180461472069c4a101a5276625789d8851f102c14745e78902179a5cdc1871735305e2138c169733063c5cc42a988220aa217ec0a505f92ce60948b3896a306345a842a588220a925bcc19716f12a762c78a9c95ab094426f8ad4854b00b41524c1d86e60b8a5c5c4f51715306e21384290ae908be26f822e8c3b075431842ff87a6187417f4ba180c6093c5d04c1980a20b0a60bc45908260ffa60ac42f0589304e2b9810f06d23046026817a981f097c0db451d8382019628e8064981b02b40bd4c0b8312046a604c183031a06243694c07890a0ffa5ccc0a117322c4a5c8c19d17213016044837b05c50aa601682a8980715b42b8854e980316342894bff8a5a082c13a817504792ff62688518952b107454a4bc5805a2f125fdc41b13c119ce0c786728cb300fc32c4bf98322162c1418ad9153d2fde0188bf5808e01ba57fc03915fd2fce55084969587101c5614bf18316160c1e98bef8ec6140a5f5c25b15712bae57683d295af162c56b80a509062baa55fcabf05052d762c38b1315db2a8424c4abf95da17f24e2c00507c62ab2318c533027209da25ec27f04fa1dc20a1cb5d138903b60298630803f007c55f8beb081e03b419784bd02852b1e2168be8957f00e401980d112e116de21582c481db03b40a1c033007225c2076cbeb003e16dc07680330286269a076c01f0c66103c19d849d01a203b225ec141157e06a222ac45d05c103b62ea85dd0bb6174c22a8623063e03b456384bc8b6f03b42db85db0c652fb623482e297d700cc4d6464f806e193a1e2c3c502620f325ddc1cd17752fa611981ba8c4b108c16684448bbf18942ef863297cf15bc2b58be589a615422f5c3e507c60c0416285a3801e0b82104c1db026e09c2069c0d3041206a42f585d48553168c1544be3882200b40d44be18c0219aa5efc46d03c923163ea88cf04f223125eec3ef07ce11325dac02f17692f6e004801701392f66123822697af0024008806e97ab069430582a497a70fd40ef4bd183da078c22f81de8b9717bc2e54bcf87da11e25e6c41909ae0fd423c4bcb81b208525cfc103173e2f26331811a8bcf2b842f385e491cb09244724bc789aa11e25e2c2a703490f8623783e0978701fc0ef4bc188d2022c0ef4bbf8f36192632488e0977b0fb417046498496094c49241a7880e19240d34bbb8046069a5dcc6d9049a1b725dbc45d15b52ed60368bb3801e02725d8c53707992eb61808ab4975701241634b85883a0d3454a4abd81ca12c410a45d988ba11e22d4c0910b52176215dc2cd0846010415d40eb805603ac55e81a4897706a425d86230bb52dd60198aac9653011c0da4ae18902125a291c5230acd12be0d0819f03fd) (q (ReplayFast.packedGroup 6 0xb724bbc13512ee12342e68af50ae634ac3548459189a098c1c281df0192078a4bbc977162a0c3a4bbcaf50ae634ac35481350ada3134131830f0336339c56780c70a9a0ecc3628225041a3422109c213090d2406005801300dd218652181c314111b160188c8a8d4f106c5ba45cd808e1b3a1c1c17507050dfe044837f027512c644f88a304f21f3a1fbc2570f5109361268832853b060c6834135853a07b409a829d061a15b40cd833f1936255c64f84b107ee33142b88cdf139e34b2258c29d026a066c19f830d1936255c6738af50ada15cc5678b15193e0aac1d984b10216168442d884b10321d0c42e87b710c6218468c80a505fa049c2e646578b0e2fcc4ce433f8156033a10ec279120104d64bb86a71a5604d418785730d522bd410e86571439087623b8d2d091a15cc0cf86cf1266301c027873c826b2bd4695824708da15c42b6847b026a13542a98389185630ec362413595ea15cc69586a904c6091c23b846d0d4e0a742b8856d08f60aac615830f0b422e2c24683030d8a0e242a984c7043a04d419f8acd180d1b163628991122a34746834991831624b24bbc29d03d924ce21881b68927124c68b48d391a6093c3c2492d8b0e343a09ac2470ae211ec6868135195a24cc5a18d07125a1fa2499c977039a2a1a353c29d0d4e07b2358c84b10ce09643a146ad984a30fc49946a788f62bd423686ad1a56342c3538477053a02e46698c2b061e301c631865114ba26443378a568d5b0a7469a81ec8d4f1aac35886a718da1ab269bc20b147d34d6695846d15ea0a742b98c25187e0c3c606817d03261aa423d826318e234d2613c587184e0f4a69acb431a4934ce3a2884d049620ba147c2f5051d261e0e689869a5f21345fc88709a1b15c42b68d0c89272b9c2494d11881e196267cc26701a525de4bb81c3135d33260cc828897c706840f242a797c6104401682a6997306c41314985930a098a305c74510e6096442642a597c6182c1524ab1886207940fd8acd1561304e1138d11044128e61138985846608923c7c50519f11b3e21881b88d9711dc0b246c7944a291c1a189e68397072c4c2444d899a113214eccc9053a109c0b2844a8d8b1e3c5fc877c8b4b28c451282cb13010a766648d2f199215c42b680990aa2155426a85a5061e0f1c2468485060607940d08bc3053a32e22d2c5710ada33242a884cd0aaa024c609830d076629e42d2850519f61b2c36386c50d561b3c16b843f1471169666485710ada024c1868a7902ca304c05c83f71562273c69685a49a6310fc2804c139992032c6098c3b946226041668a42982715c42b68299085e0c1c1878c151876004c67c85551936304a697c16513c133266958cc89a5b260452181c7141134ae2138d298826112a664ccc9061e0c1c23b89e10b4202e451889811486010420381cd0b3d33262b68cc91a51128601f84a09a5315cc60085710ada154c1e083b319ce066c57a80c5012e024c6458225044e03741318d09841608d46844d27930207345214a0d932207045064d2590aa1f0c13c88448d9b161c57546c9921a09543c546a9899a300219fc6a90d9a0cfc3644c138582305464384b106ee304a4b7ca6b15220cdc54144b1982a321c008832a81cb12c4072463f805625ba14ec29d0c7d348e50b8a19059625ea680ca31144a0b2452145a5948a28d42d282e7144932b66808cac997315c42b6855102ca131c60347d98b0e2bb2394c7290fb132b665c8cac8a0316142808282864f037c193472984b21ca2690cc69087a2bb268fc43d0931321e2b9842f190e32c268ec19103121e3a68dc19103121a5268cc18903061cba2d2ca09144a260420885a49a2f16241414bd588222f5268ac24d04b21d9a550caa10929344e2c58b5f96be2c4227dca1d148613ec5234d1181b203f2683c5891a0e0a0a5a1c5871685343e5f983d496ef05fc5bb4d0d8aa608740b044938b12124a685c56d0ae6133428a4d09827605ea683c5fd0c8e34162c484969a07075c04981e69a0332e40c481830e69084e0ea8213147d1f663ec824b0e6d33fe10a822499fb07540f24cfb891633e42638cde99f315c42b6855102ca131c24348c98ef2092c4644cf788c20c0c16e4cf5876e153a679c3b5155514065f0850099e30e24677c0f902c133b60b883dc99d70ef42a94b21876a2c82666c585199933a6017809c99cf15c42b683bd197d33960c4817f0de1338e22c847899c306441eb4cdf88b2337623b83fe99b7190c29f40bb81760f4a63cc58318f10396072832a99af335c0f24ca78ae215cc5dcc20b194e09d2387c02f00d91c363878bb904b2094c386470f8e321bac125870e85ff15f417f4ab18ae215b42b981e50aa206842638c0708c62ac202ac2bf00a93366229847299af01fc04e4cd581b60d4a00cc00b003202725d9c0051765334e0d081e299a303bc0ac4ccf819207b2394c72d049a1ca23b0c771049a1d82666c5791271332e52b8a5d0592294a664c54d159d08261058208985b04bc6168274998f106423c4c63898e083c11040dd81ba318a633c47118cd33161f983f9091d330e1c78920998309ec3ef4cbf89aa154a115c10104551f7613d87dc93eb0ba44fa4cbd815201522cfc0230b3d30de1738c36997711c44924cb9832206140c5872c996f118c0ef4933981a0c3a496c92d072a) (ReplayFast.packedGroup 6 0x186e58e861b15bd36b610582209b5705d40b8815c94cf29fc533833715152c061508a668ab302dc2ac4a9b95362c026c2c20b1b0936a609580ef02b9056e59f8cdf02b5369e0ca815c9b4b11c44964da384b6095c3c44c15970e30541014da18a9615142ba4c8d883232326cfc4cf0a31367657c83169b370c0422a4d9984fe1eda6cbc7b904fe21d25d5c43309ea2eaa6cac20b17a12cbe59783c89b2710cc2748baa9b231b144304d8d87460e744414d43882607b222cc45908b615d25e7c3e3179d324e42b884704f6224a5e6c4c71799323624383ff08be080263cc5410a8a0d6261ac5470a960d62548c4eb118d146e2c6851a94f3116422f8b1689932e1c53c8ab503fd130626084c907fd0e1e2b48386951b30d454649df970e2ad21a1ca0106862a424ebc9d7066e277a048c077012130b604a8c7a8f0307b403f81e4845308a43c04bc588222f125f7c54d198d2db62c984e90a352d762c685510ade300258cc0ab04052bae274836685a331a431c860f05a12b2622085871591044627a811086f311941bc82e2955f2fb446682de85bb0de416e4aa1869e337a3d2c5eb06022ab40028007177a0b123d1c37306551e862998c928f3f2c6405e45cb8202172c11747758302023c5aa46cb8496341a349c24b16d919be0e6866e8d23104c23c461989560852109c3e708f1059e365821281870d6460e8356817b02f40b380c28af316042fd85fd0cca191c6a185028a6f05d413a42ff85ce2aba114c2290f4a0a1e2ca8261050d08a629b87a70b221d24114873305fe1b8c0c08581087e2be43d18287048e363457583d30aca2fba29bc5790a6e1d2417f86e304521ccc1e783a70f1a01c403083cd134d14be2978c8c85ff1d2429187a5087e0bfc2bccaf90f450bfe071875b09022bd43d382ff04522bac399452383320ff217fc2290e660ebc3cb4229845235343d2428595422c4a114caf9032a08a437180e30eb612041428af30ad2026458787a70af21d2421f825d185a1da43ba84df0a46194c56e42298f46065458787a716020a142b5856d0c3208a412e87688453091c0c78749087e31e43d082290d221a4c5ae809f02ee05e43b680b706d205743cf82b5071211fc17f4b5d8402080c0eb81af0ac20da404d80f502ea056230cc75b09021e8c58787a70e9210fc5ae83a30f2d0bf630c82fc9b1f02dc5f2c4a917c936361d287969b17133428c4d8989d6146a576c4810b0e2bb46a24baf835a2eba5bdc18916f5321622e82e281b732141b3817b01b6029a6c3c3f307d611221fcc3f907d611e2687c1a11a1d36162758240950709f44764339940229ac19c8a829b0706240c686e89b0333742a84955849206b450249538ff625541d38952863f034419d849d063d175e20381cd1776175c3124d7f9a8a2b6468b4d7d8262065c1da815c8b9f02842e74d7b82e20a326bcc4e906c935de21582c08b3b0d346b4402f805e16726bac1390a6609d26b9cbe109f935c61f583fb09ad35a620e82aa85370a6c20c8d688cd3094c3344d6f80720aca6b6c00b003603f263dc00718f535ae01b8081013935a622e83fe9acf164c6a44d65802203f26b1c34713a91676040801c8577167415d4d618b220a1a6afc4eb0ae92fae0c3805d17d534ee2c48d3a97db022c5f64d5980a635626aec4e90a29356e54c81bc9ab310dc1624d5789e20da225dc40f097512a625684a90ae9355620d8aac815f02bc10044a58f161c7402e885a8947129425185749aa714841c9853e8edb03bc07a8afa814b02943b64d518aca140a5afc58916bd139e27384e507fd353e141816b0bf616fc5c94b9b831a092c5bd8b9a99bb11d466e4d4d8b2a098433d4d4b88fe125a3bbc18d0eed352627485128eef1ddc0604ac995922b725c9c187172517062e08d1698c3018c6304d47899630026a2c58704d1153e2c6854e9a87159424c4d4184b22c4269fc4c1180134f627483689a771204050868a9a73260452182cf1449339e673885e9a6b0b046588d21886615d268fcc1b088d34760768203091a32c268cc59307b9011e257801d15f6011c1014d0f833e0812686c5811a3d342e3bb80be9a130fbc2234c9d87e63272026c3ef0099339e21e888099cb05cc0bb80991846334407a80a68c9f0aac32782ac99bf00e415642dd88ca0b72667c47f093133361e18556998b16046904c9b97860792636c5690ade144a62ec4cd0aad2d7e0c88b5e98a710ac2254aeb8b0e061457547b384f61eca1e2c3c518460f32625c41b08f130ae41f87b704f2212a3b5c25504921daa519c7b510b209f441e45cd83f61732513ca4914660b245134c21929e245413f87f297e7110424a4b338b063332276c18719c90c8e27683228e7b13bc39e422f84a608ba241c483166525de27a8c5c8d8b10dc629416588c2308209ac135199e04d40b28cc90ada031c06480cd17e62b3c58a8ce70d8a25da5f9c30f091a31342268d0b03c632dc6538c54889b15c42b684271a561544269844c8fb31f646344ab1860e30524bbc54d044d1e3e12a82570f49182e30589770f1e24924bbc25704b61dfa3c7c2550f3505962b8856d12ee154410c84cd02ca2bd409a8573189a098c625806f1562003404b83850f1e32dc0f54acd884e105c2254a5d86ee04ea52bc1cf0bc617ea4cec7b9108209e4426499188c2)))) (q (q (ReplayFast.packedGroup 6 0x56267dc17b0d6a356a67cc4cd19eb16342a84ce582ee05cc0ae41558ade15a428a414f82aa053c0bd44ab894612ac1124ce1822605ea223c1fb085a111c66ec4e70d7128be4e781bc81b3036400e446b826a1ae214ac1dd08d50246013809085230a4414a8a2e99a709bc0ef4137826e3346099801c9987092c12c88e095b3312456c8d40997f18c407242d18316018c16842418416090264bc41318a52b1616781cd1789267e043817a8d17028c23f868a932f342426b41cb8392072a4b5c99f132e0bcc4b54ac389ce145a406c80d158916a62d48ac2991b0fbc1f3844a985f10f422087c48e571cac3fb48e584ae2392614c63b154e2f8a60bccc30fc9304607c8da6871b21d41c6886e958b2564401838d0ff925661c783a712b124262c7852d085d1f7615682ab000a2b12267c48d1b1d12162b9856d0912121426785168e571f743f144bd897a1cac13d872c848309744848bb9048215a46bd44cf899e130c1ff4c0789022aba601c57b08e22b825f3c4e90a2d2f8e0c780be97bf11c468346ab874a1aaa5c4c481157d01460288c109637161c58d47a182721e8213ac1390a66232c194827496fb0e8c1ea45918b2232fa5abcbb705c611942aa4b5589d6325259ac0b500392cc60b5811e961f2a8c0ee8be707fd2bee04d809509752bc662f890295db231c6a384cb15de25e46014ae58a561542564c5730ada1452560c3b107ba05c45ca4aaf87463692286c42d033e105428685070946119c1ff4aa5885a112a217c42f1a4100360068c8c898300342604aa3801a337252cc00d171128560068cfa805f00340174a11801a3602023c00d008d04b6006812c93b3003467244e7801a139a3b6c00d0ed926460068b34931700346034979801a305a471c00d13b1029e00680a68e5300344714487801a121a368c00d16f91afe0068b308b6300342d8414b801a052a082c00d02091ae60068af08c0b003430246b7801a2b9235ac00d154512ee0068aa4803b003400e43ff801a0ffa057cab5155e2644057449f893e12ea351c43f0af1044608882628d43062c564469f8a5633d234ac1911afd1a260c68d3a8d07097c6c246818b16338233ec027158114de0c88d828a03063468b43f389ca34fa1ddc00d03de065457d40bb831e02ea133c2810e5100660958cd08027004c34f80188027006429b8b0f002508be2c38a5880d7312400dc253045e18e2009c0130a6e068c0d08a3f033e21845088a1504ce1a82009c019034614dc1fd801b0026002c1f9858d099a0eec11280f9065601ac0d181a11302284450a8a3d148e008c2078cf887e710ec00c8537032a068c0d08b150d120fcc11082470d02120428043f38a6e006458a843b0d0214dc2598019162a1a2421d83f28a032f7c24943f3832a0fcc28082590d2a2bb433e4681832a1afc576868087e706543688aed0d05006600c83f3185e14dc0d181a1147e1a8a1f9ccd3033e0fac0648d2c87d70fac1f9844a8d67163c5ab46899a361afc0c586888783187c2414195832a067c0d08c290781141621f84988783065428283c106251a6e0c8892c8d0f062412a8abe8cff095c21f8abe8c3705e41024505816e123468743c1832a141425783c100310b5e16b861a878315b455583c10a6f0fe45f141958a6e1acc34d86b7032a1ad4359869b0d7225e43438189034235fc33f4979834625e2359c53714761acc0ca82790d691aee29585528a6f1aec0ca86b50a6e09fc34d4979848e088229bc6bb0a6e1acc0ca827b0d691ae60ca86b50d721aec13f827b0d3614dc359467f8cfe02640f145378346068429b46b9832a1ad40d181a1147e1acc13c869b099a1ae434381950d6a062412c869f0cfe35fc35bcb150d6d1a7e04c8cd2832b065434f868704c21ae45aa86b30346004c0d0800b185e19fc0358d8700ba10fc4bc8267131506565aa86b30346088410f81950d7609f434d8d4d01f235c20cac4d5032a35b2617c1a115ea0fe40f24b5583460684138816f192e09ca51dc1a3034228fa4f4c19b15391a8e35186a104f21a62484c56f0ad636bc13a4167801a059a27fc9df1851137e2c18c2e845f137c08085bf0bde199408d822f09fe039c48449bb937627a200cc01919a527064e08a2305ea28ea59dc11513012afe2c48abe9613017c3bb4a59831e2d52528c5871611263e1668a508c070e745fc42c9931e0b244c942cb85960b3c52c42fd89020bf468245e58c062cec2f24dc18ae2154a6dfc49d066e12ea525c4eb048528de0d5823c85ff292c17f8a369b7b15bc2a94d3184ae34c26ddc24700e919a62c0843d0cd136e612c8cdb8312345a620c13516312c260c58c4089c32c242704b4d8326026419f4a2b88822b72111c20b0445275e66d863693a30c3c18b89cb815a0c2a2bfc57f0eed1aae0478b988ba3275c4e54537825e09c21f4c40d08a617440d4401594560054531829785de272a010cb4d0041005617383e8801b0a5c00a800d00dd0fc609a8b1687d30bd44e8423d841608fc11e856f0a6d0a6617489c2852f260414b82990b4a00541f483f10d5607040e681c91412290c50e81bb04be27b26dbca2505ce28d26dac56f0ad2145a64ac58d192936ce04789c29b6315bc2a84b1389aa155a554caa9162536be0b7828c8513160c1e84195832a0a2264bc56905152c762c88c971205) (ReplayFast.packedGroup 6 0x3134187859908b2331c4194a9b8b1a154a3b7c299004d092612a82490edd28ce3b480268bb313342ec4a2d899a16345614a2389ce146a264c4c90561277623481df1aea2fb210ac21513b9284e6ba8b1d15360f224f1c3f315450a5e23b8cce842b0b9c14b4213986608940f1845f03aa186410a858d0425274e23a84ef137f04d46d048d188322b5c2a3854109de04d42ba48418b021dd2419ca39044a2e1c6ca4769944a270c17a8a448e7f28cc5b146d184d61b265e982148b5307642d4467d89d61ca22eec841109a09ec43a45ab87da0f94225449f8d92216a198c30f06160ac65f68d751781009e01381ec81fb0cc4542405784f62112023c73f04f61d42014c8330ed223441278228804f009c4038028804f00a40138057006208845fa806f008a292c5eb8c4d00e2078c023841308960fbc10a826b1bc1011e0f18ac9008e37841358bd080af089c013c029100e009c02b841b0561015e01389d300e22f5c62689010052015c209844b0a22327c58c81e317a2306c136826f044a03f40c986d08553210c428827b11050246428888304fe1ef202bcc4d005201c45eb89d3120230cc58c8bd100ae064c581812f0da1015e4e9802701fa1b1c1548057137e278c0a087bc804f1a9c19780710172313401484f9055228b44df867d004e177424f85ab1426024410b80c31445130e0f1845f0985274e014825f00e22f5c5fb89d316520fbc2188b2b042a201c1124ddd84fe23aa699c45f198d1d9e3b38d329bb7291c512833d1481346e09a8ce2999f16346ee4807899a2b5a3f0c45f0d2119362668475098711dc6ef41c38fc2201c13d87e6801b130c0064057838628a2014c02900e2115c227802900e22be4071825d1652015c3264c918a5a2f425d1c85b087e251253cca79162e04d423c46b19a921ac2503cb9711c51736220843d10ad070e0e18a068b5306cc1ff4029805201de3058a1c8053113c35380710b9a0c3462684550172290c4e18a25146a00a403b85a895af331c22f81e2942b0fd410945cd84c6091c0098ba30832078c22f84ef08be074420c8cc70a8e15042638575142a17344c5886115ad2e8e0098ba308ea098c23b84ef00e204d46d08b7519213276325843f133932465238a41144a0cf46ed4ba394862e8c2208dc49747078c472845f18951936430864c853328d414c8a24801b004c00646cb83121b2a52ccc9d1a3525661d2895882cf28ec0b344af895e296250ac013142916c62c48ba286e7004c2d8401786e60d141f282e3002e0f9c19548e98b0223a2061c45d01851b2e24086ca8d3711fc34d4ba38882333a394cc910e5106b60d688b495972e8c6f788048e33096c38c48e5854a2892128c8e511a20944497476795961d9a6fac9e10b41264649383a70fc90fde1fb89909be709643da4df19102214412c87489ba7095c12a875c87ef0fdc12a825b126d264642a888f04b21d323bdcc9113210bb652089c305da28d2126c881049a214225ec255097a1dea68ac7730f3a09f4398483390661d223b3c77f04921d9a3b4c25504921da2424c013014d1ece42487b296c7374c3c4477b84aa34543bd4a3396c61d42424ca3304fe09e442447b38f8e1ecc3da4def87560ebc4b04ae5842209c24b5c2ed12d50f1e2ab8ae5078d0d9e25d836691f309e447c4ded83161dfa4d0c2f505d226826f5c08703bd2e8e1e78ba31bd6254a68ac2791a2937ae1cf83a1100537a655e82249bcf0e8c1d287ec9bcb276465a4de388ce2bba4ebc57d13ae0f4a6f0c0cd018e05ea4fac9f50ae9351e2738d469bbf139c6004ddd89ce361c16fc5410ae9022604482de9bb70aa45124dd98d8e0a9c5124dc983060a0a4bac0ef01ea007207ec03117ae03f20dfc1c9037e25d21f4c29307d135266e4877d04ae1e421a4cd4906922baa6ebc38b074a1f026e8c3a31ba10ca611283290d81375635a801d02f603841224113822605ea6e9c859049e235a670c74d10aa092c41b483390a2092c4194cab8cf233821ceccab0f720e743de4cab874232aa2f9c88907321f0a0e5c1cb0be537461d787c29b2f13c421c49559b2e2132326c8730e8a20bc326887091b322a442d895511b10196011806481bf2a5c06f83569b9f1ad41314dcd84b609543f54dcb842e09126e4c25b04aa245a56bc84d10e221ac56b881a87ef0fdc3c24d5d801e06d20aac1551aba34d26e3c4d11ad127160db89c5036937163a2887110e62b64426466f9302290c3378a309a2b12f439c4c37814e2fa25dfca19186e286a467c90d16be250a324cbbf0c9234543bf4649919e19226e1c6ef00be1eda6d7c70100be219a6d3c4ef04890d861b085749b4b16042814a7d83321ab2172c2e514f936662158d569b1f03cc00e4d8789ce144a089c00f0225361654c81b49b07360403d813a9b03032c062817a9aff13bc2ba4d7b83fe080402581ba9ae301441614cc3909636644344b63849620ea0ddc9cf037527e60c281810dfd27d65b184f107fd26f60c586dc8c8b12a406f8644919f330c46749b993ea27e24dbc9b7137a0b9c4dc48cf84a6233a6b6cbfd0799356e21782c489df13cc27783fe9a8311942ba4d3f92c614621a1c34314d534ee22f83fe8227005c0894d2180261adc67c4d1b89763062687c4e70a2934266128c228edb33e42b7851a82b3004c0bb81730eda)) (q (ReplayFast.packedGroup 6 0x12b40b0498f945207344be48f5912221644498ad90ea11fc60a68ada895b03bc07a88e286ff24443f8827911e903361bf81e3062e02640098247061e031446686030d8a033414d83cd095a201a066c24703c60c5c1bf830f0c06004c2368841119a264451c898f0199180e696885f10b6212c30188649323032c499c0c5013212e214dca15179e106414d8ce306150dfe0f1831706fe0c3c4668099184232b4236824712650dfe0f18317061e04d426a847508ee0314049837f06ae08940618c79186a2c2c217830a86ff04d426a88cd0132025c0498013042e03cc51f86bf1322032c06286c5009e0c2c6c0830506fe0d4a256c0fd095a0cf259ac095013600724f1cbc51449264610b8d471b9e369c13148418a82151c2638840886311d423b843113c51cae6f38990809b23346ac8373009a07f207bc3c302c103c607880f7186d0eee5e781b884030eec100433d8e560cf46ee826504fa1caa1e0c3c10cb524ce5af8901114106d636281b51266012c1854657966a228432b8914966b2fe45b088ac8caf120432b40b181622cd24a0c56d1b811c761de858f153a31cc1a98ceb14ce05c4079852b0a4e0cb46ab82bd163917664a2871d0f16250426185d88be7375c2f94bbd8ada10e25d6c56b1b792c76659831092c30af46cb481d890211fc40e4841939e2a8a182cc0506091cfe42d86f70f6e219c420881886c3358c1ba836112c11c7e3f88911127e22ac39f871e93a711dc4e94a6d8f0e1eb413f8736931f08944c786c094cf004c23b86b70aa5272635a8244933f15e466d4961895227221d6c961075a0eac43a49618f8e0ea43dc48f9905a21a43db8b1d0e8503f607e8a66867b23e448c41059536041460040fd81fa0cf44cf40fd81fa29b2284c5091a2d1e363c6885f00ba1c7a402c80504fe258202bc89100ae2152256c63101ca09cc13884ad18bd2d8e0c48b618902341a5acc43f09292b7621f8adc95cf21fc5af8850959710fc47449539596254a56dc0051ac92aee4498a6584fa211a52ec08f01791426573849486c714241b14a558ade15cc4fa4a3394be06bc2ac499f866629924c7ccbf1579119612b8736843b248c10e87fe84a3119455d424d84a20932461c7b5011e1bd23b3cb6116b21d9a3fac083133d1d9e5b08a3284a7094c46145a396c61d9a165c2c105860fb42d142c98fea0b2c16447198e322972182c30502f526361368ada80ab043c02a47eb80be1d02035c18b00d5132604584c8816b055c5964055816a01523e9c6f50dde09fc381426784ce1f4c39682530fd51fd652a898f13191fce39787e30fe62b643fa4bab976606e25d1c6510d622d8e56885a091f70ef4589407b80f60272023c0470e811fee3fd891d04f223ea3c7cdf10f1e08a412d892e96bb12a4192471996ba095438c4b5d8dba095c3754b5983ba0ffa59dc2af044d08861108bcb044d2cbe58681ec829703bc0a54b299b6e2912083c0a1020d25fe5ea8a5292d3106c157473f8b121dd209dc01102750d3620d834c803f25a400f897e84932d8c124873e963b2f244334ad19ab22b42506c2a712f9279e50e8b3b13cd07260e48a1c837f06fc5064ae389de090a568c97705823064219824294bf123405b820494bb1b5438082590de928ce5ac83fe93e3003c0088a5d00a104ee007813b153108fe277823e938332642f449b9887e1e42224c415089126de67c856f192912fe135813a89732a5c64443df897e0f7c25c40fb81f6363a0e4c1c913010d361a682aa922f10f45214907882a2a92482c05f130124062408b4291ef082466882708f472f343d148db899a2d72468c947121a09fc3f74803887e245a3b7c905124e09e440141c38ede070c498827d11dd20ce434884b04f620fa403c911129609fc3f847a38832121c26b84750ed11dbe0e1827f04f2241a14bc475052d1da62a385411afd009e01380c900e111861ac846106ad17662c08bea8b33164c6c4451589d6144a17ac9b713720bbc17a89f086c711641b144ff983a0fd43d144c39746110421e887288c30ddc196445d8cda352a22ac3b50fad10c62188cce87e7163428a43638996331a136c4611a8108560c98b02842723dc0f141e787e6121c667402783da1a9c01340c7877e33ba037c6050a3101262d58690804f009c3b48027009201bc48080c68287163468740c7818e367c28c85d90531031e2d58413145a1a42037c44f009201c4013845700de085452f81e713821ac45d68d0080df01c4024845700de113c68086b1143901be62680271b360a62024ca3300de098412f876f189a01c40248807018e084c62680c30285084e22a8303190a142c2888413154a2b4427f8bd082871b1c2368bd71a02084c066c78d1156236c365891080df113c626876f00e211740248901018e01bc6808dd880df331c2a388d100dd031e10b8bf70992078a037caf304c501266268027009208544e08301177a307a024c04900de00c45588071019a031c5eb8c4d1202009c64b8d9b02860d8c12f8d93100e06bc58c83c5098609b21e2c5930a2509b65e881e3044a09ac581826d165e32aa1b1c04900de00c403880cd018e2f5c62680270286166412e80e315ea2be40f18bd115ae08941e2830f04d60d5c6068363195516660388263175626fc2cc830d07b22b8c22c84788b332eac024806f0062) (q (ReplayFast.packedGroup 6 0x30fa38bc47110d119f60bd80dd0a2114de29b867c8d7714dc35d81870e2d1b46438847111211b3e0ee81e48d7714dc3c2867d831e26f2179c2f312fd195e604872c82f305e439e464d92b619344af461b8ad62ef214bcdd10c361f1a089c297101a1ffc40883971015020e0ef8deb0106044a326c95b10260e944b3461b874a2242301cc2d01690ee61dc8cee8bb311d466e45738ed6234a179ca5b138e0bcc529402f976600ba14bc959052d15160cf88408a23021c36844ef84be19f2256c58f19d512a62c38a2a891312244b042158132085206cc1a301b1111e0d08d3a8043161c0104329865e0ca2218c0cb1b050fe60cf844687af067c67d43d1882a265a1e6c08116ad0eee51d8b0e871f004c508432d91160e3c447415d841e13bc12184870c3504ae0ae812b02620cb2198c58306610e6e2c783b30d750dfe5cb81b10ae61dea1b9c56b14a90cae6e988a48553030c27d4299839627b40df4011868e004214bc39b053109de004803919fd07fe1d88b1e820b106c07bc2af01ed030e00780c303fe0124285851104be0cac20d8277020a2fec5568007055109de2a280c304ee07fe00980c318660a5c007841b06e5041620d8941020a07fc155835503aa37a20dac1af0ab206d2061c44f001e106c061837388f2117c5fd81e286c325b44f582cd13c9030e131832b001e106c5fd8aad18ee001c0618bd086b3121c10684ae8187030c18b435393fa2a2c19d8a7e865725a4007c027001d0b0e21f8948855332442a9402f80262f6c017400f801e169464b8d39001d08ce6068d7083cf163c567417d86a6079c196404d919a0132063cd1d016602dc16140c38186004c32640c395f2004c23b84750b1e0c440be88cd091a098c2d485271afd01360268d5907c6315a007c0c30092003a061c233162a08cc2c7800f0826112c69584290552003c227850f08262a946958233018e07840ff80c2818f003c1198413154a112c6958c970852163c60d8da10a5a031c58e41c1941607044c442a99b422b3a061caf908da1c745ed8c8901850a6e0b983dc8467003c1198048853325741cc896484670a641198317001e113c287851115362504533852b08562edc0628ba48533003c2a2844f04ef34ac5774233801e104c119852d04720916288844e8473306c2254233801e104c64b8d2b154a031c18741fd882615042a38d1e83cf33541ac41bd935a0cdc4d140c7970e078c5e880c7028f277c5e040c781060c2a007c00f15f2031a078c893111e0e9c3e240c7801e0c5c579856d0aee2bd45e7852314fa078458b825d036e34b43a1886710ca01ac416408b98520f42025c8730d56209200ec7c5011e1c02008c4a906c1003e00e800f011600440f08d2d083211b41238a1506e6079a008c011003b003c063800f0096078404583f9188607f40ff817702f202cc2b882770ae634b46198263048a083400e809b0f65012e025800f018f11b41238d2d03cd01f610b8d748097022c50a800f07f201f40f181d703aa012c0cb8b79018e006419580f11a5a1b0415440f1842e03d425785731866098c6e78244809734b43d9400f81e207840a386c5001e022c1fc8bcf198e08640dc8ab300960a6c19e8099062103c6007801181162b5a007c08b07f2003c6f28147011611b41238bcf036e06e451c8adb03ce0cbc078400f828e01f4007808b037a078c0a58a39002106f60f18bcf175500465e78a15037a0044025804f1766065c0a58b9d19fd003e0a3808b00fa0784007819b184a2a641dd400f828e0784045800e8377164c6c3400f848e07444c886c5179e06dc60781b904662e2c2ec800f13ba0a620a3c1470376233420c8a79062106ee0a3808b1a6505860cd833e828f01f404581bb02c2164c12f8c6d18661f5c0a38d7a82c306ec03e808b04c606c451c816103c60dfc0a5833c837701f404582390b26097c6368c33139e06ec6bd8c450022012c0ea8619079a089211cc08b07f2098c11981b1147208e40f1814b006a23dc19e42398116098c11c8a3903aa07e41e6c14d067905860f081d503f6058419e437f969e2d241ee42a7970e2c64188416782ce2d4a0f3c74310962d8c40c417d970e310418840cd919a2fb42ac408b802611d423b808b019a139c35440cd80fa05f458a858f08da098c066830d1a5a1cfa0bec58f08ea11dc5c381e704c6033618889d31639022e009807d162a163c23684311082022c131823b019a290c261817d159e376c38f417d962a0ecc6d089d319ee1b3c5d98298819b004c420858f08ea11dc0d986b714ce35fc4e9848d0621030e363871e8117004c420871c80fb022c06681a103c20c5c03e80c3065e330c078c2a7131d022e07880cd0342078418b807d018630fc23b845f03c206846a382630fe613bc04589d31b9626ea078c0cd0342078418b807d018603c40a3c1d5067903c60eb845f03420c3c5c384771a8e098c4208233095901f607880cd03c20c5c22f81a1048e051c0be807d17d105f666383cd1bb6201a0a3cc3f184a11b41878603015a30342188cb502fa1fcc32b814713850cc656583d681e303340ea8317169a0cf406681d5062e2d3422f81a108ee079c13189d30f46376c1bf40c3984a03c4611408b861e02b40d088410d8a04d418583310116085c061499190961bdc5b98818895b089465c80fa82c3) (ReplayFast.packedGroup 6 0x1ffc3ef841f0ede0dc41d987fd0a4a04a41de87fa86e30f1437987e50e622b643ff841f03ce1dba094c3890fbe04a439887e504b213e40c485890d3a107c4ce8c9d01e634c424985ff0bf2102425a85f70ace0dc426d8cd8878b1f941e2864b078e06343988259193a2afa1e2c0b9083e1dbc00983c508ee11d40a38a2c878b1f9405c83c5083e1dbc23989b6878b107c3b784cd002612fc62e8387078a1db225fc58d099a11dc23a81471a1d0f161c483c5048e2fe410e44738fca063421d8247157e1f942c483c708e62002256c063031216242208a5701e5050e0c4841f0ede1334009846d08ee11d40a184810876124c12a899c88e7107c3b787ef0e622e6c462825f16a90f1e27c85650b12267464e82570a062f842804277899a16341e342318aa206ee2948b2482330464013809f083e1dbc4ce84770531046604f841f0ede004c13189d303ce027c229864a813f107c3b78013099a046410e809f19f22a6c23b847509ce32544df80c28233243420f876f0fca13341cd81190aa2210429387fb03761a5c4ce80270efe018c074899912e227540de41bb883e236c3b74119883e1dbc266801308ee11d40dd841f0ede16342668119123e2f9c12f800f191a09dc6aa4119921a26743bf88ed083e1dbc3f284cd07362484292806302061fec54e8841095a36d40cd81468207040c0bf8395046203a408c409f883e1dbc29589210ae21f944768125030a305c4868473123e1dfc08183d50c6a18a42cd8b27013e0b544ce82d1056a0adc185891a8943091c630899c88e7107c3b783cf0b1a133423983c71646003c5f34473883e1dbc486856f0efe231c4ce824704be018c2c385f51189114e10e858309f21f9447686bd083e1dbc4ce8c9d094212cc3bf860b18922b2c31c863508da102433286290aae36941c484db09b211cc2298b2712420edc3fd8b6900c62432250c4f9193a087427c877f0c16100220fc41f19821f9220fc27f150510761a3842d037d0a360a3828c869f1e7c2804193804e2c5418b8b15032602643564105820a107c0f6841d09aa0d3a243c487196d107e20f81ec88c30394112441f999a2cfa200c763189102fe05f8be30d7504160828b22870f15ac6d840f781ee026458a831686d331c413140f79a86113c00981ed08ea139c07b800f0b1a145c2c680130a82306c30240f78d2e2c3420b80f6820b2fec082434f81360aca1a5c05f0df10816102855881ab03546c04347804e072a18dcdcf1b0108ce07a803a8463049c18d411b846206ac5c341138af21402079c255050503be0818b9281b7009c4c040d388fe2f7a053c259133d020e0c3805f0b0a09646a7877680fb0a84512405b848e039c12e805b00fa2e4420f407d86d2004c03e80ef02ae029c0b1821303d901f657c82610106085c03e87c301b6284c422407d84c2085c1c4825d0236039c123807d0e4a1ec408080d280fb009c03e8369002603cc05383890226048c0738163011a197a08dc7c515ea284c55d411384ba01f41a3834f01c6085c0cc8d8515ea2bcc00781e509920e1c1e440db84fa2bd444840d38316138408d407d84c209741238bb100fa020e2c0877a80fb2bd4448875111061f1c2ae883a80b7009c02d8523089e34e202dc0db069e2e441a583690332004c145856b046602640498bfb06ce079415783e508022e440138af5033202e412e821701c6020c4e2826500fa044c25089a714fe293c02d80d28467009c53e40db86d20ab401381990026148c145844f0ad616842308c3f184a036c1194461833224ca20fc743105a21940808a5086d30d6401a81ec86b300e400743298652248c0c48798865306446f6426b87620c8456083dd0ade31d2034c02300d1084e353800e828f051c1098963001d08de15e83688427051c00784191ad21354109420f95f2098a0ffc0cd1aba0b8a0a4cbfb001d01ae2c1806a828f367406140558302023c0a4404f809e0264684404f83da051c0ff80c50196015412e828b0126004c112841f03ca037402786bf0a221b2402886cf0a5e186a02ac093012e051c0ff80131b9e360404b80130126373c13180cb018a091c11281e5147231dc107820d046e2f0c696873d097e1dac1f6826b00aa0c3c35987b284d70b04186832908c22b9a0ffc0e304c607b404b8013044a107c51c820f06b1051e0a381ed044a004c05c80c5019627840f280dd07ca2f0c13586bf00a219ba0a3c225015633f468180e303ca07b4131809701962cfc51c820d046a08dc0a38b19170e10c43b58571061e07fc063406780ce169c3124841877a155a11dc575047628ba0a6c19302be03bc07a814c9027291c4c08d11141120362b28c3090170bac531467d8836003a027c19f01ba079433e804f0d7d111661e8444900f113c2d583eb082634ac02484e71b410536424814c90072fb40f241db83b6078a3f9c52d0aa3163c2a847a3885e0b1a3bdc587111d0cb619687c488cf2fb40da42c3889e0b0c1268a1e810f021c2ba846719a50b0e673844105850f8e1f182c088231044539476b997a1cf21b9c957193d0dae1b9836a8e7f031c066473d99423752172c2f105c9186e30d83fe83b3076429a437b90ca10fc4a6408986f60222102c0ed040a297c6584233984a08ca25fc087097d128650784a1134d15e621e85788e3f1734401471d8d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c65a830f06ee113c69343538712079a0e1c0c70156009c65a81c3100a254c06383530f4e09fc39943538122031c12a8bf883870a040e1433188fe1a1a0e1c0270156066c65a81c30c3a2d3c1e583dc8123031c40f80ab004e32d43de8281012209e40b38842856f02ac6ac804d163230540ea89f1190d031e1c6830d06620d4c29188a3032a0e34488892906ce24ac15b80c714610d9e2c9819b09d2009c1b38b1c871b0cc41a98523114606943f3830f091a2cac477837704fa24c21bbc8cd015209da1b3c0ab189e2d3404b809309760d9c2b0817b06ee356462083ca866308a41c680e3072a0cc457c88b8872b038c57a88bd08e222ca198c18b103e096c198438d89f2244421e8911045208c4428438b804e26a21a9c92f01c622ea199cb670872005a033c06706a6280c19989fa87072e54190838286c301743be42cf83f6143202dc02700b63422022c36113ca27ac4b682cf00890dc60c38b4486df0624349436996d609fc40b43458a5a33e21a0c71f0b9a212a19dccc5087a203219bc1830efd0cd626384d307fd0c7e0a581ec82fb080c265852b0a4e05f2165c30105950c760c385c117250bce48e847112610b5e1cc82d6820707541388177020501ee01b807a85db1e0467481ec859f10342038a4c822b2dec60540cf819e13b432b403f807e00942028425059e1112000c11500010bae21689c085b316246e442cd894a018403186de8573113c02742b3975221a2149c56517e1019e1a98341066a2a12020c2cd0082019a0fbc65301d72ba42f68ad481a312040fb40858b021412032c25f1495005e1ff86b708b21552004c017068a0acc003800909fd00f604280b105c1000e53d82ef13b629ec173800314d100ae06a8c88800701940018aa113fd000e0328b85151e000c5408345167d000e53d82ed06760b6424e80d100560a4c31983e90baa10842e98003063a00f41ad82b9058e29d2032ca7b05d62a1a000c0eb00020192021c0c90085035e29d83de81ab035c06a8bda85db177c18f41a18342121a079c18901e5081605b8204846f13c411b413382662b920d1c6bb079e14da010c18f004105760d1815c85930e244b542c5850212f215dca670aad0a660d085a8843b10643b442138a5a0f0c31742038996153a0e6c19b076234620d2c099029f07b405481e2828702640f6814303c504762c0857b12a1033e0bf818103061b72054c11d08be053c23c867d044e0474013814308be053c23c867d0d22072c0f0830d0336033c0548bcf058a312c19f8c3f0fea077c57c81a113b203ec28c8dad0ca20b0c66588f8829f117c01381430336078419f8c3f0fea077c06780a9184a0c3408e80b9034211dc2c78a9d0a5a2c746ad82ab1a3626fc6388767085228bc2d088128287047422f81e1029e11e4348867d0a32115c0138c5508ae0d1c0a18dad0f65053e09a847708be06840a7858d199e33742738c1b085636842958b1d17da272a0a7c1e1004e309457a8477023a117c0d28299001e0da40a781df000e184469341a583c2009c61f819315ea11dc08e81a5039a02ac0ea82030cce13ec46a41cd98aa009c05c845f03422b8c36286670cdd069657a8dc503c2009c6128477023a0684007826306d2274c0a78bc105d9053e13181a10156075c1018b97130a03ec6b7411d804e047422f81a1029e15042a38c1b098207f20a7c7e1023b047422b814f1a66106415585470a8215341a381e1187e117c0d084c70a8a13342238ae3085e194416482f2829f106422f8bc6823b106422f800f198e1354155410588ee02fc4868105029e03dc552809f023a2ffc46c414f8d8611dc23a80bf121a0414511885b128a130c2278257143d0416082800e823b02fc0b3809e820b02fc23b8bfb05560abc08284d50fde089c06189bb100e047205fcd9d03322bcc2cb8457001e19f410989e10d5901a60c78b3d017d01160e68041004601a40d2859f0bae061c2ea8581173e0aea021c70f176a010c022814e829b37cc3e241439a12309461f814c825304a4448839710e104a61c5838c823b11dc23a8af50026152c6c389d304c5046608c825504b623c208cc77904ae1dc2081cb6f1399027e094810304f2027c3bf41038ee6027e0a181290232098c04f827911e6050c08c8103043a231408084a08207107c3b781430232098c2668103001e030c4f48b228207267409481430232098c04f8279083e1dbc4798063099a0e6c47f8127004e091c67a8c5d11f6147c1c487fb01d2047408185bb11fa18a46b3836f135a1a5c19b8998823304a408c82790286097c325899d11e6110c118c06306e104660a1825f0c961604013899d048e04a40bf841f0ede23b40928c9d02320f1409a890d089e018c55c891f09ea114c2c786b311f615d449087fb072a03a44d785bd12e6150c0468c7b02c208c21e2c99d0286097c389805d193a0dc6013844f1351046620f876f001e046406184d51645050e03b841f0ede004c0a1847708ea28b20a1c41f136e1dba094c41f0ede04a44008371028626da1b8c731025220043f787e503121624123825f0faa267408080f300c62cda0a1c013083e1dbc23a8129100211dc273858d099a0f143798731026a1f940a187cd163210d423541298e621f9412c81890b120a0c2fd8665025215946d2843d0fdd04a63f2873115b2) (ReplayFast.packedGroup 6 0xeea0b1c3cb0eb1003e19d878a8017002c00740ed95ea3672061c0cd004e02b40b1835109f6072c43940ad815a105c6e38b3a815b371c28c400b8836033415580ed17fa03b413080ad08360aac0768593155a002c00280cd0d4e0d8c28a8d87018630cc0f183ed08be06dc61d886110b503b606680ec82c7072c4f3874481db130c52140ad861e066407682bd08362ab40028ab1062e02b44f080cd0d4e11b41468163065206e4696881b120221c2076c41b155a00140cc8ab1062e002c06686a7058e03b41f68bcf1a5a2bd46678dc483330c5c20d82af13c2033435386ad187606643c589e7048e233a0f1c3c30a2502261808089061d077e04785d0806300d40f68359006100e669c8d2713c500c601a81ed000e00c401a844f100e0124695841308ea07f454d81e3154a14b415381de80630bac01c80311a7200c40e580050016001c4ba8035054a1edc17d8db30ded0bee01a814e85d700e451242d188c6378a139cc63154507760ee82728517143c227428989d6329c105823d17722cac17582da84d319441238bfd0c1a146416d8d69061e16845b685931a6904260848a4a83ef32542c684cd0ade10a41c74117822e09a20d6c06b08ad03ae39d84830e8d01ce38b885a80d70a242bd806b050e2be4039894d04ba038c43288dd115a07dc56e407395f20a1c144857b01d601ac57a825d01c6009c22782fb087a0b44145807308e206b436842fb911e110463742d1887a0a2c62d8655035612044308822851731bc41b4289850e03ac0358af503322be4145894f12ce15dc12e80e31122239c5d788c081d70a1c0358af50332009c2278af90f321ea43a687ab0d5a11c421f8149149901ae035828715ea091c12e80e3029e026414487910f261cbc3a187650eae181c075863485132e9c14487370f5a1e6c3a7875d030a11c42208481184d0a2614486390c761994323843d11d2137c1ef84a90ea501ae57a82870b0e062c168825d01c601ac4a88945180e22ba035cc4900d618ec41688970c8e2b72168c18b050e161c203840904ba038c0a78027089e023404c8b8d07a618e42df82d111c22e8443942d18b0e062c1e986370c26091c2388c7d05f60a7c2d082b505a2209441c848119022b1463244098316091c19d440795ea0a1c2c3824708122d04031840700d6224a204caf50202101e12e80e310761a8444d41f1990611c4474416d83e205b2202c6ed00c61c82182cab508d20c121fec053158d0fd60168dbe87e312543368a5c879700846a2434b956e2872135c3b104d50b3625282cd06961d1216fc58d0d3d0336597804905be113c20b8aad00160f2c4bc8007161a16342858aef0d723684296852b08562c740668bd085bf105c15582df16750f2e20b8aad00160fbc1fa8bdd142a2b3466e4129825221bc1e5888c87d3000c54943739b1a22441d4887e821332bc084871c84a7094c1b9409d806e02745fd878087bf20a43a842df85be131450a4315987201d418a41ff83fe06d2129c76104b2094a1b9c8c911e10cfe6d1875104b22162154c57319c108c62a185490ae903ce3f780f309f21cc421e82310f7103ce0798287100103ce3f2873101e62d7c12a87b881e71ffc3988af90f7203cc3f786f30fca162412a81890d1212b434587cd03562e1c3fc40f395f21f942c4873101e617f432387ef0b620c343fc428d81522c5a0cec43f09f2113c1c5819d09f202e4227846d087e160402e80611a921df40c684931a2e15942fd866509fa12cc154419d81720c5c2cb819d051908e615b830f060e009c11c833f159a02e42d28812867f0adc628844f084e303c0cf85ab090a123a15bcacd03360c34213856d067e026469483df06e60adc1ee43df867e0c3404c8239033615b401383730516323c67e85a506790cfe0cd830d004e0cfc1b942398ae215b411c43cb87462222085cd79094e042a1e3c1b109dd0f1630c8224878715bc27487a2872b2ccc281438d956a0792011c0230c7d08e620a823880d302840344383898e134c4c540af919a02ba1b3c78d13010bfe0988c10832b065417f41fd83fa150428342df802625e41b383ed08522f3c1c182de86cf25e420a8a6106ce0ffa1b7c24b161109ae135856b06dd0e0e20c854708f10b7600989f48113022416e83db07b201446ad436f8ad20e0a1b3c45b0a0d0b9628b801309cd09062c98be6838714cc59041b7962e06da0cac2e5101629aa0a0c79304aa246208fc57102ca2c82063c18d1a1502463ad80c70122228c12a881e8123031c1238d610122165406382470cf622f43ad87cf103e093c44c824104fa227a063c0c711720194384875b1156351408bc05f030e18e431d85bf154e047c0b58370818f031c451819d07fa0242073c4b31acd031e0ca85ff0b6617ec2df828100ca1c243ad818716be22e406388ab00be03041a7816b011a045c07381410f9e065c581419599b61d6a0b3cb310eed058612385b8827701442db40c79146227c258827b162a22f2048c8ab089e245c45d40658276031c048875b00ca22ec21f80a680cb04ec06380910eb6095466d85fb0b7e06244558063095a047c1b781ab01fe019444c413b8122031c140819503860d9c06ec3f10152310409a81670156009c65a819b02c2163c35984b9095604ec35f80dd043e089426984cd06ef0a6413143678156)) (q (ReplayFast.packedGroup 6 0x2ec077824b02c61ec2077c6ef06da060c66d85fb0b7e03bc3db40bb86da060c377801d04b206443db40b380520a5c57c8029075e0a5c381836d02da06043d9813f0c3a35d43d08827040e20ec124810680530e240c780bb075600a42f9887f0a5604e437f89f901661d34692813f0c5e18746ba801d1046081c10580a10b9620da059c0bb031e00a42f983ab016621fa09cc0b302fa02a40da81391a4906d62f08d2482fb00b40be41a786320c84116888482fb007442a874d10ca10f4053402986a60e245c880bb075605f437d885f10a2023c014801d01061d22014c85110be1d2402f834f048e2d54014417d81760eac1cc817d09aa0e6a0bec87d0dfa023c37e886302fa3294429417d8e96017c041834f003a091c1258a91106902ee0c787c301761ef41c887c102fa13341cd417d8f6e063c3e183890e4a079c377801d010619a43da8ca30f6102ee0c787c3017627a4652817c8323064400e417d803a1edc377872501061ed205dc7b7031e1f0c1c48d1902e232943da89e90dde132c392869900be01c40be87bf0482359c2748d3d0646091c6cc80cd15da1adc2f580bb069d05f6265835b034e080c0be80cd18d9069e2658bad028e231a0c8c581030e017c6178ab8831f0e241d28dd7073a2c4c2368725031614ac3db8c690c5e007461788e9048e09646b087b483071efc13587c082db2234135888682c713ac268825f1011055e32882631439054604c8163012a004c0ab8151006a0c5c5c883dd04c615ac10b814b1391058e0ab87d7062d04960de899881fb2a3450e406781fa2bfc03341178a620a52002c00506fd04562c08adc807f071c01f410384aa12b2078c53103b900b626582de804700b401140dd88ee176205dc08d0591016e4668467170d0076025888f15f2007202ccd690aad0076025888f00b62c543e2858f089e219c42b86af04f2211c2968873003a2d942a9847508ee131c26a8d6907fe220448483ab144d007602d804b111e2c543e2887307120ef41d988811116049c05d801d0e9e01643428b7681772204025888f00b62c543e2885704f2211c0c185890d5e037408b874f104a0b6407484810bf2049408a8ae902d607d202dc86710ae012c4478893036e1d3c0b1805a80b31c046d78a5c809701643e2804b11262994439816d10e6040c3a788250096224c2be8059079e03c4380801d014236bc05d416d82da012c02c806b036d05b6081804b00b205b43808457036d05b641280590d561f12081c04b00b22dc40db404b80b20f3c081818f10ae012c30e81d5065a2fe469b8650809705b4380805900961f120c7c16d0e02040c02c87c516e2012a0b6caf510ae01643e281850206045c6894125826a2cac41285fb0bde17fc08b874f03a2178451f8d370246081c41c822b020205b208bcaf5048e0664328410390e601643e2810311020e844238125030a0f5431b85c5022e00745bb874e822f211c02c87c515ea09e442b4103908e21cc081885715ea1c0402c87c50d560e944128b1b0c6a3584314825d0166222c5938b3905aa21e40da8b868207016413c87c4816714ac1db859080b70694380405980b2064c02d80b31049016e02c88570322064c4498481155e21ca02cc05b0e02063c2dc82470326224c2be81470e9e07b408b808d10e60e8c2388aaf0ce60a1423e8059034d016e2dc809900b502ce3578c9302062d2c10880b3166a05620dbc89310ae09fc3e241638b12017c5cd88390286091c0b1823d03fa06ac41284810bc9058e58a8c928287017c2bf816b063901de3a7843d0e85008622089b8801f089c0188c128017002c010800f0efe08543ce402180161e74007877f00ee09ec3b981d50eb2058c0dc83290f321a3c1ea802102861b7a0b1c00b0f3a14f403b800f0efe06e43cc800b0f3a058c36f827b03f61dcc04681d5045e1d620b1c00f0efe06e43cc800b0f3a0e7c0db407782c607ec0f181b9001e0ca43bf87990d361e54496848100ed07ee005879d03721e641cf8cf10f2d078e23681eb02c702340b1800b0f3a02640f186df03721e6429e8b9900ed078e36f81b90f32002c3ce879506ba14f45544163811a06e4007877f0f32002c3ce81630f2a1a6c2f8839f0dbe06de0db879682c702340dc8799119a1d6411780990dbd003e0dc879900161e742bd800f02c603cc303863b0c8e038c14387590e8a2b743cd4163834a003e0dc87990d1e1b7c0078b7102c5003e0058d1503721e6436f818f1a9a1e6c2dc8247001d06e63c581e301e60aac36f831115f21dfc0dc879700161d1416684410d120e2c3ac844f0d2e01244668b8703f6143418f86c683c72be40f142ab95f21dfc005879d034a0852152cd390fba30ea0fec12f04162c1a0dccaf90372182c57c81fc842b09fc07941b9943a2be412381b903fb1f6c07981e38efe002c13f879c837306e436f8af90efe044c3cd41b9861a06dc3bf859700d60c520dbc00b0f3a09ec13f877301e603e410a40ed8b2e2bca03bc8cd0eb1002e00584b30e8a06dc3cd80ed0efe01dc58a80f3066e34c203bc3291a61002e00580ed036e182c3bf8557071201dc5fc879880ef002c0768b150fe6027a005c00b01da01dc0dbc0ed0efe06dc67c852d0372091c04f8b1516be1e620dcc9b7036f13342c6868d08ee11d40058ac28333318c6548d3709e6) (q (ReplayFast.packedGroup 6 0x22fc595890b04f2203a035c00307ee1a8c2bc886480af000c1fb8891102224e44b386a305b1014e1d383a301e5003607780ab051a2b24245800c809f1e4c397827f0ef9013657a82628003013c6e3814f009e000403580ef048e03340648d270132000c029838911b634bc0268a4480a731b42a78955000a2902027c00100d603bc06680030192014c0278cdf154203e42ab8d271b8a330c0028045150d014e00080ef12c607b2026c4710da22fe442c4001815a030c026832f019203340e58a1d000a115c06680c901721ac402289a9150e16745508a8f13fe103c000404d99be35a41134045887a110400e40038006053a01fc0cd0b3a359a012c2991631000e00180ef048e03140cd830d019202e401282b70516091422780cd0a16026404b8139082200fc2d280451b020d2c506865914110116012844f0336000c07782b7048a2bbc285828b07ba32342d5837d03ca010613780870a6a2c6402983f8807f04ec6ac82a701b1009601280c91a4d009606480251876000c07782470e862914039819313d21edc59f802b10be1b1c07484b3008900960018247061a35644308099004a01043928747007e0b62012c30d01da0234001824701de0ad46ac88610132025c0498a591b02048c0648a45004a2134238885913d20a92020c30d012e024c52c8d81024602646ac8861000603bc123808d19b617fc2e4803f0f7621ac13f800510f62ddc47d8876807f17f4323830d01da0234001824701de0ad46ac88610132025c0498a591b02048c0648a45004a11fc686801d0b2600fc69c89e106920f8a01fc30d01da0234001824701de0ad46ac88610132025c0498a591b02048c0648a45054a009642587b70e86217442d807319b600142ff85c90c3e23ec5bb848300c9000e076830d0192000c2368099004a0d1c01f804d187500fe42587b710ba11fc14e8c2b1986066430640258006066c22788071a31000e02b8003087634fc27c80ed061a032405c80d512f6285c012803f1ab22812012c0c9061a03b402b80030876035450c8a21080625ec27c80b9142e00941a3804081ab035461d85990c1903565b6859305b634d2001c05701da0c34064814901aa287c5268003093e02b42d140d580ae052418680c9019a03540a385a501920c3402b80d507d60adc2c980ed0c1a357c6da89070211051e076830d019202e45108a1b1a46285c20582e7028e002c49e8331121903566bb80d5048105262c980ed061a03240b2808104a20b841368d5f07ca16ac27482cb1bea183450f4057861a0e34227819b02922cfc4b180c3068e2a7402b84710566000a0a4c44f01da0c340648ba31439051e4bd8a17177e288206cc08703c900c601880d8828b1bd43f5884a827f135c2a485430f4504e61978c8b0d8d04de17a809e819303240a74023804606a2094c09d03d903de07781ec81ab105462940b5954a06fa029c4130aae07b40f283e500a62f0c0fc8781070e323c1f380f702522adc28e82250062035405a88e308620edc3f8412984422e5c51c80310e51014e21683e7025229c4209855707ca323c3f9819f169e07b418b80cb018a025c1eb8c05026e014c4e841298a5a0e3a090c45d0cc1022e1d2808a820f03bc50e40fd8ab6158c24c40ef828e05240a740e182ee05bc54b80e1044903ae2208b88817721b449f80db00c6002a059c17702a502a639684650e4901c62a28b8680d313941fd83e707de0fcc35c8d2b1a41015e07e85190039013622b80a9009a015c15a806910aa11b4038881703162402034c46d056a01c4186806915a220aa02bc46d0152013464b805680d3325c236830d103a195400e8b6d0b260b040aa8d350a822f3a02bc2b508ae01c40c480270d8a015c186881d15a209a4683405780e202cc0c488230902341c1fb806909d6146c11e8056816706243408ad912022d7c5a18639003a092c2b28627102a292c4bb80ff06be2082038c73b0e821204682865b0c7a187c075830d00161d340028a9e80d334141e084811a0a1974300865b0c7a162462386cb19b60aa418688308053095c21f867f050615946b940058052064c0148389016600141b9806901de0ea43a887030262065c0ad886900e20a8405d40ef81de00a4002837301660e243a488510df61f5c00e808310bd03be002812106e502ee02f897c80d30014034888307222232034c3a9072e21f2002c389000a2e44014800507120bfc0944005800a0e8c0598029071201a409486d10dfe03e405d801d09a203bc42a818d1a0e015c1238223055103be24088230c3a015a05dc4f910aa1d341fb8cdb0bf6189c0d388cb00ad01a60028397016600a41c480bb00d2214a05dc0f9017635f437e40bb81f2065c31080470fb60074041886300d303e46be4005816600a43818005171e21643ed801d0ea2020c4344005816600a41c481290262304444888590b161c0c00988f50d2a091c12480f909a20ee4112808d041a01a459a8095000a209a059c1a5005300a414b80ef016603b405d8397075e1f0439287b50f6e073461780a7003902ee014829701de02cc07687c70ea221641cc858902fe22340b681cd003a0cfc159814509b902ce0778029052e0e2405987c7072e02ec3e040b381de00a41d7839901662232077c029075a1ef41d78882816700a414b8389016602ee5c887b50e4a) (ReplayFast.packedGroup 6 0x4c01e40178026005a0a4c01306d5051e00081a28277004c11f40dd80260372017c001005d02c600980b082730004461413580021f4a096c0010e31048e0098d7e8233004c57d411580022cb2084c013154504160008d6a8207004c09640fb80021c32076c001176503ae009898a81c700045ed40e180261ad206fc0010dc501b6000806c81b3000437c40d580021bd2068c0010db5032e000870a8193000438340c580021b82061c0010dd902e600087108157000439040a980021bda052c0010e09026600086fa812f000438a409380021b52043c0010dad021600086e881030004372407980021b62035c0010dd501a6000870280cb0004391405780021bc2029c0010da5014600086dc809f0004389404d80021c6a025c0010dcd010600083128037006c05d403b80020c42016c6c706cd00a612a8b04804b061c3be400f80020c5a006c0a91b9a0532001c46d0eea0412000c00d026a003c26681ad0002004c0ab847504390006007800303ca003410c84cd035a098c2698135098e0094158828b0002032469c8b2911c9006e00580e901e5000e0068cc9001e133426a8001000603242278a1d03961ac43c7804514d20a846e2400f829e003c07781a5019203140658029003612e415c401b812e00340078029009a04d457a801301260c6c0708a071b9e03bc2ab801b070e069400183b708620e1436289d08053003c07781e5001a032c062801b070e004c09a81a50002000c2c6827719f2300401682d101be2744293804100a21afa00dc00d001e03bc2ab814f01022bd41bc8cf90102032c077801303ca025c6e78304801f003c006806903ee006a007c1a5001e0004064844f065e00e200dcd8b001b015c01481a50006006c2918cad00761f1c025801b005206940278523001a014a027c1a5005200ec00d852300ae013c11c8b2b0f65013e3e38003195a012e3d78481155e03ca01dc0290036148c0d287b3003600a4291804b10b2015c027803b17f1013e123804e80a733f43d9404f85120922025c27f0052006c2918003109a0c3c238827d107a012c2468b2a8097006c291802900ae06940018cad1202205a00dc0570b0e00a40d280030096013c00d81ad195a1ed4425895518ce09f423d8481107a2cac40b401b90b21f1c3a8806b030a312400d883a809f00a4001828111ea00a402b804b034a09fc56c872480770e9443a4029834a000c01480e3061e1234595803b08820cf201dc05700ca2d7c032802900060c3c5c381ab009e015c0718587034a32b439583d30c7218ec2f18647039e1254029803b08e2002c03188d080cb00a4001830f091a2cac027805701c6161c0d28cad058a1cac1e9863b0c8e1254029803b08e202aa029ccbb127500ee02b802901c6161c0d28003195a1cac1e986390c1e16fc4938789002607bc00080c9170e233448c81d700c62e8416988d7054206c41e3806501f6025c01d404f80ae00a40718587034a13e421f8053009e021c12d872d0c0e18ec323860b08e209f4248877108f62caa027c053087e0694001802901c632b402b833b009e312420088e90fb214e414940538052038c02b81a51b4610fc0018cad00a62fe436682930f11014e3958ad9174d00a602b81a50006161c0298079035a32b40428d1717f217f4323809915b200a45ac81150a721d7a04cc0030c9902162c38003195a1cac1e986390c7619943238099000602144528481155e2492042c43f072a1594042409992760454453407980a6015c0d2824708ae021c39581a500ae014c1238457010e000c656858707a618ec32380991b9a096c195893b04fa01e408c40998eaa04543c3408784ae09545364053834a014c043825501321d7c13f87268133014c0438255048e06940018523195a015c240800b155e092414482c4810f014c0d280030a4632b402b8087090202640528aaf015723b413e80f28133021c029852300ae069404c80a58f121a840a04099800632b4395807989022abc132858707a61b3431a81c515d218a406880a503e605a40e880790c62126c490408780a6091c0d285230f92229c3aa824f112a09f4144889c80a706940018523195a015c2c3809900a60f4c31c863b0b7e191c5fc808701562462043c587000632b41e9863b0c8e18e42df8bf90156021c45040ab89521d545d0889480a7014c0018cad01560e9406180b9128d030e3c4879301d61d7a05cc6a116be229a055c7390fa21a843fb409984be2872043c481155e2342035c25d08ad015e0d681a50006032402b806b10aa1fa449c87851246245423883af0882018c0438247013201246b689ae81331e1448a80631355021e27c81a50002000c06480871362266c4d9899507920a2c122850b047226d42ba83f506ea2692043c0ef0092264a035c003010e224404c806b00061eac5c3894f0356040a04cc003010e22443d581a5195a095446080eb129d021e0d28003010e09fc3e14087834a000c65680870132095413f87348133000c0648d070a1211ec2408441115a0a344c34087834a000c6568471001609540358943020603ac0d58b87116901ae001830e80af06940018cad07ee015c035874d0f0a1ea421f850908e2002a035c06b0006215449b843f0192113c637891480d7069400183f7195a01ac55f804506f501ae0018cad07ee345c23d848100d6)))) (q (q (ReplayFast.packedGroup 6 0x28744dd800c8007000c01f85410ade00ec01b8109057a010405a802f0b1e11dc01d803701d62d7405f80ef00ce00cc1614041806e042421b80ef0b1e33b4121403f88ee00ec01b80eb0b1e0a6c1854003806e042405a8b230056019c2c78b150aa601b44e7842f000500de23a858f07de05b415d402f807611dc295839b005e0c0c1c080ea805f163c033839b0a5601b405a8b2308ee11d40158b150aea048c25182dd09ee10cc2a28003817e340443087b70152212c2c48003103100ae01586b3073601c401d402b815600ac23a803b170e00dc39f803f00820592015c0ab016a163c58a85570aaa14a4269816d0166036c071802b043e2bf40d9802e81b707a4059c55709a6163c2aa8b6718b202ac58a81ed03ae149c0718115043e2bf414c8b82815703bc2ab8017802e07b2000c28b0b4a0002053c01701ed027609883b5032e057c6d48d7d0136052c08f84ae811b1e4c046809d028221a204ec069129e36ec046c05b011a0274130811d0156061c130825d10d2254446f843f0cc5027602d809d0155023602d80ab011a027648c8589015d02360348075129d01a61e7800e80cb064c57c8069013a0234032893b12a2162402f80af04aa0072046c09d15f2064c053804d12320cfc04640a78326027412c80690b12062414180a70d460aca057c189050617ec2df8166813b064c57c80690f5a0cfc0c9879301862be43c4806902261eb2034c193004e02bc034809d130101a601381930ea2241403440af804e1f6c57c81931296246443480ab0f26016c0a0802901de29144a3800908de25f41a782a3051d0276030815680db105468f403797da02ba00fc00f0a9a0ecc40140098012291407786a712d2033407f81cb1ad20d3400289e714921344010400981b60274059803705de28d452380090f4a0a4451e8a31093a040c0048981003e2dd400783e507b6301433c806c8207108c2018bbb07c2175201bc09d019a00dc4e140db8b3a027201bcb85006d02ce0668a42813b033404e8963006d027606d89c2806f03fc01b80ef001e0ab4556803507ca0f9c04e83bf19ca36ac0cb8ad306aa00ec0bd812b0ada040c15f80b281ff009c28c80dd89f6072c00e40db85ee290205ac06711f603bc23b8027089e02d400e84d509f5018e03180610251018e06a806300a100d60a8803502dd0176013844f13ce008450f404f8016013c426805d01b5033e1da8274811b10f42c0808d0cba19ac6a88d0c811b16d42e1837102d62e4a03bc0a305ad019e266858d011a16ac03b808d089a019c0c984cd0b1a155c4db834504be07b40a280e3078902362668d8b0d5203bc1c34067811a362c0778066811b13342c685ab00ce01de077841305c9019e47d800e80670cbc0334021804201da00fc033003d022604d8232804b063401240598a8206ea01fc1af03fd007e01b801e805f057409d4011807600bc114800b00b22c543c483a90efa00442c98787087a12dc2c983d902210046017864f001600bc114877d054200443c3843d01fd0046005802f04521df402c8b150f1211c401f8c7f011a33cc3c18521032e2aac1d4857b09d20044259810b0a7e0c1c18486750aea128c5f2864715d6300c0ba8755011211645f740898672086c58381d903d5004612080ef004e0d0c4b78a77060e004201fc05919e61e0c0cb8aab00162c543c484710af600bc11486150c2e19d432d8d53180612cc25b87550f0e133c01f824101de25ba02cc00b01ba163c017877d0016037404480cf08da0164005872d04520eac58040cf80a21df4005872d011e033c315874081bb1cb40a487888113002c028872d011e00bc114877d054202243c3843d01ba03fe2278a6881bb2cfc34b89da81130f6c39683b30f06049c0058051011e033c017822909d200fc07f82bd060e037404440ff89d2014401783651a7a133c07f85cf0ea902260448307061208c45f286c109720052017c03b027e2b4c396800b02921e241de826b0f0600ec3be813f15a61cb400581490f120144047839907ba05c41918237021200bc3c384cb057500be27c802f0892155a017c43d07d2276c0828301005e29ba09fc03b04d61e0c2c78789027e1cb4005814980a22dac13e875517021dc209fc5930f0e163c3c48051077e002c2388397151206743a0411195160f4454340b581de02d40e540318f0200c2078ca390bd101fe07681ec80b71e4c434805d0155005e077800f162a053c00780ef0d66200c077800f09aa2c5401d8a950516005c26984c7099a03b403f85a100b6163c185855902e60f742a1823b1a5a2ca442d407f962a0c0409f8b651722052202dc1530075005e07781e501e2133426384d300fe068400b823109ea083c007401780fe03c410c84cd098e134c14580ef02aa15a45ad852b002e2be41bb811080830af42ac401796ce01fc26984c70342005c020829900b5055607785550b1e003a0a4c195013d03c626a8219098e134c14589030a5a2bc44e680f102ea05240b686c5091224240204017894608c40aa8017057a0102016c28b1a4d0006000802c828b0004301412980020512037c0010251004e009806e82df000466b416d80260cd20b2c01304e5056e0008dc282af0004202409d800202720aac0130665054e0098382829f000417640cf8002033a0a6c01312e901ee000807a807b) (q (ReplayFast.packedGroup 6 0x2400280030f8e21d4124808f069e017c02d40078012004c0028589002e000c00580a10f66006c3e38875011e031c5a882490b5a2ba4003401b800a09fc3d980a109021624661815b06de17942bf87b1048e28da004c00f002602a400d87db01320364004807c8037005c09a40138026000c002801d04b2062468b85790151004e009801d0006001404180171b7217f4323858900e62b8400580151065004e001801d000a020c00b8cc2800f001c008c20b0d0605d4138400783a2075457b800a8007003c57c8011000a063400183df00260084003401380060014023875104fe1c940978b7f07be29140778bcf0092004a005c00f15f2006c0028025001e00a40158065003e002c12a8142803f003c01580270036009401480610006002400f897d148a0a841788091077e260a015c005001e000c0158215116d00ae00d8029004a01840078003000a002400f8a4508e21f44047834f04aa1d7a014c00f0006001401488b104fe1f2a014c00f000a009400d8065004e00a45228471115100a607780290ead009605280c90012006c0078003019611c4522801f80923644680401b80d2208c0138003104e206c2388009148a012469c8818803300d40f640078a121ac4022844f148500160078007000a018c1b080b8800f001c0018005009e006c21d844101720234012857b08e2048448780190fb61f8c0478a5d16d609f41d7801e8033001400d8441009e000c0468471017215ec00380250242243c21d8911075200643f1808f14ba2dac13e801f8b5e16cc45088eb0c26190c32d81d505f2125c16a8563040a039c29f4019809e000c002801b0882023448883a908e202e42bd8007004a0484487843b00320a7c2c98197004e007c32d86771806125c450856308f602dc29f84b31ace1914092401f81720094001808d0b6617dc05e802b0181006e02780070032000c00f80b9011a0094238801b092a1f8c32d87db0b6617dc48880bd01820ea4015c2e902d2028424d88a1013a244a00fc04f0032000c150801f0056006c1f88a5d12620bc417385ad0b66009c314865b01fa2b7c49a83b1134d00ae00c829f0056009c69c402b8006013402784710092291200fc0070032013c150801f012e1f6c02b401f800e006402782a1000600141c580270092007c3ed82f31489007e027829f00061fb42388bf314ee196c01d85b30602268405e4007804e001a00dc47107e1006600c8009009d0066013897c800f113c1a089a8800b001427c8341089e04a41c54005801e001c42c8005107a09f43da801d0fb621440038859109a11c44258129004e0a844d58b2312f9001e033801c800b0074002806710b10016002801d000e215422a87b501aa00641b4804e803318740024007803600160078853000a214400387b5025e000c42c884b0252009c4268b7f08e20a844d58479083625f2003c853024e1d04002885101d204f40018859072603544268471027201542e3884b0c2a31aa002c01d01aa0014427800710aa000c3ed88590f6a148403b804e800f001442780d50146161c00c80070f69006606a8005109e1d0423f8187003a084c00c4005801e03544268005003a000c3ed88590f6a04e4238836903aa058c51982d505f218b42af401b8d4a035430e83cb102d001e003804e8033213455788588023003c00180c315f20044029827f00a1005e001800e802300440c980c2802300440b080111a9a01ac0058019010a024c21f81f08023002c00c808507460144008801701be03e42688bd917f1006600180c315f2006a008c00b08e215ec00b80df01f2006c00880190c76158c32384968037005c06f80f900a2065c1df862104f6034200cc47100a202140a38011074619044eb827b0c0212cc0688225041603ec5884017801e014413d80d1032e002c2388015010e005c00d8b0316f2006407a804b01620bf4062401b801604bc5bf809b003602c401e80c505fa070c025401b826607845224017865e09ec0688015010e12040058471032e15ec5ce80170136025408c80e10102033c03c84e3009614842284017832e09ec0688b9d0902002c238857b16f2012c2908017021e0434040807909c6114200bc1971606076c0a64015825e19c42b88b07042207545a5820101360562008c085028e2df2003c08f0115000e0018007001a02d40a281ec801b001c00183b307b602d458a80ef020e153405f896900ce051430586510f1e04b4006801503bd001e00380a70006004400380ef07b6163c58a82250fe6323c00b80e300f608d430c401781ee001a008c0b500060ecc003801101de0e1c2c780bb01ee2634594401180060ecc05a8010802b0394304832702f20c92003c007044d004623086c0800f000c58a854d00de001c26980030a86007c266854d00ea02d42c78b150076347c0a982310036005427a82dd00ba2c5405a824d04ce03a40088279022e094a00aca1d002a03b402187a30b421ac2003c003003e13342a68075162a27bc2ce8a0113e627dc173809f03321922001c0030aae005c0018b650b1e15542ab802b016a2c540038c7b022a0162003c58f00ea000c5b285550d66155c01580b5162a00cc0f48bed16b6001c5a381d3005d00ce2c780030aaa14a45b2802b193500be00d81368007019c05a858f162a03bc05f8475005e000c1e682e318f6) (ReplayFast.packedGroup 3 0xc11381bf03961074694831e800f001c10d8009089e009c06e4009800e086c03385190092001c03f8030800f089c002c0270006072c20e84150895000e0078af9000a006c13d80070012162400b8003002220fc00a807300161b2c2f38a45105a06ac077823c8023001400485890006004400b80130036009c00780070fb600742388a451646012469c401d800600141258247000e004c00b882f0bba02b410486830112038200dc00f00ca001a008c05f015d001e0038013000600140c480170f660754008801b04fe03cc3d88471049604046838d1701a615942fd87bb0bde046a00dc013002e1ecc00381d50022))) (q (ReplayFast.packedGroup 2 0x41fe800a802300240038003000a097c2274009800e000c0028219042e0022002c027039606fc21680051a521e040f681e500220b3c2244011822a089a003c00701de009c10c82170822008c2ed86230d8e0024078800b81de2914013844f000613e406b81c080131b1c0138038800f001c002c027000a) (q (ReplayFast.packedGroup 1 0x892000c001019a00160138d270005000600880070006001410c821701de33f455e83570012001c00180050432085c363802701de104401185db0c46) (ReplayFast.packedGroup 0 0x4007800d00920012000c0030002009c0e44001800600040138019005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19228 : (runProg 6 (evenMask 217) (s19228,get4 s19228 0) p19228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h40 h44 h56 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u30 := (R (R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s19228 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5163 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z7165 u44 44) u108 108),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2541,Z3619⟩,⟨⟨(R u65 Z227 65),(R Z5296 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1606,(R (R Z7834 u44 44) u108 108),Z1606,Z1606⟩,(R u63 (R u56 Z2815 56) 63),Z4006⟩,⟨⟨(R u15 Z518 15),(R Z5676 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u104 Z2004 104),(R Z3095 u44 44),(R Z4782 u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2342 u111 111),(R u63 (R u56 Z3269 56) 63),(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5216 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z7510 u24 24) u88 88),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,Z2594,Z3688⟩,⟨⟨(R u15 Z308 15),(R Z5454 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1723,(R u49 Z2932 49),(R Z4206 u84 84)⟩,⟨⟨(R Z591 u44 44),(R Z5720 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,Z2110,(R u63 Z3127 63),(R Z4867 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6861,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2361,Z3325,(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5249 u84 84) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1390 u95 95),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u56 Z2666 56),Z3764⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5505,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z1812 u100 100),Z2992,Z4548⟩,⟨⟨(R u30 Z688 30),(R (R Z5755 u100 100) u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,Z2155,Z3208,(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R u18 Z973 18),(R (R Z6951 u24 24) u88 88),(R u18 Z973 18),(R u18 Z973 18)⟩,Z2390,Z3437,(R Z5068 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5271 u84 84) u100 100),Z160,Z160⟩,⟨(R u90 Z1433 90),(R (R Z7736 u44 44) u108 108),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2738 113),Z3854⟩,⟨⟨(R u65 Z449 65),(R Z5623 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1920 u102 102),(R u63 Z3031 63),(R Z4743 u76 76)⟩,⟨⟨(R Z722 u94 94),Z5849,(R Z722 u94 94),(R Z722 u94 94)⟩,Z2229,(R u63 Z3237 63),(R Z4979 u76 76)⟩,⟨⟨(R u86 Z1112 86),Z7032,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 (R Z2524 u17 17) 49),Z3501,Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5181,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 Z2546 49),Z3639⟩,⟨⟨(R u65 Z238 65),(R Z5303 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z7844 u44 44) u108 108),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R u127 Z2849 127),(R Z4078 u76 76)⟩,⟨⟨(R u79 Z550 79),Z5696,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u104 Z2010 104),Z3101,Z4806⟩,⟨⟨(R u15 Z764 15),(R (R Z6805 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2348,(R u63 (R u56 Z3273 56) 63),(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5235 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R (R Z7528 u24 24) u88 88),Z1341,Z1341⟩,(R u113 Z2622 113),Z3733⟩,⟨⟨(R u79 Z331 79),(R (R Z5464 u100 100) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1737,(R u113 Z2952 113),(R (R Z4214 u84 84) u100 100)⟩,⟨⟨(R u15 Z634 15),Z5725,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2133,(R u127 Z3152 127),(R Z4908 u76 76)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z6875 u44 44) u108 108),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,Z2365,Z3375,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5257 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1399,(R (R Z7561 u24 24) u88 88),Z1399,Z1399⟩,(R (R Z2695 u84 84) u120 120),Z3794⟩,⟨⟨(R u104 Z392 104),Z5596,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1821,Z3002,(R Z4562 u100 100)⟩,⟨⟨Z693,(R Z5772 u100 100),Z693,Z693⟩,Z2170,Z3215,(R (R Z4930 u76 76) u84 84)⟩,⟨⟨(R u18 Z984 18),Z6993,(R u18 Z984 18),(R u18 Z984 18)⟩,(R Z2398 u102 102),Z3456,Z5091⟩⟩,⟨⟨⟨Z165,(R (R Z5276 u84 84) u100 100),Z165,Z165⟩,⟨(R Z1473 u31 31),(R (R Z7760 u44 44) u108 108),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u113 Z2745 113),Z3863⟩,⟨⟨Z472,Z5652,Z472,Z472⟩,Z1931,(R u127 Z3050 127),(R Z4747 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z6717 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2240 u108 108) u111 111),(R u127 Z3248 127),(R Z4984 u76 76)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z7091 u24 24) u88 88),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,(R u113 Z2528 113),Z3536,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5189,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1267 90),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u49 (R u18 Z2551 18) 49),Z3668⟩,⟨⟨(R Z270 u22 22),(R Z5309 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7848 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 (R Z2880 u40 40) 56),(R Z4094 u76 76)⟩,⟨⟨(R u79 Z557 79),(R Z5710 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),Z3115,(R Z4849 u100 100)⟩,⟨⟨(R u15 Z768 15),(R (R Z6824 u44 44) u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2353,(R u127 Z3294 127),(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5239 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1366 u31 31),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2633 113),Z3741⟩,⟨⟨(R u79 Z341 79),(R Z5472 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1762 u100 100),(R u113 Z2958 113),(R Z4248 u84 84)⟩,⟨⟨(R u79 Z648 79),Z5737,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2141,(R u127 Z3165 127),(R (R Z4912 u76 76) u102 102)⟩,⟨⟨Z960,Z6879,Z960,Z960⟩,Z2375,Z3395,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5261 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1403,Z7643,Z1403,Z1403⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3823⟩,⟨⟨(R u1 Z415 1),Z5601,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1843 u40 40) u44 44),(R u90 Z3007 90),Z4714⟩,⟨⟨Z708,(R Z5788 u100 100),Z708,Z708⟩,Z2182,(R Z3225 u94 94),(R (R Z4936 u76 76) u84 84)⟩,⟨⟨Z1023,(R (R Z7011 u44 44) u108 108),Z1023,Z1023⟩,(R (R (R Z2475 u40 40) u44 44) u47 47),Z3465,Z5101⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5281 u84 84) u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1494 u94 94) u95 95),Z7764,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u56 Z2767 56),Z3874⟩,⟨⟨Z492,Z5661,Z492,Z492⟩,Z1941,(R u127 Z3061 127),Z4757⟩,⟨⟨(R u79 Z743 79),(R (R Z6743 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2319 u47 47),(R u127 Z3254 127),(R Z4991 u76 76)⟩,⟨⟨Z1141,Z7129,Z1141,Z1141⟩,(R u113 Z2532 113),Z3578,(R Z5150 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5212 u84 84) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1318 90),(R (R Z7503 u24 24) u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2572 113),Z3680⟩,⟨⟨(R u86 Z287 86),Z5436,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u113 (R u65 Z1701 65) 113),(R u56 (R (R Z2884 u24 24) u40 40) 56),(R Z4122 u84 84)⟩,⟨⟨(R Z587 u44 44),(R Z5716 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,Z2083,(R Z3121 u108 108),Z4857⟩,⟨⟨(R u79 Z792 79),(R (R Z6843 u44 44) u108 108),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2357,(R Z3316 u120 120),(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5245 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R (R Z7543 u24 24) u88 88),Z1375,Z1375⟩,Z2645,Z3760⟩,⟨⟨Z353,Z5490,Z353,Z353⟩,Z1785,(R Z2988 u26 26),Z4362⟩,⟨⟨(R u79 Z660 79),Z5749,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2145,Z3194,(R Z4920 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6893,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2381,Z3418,(R (R Z5064 u84 84) u102 102)⟩⟩,⟨⟨⟨Z152,(R Z5267 u84 84),Z152,Z152⟩,⟨Z1413,Z7657,Z1413,Z1413⟩,(R u113 Z2727 113),Z3830⟩,⟨⟨(R u65 Z440 65),(R (R Z5608 u100 100) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1880,(R u63 Z3019 63),(R Z4738 u76 76)⟩,⟨⟨(R Z718 u94 94),(R Z5810 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,(R Z2188 u108 108),(R Z3229 u94 94),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨(R u86 Z1053 86),(R (R Z7027 u44 44) u108 108),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u104 Z2494 104),Z3491,Z5125⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5290 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1503 30),Z7791,(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R Z2800 u102 102) u120 120),Z3880⟩,⟨⟨(R u90 Z504 90),(R Z5671 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,(R Z1948 u40 40),Z3071,(R (R Z4775 u84 84) u102 102)⟩,⟨⟨(R u79 Z751 79),Z6790,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2329,(R u63 Z3265 63),(R Z5000 u76 76)⟩,⟨⟨Z1167,Z7150,Z1167,Z1167⟩,(R u113 Z2536 113),Z3614,(R Z5157 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5164 u102 102),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z7166 u44 44) u108 108),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u49 Z2542 49),Z3620⟩,⟨⟨(R u65 Z232 65),(R Z5297 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7835 u44 44) u108 108),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u63 Z2826 63),Z4042⟩,⟨⟨(R u15 Z519 15),(R Z5678 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u104 Z2006 104),(R Z3096 u44 44),(R Z4783 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z6802 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2344 u111 111),(R u63 Z3270 63),(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5218 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z7523 u24 24) u88 88),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u49 Z2597 49),Z3697⟩,⟨⟨(R u15 Z309 15),Z5457,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1730,(R u113 Z2940 113),(R Z4210 u84 84)⟩,⟨⟨Z618,(R Z5721 u102 102),Z618,Z618⟩,Z2112,(R u63 Z3128 63),Z4903⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6869 u44 44) u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2362,Z3326,(R Z5038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5251 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1392 u95 95),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2667,Z3765⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5587,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R Z1813 u100 100),(R u90 Z2995 90),(R (R Z4554 u100 100) u102 102)⟩,⟨⟨Z689,(R (R Z5757 u100 100) u102 102),Z689,Z689⟩,Z2156,Z3209,(R (R (R Z4927 u76 76) u84 84) u100 100)⟩,⟨⟨(R u18 Z974 18),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u18 Z974 18),(R u18 Z974 18)⟩,Z2393,Z3439,(R Z5069 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5272 u84 84) u100 100),Z161,Z161⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7743 u44 44) u108 108),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u113 Z2739 113),Z3858⟩,⟨⟨(R u65 Z450 65),(R Z5624 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1922 u102 102),(R u63 Z3037 63),(R Z4744 u76 76)⟩,⟨⟨(R Z723 u94 94),Z5862,(R Z723 u94 94),(R Z723 u94 94)⟩,Z2230,(R u63 Z3238 63),(R Z4980 u76 76)⟩,⟨⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z7085 u24 24) u88 88),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,(R u113 Z2525 113),Z3510,(R Z5138 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5183,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1262 90),(R (R Z7319 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2547 49),Z3641⟩,⟨⟨(R u65 Z239 65),(R Z5305 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R Z7845 u44 44) u108 108),(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,(R u127 Z2850 127),(R Z4080 u76 76)⟩,⟨⟨(R u79 Z551 79),Z5703,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2029 u111 111),Z3106,Z4812⟩,⟨⟨(R u15 Z765 15),Z6815,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2350,(R u63 Z3274 63),(R (R (R Z5012 u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5236 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1362 u31 31),(R (R Z7529 u24 24) u88 88),(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u113 Z2623 113),Z3735⟩,⟨⟨(R u79 Z334 79),(R Z5466 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1759 u100 100) u102 102),(R u113 Z2953 113),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u79 Z645 79),Z5732,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2134,(R u127 Z3153 127),(R Z4909 u76 76)⟩,⟨⟨Z917,(R (R Z6876 u44 44) u108 108),Z917,Z917⟩,Z2366,Z3378,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5258 u84 84) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1400,(R (R Z7562 u24 24) u88 88),Z1400,Z1400⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3799⟩,⟨⟨(R u104 Z394 104),Z5597,(R u104 Z394 104),(R u104 Z394 104)⟩,Z1822,Z3003,(R Z4572 u100 100)⟩,⟨⟨Z702,(R Z5773 u100 100),Z702,Z702⟩,Z2171,Z3217,(R (R Z4932 u76 76) u84 84)⟩,⟨⟨(R u18 Z985 18),(R (R Z6996 u44 44) u108 108),(R u18 Z985 18),(R u18 Z985 18)⟩,(R Z2399 u102 102),Z3460,(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5277 u84 84) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1490,(R (R Z7761 u44 44) u108 108),Z1490,Z1490⟩,Z2750,Z3864⟩,⟨⟨(R Z483 u26 26),(R Z5653 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1932,(R u127 Z3051 127),(R Z4749 u76 76)⟩,⟨⟨(R u15 Z735 15),Z6723,(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2241 u111 111),(R u127 Z3249 127),(R Z4987 u76 76)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z7092 u24 24) u88 88),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,(R u113 Z2529 113),Z3553,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1268 90),(R (R Z7491 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2568 113),Z3672⟩,⟨⟨(R u86 Z276 86),(R Z5312 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7849,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 (R Z2881 u24 24) 56),(R Z4096 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z5712 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z3118 u108 108),(R Z4850 u102 102)⟩,⟨⟨(R u79 Z786 79),Z6826,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2354,(R u127 Z3296 127),(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5240 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R (R Z7535 u24 24) u88 88),Z1369,Z1369⟩,(R u113 Z2634 113),Z3756⟩,⟨⟨(R u79 Z343 79),(R Z5474 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1763 u102 102),Z2965,Z4322⟩,⟨⟨(R u79 Z656 79),Z5743,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2142,(R u127 Z3166 127),(R Z4914 u76 76)⟩,⟨⟨Z961,Z6881,Z961,Z961⟩,Z2377,Z3397,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5263 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,(R (R Z7647 u44 44) u108 108),Z1404,Z1404⟩,(R u49 Z2706 49),Z3826⟩,⟨⟨(R u1 Z426 1),Z5604,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1844 u40 40) u44 44),(R u90 Z3009 90),(R Z4733 u76 76)⟩,⟨⟨Z710,(R Z5798 u102 102),Z710,Z710⟩,(R Z2183 u108 108),(R Z3226 u94 94),(R Z4953 u76 76)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z7012,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R (R Z2477 u44 44) u47 47),Z3467,Z5116⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5283 u84 84) u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1495 u94 94) u95 95),Z7768,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R Z2778 u22 22),Z3875⟩,⟨⟨(R u90 Z495 90),(R (R Z5663 u100 100) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,Z1942,(R u127 Z3062 127),(R Z4759 u102 102)⟩,⟨⟨(R u79 Z744 79),Z6745,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2326,(R u127 Z3257 127),(R (R Z4993 u76 76) u102 102)⟩,⟨⟨(R (R Z1151 u24 24) u31 31),(R (R Z7132 u44 44) u108 108),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,(R u113 Z2533 113),Z3579,(R Z5153 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5213 u84 84) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1324 90),(R (R Z7504 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2573 113),Z3682⟩,⟨⟨(R u86 Z290 86),Z5442,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 (R (R Z2885 u24 24) u40 40) 56),Z4130⟩,⟨⟨(R Z588 u44 44),(R Z5717 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2084,(R Z3122 u108 108),Z4858⟩,⟨⟨(R u79 Z793 79),Z6846,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2358,Z3317,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5246 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1376,(R (R Z7544 u24 24) u88 88),Z1376,Z1376⟩,Z2647,Z3761⟩,⟨⟨(R Z375 u40 40),Z5492,(R Z375 u40 40),(R Z375 u40 40)⟩,Z1789,(R Z2989 u26 26),Z4366⟩,⟨⟨Z669,Z5752,Z669,Z669⟩,Z2146,(R u30 Z3195 30),(R (R Z4922 u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z6896 u44 44) u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2384,Z3432,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5268 u84 84) u100 100) u102 102),Z156,Z156⟩,⟨Z1414,(R (R Z7678 u44 44) u108 108),Z1414,Z1414⟩,(R u113 Z2731 113),Z3831⟩,⟨⟨(R u65 Z441 65),(R Z5610 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1894,(R u63 Z3023 63),(R Z4739 u76 76)⟩,⟨⟨Z719,(R Z5812 u102 102),Z719,Z719⟩,Z2189,(R u63 Z3232 63),(R Z4959 u76 76)⟩,⟨⟨(R u86 Z1057 86),(R (R Z7028 u44 44) u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u104 Z2495 104),Z3493,Z5126⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5291 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1504 30),(R (R Z7809 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2806,Z3881⟩,⟨⟨(R u90 Z505 90),(R Z5673 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,(R Z1950 u40 40),Z3086,(R Z4777 u84 84)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z6794 u24 24) u88 88),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2330,(R u63 (R u56 Z3266 56) 63),(R Z5001 u76 76)⟩,⟨⟨Z1168,(R (R Z7158 u44 44) u108 108),Z1168,Z1168⟩,(R u113 Z2538 113),Z3616,(R Z5158 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5174,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u95 95),(R (R Z7308 u24 24) u88 88),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u49 Z2544 49),Z3633⟩,⟨⟨(R u65 Z233 65),(R Z5299 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1653 u88 88) u94 94) u95 95),(R (R Z7836 u44 44) u108 108),(R (R (R Z1653 u88 88) u94 94) u95 95),(R (R (R Z1653 u88 88) u94 94) u95 95)⟩,(R u127 Z2846 127),(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u15 Z524 15),(R Z5679 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u104 Z2007 104),(R Z3097 u44 44),(R Z4803 u100 100)⟩,⟨⟨(R u15 Z762 15),(R (R Z6803 u24 24) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2345 u111 111),(R u63 Z3271 63),(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5220 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u49 Z2598 49),Z3706⟩,⟨⟨(R u15 Z320 15),Z5462,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1735,(R u113 Z2943 113),(R Z4211 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z5723 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2130,(R u63 Z3140 63),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z6872,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,Z2363,Z3352,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5254 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1393 u95 95),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2671,Z3769⟩,⟨⟨(R u104 Z383 104),(R Z5589 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1814 u100 100),Z2997,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R u30 Z690 30),(R (R Z5759 u100 100) u102 102),(R u30 Z690 30),(R u30 Z690 30)⟩,Z2167,Z3211,(R (R (R Z4928 u76 76) u84 84) u102 102)⟩,⟨⟨Z979,(R (R Z6955 u24 24) u88 88),Z979,Z979⟩,(R Z2395 u102 102),Z3452,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z5273 u84 84) u100 100),Z162,Z162⟩,⟨Z1447,(R (R Z7754 u44 44) u108 108),Z1447,Z1447⟩,(R u113 Z2743 113),Z3860⟩,⟨⟨(R u65 Z452 65),Z5636,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1929,(R u127 Z3045 127),(R Z4745 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5865,(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R Z2236 u108 108) u111 111),(R u63 Z3241 63),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z7086 u24 24) u88 88),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,(R u113 Z2526 113),Z3521,(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1264 90),(R (R Z7338 u44 44) u108 108),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 (R u18 Z2548 18) 49),Z3642⟩,⟨⟨Z247,(R Z5306 u84 84),Z247,Z247⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z7846 u44 44) u108 108),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,(R u127 Z2852 127),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u79 Z555 79),(R (R Z5708 u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u104 Z2065 104),Z3108,Z4827⟩,⟨⟨(R u15 Z766 15),Z6819,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2351,(R u127 Z3291 127),(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5237 u84 84) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1363 u31 31),(R (R Z7530 u24 24) u88 88),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u113 Z2624 113),Z3738⟩,⟨⟨(R u79 Z335 79),(R Z5469 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1760 u100 100) u102 102),(R u113 Z2955 113),(R Z4240 u84 84)⟩,⟨⟨(R u79 Z646 79),Z5734,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2135,(R u127 Z3154 127),(R Z4910 u76 76)⟩,⟨⟨Z922,(R (R Z6877 u44 44) u108 108),Z922,Z922⟩,Z2367,Z3392,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5259 u84 84) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R Z7564 u24 24) u88 88),Z1401,Z1401⟩,(R (R Z2697 u84 84) u100 100),Z3810⟩,⟨⟨(R u104 Z397 104),(R Z5598 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,Z1828,(R u90 Z3004 90),(R Z4582 u100 100)⟩,⟨⟨Z704,(R Z5784 u100 100),Z704,Z704⟩,Z2179,Z3220,(R (R Z4933 u76 76) u84 84)⟩,⟨⟨(R u18 Z986 18),Z6997,(R u18 Z986 18),(R u18 Z986 18)⟩,(R Z2400 u102 102),Z3463,(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5278 u84 84) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1491,(R (R Z7762 u44 44) u108 108),Z1491,Z1491⟩,Z2753,Z3866⟩,⟨⟨(R Z484 u26 26),(R Z5654 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1933,(R u127 Z3056 127),(R Z4750 u76 76)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z6734 u24 24) u88 88),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,Z2295,(R u127 Z3250 127),(R Z4989 u76 76)⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z7094 u24 24) u88 88),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,(R u113 Z2530 113),Z3572,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5209 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1287,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z1287,Z1287⟩,(R u113 Z2569 113),Z3675⟩,⟨⟨(R u86 Z281 86),Z5432,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u49 (R u1 Z1679 1) 49),(R u56 (R (R Z2882 u24 24) u40 40) 56),(R Z4106 u76 76)⟩,⟨⟨Z579,(R Z5713 u100 100),Z579,Z579⟩,(R (R u104 (R Z2081 u100 100) 104) u120 120),Z3119,Z4852⟩,⟨⟨(R u79 Z787 79),Z6827,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2355,(R u127 Z3297 127),(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5242 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z1370,Z1370⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R u79 Z344 79),(R Z5477 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1765,Z2968,Z4326⟩,⟨⟨(R u79 Z657 79),Z5746,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2143,Z3175,(R Z4917 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6883,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2378,Z3399,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5264 u84 84),Z139,Z139⟩,⟨Z1411,Z7649,Z1411,Z1411⟩,(R u49 Z2707 49),Z3828⟩,⟨⟨(R u65 Z434 65),Z5606,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1871,(R u90 Z3010 90),(R (R Z4734 u76 76) u84 84)⟩,⟨⟨Z712,(R Z5801 u102 102),Z712,Z712⟩,(R Z2185 u108 108),(R Z3227 u94 94),(R Z4955 u76 76)⟩,⟨⟨(R u86 Z1051 86),Z7014,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R Z2478 u40 40) u47 47),Z3488,(R Z5118 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5284 u84 84) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7788 u44 44) u108 108),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u86 Z2788 86),Z3877⟩,⟨⟨(R u90 Z502 90),(R Z5665 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,Z1943,(R u127 Z3063 127),(R Z4773 u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R Z6774 u44 44) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2327,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4995 u76 76)⟩,⟨⟨(R (R Z1153 u24 24) u31 31),Z7135,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u113 Z2534 113),Z3589,(R Z5155 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5214 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1330 90),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u113 Z2575 113),Z3684⟩,⟨⟨(R Z295 u102 102),Z5443,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2920 49),(R Z4155 u102 102)⟩,⟨⟨(R Z589 u44 44),(R Z5718 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,Z2107,(R Z3123 u108 108),(R (R Z4859 u100 100) u102 102)⟩,⟨⟨(R u79 Z794 79),(R (R Z6851 u44 44) u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2359,Z3318,(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5247 u84 84),Z88,Z88⟩,⟨(R Z1388 u95 95),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u56 Z2664 56),Z3762⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5493,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1808,(R Z2990 u26 26),(R Z4519 u102 102)⟩,⟨⟨Z671,(R (R Z5753 u100 100) u102 102),Z671,Z671⟩,Z2153,(R u30 Z3197 30),(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z969,Z6899,Z969,Z969⟩,Z2386,Z3433,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5269 u84 84) u100 100),Z158,Z158⟩,⟨(R u90 Z1421 90),(R (R Z7679 u44 44) u108 108),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u113 Z2732 113),Z3832⟩,⟨⟨(R u65 Z446 65),(R Z5613 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1918 u102 102),(R u63 Z3024 63),(R Z4740 u76 76)⟩,⟨⟨(R Z720 u94 94),(R Z5813 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,(R (R Z2212 u44 44) u47 47),(R u63 Z3233 63),(R Z4964 u76 76)⟩,⟨⟨(R u86 Z1058 86),(R (R Z7029 u44 44) u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R (R Z2503 u108 108) u111 111),Z3495,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5293 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1510 30),(R (R Z7810 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u63 (R u56 Z2811 56) 63),(R Z3974 u76 76)⟩,⟨⟨(R Z507 u76 76),(R Z5674 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z2001 u40 40) u47 47),Z3093,(R Z4779 u84 84)⟩,⟨⟨Z758,(R (R Z6796 u24 24) u88 88),Z758,Z758⟩,Z2331,(R u63 Z3267 63),(R (R Z5002 u76 76) u100 100)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R (R Z7163 u44 44) u108 108),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2539 113),Z3617,(R Z5160 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5177,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R (R Z7310 u24 24) u88 88),Z1235,Z1235⟩,(R u49 (R u18 Z2545 18) 49),Z3635⟩,⟨⟨(R u65 Z237 65),(R Z5302 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R Z7843 u44 44) u108 108),(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,(R u127 Z2847 127),(R Z4062 u76 76)⟩,⟨⟨(R u15 Z531 15),Z5692,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u104 Z2009 104),Z3099,(R Z4804 u102 102)⟩,⟨⟨(R u15 Z763 15),(R (R Z6804 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2347 u111 111),(R u63 (R u56 Z3272 56) 63),(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5221 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z7527 u24 24) u88 88),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,(R u113 Z2621 113),Z3719⟩,⟨⟨(R u79 Z328 79),Z5463,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1736,(R u113 Z2946 113),(R Z4212 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z5724 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2131,(R u127 Z3151 127),(R Z4906 u76 76)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z6874 u44 44) u108 108),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,Z2364,Z3357,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5256 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z1394,Z1394⟩,(R (R Z2694 u100 100) u120 120),Z3774⟩,⟨⟨(R u104 Z386 104),Z5594,(R u104 Z386 104),(R u104 Z386 104)⟩,(R Z1815 u100 100),(R u90 Z2998 90),(R Z4560 u100 100)⟩,⟨⟨(R u30 Z691 30),(R (R Z5760 u100 100) u102 102),(R u30 Z691 30),(R u30 Z691 30)⟩,Z2169,Z3214,(R (R Z4929 u76 76) u84 84)⟩,⟨⟨Z980,(R (R Z6977 u44 44) u108 108),Z980,Z980⟩,(R Z2396 u102 102),Z3455,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5275 u84 84) u100 100),Z164,Z164⟩,⟨(R u30 Z1452 30),(R (R Z7759 u44 44) u108 108),(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R u113 Z2744 113),Z3861⟩,⟨⟨Z459,Z5649,Z459,Z459⟩,Z1930,(R u127 Z3049 127),(R Z4746 u76 76)⟩,⟨⟨(R u15 Z728 15),Z5871,(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z2238 u108 108) u111 111),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u113 Z2527 113),Z3524,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1265 90),(R (R Z7388 u44 44) u108 108),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 (R u18 Z2550 18) 49),Z3654⟩,⟨⟨Z262,(R Z5308 u84 84),Z262,Z262⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7847 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2855 u120 120),(R (R Z4087 u76 76) u102 102)⟩,⟨⟨(R u79 Z556 79),(R Z5709 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),Z3112,Z4836⟩,⟨⟨(R u15 Z767 15),Z6820,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2352,(R u127 Z3293 127),(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5238 u84 84) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u31 31),(R (R Z7533 u24 24) u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨(R u79 Z340 79),(R Z5471 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1761 u100 100) u102 102),(R u113 Z2956 113),(R Z4246 u84 84)⟩,⟨⟨(R u79 Z647 79),Z5736,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2136,(R u127 Z3163 127),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R Z941 u17 17),Z6878,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2368,Z3393,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5260 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1402,(R (R Z7623 u44 44) u108 108),Z1402,Z1402⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3813⟩,⟨⟨(R Z400 u88 88),(R Z5599 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1834,(R u90 Z3006 90),(R Z4584 u100 100)⟩,⟨⟨Z706,(R Z5785 u100 100),Z706,Z706⟩,Z2180,Z3224,(R (R Z4935 u76 76) u84 84)⟩,⟨⟨(R Z995 u24 24),Z6999,(R Z995 u24 24),(R Z995 u24 24)⟩,Z2454,Z3464,Z5095⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5280 u84 84) u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1493,Z7763,Z1493,Z1493⟩,(R u56 Z2756 56),Z3868⟩,⟨⟨(R u90 Z491 90),Z5656,(R u90 Z491 90),(R u90 Z491 90)⟩,Z1934,(R u127 Z3057 127),(R Z4751 u84 84)⟩,⟨⟨(R u79 Z742 79),Z6738,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2318 u47 47),(R u127 Z3253 127),(R Z4990 u76 76)⟩,⟨⟨Z1129,(R (R Z7113 u44 44) u108 108),Z1129,Z1129⟩,(R u113 Z2531 113),Z3575,(R (R Z5148 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5211 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1317 90),(R (R Z7502 u24 24) u88 88),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2570 113),Z3677⟩,⟨⟨(R u86 Z285 86),(R Z5433 u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,(R u113 (R u65 Z1695 65) 113),(R u56 (R (R Z2883 u24 24) u40 40) 56),(R Z4116 u76 76)⟩,⟨⟨Z586,(R Z5715 u100 100),Z586,Z586⟩,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R Z3120 u108 108),Z4855⟩,⟨⟨(R u79 Z788 79),Z6840,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2356,(R u127 Z3300 127),(R (R Z5022 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5243 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1371,(R (R Z7542 u24 24) u88 88),Z1371,Z1371⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨(R u79 Z346 79),(R Z5480 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1770,Z2977,Z4354⟩,⟨⟨(R u79 Z658 79),Z5748,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2144,Z3177,(R Z4919 u76 76)⟩,⟨⟨(R Z965 u84 84),Z6891,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2380,Z3417,(R (R Z5063 u84 84) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5266 u84 84),Z141,Z141⟩,⟨Z1412,(R (R Z7655 u44 44) u108 108),Z1412,Z1412⟩,(R u49 Z2719 49),Z3829⟩,⟨⟨(R u65 Z437 65),Z5607,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1873,Z3012,(R Z4736 u76 76)⟩,⟨⟨Z715,(R Z5807 u102 102),Z715,Z715⟩,(R Z2186 u108 108),(R Z3228 u94 94),(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R u86 Z1052 86),(R (R Z7022 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3489,Z5123⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5285 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7789 u44 44) u108 108),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u86 Z2797 86),Z3878⟩,⟨⟨Z503,(R Z5668 u100 100),Z503,Z503⟩,Z1944,Z3068,(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R u79 Z748 79),Z6775,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2328,Z3264,(R Z4998 u76 76)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R (R Z7147 u44 44) u108 108),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u113 Z2535 113),Z3613,(R Z5156 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5215 u84 84),Z35,Z35⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z7509 u24 24) u88 88),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R Z2593 u82 82),Z3686⟩,⟨⟨Z300,Z5447,Z300,Z300⟩,Z1712,(R u49 Z2921 49),(R Z4194 u84 84)⟩,⟨⟨(R Z590 u44 44),(R Z5719 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2108,Z3124,(R Z4861 u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6859,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2360,Z3320,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5248 u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1389 u95 95),(R (R Z7556 u24 24) u88 88),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u56 Z2665 56),Z3763⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5504,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1809,(R Z2991 u26 26),Z4538⟩,⟨⟨(R u30 Z681 30),(R (R Z5754 u100 100) u102 102),(R u30 Z681 30),(R u30 Z681 30)⟩,Z2154,Z3198,(R (R Z4925 u76 76) u84 84)⟩,⟨⟨(R u18 Z972 18),(R (R Z6949 u24 24) u88 88),(R u18 Z972 18),(R u18 Z972 18)⟩,Z2387,Z3434,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z159,(R (R Z5270 u84 84) u100 100),Z159,Z159⟩,⟨(R u90 Z1424 90),(R (R Z7680 u44 44) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2733 113),Z3847⟩,⟨⟨(R u65 Z447 65),(R Z5616 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1919 u102 102),(R u63 Z3025 63),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R Z721 u94 94),(R Z5816 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,(R (R Z2214 u44 44) u47 47),(R u63 Z3234 63),(R Z4965 u76 76)⟩,⟨⟨Z1075,(R (R Z7030 u44 44) u108 108),Z1075,Z1075⟩,(R u49 Z2511 49),Z3496,(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5294 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1516 30),(R (R Z7833 u44 44) u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u63 (R u56 Z2814 56) 63),Z3990⟩,⟨⟨Z512,(R Z5675 u102 102),Z512,Z512⟩,(R (R Z2002 u40 40) u47 47),(R Z3094 u44 44),(R Z4780 u84 84)⟩,⟨⟨(R u15 Z759 15),(R (R Z6800 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2339,(R u63 Z3268 63),(R (R Z5003 u76 76) u102 102)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R (R Z7164 u44 44) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2540 113),Z3618,(R Z5161 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19228 ok19228)
